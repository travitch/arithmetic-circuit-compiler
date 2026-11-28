//! Arithmetic in the prime field that constraint coefficients and witness values live in.
//!
//! The exposition this implementation follows works in the rationals, which is fine for reading
//! but not for computing: a QAP needs multiplicative inverses, and a field of fractions pulls in
//! either unbounded denominators or floating point error.  A prime field gives exact inverses at
//! a fixed width instead.

use std::fmt;
use std::ops;

/// The order of the field.
///
/// 2^61 - 1 is prime, and the product of two residues still fits in a u128, so modular
/// multiplication needs no special tricks.
pub const P: u64 = (1 << 61) - 1;

/// An element of the prime field of order [`P`], always stored in canonical form (less than `P`).
///
/// Values live in a field rather than in the integers because `Gate::Inv` needs multiplicative
/// inverses, as does dividing a QAP's `t(x)` by its vanishing polynomial.  Neither is expressible
/// with integer arithmetic.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Fp(u64);

impl Fp {
    pub const ZERO: Fp = Fp(0);
    pub const ONE: Fp = Fp(1);

    /// Reduce an integer into the field, wrapping negative values around to the top of the range
    pub fn from_i64(n: i64) -> Self {
        Fp((n as i128).rem_euclid(P as i128) as u64)
    }

    /// Raise to a power by square-and-multiply
    pub fn pow(self, mut exp: u64) -> Self {
        let mut acc = Fp::ONE;
        let mut base = self;

        while exp > 0 {
            if exp & 1 == 1 {
                acc = acc * base;
            }
            base = base * base;
            exp >>= 1;
        }

        acc
    }

    /// Whether the element sits in the upper half of the field, where it is read as a small
    /// negative rather than as a huge positive
    ///
    /// Nothing in the arithmetic cares, since the field has no order to speak of, but anything
    /// writing an element out does: that is the half [`Debug`] counts down from the modulus.
    pub fn is_negative(self) -> bool {
        self.0 > P / 2
    }

    /// The signed integer this element is read as: itself in the lower half of the field, and the
    /// negative it counts down from the modulus in the upper half
    ///
    /// Every element has one, since the field is narrower than an `i64`, but only an element that
    /// came from a small integer has a short one.
    pub fn to_i64(self) -> i64 {
        if self.is_negative() {
            -((P - self.0) as i64)
        } else {
            self.0 as i64
        }
    }

    /// The multiplicative inverse, or `None` for zero, which has none
    ///
    /// Fermat's little theorem gives x^(P-1) == 1 for every non-zero x, so x^(P-2) is the inverse.
    pub fn inverse(self) -> Option<Self> {
        if self == Fp::ZERO {
            None
        } else {
            Some(self.pow(P - 2))
        }
    }
}

impl fmt::Debug for Fp {
    /// Render elements in the upper half of the field as small negatives.
    ///
    /// Subtraction gates and interpolation produce those constantly, and `-5` is much easier to
    /// recognize than `2305843009213693946`.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.to_i64())
    }
}

impl ops::Add for Fp {
    type Output = Fp;

    fn add(self, rhs: Fp) -> Fp {
        // Both operands are below 2^61, so the sum cannot overflow a u64
        let sum = self.0 + rhs.0;
        Fp(if sum >= P { sum - P } else { sum })
    }
}

impl ops::Sub for Fp {
    type Output = Fp;

    fn sub(self, rhs: Fp) -> Fp {
        // Add the modulus back in when the difference would be negative
        Fp(if self.0 >= rhs.0 {
            self.0 - rhs.0
        } else {
            self.0 + P - rhs.0
        })
    }
}

impl ops::Mul for Fp {
    type Output = Fp;

    fn mul(self, rhs: Fp) -> Fp {
        Fp((self.0 as u128 * rhs.0 as u128 % P as u128) as u64)
    }
}

impl ops::Neg for Fp {
    type Output = Fp;

    fn neg(self) -> Fp {
        Fp::ZERO - self
    }
}

#[cfg(test)]
mod test {
    use super::{Fp, P};

    #[test]
    fn test_small_arithmetic() {
        // Values that stay well inside the field should behave exactly like the integers they
        // came from
        for a in -10i64..10 {
            for b in -10i64..10 {
                let (x, y) = (Fp::from_i64(a), Fp::from_i64(b));
                assert_eq!(x + y, Fp::from_i64(a + b), "{a} + {b}");
                assert_eq!(x - y, Fp::from_i64(a - b), "{a} - {b}");
                assert_eq!(x * y, Fp::from_i64(a * b), "{a} * {b}");
            }
        }
    }

    #[test]
    fn test_negation() {
        assert_eq!(-Fp::from_i64(7), Fp::from_i64(-7));
        assert_eq!(-Fp::ZERO, Fp::ZERO);
        assert_eq!(Fp::from_i64(-1) + Fp::ONE, Fp::ZERO);
    }

    #[test]
    fn test_wrapping_at_the_modulus() {
        // -1 is the largest canonical element, so doubling it exercises the widest sum the
        // addition has to handle without overflowing a u64
        let neg_one = Fp::from_i64(-1);
        assert_eq!(neg_one, Fp(P - 1));
        assert_eq!(neg_one + neg_one, Fp::from_i64(-2));

        // (-1) * (-1) == 1 is the widest product
        assert_eq!(neg_one * neg_one, Fp::ONE);
    }

    #[test]
    fn test_pow() {
        assert_eq!(Fp::from_i64(3).pow(0), Fp::ONE);
        assert_eq!(Fp::from_i64(3).pow(4), Fp::from_i64(81));

        // Fermat's little theorem, which the inversion relies on
        assert_eq!(Fp::from_i64(7).pow(P - 1), Fp::ONE);
    }

    #[test]
    fn test_inverse() {
        for n in 1i64..20 {
            let x = Fp::from_i64(n);
            assert_eq!(x * x.inverse().unwrap(), Fp::ONE, "inverse of {n}");
        }

        // The inverse is what makes division by a constant exact, unlike in the floating point
        // interpolation
        let third = Fp::from_i64(3).inverse().unwrap();
        assert_eq!(third * Fp::from_i64(6), Fp::from_i64(2));

        assert_eq!(Fp::ZERO.inverse(), None);
    }

    #[test]
    fn test_debug_renders_negatives() {
        assert_eq!(format!("{:?}", Fp::ZERO), "0");
        assert_eq!(format!("{:?}", Fp::from_i64(5)), "5");
        assert_eq!(format!("{:?}", Fp::from_i64(-5)), "-5");
    }

    #[test]
    fn test_to_i64_recovers_small_integers() {
        for n in [0, 1, -1, 5, -5, i32::MAX as i64, -(i32::MAX as i64)] {
            assert_eq!(Fp::from_i64(n).to_i64(), n, "{n}");
        }

        // An element with no small preimage still has a representative, which is as wide as the
        // half of the field it sits in
        assert_eq!(
            Fp::from_i64(3).inverse().unwrap().to_i64(),
            -((P as i64 - 1) / 3)
        );
    }
}
