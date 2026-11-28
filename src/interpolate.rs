//! Polynomials over [`Fp`], and Lagrange interpolation into coefficient form.
//!
//! Polynomials are held as coefficients rather than as a bundle of sample points, because the
//! last step of the QAP conversion divides `t(x)` by the vanishing polynomial and has to see
//! that the remainder is zero.  A polynomial carried around as samples can report a quotient at
//! those samples, but it cannot show that the division was exact.

use std::ops;

use crate::field::Fp;

/// A polynomial in coefficient form, lowest degree first: `coeffs[i]` multiplies x^i.
///
/// Trailing zero coefficients are always trimmed, so the representation of a given polynomial is
/// unique and both [`Poly::degree`] and equality are meaningful.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Poly(Vec<Fp>);

impl Poly {
    /// Build a polynomial from coefficients, lowest degree first
    pub fn new(coeffs: Vec<Fp>) -> Self {
        let mut poly = Poly(coeffs);
        poly.trim();
        poly
    }

    /// The zero polynomial
    pub fn zero() -> Self {
        Poly(Vec::new())
    }

    /// Drop trailing zero coefficients to keep the representation canonical
    fn trim(&mut self) {
        while self.0.last() == Some(&Fp::ZERO) {
            self.0.pop();
        }
    }

    /// The coefficients, lowest degree first
    pub fn coeffs(&self) -> &[Fp] {
        &self.0
    }

    /// The degree, or `None` for the zero polynomial, which has no degree
    pub fn degree(&self) -> Option<usize> {
        self.0.len().checked_sub(1)
    }

    /// Whether this is the zero polynomial
    ///
    /// This is the shape the QAP's divisibility check takes: the remainder of `t(x)` over the
    /// vanishing polynomial is zero exactly when every constraint is satisfied.
    pub fn is_zero(&self) -> bool {
        self.0.is_empty()
    }

    /// Evaluate at `x` by Horner's method
    pub fn evaluate(&self, x: Fp) -> Fp {
        let mut acc = Fp::ZERO;

        for c in self.0.iter().rev() {
            acc = acc * x + *c;
        }

        acc
    }

    /// Multiply every coefficient by a scalar
    pub fn scale(&self, k: Fp) -> Poly {
        Poly::new(self.0.iter().map(|c| *c * k).collect())
    }

    /// Divide by `divisor`, returning the quotient and remainder, or `None` when `divisor` is
    /// zero.
    ///
    /// The result always satisfies `self == quotient * divisor + remainder` with the remainder
    /// of lower degree than the divisor.  Only a field makes this work for any non-zero divisor:
    /// cancelling the leading term needs the inverse of the divisor's leading coefficient, which
    /// the integers would only supply for a divisor leading with 1 or -1.
    pub fn divide(&self, divisor: &Poly) -> Option<(Poly, Poly)> {
        // The zero polynomial has no degree, and nothing can be divided by it
        let divisor_degree = divisor.degree()?;

        // A dividend of lower degree is already its own remainder, and that covers the zero
        // dividend too
        let Some(degree) = self.degree() else {
            return Some((Poly::zero(), Poly::zero()));
        };
        if degree < divisor_degree {
            return Some((Poly::zero(), self.clone()));
        }

        let lead_inverse = divisor.0[divisor_degree]
            .inverse()
            .expect("a trimmed polynomial has a non-zero leading coefficient");

        let mut quotient = vec![Fp::ZERO; degree - divisor_degree + 1];
        let mut remainder = self.0.clone();

        // Work down from the highest term.  Each step picks the quotient coefficient that
        // cancels the current leading term of the remainder, then subtracts the divisor scaled
        // by it, which drops the remainder's degree by one.
        for i in (0..quotient.len()).rev() {
            let factor = remainder[i + divisor_degree] * lead_inverse;

            // Nothing to cancel, and the leading term is already zero
            if factor == Fp::ZERO {
                continue;
            }

            quotient[i] = factor;
            for (j, d) in divisor.0.iter().enumerate() {
                remainder[i + j] = remainder[i + j] - factor * *d;
            }
        }

        Some((Poly::new(quotient), Poly::new(remainder)))
    }

    /// Interpolate the unique polynomial of degree less than `values.len()` that takes
    /// `values[i]` at x = i+1.
    ///
    /// Offsetting the x coordinates by one is the convention the R1CS-to-QAP conversion uses:
    /// constraint `i` is pinned to x = i+1, which puts the roots of the matching vanishing
    /// polynomial at 1..=n rather than straddling zero.
    pub fn interpolate(values: &[Fp]) -> Poly {
        let mut acc = Poly::zero();

        for (i, v) in values.iter().enumerate() {
            // A zero value contributes nothing, so skip building a basis polynomial that is only
            // going to be scaled away
            if *v == Fp::ZERO {
                continue;
            }

            // The i-th Lagrange basis polynomial is the product of (x - x_j) over every *other*
            // point, which vanishes at all of them, divided by whatever that product comes to at
            // x_i so that the basis is 1 there
            let x_i = Fp::from_i64(i as i64 + 1);
            let mut basis = Poly::new(vec![Fp::ONE]);
            let mut denominator = Fp::ONE;

            for j in 0..values.len() {
                if j == i {
                    continue;
                }

                let x_j = Fp::from_i64(j as i64 + 1);
                basis = basis * Poly::new(vec![-x_j, Fp::ONE]);
                denominator = denominator * (x_i - x_j);
            }

            let inverse = denominator
                .inverse()
                .expect("the x coordinates are distinct, so no denominator can be zero");
            acc = acc + basis.scale(*v * inverse);
        }

        acc
    }

    /// The vanishing polynomial Z(x) = (x-1)(x-2)...(x-n)
    ///
    /// Its roots are exactly the x coordinates that [`Poly::interpolate`] pins the `n` constraints
    /// to, which is what makes `t(x)` divisible by it precisely when every constraint holds.
    pub fn vanishing(n: usize) -> Poly {
        let mut acc = Poly::new(vec![Fp::ONE]);

        for i in 1..=n {
            acc = acc * Poly::new(vec![Fp::from_i64(-(i as i64)), Fp::ONE]);
        }

        acc
    }
}

impl ops::Add for Poly {
    type Output = Poly;

    fn add(self, rhs: Poly) -> Poly {
        let mut coeffs = vec![Fp::ZERO; self.0.len().max(rhs.0.len())];

        for (i, c) in self.0.iter().enumerate() {
            coeffs[i] = coeffs[i] + *c;
        }
        for (i, c) in rhs.0.iter().enumerate() {
            coeffs[i] = coeffs[i] + *c;
        }

        Poly::new(coeffs)
    }
}

impl ops::Sub for Poly {
    type Output = Poly;

    fn sub(self, rhs: Poly) -> Poly {
        let mut coeffs = vec![Fp::ZERO; self.0.len().max(rhs.0.len())];

        for (i, c) in self.0.iter().enumerate() {
            coeffs[i] = coeffs[i] + *c;
        }
        for (i, c) in rhs.0.iter().enumerate() {
            coeffs[i] = coeffs[i] - *c;
        }

        Poly::new(coeffs)
    }
}

impl ops::Mul for Poly {
    type Output = Poly;

    fn mul(self, rhs: Poly) -> Poly {
        // The zero polynomial has no coefficients at all, so there is no product term to build
        if self.0.is_empty() || rhs.0.is_empty() {
            return Poly::zero();
        }

        let mut coeffs = vec![Fp::ZERO; self.0.len() + rhs.0.len() - 1];

        for (i, a) in self.0.iter().enumerate() {
            for (j, b) in rhs.0.iter().enumerate() {
                coeffs[i + j] = coeffs[i + j] + *a * *b;
            }
        }

        Poly::new(coeffs)
    }
}

#[cfg(test)]
mod test {
    use super::Poly;
    use crate::field::Fp;

    /// Build a polynomial from integer coefficients, lowest degree first
    fn poly(coeffs: &[i64]) -> Poly {
        Poly::new(coeffs.iter().map(|n| Fp::from_i64(*n)).collect())
    }

    /// Reduce integers into the field, for comparing against coefficients or values
    fn field(values: &[i64]) -> Vec<Fp> {
        values.iter().map(|n| Fp::from_i64(*n)).collect()
    }

    #[test]
    fn test_degree_ignores_trailing_zeros() {
        assert_eq!(Poly::zero().degree(), None);
        assert_eq!(poly(&[0, 0, 0]).degree(), None);
        assert_eq!(poly(&[7]).degree(), Some(0));
        assert_eq!(poly(&[1, 2, 3]).degree(), Some(2));
        assert_eq!(poly(&[1, 2, 3, 0, 0]).degree(), Some(2));

        // Trimming is what makes equality compare polynomials rather than representations
        assert_eq!(poly(&[1, 2, 3, 0]), poly(&[1, 2, 3]));
    }

    #[test]
    fn test_evaluate() {
        // 1 + 2x + 3x^2
        let p = poly(&[1, 2, 3]);
        assert_eq!(p.evaluate(Fp::ZERO), Fp::from_i64(1));
        assert_eq!(p.evaluate(Fp::ONE), Fp::from_i64(6));
        assert_eq!(p.evaluate(Fp::from_i64(2)), Fp::from_i64(17));

        // Negative arguments work like any other field element: 1 - 2 + 3
        assert_eq!(p.evaluate(Fp::from_i64(-1)), Fp::from_i64(2));

        assert_eq!(Poly::zero().evaluate(Fp::from_i64(5)), Fp::ZERO);
    }

    #[test]
    fn test_arithmetic() {
        assert_eq!(poly(&[1, 2]) + poly(&[3, 4, 5]), poly(&[4, 6, 5]));

        // Subtracting equal polynomials has to trim all the way down to zero
        assert_eq!(poly(&[1, 2, 3]) - poly(&[1, 2, 3]), Poly::zero());
        assert_eq!(poly(&[1, 2]) - poly(&[3, 4, 5]), poly(&[-2, -2, -5]));

        // (1 + x)(1 - x) == 1 - x^2
        assert_eq!(poly(&[1, 1]) * poly(&[1, -1]), poly(&[1, 0, -1]));
        assert_eq!(poly(&[1, 2, 3]) * Poly::zero(), Poly::zero());

        assert_eq!(poly(&[1, 2, 3]).scale(Fp::from_i64(2)), poly(&[2, 4, 6]));
    }

    #[test]
    fn test_interpolate_passes_through_its_points() {
        let values = field(&[3, -1, 4, 1, 5]);
        let p = Poly::interpolate(&values);

        // Five points determine a polynomial of degree at most four
        assert!(p.degree().unwrap() < values.len());

        for (i, v) in values.iter().enumerate() {
            assert_eq!(p.evaluate(Fp::from_i64(i as i64 + 1)), *v, "point {i}");
        }
    }

    #[test]
    fn test_interpolate_edge_cases() {
        assert_eq!(Poly::interpolate(&[]), Poly::zero());

        // All-zero values are the common case for a sparse constraint column
        assert_eq!(Poly::interpolate(&field(&[0, 0, 0, 0])), Poly::zero());

        // A constant interpolates to itself, with no higher terms
        assert_eq!(Poly::interpolate(&field(&[7, 7, 7])), poly(&[7]));
    }

    #[test]
    fn test_interpolate_matches_the_published_example() {
        // The exposition's x^3 + x + 5 = 35 circuit has four constraints, and the `~one` column
        // of its A matrix is [0, 0, 0, 5].  That interpolates to -5 + (55/6)x - 5x^2 + (5/6)x^3,
        // which the post prints in decimal as [-5.0, 9.166, -5.0, 0.833].
        let p = Poly::interpolate(&field(&[0, 0, 0, 5]));

        let sixth = Fp::from_i64(6).inverse().unwrap();
        let expected = vec![
            Fp::from_i64(-5),
            Fp::from_i64(55) * sixth,
            Fp::from_i64(-5),
            Fp::from_i64(5) * sixth,
        ];

        assert_eq!(p.coeffs(), expected.as_slice());
    }

    #[test]
    fn test_divide_exactly() {
        // (1 + x)(1 - x) == 1 - x^2, so dividing back out leaves no remainder
        let (quotient, remainder) = poly(&[1, 0, -1]).divide(&poly(&[1, 1])).unwrap();
        assert_eq!(quotient, poly(&[1, -1]));
        assert!(remainder.is_zero());

        // Dividing by a constant is a scaling, which needs the field inverse
        let (quotient, remainder) = poly(&[4, 6, 8]).divide(&poly(&[2])).unwrap();
        assert_eq!(quotient, poly(&[2, 3, 4]));
        assert!(remainder.is_zero());
    }

    #[test]
    fn test_divide_with_remainder() {
        // x^2 == (x + 1)(x - 1) + 1
        let (quotient, remainder) = poly(&[0, 0, 1]).divide(&poly(&[-1, 1])).unwrap();
        assert_eq!(quotient, poly(&[1, 1]));
        assert_eq!(remainder, poly(&[1]));
    }

    #[test]
    fn test_divide_edge_cases() {
        // Nothing divides by zero
        assert_eq!(poly(&[1, 2, 3]).divide(&Poly::zero()), None);

        // Zero divided by anything is zero, with nothing left over
        let (quotient, remainder) = Poly::zero().divide(&poly(&[1, 1])).unwrap();
        assert!(quotient.is_zero());
        assert!(remainder.is_zero());

        // A dividend of lower degree passes straight through as the remainder
        let (quotient, remainder) = poly(&[5]).divide(&poly(&[1, 1, 1])).unwrap();
        assert!(quotient.is_zero());
        assert_eq!(remainder, poly(&[5]));
    }

    #[test]
    fn test_divide_reconstructs_the_dividend() {
        let cases = [
            (poly(&[1, 2, 3, 4, 5]), poly(&[1, 1])),
            (poly(&[1, 2, 3, 4, 5]), poly(&[-7, 0, 2])),
            (poly(&[0, 0, 0, 1]), poly(&[3, 5, 9])),
            (poly(&[-4, 11, 0, -2, 0, 6]), poly(&[2, -3, 1])),
        ];

        for (dividend, divisor) in cases {
            let (quotient, remainder) = dividend.divide(&divisor).unwrap();

            assert_eq!(
                quotient.clone() * divisor.clone() + remainder.clone(),
                dividend,
                "{dividend:?} / {divisor:?}"
            );

            // A remainder that still reached the divisor's degree would mean the division
            // stopped early
            if let Some(d) = remainder.degree() {
                assert!(d < divisor.degree().unwrap(), "{dividend:?} / {divisor:?}");
            }
        }
    }

    #[test]
    fn test_divide_by_the_vanishing_polynomial() {
        // The shape the QAP ends in: with n constraints, t(x) has degree 2(n-1) and Z(x) has
        // degree n, so the quotient h(x) comes out at degree n-2.
        let n = 5;
        let z = Poly::vanishing(n);
        let h = poly(&[7, -2, 0, 4]);
        assert_eq!(h.degree(), Some(n - 2));

        let t = h.clone() * z.clone();
        assert_eq!(t.degree(), Some(2 * (n - 1)));

        let (quotient, remainder) = t.divide(&z).unwrap();
        assert_eq!(quotient, h);
        assert!(remainder.is_zero());

        // Perturbing t by a single constraint's worth breaks the divisibility, which is the
        // whole point of the check
        let (_, remainder) = (t + poly(&[1])).divide(&z).unwrap();
        assert!(!remainder.is_zero());
    }

    #[test]
    fn test_vanishing() {
        // (x-1)(x-2)(x-3)(x-4) == 24 - 50x + 35x^2 - 10x^3 + x^4, the Z the post reports
        let z = Poly::vanishing(4);
        assert_eq!(z, poly(&[24, -50, 35, -10, 1]));

        // The roots are exactly the x coordinates the constraints are pinned to
        for i in 1..=4 {
            assert_eq!(z.evaluate(Fp::from_i64(i)), Fp::ZERO, "root {i}");
        }
        assert_ne!(z.evaluate(Fp::from_i64(5)), Fp::ZERO);

        assert_eq!(Poly::vanishing(0), poly(&[1]));
    }
}
