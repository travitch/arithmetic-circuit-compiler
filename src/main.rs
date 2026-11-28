use std::collections::HashMap;
use std::path::PathBuf;

use clap::Parser;

use crate::core::{Assignment, Circuit, Expr, Gate, Program, Var};
use crate::field::Fp;
use crate::interpolate::Poly;
use crate::var_mapping::VarMapping;

mod core;
mod field;
mod interpolate;
mod render;
mod var_mapping;

/// State required to translate expressions into gates
struct ExprTranslator {
    id_src: usize,
    gates: Vec<Assignment<Gate>>,
}

impl ExprTranslator {
    fn new() -> Self {
        ExprTranslator {
            id_src: 0,
            gates: Vec::new(),
        }
    }

    fn fresh_var(&mut self) -> Var {
        let ident = format!("v{}", self.id_src);
        self.id_src = self.id_src + 1;
        Var::new(&ident)
    }

    /// Produce the variable holding the value of `expr`.
    ///
    /// An expression that is already a variable needs no gate of its own; anything else gets a
    /// fresh temporary to bind to.
    fn bind(&mut self, expr: &Expr) -> Var {
        match expr {
            Expr::Var(v) => v.clone(),
            _ => {
                let v = self.fresh_var();
                self.accept(&Assignment::new(v.clone(), expr.clone()));
                v
            }
        }
    }

    fn accept(&mut self, assignment: &Assignment<Expr>) {
        match assignment.value() {
            Expr::Var(v) => {
                self.gates.push(Assignment::new(
                    assignment.bound_var().clone(),
                    Gate::Var(v.clone()),
                ));
            }
            Expr::Num(n) => {
                self.gates.push(Assignment::new(
                    assignment.bound_var().clone(),
                    Gate::Num(*n),
                ));
            }
            Expr::Add(e1, e2) => {
                let v1 = self.bind(e1);
                let v2 = self.bind(e2);
                self.gates.push(Assignment::new(
                    assignment.bound_var().clone(),
                    Gate::Add(v1, v2),
                ));
            }
            Expr::Sub(e1, e2) => {
                let v1 = self.bind(e1);
                let v2 = self.bind(e2);
                self.gates.push(Assignment::new(
                    assignment.bound_var().clone(),
                    Gate::Sub(v1, v2),
                ));
            }
            Expr::Mul(e1, e2) => {
                let v1 = self.bind(e1);
                let v2 = self.bind(e2);
                self.gates.push(Assignment::new(
                    assignment.bound_var().clone(),
                    Gate::Mul(v1, v2),
                ));
            }
            Expr::Div(e1, e2) => {
                // Dividing is multiplying by the inverse of the divisor.  Going through an
                // explicit inversion gate costs an extra constraint, but the inversion is only
                // satisfiable when the divisor is non-zero, which the single constraint
                // `out * divisor = dividend` would not catch.
                let v1 = self.bind(e1);
                let v2 = self.bind(e2);

                let inv = self.fresh_var();
                self.gates.push(Assignment::new(inv.clone(), Gate::Inv(v2)));
                self.gates.push(Assignment::new(
                    assignment.bound_var().clone(),
                    Gate::Mul(v1, inv),
                ));
            }
            Expr::Pow(v, n) => {
                // There is no exponentiation gate, so unroll the power into a chain of
                // multiplications.  A negative exponent is the inverse of the matching positive
                // power, which the inversion gate already handles.
                if *n == 0 {
                    self.gates.push(Assignment::new(
                        assignment.bound_var().clone(),
                        Gate::Num(1),
                    ));
                } else {
                    // Multiply v by itself |n| - 1 times, keeping the running product in acc
                    let mut acc = v.clone();
                    for _ in 1..n.abs() {
                        let next = self.fresh_var();
                        self.gates
                            .push(Assignment::new(next.clone(), Gate::Mul(acc, v.clone())));
                        acc = next;
                    }

                    // The product lives in a temporary, so copy (or invert) it into the name the
                    // caller asked for
                    let gate = if *n > 0 {
                        Gate::Var(acc)
                    } else {
                        Gate::Inv(acc)
                    };
                    self.gates
                        .push(Assignment::new(assignment.bound_var().clone(), gate));
                }
            }
        }
    }
}

impl Program {
    fn compile(self) -> Circuit {
        let mut translator = ExprTranslator::new();

        for a in self.assignments() {
            translator.accept(a);
        }

        Circuit::new(translator.gates)
    }
}

/// One rank-1 constraint as a coefficient for every variable in each of three vectors.
#[derive(Debug)]
struct R1CS {
    a: Vec<Fp>,
    b: Vec<Fp>,
    c: Vec<Fp>,
}

struct CircuitBuilder {
    var_mapping: VarMapping,
    constraints: Vec<R1CS>,
}

impl CircuitBuilder {
    fn new(circuit: &Circuit) -> Self {
        CircuitBuilder {
            var_mapping: VarMapping::new(circuit.assignments()),
            constraints: Vec::new(),
        }
    }

    fn accept(&mut self, bound_var: &Var, gate: &Gate) {
        // The a constraint "selects" the lhs
        //
        // The b constraint "selects" the rhs
        //
        // The c constraint "selects" the output var
        //
        // More formally, each vector is a linear combination of coefficients multiplied by the vars
        // in the variable mapping, summing the result
        let mut a = self.default_vec();
        let mut b = self.default_vec();

        // Every gate but the inversion selects its own bound var in c; the inversion selects the
        // constant 1 instead, so the match reports which index c belongs to.
        let c_idx = match gate {
            Gate::Var(var) => {
                // There is only one argument, so we arbitrarily use the a vector to encode the variable copy
                //
                // Set the one variable in `b` to avoid annihiliating `a`/
                a[self.var_mapping.get(var)] = Fp::ONE;
                b[self.var_mapping.one()] = Fp::ONE;
                self.var_mapping.get(bound_var)
            }
            Gate::Num(n) => {
                // There is only one argument, so we arbitrarily use the a vector to encode the constant assignment
                //
                // Set the one variable in `b` to avoid annihiliating `a`/
                a[self.var_mapping.one()] = Fp::from_i64(*n);
                b[self.var_mapping.one()] = Fp::ONE;
                self.var_mapping.get(bound_var)
            }
            Gate::Add(var1, var2) => {
                // You should be able to select two addends in a; you need b to do a multiply
                //
                // You do need to set b to 1 (to avoid eliminating the entire gate)
                a[self.var_mapping.get(var1)] = Fp::ONE;
                a[self.var_mapping.get(var2)] = Fp::ONE;
                b[self.var_mapping.one()] = Fp::ONE;
                self.var_mapping.get(bound_var)
            }
            Gate::Sub(var1, var2) => {
                a[self.var_mapping.get(var1)] = Fp::ONE;
                a[self.var_mapping.get(var2)] = -Fp::ONE;
                b[self.var_mapping.one()] = Fp::ONE;
                self.var_mapping.get(bound_var)
            }
            Gate::Mul(var1, var2) => {
                a[self.var_mapping.get(var1)] = Fp::ONE;
                b[self.var_mapping.get(var2)] = Fp::ONE;
                self.var_mapping.get(bound_var)
            }
            Gate::Inv(var) => {
                // bound_var * var == 1, which pins bound_var to the inverse of var and is
                // unsatisfiable when var is zero
                a[self.var_mapping.get(bound_var)] = Fp::ONE;
                b[self.var_mapping.get(var)] = Fp::ONE;
                self.var_mapping.one()
            }
        };

        let mut c = self.default_vec();
        c[c_idx] = Fp::ONE;

        self.constraints.push(R1CS { a, b, c });
    }

    /// Allocate a vector with one entry for each variable in the variable mapping.
    ///
    /// The initial values are all zero.
    fn default_vec(&self) -> Vec<Fp> {
        let len = self.var_mapping.num_vars();
        let mut v = Vec::with_capacity(len);
        v.resize(len, Fp::ZERO);

        v
    }
}

struct System {
    /// The gates the constraints were built from, in the order they must be evaluated.
    ///
    /// Computing a witness needs both these gates and the variable mapping that says where each
    /// gate's result belongs, so the system holds onto them rather than dropping them after the
    /// constraints are built.
    gates: Vec<Assignment<Gate>>,
    constraints: Vec<R1CS>,
    var_mapping: VarMapping,
}

impl Circuit {
    fn compile(self) -> System {
        let mut builder = CircuitBuilder::new(&self);
        for gate in self.assignments() {
            builder.accept(gate.bound_var(), gate.value());
        }

        System {
            gates: self.assignments().iter().cloned().collect(),
            constraints: builder.constraints,
            var_mapping: builder.var_mapping,
        }
    }
}

/// Why a circuit could not be evaluated on a given set of inputs
#[derive(Debug, PartialEq, Eq)]
enum EvalError {
    /// No value was supplied for one of the circuit's input variables
    MissingInput(Var),
    /// A gate read a variable that no earlier gate had bound
    Unbound(Var),
    /// An inversion gate was handed zero, which has no inverse
    NotInvertible(Var),
}

/// A satisfying assignment for every variable in a system, indexed by its variable mapping.
///
/// Position zero holds the constant 1, then the inputs, then `~out`, then the internal
/// variables.  That is the same layout the constraint vectors use, which is what lets a
/// constraint be checked by dotting it against a witness.
#[derive(Debug, PartialEq, Eq)]
struct Witness(Vec<Fp>);

impl Witness {
    fn values(&self) -> &[Fp] {
        &self.0
    }
}

impl R1CS {
    /// The linear combination a coefficient vector describes, evaluated against a witness
    fn dot(coefficients: &[Fp], witness: &Witness) -> Fp {
        coefficients
            .iter()
            .zip(witness.values())
            .map(|(coefficient, value)| *coefficient * *value)
            .fold(Fp::ZERO, |acc, term| acc + term)
    }

    /// Whether `a . w * b . w == c . w`, the rank-1 constraint this triple of vectors encodes
    fn is_satisfied(&self, witness: &Witness) -> bool {
        Self::dot(&self.a, witness) * Self::dot(&self.b, witness) == Self::dot(&self.c, witness)
    }
}

impl System {
    /// Run the circuit on concrete inputs to produce the witness.
    ///
    /// Only the private inputs have to be supplied.  Everything else, including `~out`, is computed
    /// here, which is the point: the prover has to know the whole assignment, while the verifier
    /// only ever sees the inputs and the output.
    fn evaluate(&self, inputs: &HashMap<Var, Fp>) -> Result<Witness, EvalError> {
        let mapping = &self.var_mapping;

        // `None` marks a slot nothing has written yet, so a gate that reads a variable before
        // the gate binding it is reported rather than silently reading a zero
        let mut values = vec![None; mapping.num_vars()];
        values[mapping.one()] = Some(Fp::ONE);

        for var in mapping.input_vars() {
            let value = inputs
                .get(var)
                .ok_or_else(|| EvalError::MissingInput(var.clone()))?;
            values[mapping.get(var)] = Some(*value);
        }

        // `ExprTranslator` emits a gate's operands ahead of the gate itself, so a single pass in
        // gate order is enough and nothing has to be revisited
        for assignment in &self.gates {
            let read =
                |var: &Var| values[mapping.get(var)].ok_or_else(|| EvalError::Unbound(var.clone()));

            let value = match assignment.value() {
                Gate::Var(var) => read(var)?,
                Gate::Num(n) => Fp::from_i64(*n),
                Gate::Add(var1, var2) => read(var1)? + read(var2)?,
                Gate::Sub(var1, var2) => read(var1)? - read(var2)?,
                Gate::Mul(var1, var2) => read(var1)? * read(var2)?,
                Gate::Inv(var) => read(var)?
                    .inverse()
                    .ok_or_else(|| EvalError::NotInvertible(var.clone()))?,
            };

            values[mapping.get(assignment.bound_var())] = Some(value);
        }

        // Every variable in the mapping is the constant, an input, or bound by one of the gates
        Ok(Witness(
            values
                .into_iter()
                .map(|value| value.expect("every variable is written"))
                .collect(),
        ))
    }
}

/// The Quadratic Arithmetic Program (QAP)
///
/// The QAP consists of three groups of polynomials.
///
/// Each group holds one polynomial per variable, indexed the same way the constraint vectors are,
/// so `poly_a[i]` describes how variable `i` is weighted in the `a` vector of every constraint.
struct QAP {
    poly_a: Vec<Poly>,
    poly_b: Vec<Poly>,
    poly_c: Vec<Poly>,
    /// How many constraints were interpolated.
    ///
    /// This cannot be recovered from the polynomials themselves, since a variable appearing in no
    /// constraint interpolates to zero and loses its degree, so the count is carried here.  It is
    /// the degree of the vanishing polynomial the QAP divides by.
    constraint_count: usize,
}

impl QAP {
    /// Collapse one group of per-variable polynomials against a witness.
    ///
    /// This is the R1CS dot product `a . w` with polynomials standing in for the coefficients,
    /// so the result evaluated at x = i+1 is exactly the scalar `a . w` of constraint i.
    fn dot(group: &[Poly], witness: &Witness) -> Poly {
        group
            .iter()
            .zip(witness.values())
            .map(|(poly, value)| poly.scale(*value))
            .fold(Poly::zero(), |acc, term| acc + term)
    }

    /// The vanishing polynomial Z(x) = (x-1)(x-2)...(x-n), whose roots are exactly the x
    /// coordinates that the system's `n` constraints are pinned to
    fn vanishing(&self) -> Poly {
        Poly::vanishing(self.constraint_count)
    }

    /// t(x) = (A . w)(B . w) - (C . w), the single polynomial carrying every constraint at once.
    ///
    /// Constraint i holds exactly when this vanishes at x = i+1, because there the three dot
    /// products take the scalar values that the R1CS check compares.
    fn t(&self, witness: &Witness) -> Poly {
        let a = Self::dot(&self.poly_a, witness);
        let b = Self::dot(&self.poly_b, witness);
        let c = Self::dot(&self.poly_c, witness);

        a * b - c
    }

    /// Divide t(x) by Z(x), returning the quotient h(x) and the remainder.
    ///
    /// A witness satisfying every constraint makes t(x) vanish at all `n` x coordinates, which
    /// are precisely Z(x)'s roots, so the division comes out exact.  Break one constraint and
    /// t(x) no longer vanishes there, so something is left behind.  Collapsing `n` separate
    /// checks into a single divisibility question this way is the point of the QAP.
    fn divide_t(&self, witness: &Witness) -> (Poly, Poly) {
        self.t(witness)
            .divide(&self.vanishing())
            .expect("the vanishing polynomial is never zero")
    }

    /// Whether dividing t(x) by Z(x) leaves no remainder, which holds precisely when the witness
    /// satisfies every constraint in the system
    fn is_satisfied(&self, witness: &Witness) -> bool {
        let (_, remainder) = self.divide_t(witness);

        remainder.is_zero()
    }
}

impl System {
    /// Translate the R1CS constraints into a set of polynomials.
    ///
    /// When the input circuit has G gates and M variables, the R1CS system has G groups of 3
    /// vectors, each of length M.
    ///
    /// This interpolation turns that inside out, producing 3 groups of M polynomials of degree
    /// G-1.  Each polynomial follows one variable *down a column* of a constraint matrix, through
    /// that variable's coefficient in each of the G constraints in turn.  Constraint i is pinned
    /// to the x coordinate i+1, so evaluating every polynomial in a group at x=1 reassembles the
    /// first constraint's vector.
    fn interpolate(&self) -> QAP {
        let num_vars = self.var_mapping.num_vars();
        let mut poly_a = Vec::with_capacity(num_vars);
        let mut poly_b = Vec::with_capacity(num_vars);
        let mut poly_c = Vec::with_capacity(num_vars);

        for i in 0..num_vars {
            let mut a_column = Vec::with_capacity(self.constraints.len());
            let mut b_column = Vec::with_capacity(self.constraints.len());
            let mut c_column = Vec::with_capacity(self.constraints.len());

            for c in &self.constraints {
                a_column.push(c.a[i]);
                b_column.push(c.b[i]);
                c_column.push(c.c[i]);
            }

            poly_a.push(Poly::interpolate(&a_column));
            poly_b.push(Poly::interpolate(&b_column));
            poly_c.push(Poly::interpolate(&c_column));
        }

        QAP {
            poly_a,
            poly_b,
            poly_c,
            constraint_count: self.constraints.len(),
        }
    }
}

/// Collect concrete input values to evaluate a circuit on
fn inputs(bindings: &[(&str, i64)]) -> HashMap<Var, Fp> {
    bindings
        .iter()
        .map(|(name, value)| (Var::new(name), Fp::from_i64(*value)))
        .collect()
}

/// Compile an arithmetic program into an R1CS system and the QAP it implies
#[derive(Debug, Parser)]
#[command(version, about)]
struct Args {
    /// Directory to write generated images to The directory is created if it does not exist.  If
    /// this is not specified, no states are rendered.
    #[arg(short = 'o', long, value_name = "DIR")]
    image_dir: Option<PathBuf>,
}

fn main() -> anyhow::Result<()> {
    env_logger::init();

    let args = Args::parse();

    let x = Var::new("x");
    let y = Var::new("y");
    let out = Var::new("out");
    let con1 = Assignment::new(
        y.clone(),
        Expr::Mul(
            Box::new(Expr::Var(x.clone())),
            Box::new(Expr::Mul(
                Box::new(Expr::Var(x.clone())),
                Box::new(Expr::Var(x.clone())),
            )),
        ),
    );
    let con2 = Assignment::new(
        out,
        Expr::Add(
            Box::new(Expr::Add(
                Box::new(Expr::Var(x.clone())),
                Box::new(Expr::Var(y.clone())),
            )),
            Box::new(Expr::Num(9)),
        ),
    );

    let prog = Program::new(vec![con1, con2]);
    let private_inputs = inputs(&[("x", 7)]);

    let circ = prog.compile();

    // Render before compiling to R1CS, which consumes the circuit
    if let Some(dir) = &args.image_dir {
        let graph = dir.join("circuit-graph.svg");
        render::write_circuit_graph_svg(&circ, &graph)?;
        log::info!("wrote the circuit graph to {}", graph.display());

        let gates = dir.join("circuit-gates.svg");
        render::write_circuit_gates_svg(&circ, &gates)?;
        log::info!("wrote the circuit gates to {}", gates.display());
    }

    let r1cs = circ.compile();

    if let Some(dir) = &args.image_dir {
        let system = dir.join("r1cs-system.svg");
        render::write_system_svg(&r1cs, &system)?;
        log::info!("wrote the R1CS system to {}", system.display());
    }

    let qap = r1cs.interpolate();

    if let Some(dir) = &args.image_dir {
        let coefficients = dir.join("qap-coefficients.svg");
        render::write_qap_coefficients_svg(&r1cs, &qap, &coefficients)?;
        log::info!("wrote the QAP coefficients to {}", coefficients.display());

        let algebra = dir.join("qap-algebra.svg");
        render::write_qap_algebra_svg(&r1cs, &qap, &algebra)?;
        log::info!("wrote the QAP polynomials to {}", algebra.display());

        let points = dir.join("qap-points.svg");
        render::write_qap_points_svg(&r1cs, &qap, &points)?;
        log::info!("wrote the QAP points to {}", points.display());

        let plot = dir.join("qap-plot.svg");
        render::write_qap_plot_svg(&r1cs, &qap, &plot)?;
        log::info!("wrote the QAP plot to {}", plot.display());

        let evaluation = dir.join("qap-evaluation.svg");
        render::write_qap_evaluation_svg(&r1cs, &qap, &evaluation)?;
        log::info!("wrote the QAP evaluation to {}", evaluation.display());
    }

    let witness = r1cs.evaluate(&private_inputs).unwrap();

    if let Some(dir) = &args.image_dir {
        let rendered = dir.join("witness.svg");
        render::write_witness_svg(&r1cs, &private_inputs, &witness, &rendered)?;
        log::info!("wrote the witness to {}", rendered.display());

        let check = dir.join("r1cs-check.svg");
        render::write_check_svg(&r1cs, &witness, &check)?;
        log::info!("wrote the constraint check to {}", check.display());

        let division = dir.join("qap-division.svg");
        render::write_qap_division_svg(&qap, &witness, &division)?;
        log::info!("wrote the QAP divisibility check to {}", division.display());
    }

    if !qap.is_satisfied(&witness) {
        log::error!("QAP is not satisfied");
        anyhow::bail!("QAP is not satisfied");
    }

    let (h, remainder) = qap.divide_t(&witness);
    if !remainder.is_zero() {
        log::error!("The remainder after dividing t by Z is not zero");
        anyhow::bail!("The remainder after dividing t by Z is not zero");
    }

    if h * qap.vanishing() != qap.t(&witness) {
        anyhow::bail!("The quotient does not reconstruct t");
    }

    // Generate a corrupted witness to show that the computational integrity check detects
    // tampering by the prover.
    let mut corrupted = witness.values().to_vec();
    let last = corrupted.len() - 1;
    corrupted[last] = corrupted[last] + Fp::ONE;
    let corrupted = Witness(corrupted);

    if let Some(dir) = &args.image_dir {
        let rendered = dir.join("witness-corrupted.svg");
        render::write_witness_svg(&r1cs, &private_inputs, &corrupted, &rendered)?;
        log::info!("wrote the corrupted witness to {}", rendered.display());

        let check = dir.join("r1cs-check-corrupted.svg");
        render::write_check_svg(&r1cs, &corrupted, &check)?;
        log::info!(
            "wrote the corrupted constraint check to {}",
            check.display()
        );

        let division = dir.join("qap-division-corrupted.svg");
        render::write_qap_division_svg(&qap, &corrupted, &division)?;
        log::info!(
            "wrote the corrupted QAP divisibility check to {}",
            division.display()
        );
    }

    if qap.is_satisfied(&corrupted) {
        anyhow::bail!("The QAP is satisfied despite the witness being corrupted");
    }

    let (_h_corrupted, remainder_corrupted) = qap.divide_t(&corrupted);

    // Validate that the corrupted witness is detected
    if remainder_corrupted.is_zero() {
        anyhow::bail!("The remainder for the corrupted witness should not be zero");
    }

    Ok(())
}

#[cfg(test)]
mod test {
    use crate::EvalError;
    use crate::core::{Assignment, Circuit, Expr, Gate, Program, Var};
    use crate::field::Fp;
    use crate::inputs;
    use crate::interpolate::Poly;

    /// Reduce integers into the field, for writing expected coefficient vectors and values
    fn field(values: &[i64]) -> Vec<Fp> {
        values.iter().map(|n| Fp::from_i64(*n)).collect()
    }

    fn test_circuit_1() -> Circuit {
        Circuit::new(vec![
            Assignment::new(Var::new("sym_1"), Gate::Mul(Var::new("x"), Var::new("x"))),
            Assignment::new(Var::new("y"), Gate::Mul(Var::new("sym_1"), Var::new("x"))),
            Assignment::new(Var::new("sym_2"), Gate::Add(Var::new("y"), Var::new("x"))),
            Assignment::new(Var::new("five"), Gate::Num(5)),
            Assignment::new(
                Var::new("~out"),
                Gate::Add(Var::new("sym_2"), Var::new("five")),
            ),
        ])
    }

    #[test]
    fn test_r1cs() {
        let circuit = test_circuit_1();
        let r1cs = circuit.compile();
        assert_eq!(r1cs.constraints.len(), 5);
        for c in &r1cs.constraints {
            assert_eq!(c.a.len(), 7);
            assert_eq!(c.b.len(), 7);
            assert_eq!(c.c.len(), 7);
        }

        // The var map is
        //
        // ~one, x, ~out, sym_1, y, sym_2, five

        let c1 = &r1cs.constraints[0];
        assert_eq!(c1.a, field(&[0, 1, 0, 0, 0, 0, 0]));
        assert_eq!(c1.b, field(&[0, 1, 0, 0, 0, 0, 0]));
        assert_eq!(c1.c, field(&[0, 0, 0, 1, 0, 0, 0]));

        println!("var mapping: {:?}", r1cs.var_mapping);
        for c in r1cs.constraints {
            println!("- {:?}", c);
        }
    }

    #[test]
    fn test_div_desugars_to_inversion() {
        let prog = Program::new(vec![Assignment::new(
            Var::new("~out"),
            Expr::Div(
                Box::new(Expr::Var(Var::new("x"))),
                Box::new(Expr::Var(Var::new("y"))),
            ),
        )]);
        let circuit = prog.compile();
        let gates = circuit.assignments();

        // Both operands are already variables, so they need no temporaries: the divisor is
        // inverted and the dividend is multiplied by that inverse
        assert_eq!(gates.len(), 2);
        let inv_var = match gates[0].value() {
            Gate::Inv(var) => {
                assert_eq!(*var, Var::new("y"));
                gates[0].bound_var().clone()
            }
            g => panic!("expected an inversion gate, got {g:?}"),
        };
        match gates[1].value() {
            Gate::Mul(var1, var2) => {
                assert_eq!(*gates[1].bound_var(), Var::new("~out"));
                assert_eq!(*var1, Var::new("x"));
                assert_eq!(*var2, inv_var);
            }
            g => panic!("expected a multiplication gate, got {g:?}"),
        }
    }

    #[test]
    fn test_pow_unrolls_to_multiplication() {
        let prog = Program::new(vec![Assignment::new(
            Var::new("~out"),
            Expr::Pow(Var::new("x"), 3),
        )]);
        let circuit = prog.compile();
        let gates = circuit.assignments();

        // x * x, then that product times x again, then a copy into the target name
        assert_eq!(gates.len(), 3);
        match gates[0].value() {
            Gate::Mul(var1, var2) => {
                assert_eq!(*var1, Var::new("x"));
                assert_eq!(*var2, Var::new("x"));
            }
            g => panic!("expected a multiplication gate, got {g:?}"),
        }
        match gates[1].value() {
            Gate::Mul(var1, var2) => {
                assert_eq!(*var1, *gates[0].bound_var());
                assert_eq!(*var2, Var::new("x"));
            }
            g => panic!("expected a multiplication gate, got {g:?}"),
        }
        match gates[2].value() {
            Gate::Var(var) => {
                assert_eq!(*gates[2].bound_var(), Var::new("~out"));
                assert_eq!(*var, *gates[1].bound_var());
            }
            g => panic!("expected a copy gate, got {g:?}"),
        }
    }

    #[test]
    fn test_pow_edge_exponents() {
        // x^0 is the constant 1
        let prog = Program::new(vec![Assignment::new(
            Var::new("~out"),
            Expr::Pow(Var::new("x"), 0),
        )]);
        let circuit = prog.compile();
        let gates = circuit.assignments();
        assert_eq!(gates.len(), 1);
        match gates[0].value() {
            Gate::Num(n) => {
                assert_eq!(*gates[0].bound_var(), Var::new("~out"));
                assert_eq!(*n, 1);
            }
            g => panic!("expected a constant gate, got {g:?}"),
        }

        // x^-2 is the inverse of x * x
        let prog = Program::new(vec![Assignment::new(
            Var::new("~out"),
            Expr::Pow(Var::new("x"), -2),
        )]);
        let circuit = prog.compile();
        let gates = circuit.assignments();
        assert_eq!(gates.len(), 2);
        match gates[1].value() {
            Gate::Inv(var) => {
                assert_eq!(*gates[1].bound_var(), Var::new("~out"));
                assert_eq!(*var, *gates[0].bound_var());
            }
            g => panic!("expected an inversion gate, got {g:?}"),
        }
    }

    #[test]
    fn test_r1cs_inv() {
        let circuit = Circuit::new(vec![
            Assignment::new(Var::new("inv_x"), Gate::Inv(Var::new("x"))),
            Assignment::new(
                Var::new("~out"),
                Gate::Mul(Var::new("y"), Var::new("inv_x")),
            ),
        ]);
        let r1cs = circuit.compile();

        // The var map is
        //
        // ~one, x, y, ~out, inv_x

        // inv_x * x == 1
        let c1 = &r1cs.constraints[0];
        assert_eq!(c1.a, field(&[0, 0, 0, 0, 1]));
        assert_eq!(c1.b, field(&[0, 1, 0, 0, 0]));
        assert_eq!(c1.c, field(&[1, 0, 0, 0, 0]));

        // ~out == y * inv_x
        let c2 = &r1cs.constraints[1];
        assert_eq!(c2.a, field(&[0, 0, 1, 0, 0]));
        assert_eq!(c2.b, field(&[0, 0, 0, 0, 1]));
        assert_eq!(c2.c, field(&[0, 0, 0, 1, 0]));
    }

    #[test]
    fn test_witness() {
        let system = test_circuit_1().compile();
        let witness = system.evaluate(&inputs(&[("x", 3)])).unwrap();

        // The var map is
        //
        // ~one, x, ~out, sym_1, y, sym_2, five
        //
        // which is the exposition's witness for x^3 + x + 5 = 35, plus the `five` variable this
        // compiler spends a gate on rather than folding into the constant column
        assert_eq!(witness.values(), field(&[1, 3, 35, 9, 27, 30, 5]));

        for (i, c) in system.constraints.iter().enumerate() {
            assert!(c.is_satisfied(&witness), "constraint {i} is not satisfied");
        }
    }

    #[test]
    fn test_witness_rejects_a_tampered_assignment() {
        let system = test_circuit_1().compile();
        let mut witness = system.evaluate(&inputs(&[("x", 3)])).unwrap();

        // Claiming a different output without changing anything else has to break a constraint,
        // or the system would not be pinning the output down at all
        witness.0[2] = Fp::from_i64(36);
        assert!(!system.constraints.iter().all(|c| c.is_satisfied(&witness)));
    }

    #[test]
    fn test_witness_requires_every_input() {
        let system = test_circuit_1().compile();

        assert_eq!(
            system.evaluate(&inputs(&[])),
            Err(EvalError::MissingInput(Var::new("x")))
        );
    }

    #[test]
    fn test_witness_for_a_power() {
        // `Expr::Pow` unrolls into multiplications and ends in a copy gate, so this covers the
        // `Gate::Var` constraint as well
        let system = Program::new(vec![Assignment::new(
            Var::new("~out"),
            Expr::Pow(Var::new("x"), 3),
        )])
        .compile()
        .compile();

        let witness = system.evaluate(&inputs(&[("x", 2)])).unwrap();
        assert_eq!(
            witness.values()[system.var_mapping.get(&Var::new("~out"))],
            Fp::from_i64(8)
        );

        for (i, c) in system.constraints.iter().enumerate() {
            assert!(c.is_satisfied(&witness), "constraint {i} is not satisfied");
        }
    }

    #[test]
    fn test_witness_for_a_division() {
        let program = || {
            Program::new(vec![Assignment::new(
                Var::new("~out"),
                Expr::Div(
                    Box::new(Expr::Var(Var::new("x"))),
                    Box::new(Expr::Var(Var::new("y"))),
                ),
            )])
        };
        let system = program().compile().compile();

        let witness = system.evaluate(&inputs(&[("x", 6), ("y", 3)])).unwrap();
        assert_eq!(
            witness.values()[system.var_mapping.get(&Var::new("~out"))],
            Fp::from_i64(2)
        );

        for (i, c) in system.constraints.iter().enumerate() {
            assert!(c.is_satisfied(&witness), "constraint {i} is not satisfied");
        }

        // Dividing by zero has no witness at all, which is what makes the inversion gate's
        // constraint unsatisfiable rather than merely wrong.  The variable named is the
        // temporary the divisor was bound to, not `y`.
        let err = system.evaluate(&inputs(&[("x", 6), ("y", 0)])).unwrap_err();
        assert!(matches!(err, EvalError::NotInvertible(_)), "{err:?}");
    }

    #[test]
    fn test_witness_for_a_fraction() {
        // 1/3 has no integer representation, so this only works because witness values live in
        // a field
        let system = Program::new(vec![Assignment::new(
            Var::new("~out"),
            Expr::Div(Box::new(Expr::Num(1)), Box::new(Expr::Var(Var::new("x")))),
        )])
        .compile()
        .compile();

        let witness = system.evaluate(&inputs(&[("x", 3)])).unwrap();
        let out = witness.values()[system.var_mapping.get(&Var::new("~out"))];
        assert_eq!(out * Fp::from_i64(3), Fp::ONE);

        for (i, c) in system.constraints.iter().enumerate() {
            assert!(c.is_satisfied(&witness), "constraint {i} is not satisfied");
        }
    }

    #[test]
    fn test_poly() {
        let circuit = test_circuit_1();
        let r1cs = circuit.compile();
        let polys = r1cs.interpolate();

        // Evaluating a whole group at x=i+1 reassembles constraint i exactly, because each x
        // coordinate is one of the interpolation points.
        for (i, c) in r1cs.constraints.iter().enumerate() {
            let x = Fp::from_i64(i as i64 + 1);
            let at = |group: &[Poly]| -> Vec<Fp> { group.iter().map(|p| p.evaluate(x)).collect() };

            assert_eq!(at(&polys.poly_a), c.a, "constraint {i} a");
            assert_eq!(at(&polys.poly_b), c.b, "constraint {i} b");
            assert_eq!(at(&polys.poly_c), c.c, "constraint {i} c");
        }
    }

    #[test]
    fn test_t_vanishes_at_every_constraint_point() {
        let system = test_circuit_1().compile();
        let qap = system.interpolate();
        let witness = system.evaluate(&inputs(&[("x", 3)])).unwrap();
        let t = qap.t(&witness);

        // t(x) encodes `a . w * b . w - c . w`, so it is zero at a constraint's x coordinate
        // exactly when that constraint is satisfied
        for i in 0..system.constraints.len() {
            let x = Fp::from_i64(i as i64 + 1);
            assert_eq!(t.evaluate(x), Fp::ZERO, "constraint {i}");
        }

        // With n constraints, A . w and B . w each have degree at most n-1, so their product
        // caps t at 2(n-1)
        let n = system.constraints.len();
        assert!(t.degree().unwrap() <= 2 * (n - 1));
    }

    #[test]
    fn test_qap_is_satisfied() {
        let system = test_circuit_1().compile();
        let qap = system.interpolate();
        let witness = system.evaluate(&inputs(&[("x", 3)])).unwrap();

        assert!(qap.is_satisfied(&witness));

        let (h, remainder) = qap.divide_t(&witness);
        assert!(remainder.is_zero());

        // Dividing a degree 2(n-1) polynomial by Z's degree n leaves h at degree n-2
        let n = system.constraints.len();
        assert!(h.degree().unwrap() <= n - 2);

        // The quotient has to actually reconstruct t, not merely divide without complaint
        assert_eq!(h * qap.vanishing(), qap.t(&witness));
    }

    #[test]
    fn test_qap_rejects_a_tampered_witness() {
        let system = test_circuit_1().compile();
        let qap = system.interpolate();
        let mut witness = system.evaluate(&inputs(&[("x", 3)])).unwrap();

        // Claim a different output, as in the R1CS-level check
        witness.0[2] = Fp::from_i64(36);

        assert!(!qap.is_satisfied(&witness));
        let (_, remainder) = qap.divide_t(&witness);
        assert!(!remainder.is_zero());

        // The only constraint this breaks is the last one, which binds `~out`, so that is the
        // single x coordinate where t(x) stops vanishing
        let t = qap.t(&witness);
        for i in 0..system.constraints.len() - 1 {
            assert_eq!(
                t.evaluate(Fp::from_i64(i as i64 + 1)),
                Fp::ZERO,
                "constraint {i}"
            );
        }
        assert_ne!(
            t.evaluate(Fp::from_i64(system.constraints.len() as i64)),
            Fp::ZERO
        );
    }

    #[test]
    fn test_qap_agrees_with_the_r1cs() {
        // The QAP is a restatement of the R1CS, so the two checks have to reach the same verdict
        // on any witness, satisfying or not
        let system = test_circuit_1().compile();
        let qap = system.interpolate();
        let mut witness = system.evaluate(&inputs(&[("x", 3)])).unwrap();

        for claimed_out in [35, 36, 0] {
            witness.0[2] = Fp::from_i64(claimed_out);

            let r1cs_holds = system.constraints.iter().all(|c| c.is_satisfied(&witness));
            assert_eq!(
                qap.is_satisfied(&witness),
                r1cs_holds,
                "~out = {claimed_out}"
            );
        }
    }

    #[test]
    fn test_qap_for_a_division() {
        // The inversion gate puts the constant 1 in a `c` vector rather than a bound variable,
        // so it is worth confirming that it survives the trip through the polynomials
        let system = Program::new(vec![Assignment::new(
            Var::new("~out"),
            Expr::Div(
                Box::new(Expr::Var(Var::new("x"))),
                Box::new(Expr::Var(Var::new("y"))),
            ),
        )])
        .compile()
        .compile();
        let qap = system.interpolate();

        let witness = system.evaluate(&inputs(&[("x", 6), ("y", 4)])).unwrap();
        assert!(qap.is_satisfied(&witness));

        // 6/4 is not an integer, so the whole witness only exists in the field
        let out = witness.values()[system.var_mapping.get(&Var::new("~out"))];
        assert_eq!(out * Fp::from_i64(4), Fp::from_i64(6));
    }
}
