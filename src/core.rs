#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Var(String);

impl Var {
    pub fn new(name: &str) -> Self {
        Var(name.into())
    }

    pub fn name(&self) -> &str {
        &self.0
    }
}

#[derive(Clone)]
pub enum Expr {
    Var(Var),
    Num(i64),
    Add(Box<Expr>, Box<Expr>),
    Sub(Box<Expr>, Box<Expr>),
    Mul(Box<Expr>, Box<Expr>),
    Div(Box<Expr>, Box<Expr>),
    /// Turns into repeated multiplications when compiled to a circuit
    Pow(Var, i64),
}

#[derive(Debug, Clone)]
pub struct Assignment<T>(Var, T);

impl<T> Assignment<T> {
    pub fn new(var: Var, val: T) -> Self {
        Assignment(var, val)
    }

    pub fn bound_var(&self) -> &Var {
        &self.0
    }

    pub fn value(&self) -> &T {
        &self.1
    }
}

/// The output variable is the variable in the last assignment
pub struct Program(Vec<Assignment<Expr>>);

impl Program {
    pub fn new(assignments: Vec<Assignment<Expr>>) -> Self {
        Program(assignments)
    }

    pub fn assignments(&self) -> &[Assignment<Expr>] {
        &self.0
    }
}

#[derive(Debug, Clone)]
pub enum Gate {
    Var(Var),
    Num(i64),
    Add(Var, Var),
    Sub(Var, Var),
    Mul(Var, Var),
    /// The multiplicative inverse of the variable
    ///
    /// R1CS has no division gate, so `Expr::Div` is desugared into an inversion followed by a
    /// multiplication.
    Inv(Var),
}

/// The output variable is the one defined in the last assignment
#[derive(Debug)]
pub struct Circuit(Vec<Assignment<Gate>>);

impl Circuit {
    pub fn new(assignments: Vec<Assignment<Gate>>) -> Self {
        Circuit(assignments)
    }

    pub fn assignments(&self) -> &[Assignment<Gate>] {
        &self.0
    }
}
