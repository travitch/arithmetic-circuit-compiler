use std::collections::HashMap;
use std::fmt;

use crate::core::{Assignment, Gate, Var};

/// The name of the constant at index zero
///
/// It is not stored in the mapping, since no gate ever binds it, so it is named here instead.
const ONE: &str = "~one";

/// In the system, the variable mapping is as follows:
///
/// - There is a dummy variable at index zero called ~one that represents the constant 1
/// - The next variables are the input variables (that have no gate bound to them)
/// - Next comes the output variable ~out
/// - Then all of the input variables in the order implied by the arithmetic circuit
pub struct VarMapping {
    mapping: HashMap<Var, usize>,
    input_var_count: usize,
}

impl fmt::Debug for VarMapping {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut pairs: Vec<(Var, usize)> =
            self.mapping.iter().map(|(v, i)| (v.clone(), *i)).collect();
        pairs.sort_by(|a, b| a.1.cmp(&b.1));
        let mut all = vec![(Var::new(ONE), 0)];
        all.extend(pairs);
        write!(f, "{:?}", all)?;
        Ok(())
    }
}

impl VarMapping {
    pub fn new(gates: &[Assignment<Gate>]) -> Self {
        // The output var is the last bound gate
        let out_var = gates[gates.len() - 1].bound_var().clone();

        // Calculate the input vars.  They are the variables that are never bound as gates.
        //
        // Note that the output variable is in this set, so the traversal over the gates doesn't
        // need to do any special handling for output variables.
        let mut bound_vars = Vec::new();
        for a in gates {
            bound_vars.push(a.bound_var().clone());
        }

        let mut input_vars = Vec::new();
        for a in gates {
            match a.value() {
                Gate::Var(var) => {
                    if !bound_vars.contains(var) && !input_vars.contains(var) {
                        input_vars.push(var.clone());
                    }
                }
                Gate::Num(_) => {}
                Gate::Add(var1, var2) => {
                    if !bound_vars.contains(var1) && !input_vars.contains(var1) {
                        input_vars.push(var1.clone());
                    }
                    if !bound_vars.contains(var2) && !input_vars.contains(var2) {
                        input_vars.push(var2.clone());
                    }
                }
                Gate::Sub(var1, var2) => {
                    if !bound_vars.contains(var1) && !input_vars.contains(var1) {
                        input_vars.push(var1.clone());
                    }
                    if !bound_vars.contains(var2) && !input_vars.contains(var2) {
                        input_vars.push(var2.clone());
                    }
                }
                Gate::Mul(var1, var2) => {
                    if !bound_vars.contains(var1) && !input_vars.contains(var1) {
                        input_vars.push(var1.clone());
                    }
                    if !bound_vars.contains(var2) && !input_vars.contains(var2) {
                        input_vars.push(var2.clone());
                    }
                }
                Gate::Inv(var) => {
                    if !bound_vars.contains(var) && !input_vars.contains(var) {
                        input_vars.push(var.clone());
                    }
                }
            }
        }

        let input_var_count = input_vars.len();

        let mut mapping = HashMap::new();
        // Index 0 is always the constant 1, so never assign 0 to another var
        //
        // We don't explicitly store the variable name for 1.
        let mut idx = 1;

        for v in input_vars {
            mapping.insert(v, idx);
            idx = idx + 1;
        }

        bound_vars.pop();
        mapping.insert(out_var, idx);
        idx = idx + 1;

        for v in bound_vars.iter() {
            mapping.insert(v.clone(), idx);
            idx = idx + 1;
        }

        VarMapping {
            mapping,
            input_var_count,
        }
    }

    pub fn get(&self, v: &Var) -> usize {
        self.mapping[v]
    }

    pub fn one(&self) -> usize {
        0
    }

    pub fn num_vars(&self) -> usize {
        1 + self.mapping.len()
    }

    /// Every variable, in mapping order, which is the order a constraint vector's coefficients
    /// and a witness' values come in
    ///
    /// The constant at index zero is named [`ONE`], so that a coefficient can be labelled by
    /// looking its position up here.
    pub fn var_names(&self) -> Vec<&str> {
        let mut names = vec![ONE; self.num_vars()];
        for (var, idx) in &self.mapping {
            names[*idx] = var.name();
        }

        names
    }

    /// The input variables, in mapping order
    ///
    /// They occupy indices 1..=input_var_count, immediately after the constant, so they are the
    /// values a caller has to supply before a circuit can be evaluated.
    pub fn input_vars(&self) -> Vec<&Var> {
        // The constant at index zero is not stored in the mapping, so every index here is at
        // least one
        let mut vars: Vec<&Var> = self
            .mapping
            .iter()
            .filter(|(_, idx)| **idx <= self.input_var_count)
            .map(|(var, _)| var)
            .collect();
        vars.sort_by_key(|var| self.mapping[*var]);

        vars
    }
}
