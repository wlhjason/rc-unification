#[derive(PartialEq, Eq, PartialOrd, Ord, Clone, Copy, Debug, Hash)]
struct TypeVar(usize);

#[derive(Debug, Clone, Eq, PartialEq)]
enum Type {
    Unit,
    Fin(u32),
    Hom(Box<Type>, Box<Type>),
    Tensor(Box<Type>, Box<Type>),
    Var(TypeVar),
}

enum TypeConstraint {
    Equal(Type, Type)
}

#[derive(Debug)]
struct UnificationError(Type, Type);

#[derive(Clone)]
enum UnionFindEntry {
    Root { value: Option<Type> },
    Child { parent: TypeVar },
}

struct UnificationTable {
    entries: Vec<UnionFindEntry>,
}

impl UnificationTable {
    fn new() -> Self {
        Self { entries: vec![] }
    }

    fn new_key(&mut self, value: Option<Type>) -> TypeVar {
        self.entries.push(UnionFindEntry::Root { value });
        TypeVar(self.entries.len() - 1)
    }

    fn get_root_index(&self, i: TypeVar) -> Option<TypeVar> {
        match self.entries.get(i.0) {
            Some(UnionFindEntry::Root { .. }) => Some(i),
            Some(UnionFindEntry::Child { parent }) => self.get_root_index(*parent),
            None => None,
        }
    }

    fn unify_value_value(
        &self,
        v1: Option<Type>,
        v2: Option<Type>,
    ) -> Result<Option<Type>, UnificationError> {
        match (v1, v2) {
            (Some(x), Some(y)) => {
                if x == y {
                    Ok(Some(x))
                } else {
                    Err(UnificationError(x, y))
                }
            }
            (Some(x), None) | (None, Some(x)) => Ok(Some(x)),
            (None, None) => Ok(None),
        }
    }

    fn unify_var_var(&mut self, i1: TypeVar, i2: TypeVar) -> Result<(), UnificationError> {
        let root1_index = self.get_root_index(i1).unwrap();
        let root2_index = self.get_root_index(i2).unwrap();

        let v1 = self.probe_value(root1_index);
        let v2 = self.probe_value(root2_index);
        let new_value = self.unify_value_value(v1, v2)?;

        self.entries[root1_index.0] = UnionFindEntry::Root { value: new_value };
        self.entries[root2_index.0] = UnionFindEntry::Child {
            parent: root1_index,
        };
        Ok(())
    }

    fn unify_var_value(&mut self, i: TypeVar, value: Option<Type>) -> Result<(), UnificationError> {
        let root_index = self.get_root_index(i).unwrap();
        let root_value = self.probe_value(root_index);
        let new_value = self.unify_value_value(root_value, value)?;
        self.entries[root_index.0] = UnionFindEntry::Root { value: new_value };
        Ok(())
    }

    fn probe_value(&self, i: TypeVar) -> Option<Type> {
        let root_index = self.get_root_index(i)?;
        match self.entries.get(root_index.0).unwrap() {
            UnionFindEntry::Root { value: v } => v.clone(),
            _ => unreachable!(),
        }
    }
}

struct Unifier {
    unification_table: UnificationTable
}

impl Unifier {
    fn new() -> Self {
        Unifier { unification_table: UnificationTable::new() }
    }

    fn new_type_var(&mut self) -> TypeVar {
        self.unification_table.new_key(None)
    }

    fn normalize(&mut self, ty: Type) -> Type {
        match ty {
            ty @ (Type::Unit | Type::Fin(_)) => ty,
            Type::Hom(a, b) => Type::Hom(Box::new(self.normalize(*a)), Box::new(self.normalize(*b))),
            Type::Tensor(a, b) => Type::Tensor(Box::new(self.normalize(*a)), Box::new(self.normalize(*b))),
            Type::Var(a) => {
                match self.unification_table.probe_value(a) {
                    Some(t) => self.normalize(t),
                    None => Type::Var(a.clone())
                }
            }
        }
    }

    fn unify(&mut self, ty: Type, other: Type) -> Result<(), UnificationError> {
        println!("unify({:?}, {:?})", ty, other);
        let ty = self.normalize(ty);
        let other = self.normalize(other);
        match (ty, other) {
            (Type::Unit, Type::Unit) => {},
            (x @ Type::Fin(i1), y @ Type::Fin(i2)) => {
                if i1 != i2 {return Err(UnificationError(x, y))}
            },
            (Type::Hom(a, b), Type::Hom(c, d))
            | (Type::Tensor(a, b), Type::Tensor(c, d)) => {
                self.unify(*a, *c)?;
                self.unify(*b, *d)?;
            },
            (Type::Var(a), Type::Var(b)) => {
                self.unification_table.unify_var_var(a, b)?
            }
            (Type::Var(a), v) | (v, Type::Var(a)) => {
                self.unification_table.unify_var_value(a, Some(v.clone()))?
            },
            (ty, other) => return Err(UnificationError(ty, other))
        }
        Ok(())
    }

    fn run(&mut self, constraints: Vec<TypeConstraint>) -> Result<Vec<Type>, UnificationError> {
        for constraint in constraints {
            match constraint {
                TypeConstraint::Equal(ty, other) => {
                    self.unify(ty, other)?
                }
            }
        }
        let num_vars = self.unification_table.entries.len();
        let type_substitution = (0..num_vars)
            .map(|i| Type::Var(TypeVar(i)))
            .map(|value| self.normalize(value))
            .collect();
        Ok(type_substitution)
    }
}

fn main() {
    println!("Hello, world!");
}

#[cfg(test)]
mod tests {
    use crate::{Type, TypeConstraint, Unifier};

    #[test]
    fn test_unification() {
        let mut unifier = Unifier::new();
        unifier.new_type_var();
        let result = unifier.run(vec![]);
        assert!(result.is_ok());

        let mut unifier = Unifier::new();
        let result = unifier.run(vec![
            TypeConstraint::Equal(Type::Unit, Type::Unit)
        ]);
        assert!(result.is_ok());

        let mut unifier = Unifier::new();
        let result = unifier.run(vec![
            TypeConstraint::Equal(Type::Fin(1), Type::Fin(1))
        ]);
        assert!(result.is_ok());

        let mut unifier = Unifier::new();
        let t0 = unifier.new_type_var();
        let result = unifier.run(vec![
            TypeConstraint::Equal(Type::Var(t0), Type::Unit)
        ]);
        assert!(result.is_ok());

        let mut unifier = Unifier::new();
        let t0 = unifier.new_type_var();
        let result = unifier.run(vec![
            TypeConstraint::Equal(Type::Var(t0), Type::Unit),
            TypeConstraint::Equal(Type::Var(t0), Type::Fin(2))
        ]);
        assert!(result.is_err());

        let mut unifier = Unifier::new();
        let result = unifier.run(vec![
            TypeConstraint::Equal(Type::Fin(1), Type::Fin(2))
        ]);
        assert!(result.is_err());

        // Hom(Fin(2), Fin(5)) Fin(2) -> Fin(5)
        // Constraints:
        //  t2 = Fin(2)
        //  t1 = Hom(t2, t3)
        //  t1 = Hom(t0, Fin(5))
        //  t0 = Fin(2)
        let mut unifier = Unifier::new();
        let t0 = unifier.new_type_var();
        let t1 = unifier.new_type_var();
        let t2 = unifier.new_type_var();
        let t3 = unifier.new_type_var();
        let result = unifier.run(vec![
            TypeConstraint::Equal(Type::Var(t2), Type::Fin(2)),
            TypeConstraint::Equal(Type::Var(t1), Type::Hom(Box::new(Type::Var(t2)), Box::new(Type::Var(t3)))),
            TypeConstraint::Equal(Type::Var(t1), Type::Hom(Box::new(Type::Var(t0)), Box::new(Type::Fin(5)))),
            TypeConstraint::Equal(Type::Var(t0), Type::Fin(2)),
        ]);
        assert!(result.is_ok());

        // Hom(Fin(2), Fin(5)) Fin(3)
        // Constraints:
        //  t2 = Fin(3)
        //  t1 = Hom(t2, t3)
        //  t1 = Hom(t0, Fin(5))
        //  t0 = Fin(2)
        let mut unifier = Unifier::new();
        let t0 = unifier.new_type_var();
        let t1 = unifier.new_type_var();
        let t2 = unifier.new_type_var();
        let t3 = unifier.new_type_var();
        let result = unifier.run(vec![
            TypeConstraint::Equal(Type::Var(t2), Type::Fin(3)),
            TypeConstraint::Equal(Type::Var(t1), Type::Hom(Box::new(Type::Var(t2)), Box::new(Type::Var(t3)))),
            TypeConstraint::Equal(Type::Var(t1), Type::Hom(Box::new(Type::Var(t0)), Box::new(Type::Fin(5)))),
            TypeConstraint::Equal(Type::Var(t0), Type::Fin(2)),
        ]);
        assert!(result.is_err());
    }

}