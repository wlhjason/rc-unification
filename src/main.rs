use ena::unify::{EqUnifyValue, InPlaceUnificationTable, UnifyKey};

#[derive(PartialEq, Eq, PartialOrd, Ord, Clone, Copy, Debug, Hash)]
struct TypeVar(u32);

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

impl UnifyKey for TypeVar {
    type Value = Option<Type>;

    fn index(&self) -> u32 {
        self.0
    }

    fn from_index(u: u32) -> Self {
        Self(u)
    }

    fn tag() -> &'static str {
        "TypeVar"
    }
}

impl EqUnifyValue for Type {}

#[derive(Debug)]
struct UnificationError(Type, Type);

struct Unifier {
    unification_table: InPlaceUnificationTable<TypeVar>
}

impl Unifier {
    fn new() -> Self {
        Unifier { unification_table: InPlaceUnificationTable::new() }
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
                self.unification_table.unify_var_var(a, b).map_err(
                    |(x, y)| UnificationError(x, y)
                )?
            }
            (Type::Var(a), v) | (v, Type::Var(a)) => {
                self.unification_table.unify_var_value(a, Some(v.clone())).map_err(
                    |(x, y)| UnificationError(x, y)
                )?
            },
            (ty, other) => return Err(UnificationError(ty, other))
        }
        Ok(())
    }

    fn run(&mut self, constraints: Vec<TypeConstraint>) -> Result<(), UnificationError> {
        for constraint in constraints {
            match constraint {
                TypeConstraint::Equal(ty, other) => {
                    self.unify(ty, other)?
                }
            }
        }
        Ok(())
    }
}

fn main() {
    println!("Hello, world!");
}

mod tests {
    use crate::{Type, TypeConstraint, Unifier};

    #[test]
    fn test_unification() {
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