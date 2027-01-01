/-!
# Two published theorems used in the proof, as statements

* `StabiliserCover`: B. Le Saëc, J.-É. Pin and P. Weil, *Semigroups with idempotent stabilizers and applications to
  automata theory* (1991), Theorem 1.1. Proved in `Stabilizers.lean`.
* `SimonPaths`: I. Simon's theorem on path congruences. Proved in `Simon.lean`.
-/
namespace Cited

/-- Every finite semigroup is a quotient of a finite semigroup in which every
right stabilizer satisfies `x x = x` and `x y x = x y`. -/
def StabiliserCover : Prop :=
  ∀ (n : Nat) (mul : Fin n → Fin n → Fin n),
    (∀ a b c, mul (mul a b) c = mul a (mul b c)) →
    ∃ (m : Nat) (mul' : Fin m → Fin m → Fin m) (π : Fin m → Fin n),
      (∀ a b c, mul' (mul' a b) c = mul' a (mul' b c)) ∧
      (∀ a b, π (mul' a b) = mul (π a) (π b)) ∧
      (∀ a, ∃ b, π b = a) ∧
      ∀ s x y, mul' s x = s → mul' s y = s →
        mul' x x = x ∧ mul' (mul' x y) x = mul' x y

/-- `Walk src tgt p l q`: the edge list `l` is a walk from `p` to `q`. -/
def Walk {V E : Type} (src tgt : E → V) : V → List E → V → Prop
  | p, [], q => p = q
  | p, e :: l, q => src e = p ∧ Walk src tgt (tgt e) l q

/-- A path congruence with `p p ~ p` and `p q ~ q p` for loops at a common vertex
identifies coterminal walks with the same set of edges. `R p q` relates walks
from `p` to `q`. -/
def SimonPaths : Prop :=
  ∀ (V E : Type) (src tgt : E → V) (R : V → V → List E → List E → Prop),
    (∀ p q l, Walk src tgt p l q → R p q l l) →
    (∀ p q l l', R p q l l' → R p q l' l) →
    (∀ p q l l' l'', R p q l l' → R p q l' l'' → R p q l l'') →
    (∀ p q r s u l l' w, Walk src tgt p u q → Walk src tgt q l r →
      Walk src tgt q l' r → Walk src tgt r w s → R q r l l' →
      R p s (u ++ l ++ w) (u ++ l' ++ w)) →
    (∀ p l, Walk src tgt p l p → R p p (l ++ l) l) →
    (∀ p l l', Walk src tgt p l p → Walk src tgt p l' p → R p p (l ++ l') (l' ++ l)) →
    ∀ p q l l', Walk src tgt p l q → Walk src tgt p l' q →
      (∀ e, e ∈ l ↔ e ∈ l') → R p q l l'

end Cited
