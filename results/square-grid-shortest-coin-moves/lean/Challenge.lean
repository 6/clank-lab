import FirstArrival

/-! The two formal parts of the shortest-play reduction. A site is an element of P.
The move, play, rooted order and coverage predicates are defined in FirstArrival. -/

namespace Challenge
open CoinMoving
universe u
variable {P : Type u}

theorem firstArrival {adj : P → P → Prop} {arena work bank start finish : Sites P}
    {seed : P} {n : Nat}
    (closed : ∀ x a b, arena a → arena b → a ≠ b → adj x a → adj x b → arena x)
    (parent : ∀ x a b, work x → arena a → arena b → a ≠ b →
        adj x a → adj x b → work a ∨ work b)
    (disjoint : ∀ x, work x → ¬ bank x)
    (initial : ∀ x, start x → arena x)
    (seedOnly : ∀ x, start x → work x → x = seed)
    (noBank : ∀ x, start x → ¬ bank x)
    (play : Play adj start n finish) :
    (∀ x, finish x → arena x) ∧
    ∃ w b : List P, Rooted adj seed w ∧ b.Nodup ∧
      Covers work finish w ∧ Covers bank finish b ∧ w.length + b.length ≤ n + 1 := CoinMoving.firstArrival closed parent disjoint initial seedOnly noBank play

theorem separated {L C D R K optimum : Nat} (gap : C < L)
    (lo : D + L * R ≤ optimum) (hi : optimum ≤ D + L * R + C) :
    optimum ≤ D + L * K + C ↔ R ≤ K := CoinMoving.separated gap lo hi

/-- info: 'Challenge.firstArrival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms firstArrival

/-- info: 'Challenge.separated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms separated

end Challenge
