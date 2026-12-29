import P18

/- The conditional statement used for the first return.
   D records the common height and the two sets of path statistics.
   T supplies their signed path profiles, S the unit steps, and bands
   the local metric and branch conditions. Length zero represents v. -/
example {D : Return.Data} {s : Bool} (T : Return.Trails D)
    (S : Return.UnitStep D) (bands : Return.Bands D)
    (start : ∀ e, T.len 0 e = 0) (lastLevel : D.z s D.n = D.z s 0)
    (up : ∀ t, t ≤ D.n → ∀ e, 0 < T.len t e →
      T.path s t e 1 = D.z s 0 + 1) :
    T.len D.n false = 0 ↔ T.len D.n true = 0 :=
  Return.returnTogether T S bands start lastLevel up

/-- info: 'Return.returnTogether' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Return.returnTogether

open Triad Triad.Affine Triad.Tree

example {V : Type} (divisor : FiniteDivisorTheorem V) (wnu : SpecialWNUTheorem V)
    (finite : Listed V) (E : V → V → Prop) (direction : ∀ x y, E x y → ¬ E y x)
    (tree : Rooted (undirected E)) (three : Three (undirected E))
    (tay : ∃ o, Poly E o ∧ Taylor o) : MeetSD (Poly E) :=
  Triad.Affine.triad divisor wnu finite E direction tree three tay

/-- info: 'Triad.Affine.triad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Triad.Affine.triad

/- Unfold the algebraic properties for comparison with Theorem 1.
   Op includes positive arity and idempotence. Model means satisfaction
   of all identities, Cong a compatible equivalence, and Join the
   equivalence given by finite chains using either relation. -/
example {V : Type} (E : V → V → Prop) (o : Op V) :
    Poly E o ↔ ∀ x y, (∀ i, E (x i) (y i)) → E (o.f x) (o.f y) := Iff.rfl

example {V : Type} (o : Op V) :
    Taylor o ↔ ∀ j : Fin o.n, ∃ a b : Fin o.n → Bool, a j ≠ b j ∧
      ∀ x y : V, o.f (fun i => if a i then x else y) =
        o.f (fun i => if b i then x else y) := Iff.rfl

example {V : Type} (A : Op V → Prop) :
    MeetSD A ↔ ∀ {B : Type} (F : Algebra V B), Model A F → ∀ R S T,
      Cong A F R → Cong A F S → Cong A F T →
      (∀ x y, R x y → (S x y ↔ T x y)) →
      ∀ x y, R x y → Join S T x y → S x y := Iff.rfl

/- W ends at the initial height with no intermediate return.
   M gives equal minima of colour changes at paired extreme visits. -/
example {G : Return.Graph.Tree} (W : Return.Graph.Pair G)
    (M : Return.Graph.Matched W) :
    W.pt W.n false = G.v ↔ W.pt W.n true = G.v :=
  Return.Graph.together W M

/-- info: 'Return.Graph.together' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Return.Graph.together

example {V : Type} (divisor : FiniteDivisorTheorem V) (wnu : SpecialWNUTheorem V)
    (finite : Listed V) (E : V → V → Prop) (direction : ∀ x y, E x y → ¬ E y x)
    (tree : Rooted (undirected E))
    (tay : ∃ o, Poly E o ∧ Taylor o) : MeetSD (Poly E) :=
  Triad.Affine.p18 divisor wnu finite E direction tree tay

/-- info: 'Triad.Affine.p18' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Triad.Affine.p18
