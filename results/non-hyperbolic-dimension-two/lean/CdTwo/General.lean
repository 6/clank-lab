import CdTwo.Main

/-!
The two groups in the form used by `Main.lean`: for every connected
complex `Z` with a finite covering to `X`, every base point and every choice of paths.
`Statements.lean` has the paper's form, without a choice of paths.
-/

namespace CdTwo.General

variable {n : ℕ}

/-- The number of `N`-orbits of `k`-cubes that cross the level `t + 1/2`. -/
noncomputable def cells {Z : Cx (Fin 3)} (B : Based Z) (t : ℤ) (k : ℕ) : ℕ :=
  Nat.card (Orb B.N (B.U.Sl B.acts t k))

/-! ### The two groups -/

section groups

variable {Z : Cx (Fin 3)} (B : Based Z) (p : Z.Cover (X n)) [Finite Z.Cube]

include p

/-- The deck group is hyperbolic. -/
theorem group_a (I2 : FlatInput) (hn2 : 2 ^ 64 < n) : HypGroup B.H :=
  B.hypGroup I2 hn2 p ((flag n).pull p)

/-- The kernel of the height homomorphism is finitely presented. -/
theorem group_b (I1 : CAT0Input) (hn : Odd n) (hn1 : 1 < n) : Group.IsFinitelyPresented B.N :=
  (B.fibre I1 ((flag n).pull p) (fun ε => (links hn hn1 ε).pull p) 0).1

variable {t : ℤ} (ht : 1 + cells B t 2 < cells B t 1 + cells B t 3)

include ht

/-- The finite free resolution. -/
theorem group_c (I1 : CAT0Input) (hn : Odd n) (hn1 : 1 < n)
    (hfin : ∀ k, Finite (Orb B.N (B.U.Sl B.acts t k))) :
    FinRes B.N (cells B t 3) (cells B t 2) (cells B t 1) := by
  have e := fun k => Nat.card_congr (B.orbEquiv t k)
  unfold cells at ht ⊢
  rw [e, e, e] at ht ⊢
  exact res B I1 ((flag n).pull p) (fun ε => (links hn hn1 ε).pull p)
    (fun k => have := hfin k; Finite.of_equiv _ (B.orbEquiv t k)) ht

/-- The deck group is torsion-free. -/
theorem group_d (I1 : CAT0Input) (hn : Odd n) (hn1 : 1 < n) (x : B.H)
    (hx : IsOfFinOrder x) : x = 1 := by
  have e := fun k => Nat.card_congr (B.orbEquiv t k)
  unfold cells at ht
  rw [e, e, e] at ht
  exact B.torsionFree (B.fibre I1 ((flag n).pull p) (fun ε => (links hn hn1 ε).pull p) t).2
    (cross_ne B ht) x hx

end groups

end CdTwo.General
