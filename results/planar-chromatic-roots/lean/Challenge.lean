import PCD

/-!
# What is proved

`IsPlanar`, `IsChromaticPolynomial` and `planarRoots` below are written out in full, using only
Mathlib. They are the definitions used by the proof (`rfl`). Graphs are simple; the empty graph
has no root.
-/

open Set

namespace Challenge

/-- A drawing in the plane: vertices are distinct points, edges are simple arcs between their ends,
no arc passes through another vertex, and two different edges meet only at a common end. -/
def IsPlanar {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (p : V → ℝ × ℝ) (γ : V → V → ℝ → ℝ × ℝ),
    Function.Injective p ∧
    ∀ u v, G.Adj u v →
      ContinuousOn (γ u v) (Icc 0 1) ∧ InjOn (γ u v) (Icc 0 1) ∧
      γ u v 0 = p u ∧ γ u v 1 = p v ∧
      (∀ w, p w ∈ γ u v '' Icc 0 1 → w = u ∨ w = v) ∧
      ∀ u' v', G.Adj u' v' → s(u, v) ≠ s(u', v') →
        ∀ z ∈ γ u v '' Icc 0 1 ∩ γ u' v' '' Icc 0 1,
          ∃ w, z = p w ∧ (w = u ∨ w = v) ∧ (w = u' ∨ w = v')

/-- `P` counts the proper colourings with `q` colours, for every natural number `q`. -/
def IsChromaticPolynomial {V : Type*} (G : SimpleGraph V) (P : Polynomial ℝ) : Prop :=
  ∀ q : ℕ, P.eval (q : ℝ) = Nat.card (G.Coloring (Fin q))

/-- The real chromatic roots of finite planar graphs. -/
def planarRoots : Set ℝ :=
  {r | ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V) (P : Polynomial ℝ),
    IsPlanar G ∧ IsChromaticPolynomial G P ∧ P.eval r = 0}

/-- **Thomassen's 1997 conjecture**, as printed by Perrett and Thomassen (Conjecture 1.1): if `𝒢` is
the family of planar graphs, `[3, 4]` lies in the closure of its set of real chromatic roots. -/
theorem thomassen_conjecture : Icc (3 : ℝ) 4 ⊆ closure planarRoots := PCD.thomassen_conjecture

/-- The same on `[2, 4]`. -/
theorem dense_two_four : Icc (2 : ℝ) 4 ⊆ closure planarRoots := PCD.dense_two_four

/-- The whole interval `[32/27, 4]`, from Thomassen's theorem of 1997 for `[32/27, 2]`, which is
assumed here. -/
theorem dense_full (thomassen1997 : Icc (32 / 27 : ℝ) 2 ⊆ closure planarRoots) :
    Icc (32 / 27 : ℝ) 4 ⊆ closure planarRoots := PCD.dense_full thomassen1997

/-- For every real `x` in `(3, 4)` other than `τ + 2 = (5 + √5) / 2` some finite planar graph has a
negative chromatic value at `x`. -/
theorem negative_values {x : ℝ} (h0 : 3 < x) (h1 : x < 4) (hx : x ≠ (5 + √5) / 2) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V) (P : Polynomial ℝ),
      IsPlanar G ∧ IsChromaticPolynomial G P ∧ P.eval x < 0 := by
  obtain ⟨V, hV, G, p, P, hG, hP, h⟩ := PCD.neg_of_ne h0 h1 hx
  exact ⟨V, hV, G, P, hG.isPlanar, hP, h⟩

/-- For every real `x < 4` other than `τ + 2` some finite planar graph has a chromatic value at `x`
that is not positive. So `τ + 2` is the only real number below 4 at which every planar graph can be
positive (Perrett's Conjecture 6.17; at `τ + 2` they are positive by a cited theorem). -/
theorem not_positive {x : ℝ} (h : x < 4) (hx : x ≠ (5 + √5) / 2) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V) (P : Polynomial ℝ),
      IsPlanar G ∧ IsChromaticPolynomial G P ∧ P.eval x ≤ 0 := PCD.not_positive h hx

/-! ### Mactabi's disks -/

/-- `G` is drawn in the square with corners `l = (0, 1)`, `x = (-1, 0)`, `r = (0, -1)`,
`X = (1, 0)`, as in `IsPlanar`. The sides of the square are edges. All other vertices, and the inner
points of all other edges, lie strictly inside. -/
def IsDisk {V : Type*} (G : SimpleGraph V) (l x r X : V) : Prop :=
  ∃ (p : V → ℝ × ℝ) (γ : V → V → ℝ → ℝ × ℝ),
    Function.Injective p ∧
    (∀ u v, G.Adj u v →
      ContinuousOn (γ u v) (Icc 0 1) ∧ InjOn (γ u v) (Icc 0 1) ∧
      γ u v 0 = p u ∧ γ u v 1 = p v ∧
      (∀ w, p w ∈ γ u v '' Icc 0 1 → w = u ∨ w = v) ∧
      ∀ u' v', G.Adj u' v' → s(u, v) ≠ s(u', v') →
        ∀ z ∈ γ u v '' Icc 0 1 ∩ γ u' v' '' Icc 0 1,
          ∃ w, z = p w ∧ (w = u ∨ w = v) ∧ (w = u' ∨ w = v')) ∧
    (p l = (0, 1) ∧ p x = (-1, 0) ∧ p r = (0, -1) ∧ p X = (1, 0)) ∧
    (G.Adj l x ∧ G.Adj x r ∧ G.Adj r X ∧ G.Adj X l) ∧
    (∀ w, w ≠ l → w ≠ x → w ≠ r → w ≠ X → |(p w).1| + |(p w).2| < 1) ∧
    (∀ u v, G.Adj u v →
      (∀ t ∈ Ioo (0 : ℝ) 1, |(γ u v t).1| + |(γ u v t).2| < 1) ∨
      ((s(u, v) = s(l, x) ∨ s(u, v) = s(x, r) ∨ s(u, v) = s(r, X) ∨ s(u, v) = s(X, l)) ∧
        γ u v '' Icc 0 1 = segment ℝ (p u) (p v)))

/-- The polynomials `u, B, D₀` of the preprint's Lemma 2.1: for colours of the rim that differ along
its sides, the number of extensions to `G` is `D₀ + u [x = X] + (B - D₀) [l = r]`. -/
def RimCount {V : Type*} (G : SimpleGraph V) (l x r X : V) (U B D : Polynomial ℝ) : Prop :=
  ∀ (n : ℕ) (cl cx cr cX : Fin n), cl ≠ cx → cx ≠ cr → cr ≠ cX → cX ≠ cl →
    (Nat.card {c : G.Coloring (Fin n) // c l = cl ∧ c x = cx ∧ c r = cr ∧ c X = cX} : ℝ) =
      D.eval (n : ℝ) + (if cx = cX then U.eval (n : ℝ) else 0) +
        (if cl = cr then B.eval (n : ℝ) - D.eval (n : ℝ) else 0)

/-- What we use of Proposition 2.2 of R. Mactabi's preprint arXiv:2610.23989: for each `q` in
`(τ + 2, 4)` there is a finite disk whose eigenvalues `u`, `v = u + (q - 2) D₀`,
`e = u + (q - 1) B` satisfy `u < 0`, `0 < v < -u` and `0 < e < -u`. The proposition also says that
the disk is triangulated and has no boundary diagonal, which is not needed. -/
def MactabiDisks : Prop :=
  ∀ q : ℝ, (5 + √5) / 2 < q → q < 4 →
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V) (l x r X : V) (U B D : Polynomial ℝ),
      IsDisk G l x r X ∧ RimCount G l x r X U B D ∧ U.eval q < 0 ∧
      (0 < U.eval q + (q - 2) * D.eval q ∧ U.eval q + (q - 2) * D.eval q < -U.eval q) ∧
      (0 < U.eval q + (q - 1) * B.eval q ∧ U.eval q + (q - 1) * B.eval q < -U.eval q)

/-- The part of Mactabi's result assumed here also gives the negative values above `τ + 2`: glue two
copies of the disk along the path `l, X, r` and join the two outer vertices by an edge. -/
theorem negative_of_disks (mactabi : MactabiDisks) {x : ℝ} (h0 : (5 + √5) / 2 < x) (h1 : x < 4) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V) (P : Polynomial ℝ),
      IsPlanar G ∧ IsChromaticPolynomial G P ∧ P.eval x < 0 := by
  obtain ⟨V, hV, G, l, y, r, X, U, B, D, ⟨p, γ, d1, d2, d3, d4, d5, d6⟩, hc, hu, hv, he⟩ :=
    mactabi x h0 h1
  have h3 : 3 < x := by
    have : (1 : ℝ) ≤ √5 := Real.one_le_sqrt.2 (by norm_num)
    linarith
  exact PCD.double_neg ⟨d1, d2, d3, d4, d5, d6⟩ hc h3 hu hv.1 hv.2 he.1 he.2

/-- Every finite graph has exactly one chromatic polynomial, and it is not zero. So the set of roots
above is not enlarged by the definition. -/
theorem chromatic_unique {V : Type} [Finite V] (G : SimpleGraph V) :
    ∃! P : Polynomial ℝ, IsChromaticPolynomial G P := by
  obtain ⟨P, hP⟩ := PCD.exists_chromatic G
  exact ⟨P, hP, fun Q hQ => PCD.IsChromaticPolynomial.unique hQ hP⟩

theorem chromatic_ne_zero {V : Type} [Finite V] (G : SimpleGraph V) {P : Polynomial ℝ}
    (hP : IsChromaticPolynomial G P) : P ≠ 0 := by
  rintro rfl
  have h := hP (Nat.card V)
  rw [Polynomial.eval_zero] at h
  have hne : Nonempty (G.Coloring (Fin (Nat.card V))) :=
    ⟨SimpleGraph.Coloring.mk (Finite.equivFin V) fun {a b} hab he =>
      hab.ne ((Finite.equivFin V).injective he)⟩
  have hfin : Finite (G.Coloring (Fin (Nat.card V))) :=
    Finite.of_injective (fun c => (c : V → Fin (Nat.card V))) DFunLike.coe_injective
  exact absurd h.symm (Nat.cast_ne_zero.2 Nat.card_pos.ne')

/-- info: 'Challenge.thomassen_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms thomassen_conjecture
/-- info: 'Challenge.dense_two_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dense_two_four
/-- info: 'Challenge.dense_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dense_full
/-- info: 'Challenge.negative_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms negative_values
/-- info: 'Challenge.not_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms not_positive
/-- info: 'Challenge.negative_of_disks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms negative_of_disks

end Challenge
