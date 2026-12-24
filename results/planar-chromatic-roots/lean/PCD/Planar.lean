import Mathlib

/-!
# Planar graphs, chromatic polynomials and straight-line drawings
-/

namespace PCD

open Set

/-- The plane. -/
abbrev Plane := ℝ × ℝ

/-- A graph is planar if it can be drawn in the plane: vertices are distinct points, edges are
simple arcs between their ends, no arc passes through another vertex, and arcs of two different
edges meet only at a common end. -/
def IsPlanar {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (p : V → Plane) (γ : V → V → ℝ → Plane),
    Function.Injective p ∧
    ∀ u v, G.Adj u v →
      ContinuousOn (γ u v) (Icc 0 1) ∧ InjOn (γ u v) (Icc 0 1) ∧
      γ u v 0 = p u ∧ γ u v 1 = p v ∧
      (∀ w, p w ∈ γ u v '' Icc 0 1 → w = u ∨ w = v) ∧
      ∀ u' v', G.Adj u' v' → s(u, v) ≠ s(u', v') →
        ∀ z ∈ γ u v '' Icc 0 1 ∩ γ u' v' '' Icc 0 1,
          ∃ w, z = p w ∧ (w = u ∨ w = v) ∧ (w = u' ∨ w = v')

/-- `P` is the chromatic polynomial of `G`: it counts the proper colourings with `q` colours for
every natural number `q`. This determines `P`. -/
def IsChromaticPolynomial {V : Type*} (G : SimpleGraph V) (P : Polynomial ℝ) : Prop :=
  ∀ q : ℕ, P.eval (q : ℝ) = Nat.card (G.Coloring (Fin q))

lemma IsChromaticPolynomial.unique {V : Type*} {G : SimpleGraph V} {P Q : Polynomial ℝ}
    (hP : IsChromaticPolynomial G P) (hQ : IsChromaticPolynomial G Q) : P = Q := by
  refine Polynomial.eq_of_infinite_eval_eq P Q (Set.Infinite.mono ?_
    (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))))
  rintro _ ⟨q, rfl⟩
  exact (hP q).trans (hQ q).symm

/-- A straight-line drawing. -/
structure Straight {V : Type*} (G : SimpleGraph V) (p : V → Plane) : Prop where
  inj : Function.Injective p
  vertex : ∀ u v w, G.Adj u v → p w ∈ segment ℝ (p u) (p v) → w = u ∨ w = v
  edge : ∀ u v u' v', G.Adj u v → G.Adj u' v' → u ≠ u' → u ≠ v' → v ≠ u' → v ≠ v' →
    Disjoint (segment ℝ (p u) (p v)) (segment ℝ (p u') (p v'))

/-- Two segments from a common point meet only there if neither contains the other's end. -/
lemma segment_common {a b c z : Plane} (hb : b ∉ segment ℝ a c) (hc : c ∉ segment ℝ a b)
    (h1 : z ∈ segment ℝ a b) (h2 : z ∈ segment ℝ a c) : z = a := by
  rw [segment_eq_image'] at h1 h2
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := h1
  obtain ⟨t, ⟨ht0, ht1⟩, h⟩ := h2
  simp only at h
  have h' : t • (c - a) = s • (b - a) := by simpa using h
  by_contra hne
  have hs : 0 < s := by
    rcases hs0.lt_or_eq with h | h
    · exact h
    · subst h; simp at hne
  have ht : 0 < t := by
    rcases ht0.lt_or_eq with h | h
    · exact h
    · subst h
      rw [zero_smul] at h'
      exact absurd (show a + s • (b - a) = a by rw [← h', add_zero]) hne
  rcases le_total s t with hst | hst
  · -- c - a = (s/t) (b - a), so c lies on segment a b
    apply hc
    rw [segment_eq_image']
    refine ⟨s / t, ⟨by positivity, by rw [div_le_one ht]; exact hst⟩, ?_⟩
    have : c - a = (s / t) • (b - a) := by
      rw [div_eq_inv_mul, mul_smul, ← h', smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    simp only; rw [← this]; abel
  · apply hb
    rw [segment_eq_image']
    refine ⟨t / s, ⟨by positivity, by rw [div_le_one hs]; exact hst⟩, ?_⟩
    have : b - a = (t / s) • (c - a) := by
      rw [div_eq_inv_mul, mul_smul, h', smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    simp only; rw [← this]; abel

theorem Straight.isPlanar {V : Type*} {G : SimpleGraph V} {p : V → Plane} (h : Straight G p) :
    IsPlanar G := by
  refine ⟨p, fun u v t => p u + t • (p v - p u), h.inj, fun u v huv => ?_⟩
  have himg : ∀ a b : V, (fun t : ℝ => p a + t • (p b - p a)) '' Icc 0 1
      = segment ℝ (p a) (p b) := fun a b => (segment_eq_image' ℝ (p a) (p b)).symm
  have hne : p v - p u ≠ 0 := sub_ne_zero.2 fun e => huv.ne' (h.inj e)
  refine ⟨by fun_prop, ?_, by simp, by simp, ?_, ?_⟩
  · intro s _ t _ hst
    have : (s - t) • (p v - p u) = 0 := by
      have : s • (p v - p u) = t • (p v - p u) := by simpa using hst
      rw [sub_smul, this, sub_self]
    rcases smul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hne
  · intro w hw; rw [himg] at hw; exact h.vertex u v w huv hw
  · intro u' v' huv' hs z hz
    rw [himg, himg] at hz
    have key : ∀ a b c : V, G.Adj a b → G.Adj a c → b ≠ c → z ∈ segment ℝ (p a) (p b) →
        z ∈ segment ℝ (p a) (p c) → z = p a := by
      intro a b c hab hac hbc h1 h2
      refine segment_common ?_ ?_ h1 h2
      · intro hh; rcases h.vertex a c b hac hh with e | e
        · exact hab.ne' e
        · exact hbc e
      · intro hh; rcases h.vertex a b c hab hh with e | e
        · exact hac.ne' e
        · exact hbc e.symm
    by_cases h1 : u = u'
    · subst h1
      have hvv : v ≠ v' := fun e => hs (by rw [e])
      exact ⟨u, key u v v' huv huv' hvv hz.1 hz.2, Or.inl rfl, Or.inl rfl⟩
    by_cases h2 : u = v'
    · subst h2
      have hvv : v ≠ u' := fun e => hs (by rw [e, Sym2.eq_swap])
      exact ⟨u, key u v u' huv huv'.symm hvv hz.1 (segment_symm ℝ (p u') _ ▸ hz.2),
        Or.inl rfl, Or.inr rfl⟩
    by_cases h3 : v = u'
    · subst h3
      have hvv : u ≠ v' := h2
      exact ⟨v, key v u v' huv.symm huv' hvv (segment_symm ℝ (p u) _ ▸ hz.1) hz.2,
        Or.inr rfl, Or.inl rfl⟩
    by_cases h4 : v = v'
    · subst h4
      have hvv : u ≠ u' := h1
      exact ⟨v, key v u u' huv.symm huv'.symm hvv (segment_symm ℝ (p u) _ ▸ hz.1)
        (segment_symm ℝ (p u') _ ▸ hz.2), Or.inr rfl, Or.inr rfl⟩
    exact absurd hz (Set.disjoint_iff.1 (h.edge u v u' v' huv huv' h1 h2 h3 h4) ·)

end PCD
