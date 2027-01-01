import NBody.Conserved

/-!
# An orthonormal frame adapted to a matching

Give the space of coefficient vectors `(c_a)`, one real number for each body, the inner product
`∑ m_a c_a c'_a`. The position `∑ m_a c_a q_a` and the velocity `∑ m_a c_a u_a` attached to each
member of an orthonormal basis split kinetic energy and angular momentum without cross terms.
We prescribe the members belonging to a distinguished pair, to the other pairs of a matching, to
the center of mass, and to the difference between the center of a further group and the center of
the distinguished pair. All remaining members come from extending to an orthonormal basis. This
replaces the choice of a tree of Jacobi coordinates.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace NBody

open Set MeasureTheory Filter Module
open scoped RealInnerProductSpace Topology

/-- A distinguished pair `(i,j)`, a third body `k`, and disjoint further pairs `F` which avoid
`i` and `j` but may contain `k`. -/
structure Matching (ι : Type) where
  i : ι
  j : ι
  k : ι
  F : Finset (ι × ι)
  hij : i ≠ j
  hik : i ≠ k
  hjk : j ≠ k
  ne : ∀ f ∈ F, f.1 ≠ f.2
  away : ∀ f ∈ F, (f.1 ≠ i ∧ f.1 ≠ j) ∧ (f.2 ≠ i ∧ f.2 ≠ j)
  disj : ∀ f ∈ F, ∀ g ∈ F, f ≠ g → (f.1 ≠ g.1 ∧ f.1 ≠ g.2) ∧ (f.2 ≠ g.1 ∧ f.2 ≠ g.2)

instance {ι : Type} [Finite ι] : Finite (Matching ι) := by
  classical
  refine Finite.of_injective (fun μ : Matching ι => (μ.i, μ.j, μ.k, μ.F)) ?_
  intro a b h
  cases a
  cases b
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rfl

namespace Matching
variable {ι : Type} (μ : Matching ι)

/-- The members of the group of `k`: the pair containing it, or `k` alone. -/
def Mate (a : ι) : Prop := a = μ.k ∨ ∃ f ∈ μ.F, (f.1 = μ.k ∧ f.2 = a) ∨ (f.2 = μ.k ∧ f.1 = a)

lemma mate_pair {f : ι × ι} (hf : f ∈ μ.F) : μ.Mate f.1 ↔ μ.Mate f.2 := by
  have h (g : ι × ι) (hg : g ∈ μ.F) (hn : f.1 = g.1 ∨ f.1 = g.2 ∨ f.2 = g.1 ∨ f.2 = g.2) :
      g = f := by
    by_contra hne
    have := μ.disj f hf g hg (Ne.symm hne)
    tauto
  constructor
  · rintro (h₁ | ⟨g,hg,⟨h₁,h₂⟩ | ⟨h₁,h₂⟩⟩)
    · exact Or.inr ⟨f,hf,Or.inl ⟨h₁,rfl⟩⟩
    · have := h g hg (by simp [h₂]); subst this
      exact absurd h₂.symm (μ.ne g hg)
    · have := h g hg (by simp [h₂]); subst this
      exact Or.inl h₁
  · rintro (h₁ | ⟨g,hg,⟨h₁,h₂⟩ | ⟨h₁,h₂⟩⟩)
    · exact Or.inr ⟨f,hf,Or.inr ⟨h₁,rfl⟩⟩
    · have := h g hg (by simp [h₂]); subst this
      exact Or.inl h₁
    · have := h g hg (by simp [h₂]); subst this
      exact absurd h₂ (μ.ne g hg)

lemma not_mate_i : ¬μ.Mate μ.i := by
  rintro (h | ⟨f,hf,⟨_,h⟩ | ⟨_,h⟩⟩)
  · exact μ.hik h
  · exact (μ.away f hf).2.1 h
  · exact (μ.away f hf).1.1 h

lemma not_mate_j : ¬μ.Mate μ.j := by
  rintro (h | ⟨f,hf,⟨_,h⟩ | ⟨_,h⟩⟩)
  · exact μ.hjk h
  · exact (μ.away f hf).2.2 h
  · exact (μ.away f hf).1.2 h

lemma mate_k : μ.Mate μ.k := Or.inl rfl

end Matching

section Profiles
variable {ι : Type} [Fintype ι]

/-- A coefficient vector as an element of a Euclidean space. -/
def prof (m c : ι → ℝ) : EuclideanSpace ℝ ι := WithLp.toLp 2 fun a => √(m a) * c a

lemma prof_inner {m : ι → ℝ} (hm : ∀ i, 0 < m i) (c e : ι → ℝ) :
    ⟪prof m c, prof m e⟫ = ∑ a, m a * c a * e a := by
  simp only [prof, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := Real.mul_self_sqrt (hm a).le
  linear_combination (c a * e a) * this

open Classical in
/-- Coefficients of the relative position of a pair. -/
def pairCoef (m : ι → ℝ) (a b : ι) (x : ι) : ℝ :=
  √(m a * m b / (m a + m b)) * ((if x = b then 1 / m b else 0) - (if x = a then 1 / m a else 0))

lemma sum_pairCoef {m : ι → ℝ} (hm : ∀ i, 0 < m i) {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a b : ι) (q : ι → V) :
    ∑ x, (m x * pairCoef m a b x) • q x = √(m a * m b / (m a + m b)) • (q b - q a) := by
  classical
  have h (x : ι) : (m x * pairCoef m a b x) • q x = √(m a * m b / (m a + m b)) •
      ((if x = b then q x else 0) - (if x = a then q x else 0)) := by
    have hx := (hm x).ne'
    unfold pairCoef
    split_ifs with h₁ h₂ h₂ <;> subst_vars <;> simp <;> field_simp
  simp only [h, ← Finset.smul_sum, Finset.sum_sub_distrib]
  simp

lemma pairCoef_inner {m : ι → ℝ} (hm : ∀ i, 0 < m i) (a b : ι) (c : ι → ℝ) :
    ⟪prof m (pairCoef m a b), prof m c⟫ = √(m a * m b / (m a + m b)) * (c b - c a) := by
  rw [prof_inner hm]
  simpa using sum_pairCoef hm a b c

lemma pairCoef_norm {m : ι → ℝ} (hm : ∀ i, 0 < m i) {a b : ι} (h : a ≠ b) :
    ‖prof m (pairCoef m a b)‖ = 1 := by
  have ha := hm a
  have hb := hm b
  have h₁ : ‖prof m (pairCoef m a b)‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, pairCoef_inner hm]
    simp only [pairCoef, h, h.symm, ite_true, ite_false, sub_zero, zero_sub]
    have := Real.mul_self_sqrt (show 0 ≤ m a * m b / (m a + m b) by positivity)
    have he : m a * m b / (m a + m b) * (1/m b + 1/m a) = 1 := by field_simp
    linear_combination (1/m b + 1/m a) * this + he
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h₁

end Profiles

namespace Matching
variable {ι : Type} [Fintype ι] (μ : Matching ι) (m : ι → ℝ)

open Classical in
/-- Total mass of the group of `k`. -/
def mateMass : ℝ := ∑ a, if μ.Mate a then m a else 0

lemma mateMass_pos {m : ι → ℝ} (hm : ∀ i, 0 < m i) : 0 < μ.mateMass m := by
  classical
  refine Finset.sum_pos' (fun a _ => ?_) ⟨μ.k, Finset.mem_univ _, by simp [μ.mate_k, hm]⟩
  split_ifs <;> [exact (hm a).le; exact le_rfl]

open Classical in
/-- Coefficients of the difference of the two group centers. -/
def gapCoef (a : ι) : ℝ :=
  (if μ.Mate a then 1 / μ.mateMass m else 0) -
    (if a = μ.i ∨ a = μ.j then 1 / (m μ.i + m μ.j) else 0)

/-- The square of its norm. -/
def gapWeight : ℝ := 1 / μ.mateMass m + 1 / (m μ.i + m μ.j)

open Classical in
/-- The center of the group of `k`. -/
def mateCenter {V : Type*} [AddCommGroup V] [Module ℝ V] (q : ι → V) : V :=
  (1 / μ.mateMass m) • ∑ a, if μ.Mate a then m a • q a else 0

lemma sum_gapCoef {V : Type*} [AddCommGroup V] [Module ℝ V] (q : ι → V) :
    ∑ a, (m a * μ.gapCoef m a) • q a =
      μ.mateCenter m q - (1 / (m μ.i + m μ.j)) • (m μ.i • q μ.i + m μ.j • q μ.j) := by
  classical
  have h (a : ι) : (m a * μ.gapCoef m a) • q a =
      (1 / μ.mateMass m) • (if μ.Mate a then m a • q a else 0) - (1 / (m μ.i + m μ.j)) •
        ((if a = μ.i then m a • q a else 0) + (if a = μ.j then m a • q a else 0)) := by
    unfold gapCoef
    have := μ.hij
    split_ifs <;> simp_all [smul_smul] <;> module
  simp only [h, Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_add_distrib]
  simp [mateCenter]

lemma gap_norm_sq {m : ι → ℝ} (hm : ∀ i, 0 < m i) :
    ‖prof m (μ.gapCoef m)‖^2 = μ.gapWeight m := by
  classical
  have hM := (μ.mateMass_pos hm).ne'
  have hp : m μ.i + m μ.j ≠ 0 := (add_pos (hm _) (hm _)).ne'
  rw [← real_inner_self_eq_norm_sq, prof_inner hm]
  have h := μ.sum_gapCoef m (fun a => μ.gapCoef m a)
  simp only [smul_eq_mul] at h
  rw [h]
  have h₁ : μ.mateCenter m (fun a => μ.gapCoef m a) = 1 / μ.mateMass m := by
    have : (∑ a, if μ.Mate a then m a • μ.gapCoef m a else 0) =
        ∑ a, (if μ.Mate a then m a else 0) * (1 / μ.mateMass m) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs with ha
      · have : ¬(a = μ.i ∨ a = μ.j) := by
          rintro (rfl | rfl)
          exacts [μ.not_mate_i ha, μ.not_mate_j ha]
        simp [gapCoef, ha, this]
      · simp
    rw [mateCenter, this, ← Finset.sum_mul, ← mateMass, smul_eq_mul]
    field_simp
  rw [h₁]
  simp only [gapCoef, μ.not_mate_i, μ.not_mate_j, ite_false, true_or, or_true, ite_true, gapWeight]
  field_simp
  ring

lemma gapCoef_pair {f : ι × ι} (hf : f ∈ μ.F) : μ.gapCoef m f.1 = μ.gapCoef m f.2 := by
  classical
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := μ.away f hf
  simp [gapCoef, μ.mate_pair hf, h₁, h₂, h₃, h₄]

lemma gapCoef_dist : μ.gapCoef m μ.i = μ.gapCoef m μ.j := by
  simp [gapCoef, μ.not_mate_i, μ.not_mate_j]

lemma gap_center {m : ι → ℝ} (hm : ∀ i, 0 < m i) : ∑ a, m a * μ.gapCoef m a = 0 := by
  classical
  have h := μ.sum_gapCoef m (fun _ => (1:ℝ))
  simp only [smul_eq_mul, mul_one] at h
  rw [h, mateCenter]
  have hM := (μ.mateMass_pos hm).ne'
  have hp : m μ.i + m μ.j ≠ 0 := (add_pos (hm _) (hm _)).ne'
  simp only [smul_eq_mul, mul_one]
  rw [← mateMass]
  field_simp
  simp

end Matching

end NBody
