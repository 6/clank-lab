import NBody.Tight

/-!
# Bounds for the single coordinates of a guarded state
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace NBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology ENNReal

variable [Setting]

variable {ι : Type} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i} {A Q M L E v : ℝ} {q u : Config ι}

/-- One bound for all combinations of the masses which occur. -/
structure MassBound (m : ι → ℝ) (Q : ℝ) : Prop where
  one : 1 ≤ Q
  mass : ∀ a, m a ≤ Q
  inv : ∀ a, 1 / m a ≤ Q
  mul : ∀ a b, m a * m b ≤ Q
  root : ∀ a b, √(m a * m b / (m a + m b)) ≤ Q
  rootInv : ∀ a b, 1 / √(m a * m b / (m a + m b)) ≤ Q

lemma exists_massBound (m : ι → ℝ) : ∃ Q, MassBound m Q := by
  have h1 (f : ι → ℝ) : ∀ᶠ Q : ℝ in atTop, ∀ a, f a ≤ Q :=
    eventually_all.mpr fun a => eventually_ge_atTop _
  have h2 (f : ι → ι → ℝ) : ∀ᶠ Q : ℝ in atTop, ∀ a b, f a b ≤ Q :=
    eventually_all.mpr fun a => h1 _
  obtain ⟨Q,h₁,h₂,h₃,h₄,h₅,h₆⟩ := ((eventually_ge_atTop (1:ℝ)).and ((h1 m).and
    ((h1 fun a => 1 / m a).and ((h2 fun a b => m a * m b).and
      ((h2 fun a b => √(m a * m b / (m a + m b))).and
        (h2 fun a b => 1 / √(m a * m b / (m a + m b)))))))).exists
  exact ⟨Q,h₁,h₂,h₃,h₄,h₅,h₆⟩

/-- The states which occur before a stopping time. -/
structure Seen (hm : ∀ i, 0 < m i) (A M L v : ℝ) (q u : Config ι) : Prop where
  one : 1 ≤ v
  safe : Safe hm A v q u
  energy : |totalEnergy m q u| ≤ M
  angular : ∀ a b : Space, ‖a‖ = 1 → ‖b‖ = 1 → |totalSpin m q u a b| ≤ M
  center : ‖moment m q‖ ≤ M
  momentum : ‖moment m u‖ ≤ M
  size : ‖q‖ ≤ L * v

namespace Matching
variable (μ : Matching ι)

lemma comp_pair (hm : ∀ i, 0 < m i) (q : Config ι) (f : μ.F) :
    μ.comp hm q (.inl (.inl f)) =
      √(m f.1.1 * m f.1.2 / (m f.1.1 + m f.1.2)) • (q f.1.2 - q f.1.1) := by
  have h := μ.comp_place hm q (.inl (.inl f))
  exact h.trans (sum_pairCoef hm _ _ _)

lemma comp_dist (hm : ∀ i, 0 < m i) (q : Config ι) :
    μ.comp hm q (.inr (.inr ())) =
      √(m μ.i * m μ.j / (m μ.i + m μ.j)) • (q μ.j - q μ.i) :=
  (μ.comp_place hm q (.inr (.inr ()))).trans (sum_pairCoef hm _ _ _)

lemma comp_center (hm : ∀ i, 0 < m i) (q : Config ι) :
    μ.comp hm q (.inl (.inr ())) = (1 / √(∑ a, m a)) • moment m q := by
  refine (μ.comp_place hm q (.inl (.inr ()))).trans ?_
  simp only [coef, moment, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun a _ => by rw [mul_comm]

lemma comp_gap (hm : ∀ i, 0 < m i) (q : Config ι) :
    μ.comp hm q (.inr (.inl (Fin.last _))) = (1 / √(μ.gapWeight m)) •
      (μ.mateCenter m q - (massesAt hm μ.i μ.j).center (q μ.i) (q μ.j)) := by
  refine (μ.comp_place hm q (.inr (.inl ()))).trans ?_
  have h : ∑ a, (m a * μ.coef m (.inr (.inl ())) a) • q a =
      (1 / √(μ.gapWeight m)) • ∑ a, (m a * μ.gapCoef m a) • q a := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [coef, smul_smul]
    congr 1
    ring
  rw [h, μ.sum_gapCoef m]
  congr 2
  have h₁ := (add_pos (hm μ.i) (hm μ.j)).ne'
  simp only [PairMass.center, PairMass.l, PairMass.total, massesAt]
  have h₂ : m μ.i / (m μ.i + m μ.j) = 1 - m μ.j / (m μ.i + m μ.j) := by field_simp; ring
  simp only [smul_add, smul_smul, one_div_mul_eq_div, h₂]
  module

end Matching

lemma root_sq (hm : ∀ i, 0 < m i) (a b : ι) :
    √(m a * m b / (m a + m b))^2 = m a * m b / (m a + m b) :=
  Real.sq_sqrt (div_pos (mul_pos (hm a) (hm b)) (add_pos (hm a) (hm b))).le

lemma root_pos (hm : ∀ i, 0 < m i) (a b : ι) : 0 < √(m a * m b / (m a + m b)) :=
  Real.sqrt_pos.mpr (div_pos (mul_pos (hm a) (hm b)) (add_pos (hm a) (hm b)))

/-- The binding energy in the coordinates of the chart. -/
lemma binding_comp (hm : ∀ i, 0 < m i) (q u : Config ι) (a b : ι) :
    ‖√(m a * m b / (m a + m b)) • (u b - u a)‖^2 / 2 + m a * m b * newton (q b - q a) =
      binding hm q u a b := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, root_sq hm]
  simp only [binding, PairMass.energy, PairMass.μ, PairMass.total, massesAt]
  ring

/-- The common energy bound, in units of `v²`. -/
def energyCap (N : ℕ) (Q M : ℝ) : ℝ := M + (N:ℝ)^2 * Q + (N + 1)

/-- All binding energies of the matching are nearly nonnegative, so each is at most `O(v²)`, and
so are the squares of the outer velocities. -/
lemma Seen.shares (h : Seen hm A M L v q u) (hQ : MassBound m Q) (hA : 1 ≤ A) (hM : 0 ≤ M)
    {μ : Matching ι} (hμ : μ.Covers A v q) :
    (∀ f ∈ μ.F, binding hm q u f.1 f.2 ≤ energyCap (Fintype.card ι) Q M * v^2) ∧
    binding hm q u μ.i μ.j ≤ energyCap (Fintype.card ι) Q M * v^2 ∧
    ∀ r, ‖μ.comp hm u (.inr (.inl r))‖^2 ≤ 2 * energyCap (Fintype.card ι) Q M * v^2 := by
  have hv : 0 < v := by linarith [h.one]
  have hv1 : 1 ≤ v^2 := one_le_pow₀ h.one
  have hQ0 : 0 ≤ Q := by linarith [hQ.one]
  have hp := hμ.potential hm hA hv hQ.mul hQ0
  have hk : 2 * kinetic m u = ∑ s, ‖μ.comp hm u s‖^2 := by
    rw [μ.comp_norm hm, kinetic, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
    PUnit.default_eq_unit] at hk
  have hpairs : ∑ f : μ.F, ‖μ.comp hm u (.inl (.inl f))‖^2 / 2 +
      ∑ f ∈ μ.F, m f.1 * m f.2 * newton (q f.2 - q f.1) = ∑ f ∈ μ.F, binding hm q u f.1 f.2 := by
    rw [← Finset.sum_coe_sort μ.F, ← Finset.sum_coe_sort μ.F, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun f _ => by rw [μ.comp_pair hm, binding_comp hm]
  rw [← Finset.sum_div] at hpairs
  have hdist := binding_comp hm q u μ.i μ.j
  rw [← μ.comp_dist hm] at hdist
  have he := (abs_le.mp h.energy).2
  have htot : ∑ f ∈ μ.F, binding hm q u f.1 f.2 + binding hm q u μ.i μ.j +
      (∑ r, ‖μ.comp hm u (.inr (.inl r))‖^2) / 2 ≤ (M + (Fintype.card ι : ℝ)^2 * Q) * v^2 := by
    have h₀ := sq_nonneg ‖μ.comp hm u (.inl (.inr ()))‖
    have h₁ : M ≤ M * v^2 := le_mul_of_one_le_right hM hv1
    have h₂ : 0 ≤ (Fintype.card ι : ℝ)^2 * (Q * v^2) := by positivity
    unfold totalEnergy at he
    linarith
  have hlow : ∀ f ∈ μ.F, 0 ≤ binding hm q u f.1 f.2 + v^2 := fun f hf => by
    linarith [h.safe.lower (μ.ne f hf)]
  have hld := h.safe.lower μ.hij
  have hcard : (μ.F.card : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast (show μ.F.card ≤ Fintype.card ι by have := μ.card_le hm; omega)
  have hsum : ∑ f ∈ μ.F, (binding hm q u f.1 f.2 + v^2) =
      ∑ f ∈ μ.F, binding hm q u f.1 f.2 + μ.F.card * v^2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hcv := mul_le_mul_of_nonneg_right hcard (sq_nonneg v)
  have hsn := Finset.sum_nonneg hlow
  have hon : ∀ r ∈ Finset.univ, 0 ≤ ‖μ.comp hm u (.inr (.inl r))‖^2 := fun r _ => sq_nonneg _
  have hos := Finset.sum_nonneg hon
  unfold energyCap
  refine ⟨fun f hf => ?_, ?_, fun r => ?_⟩
  · have := Finset.single_le_sum hlow hf
    linarith
  · linarith
  · have := Finset.single_le_sum hon (Finset.mem_univ r)
    linarith

/-- A bound for the binding energy bounds the relative speed by the distance. -/
lemma pair_speed_bound (hm : ∀ i, 0 < m i) (hQ : MassBound m Q) {W : ℝ} (hW : 0 ≤ W) (hE : 0 < E)
    (hv : 0 < v) {a b : ι} (hne : q b ≠ q a) (hr : ‖q b - q a‖ ≤ E * len v)
    (hb : binding hm q u a b ≤ W * v^2) :
    ‖√(m a * m b / (m a + m b)) • (u b - u a)‖ ≤ √((2 * W * E^α + 2*Q) * Q^α) *
      ‖√(m a * m b / (m a + m b)) • (q b - q a)‖ ^ (-(α/2)) := by
  have hQ0 : 0 < Q := by linarith [hQ.one]
  have hs := root_pos hm a b
  have hr0 : 0 < ‖q b - q a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hα := α_pos
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_mul_natCast (norm_nonneg _),
    show -(α/2) * ((2:ℕ):ℝ) = -α by push_cast; ring]
  have h₁ : v^2 ≤ E^α * ‖q b - q a‖ ^ (-α) := by
    have h := Real.rpow_le_rpow_of_nonpos hr0 hr (neg_nonpos.mpr hα.le)
    rw [mul_len_rpow hv hE.le] at h
    have h' := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hE.le α)
    rwa [← mul_assoc, ← Real.rpow_add hE, add_neg_cancel, Real.rpow_zero, one_mul] at h'
  have h₂ : ‖q b - q a‖ ^ (-α) ≤ Q^α * ‖√(m a * m b / (m a + m b)) • (q b - q a)‖ ^ (-α) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, Real.mul_rpow hs.le hr0.le, ← mul_assoc]
    refine le_mul_of_one_le_left (Real.rpow_nonneg hr0.le _) ?_
    have h := Real.rpow_le_rpow_of_nonpos hs (hQ.root a b) (neg_nonpos.mpr hα.le)
    have h' := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hQ0.le α)
    rwa [← Real.rpow_add hQ0, add_neg_cancel, Real.rpow_zero] at h'
  have h₃ := binding_comp hm q u a b
  have h₄ : m a * m b * ‖q b - q a‖ ^ (-α) ≤ Q * ‖q b - q a‖ ^ (-α) :=
    mul_le_mul_of_nonneg_right (hQ.mul a b) (Real.rpow_nonneg hr0.le _)
  simp only [newton, mul_neg] at h₃
  have h₅ := mul_le_mul_of_nonneg_left h₁ hW
  calc
    _ ≤ (2 * W * E^α + 2*Q) * ‖q b - q a‖ ^ (-α) := by linarith
    _ ≤ (2 * W * E^α + 2*Q) * (Q^α * ‖√(m a * m b / (m a + m b)) • (q b - q a)‖ ^ (-α)) := by
      gcongr
    _ = _ := by ring

namespace Matching
variable (μ : Matching ι)

/-- Averages over the group of `k` stay as close to `k` as its members. -/
lemma mateCenter_near (hm : ∀ i, 0 < m i) (x : Config ι) {R : ℝ}
    (h : ∀ a, μ.Mate a → ‖x a - x μ.k‖ ≤ R) : ‖μ.mateCenter m x - x μ.k‖ ≤ R := by
  classical
  have hM := μ.mateMass_pos hm
  have he : μ.mateCenter m x - x μ.k =
      (1 / μ.mateMass m) • ∑ a, if μ.Mate a then m a • (x a - x μ.k) else 0 := by
    have h₁ : (∑ a, if μ.Mate a then m a • (x a - x μ.k) else 0) =
        (∑ a, if μ.Mate a then m a • x a else 0) - μ.mateMass m • x μ.k := by
      rw [mateMass, Finset.sum_smul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> module
    rw [h₁, smul_sub, smul_smul, one_div_mul_cancel hM.ne', one_smul, mateCenter]
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), one_div_mul_eq_div,
    div_le_iff₀ hM, mateMass, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  split_ifs with ha
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hm a), mul_comm]
    exact mul_le_mul_of_nonneg_right (h a ha) (hm a).le
  · simp

lemma gapWeight_le (hm : ∀ i, 0 < m i) (hQ : MassBound m Q) : μ.gapWeight m ≤ 2 * Q := by
  classical
  have h₁ : m μ.k ≤ μ.mateMass m := by
    have h := Finset.single_le_sum (f := fun a => if μ.Mate a then m a else 0) (fun a _ => by
      show 0 ≤ if μ.Mate a then m a else 0
      split_ifs <;> [exact (hm a).le; exact le_rfl]) (Finset.mem_univ μ.k)
    simpa [μ.mate_k, mateMass] using h
  have h₂ := one_div_le_one_div_of_le (hm _) h₁
  have h₃ := one_div_le_one_div_of_le (hm _) (show m μ.i ≤ m μ.i + m μ.j by linarith [hm μ.j])
  unfold gapWeight
  linarith [hQ.inv μ.k, hQ.inv μ.i]

lemma gapWeight_ge (hm : ∀ i, 0 < m i) (hQ : MassBound m Q) : 1 / (2 * Q) ≤ μ.gapWeight m := by
  have h₁ := μ.mateMass_pos hm
  have h₂ := one_div_le_one_div_of_le (add_pos (hm μ.i) (hm μ.j))
    (show m μ.i + m μ.j ≤ 2 * Q by linarith [hQ.mass μ.i, hQ.mass μ.j])
  have h₃ : 0 < 1 / μ.mateMass m := by positivity
  unfold gapWeight
  linarith

end Matching

lemma one_add_sum_le {κ : Type*} (s : Finset κ) (x : κ → ℝ) (hx : ∀ a, 0 ≤ x a) :
    1 + ∑ a ∈ s, x a ≤ ∏ a ∈ s, (1 + x a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have := Finset.sum_nonneg (s := s) fun b _ => hx b
    nlinarith [hx a]

end NBody
