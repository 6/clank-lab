import Flight.Deflection

/-! # Uniform bounds for regular, slow and nearby edges -/

noncomputable section
namespace SixSeven.Flight
open NBody Set MeasureTheory
open scoped RealInnerProductSpace

variable [Setting] {X Z U : ℝ → Space} {L V : Space} {b J A R T K : ℝ}

structure EdgeBudget (X : ℝ → Space) (b J R K : ℝ) : Prop where
  floor : J ≤ R * ‖X b‖
  budget : (∫ t in (0:ℝ)..b, 1 / ‖X t‖^2) ≤ K / J

lemma turn_budget (hb : b ∈ Icc 0 T) (hx : ContinuousOn X (Icc 0 b))
    (hj : 0 < area L V) (hv : max 1 ‖V‖ ≤ R)
    (hk : 2*(turnFactor^2+4)*Real.pi ≤ K) (ht : T*turnFactor^2 ≤ K)
    (hz : ∀ t ∈ Icc 0 b, HasDerivAt Z (U t) t)
    (hu : ∀ t ∈ Icc 0 b, 2 * ‖U t - V‖ ≤ max 1 ‖V‖)
    (hslow : ‖V‖ < 1 → 1 ≤ area L V)
    (he : ∀ t ∈ Icc 0 b, turnFactor * ‖V‖ * ‖Z t - X t‖ ≤ area L V)
    (hm : ∀ t ∈ Icc 0 b, ∀ i j, 2 * Setting.d *
      |minor (X t) (U t) i j - minor L V i j| ≤ area L V) :
    EdgeBudget X b (area L V) (turnFactor * R) K := by
  have hf (t) (ht : t ∈ Icc 0 b) := turn_floor hj (hu t ht) (le_max_right _ _) (hm t ht)
  have ha := turn_pos
  refine ⟨(hf b (right_mem_Icc.mpr hb.1)).trans (by gcongr),?_⟩
  rcases le_or_gt 1 ‖V‖ with h|h
  · simp only [max_eq_right h] at hu hf
    exact (corrected_budget hb.1 hx hj ha hz hu he hf).trans (by gcongr)
  simp only [max_eq_left h.le,mul_one] at hf
  refine (constant_budget hb.1 hx (div_pos hj ha) fun t ht =>
    (div_le_iff₀' ha).mpr (hf t ht)).trans ?_
  have hK := (mul_nonneg (hb.1.trans hb.2) (sq_nonneg turnFactor)).trans ht
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hb.2 (sq_nonneg turnFactor),
    mul_le_mul_of_nonneg_left (hslow h) hK]

lemma distant_budget (hb : b ∈ Icc 0 T) (hx : ContinuousOn X (Icc 0 b))
    (hj : 0 < J) (hr : 1 ≤ R) (hd : J ≤ R)
    (hK : 4*T ≤ K) (hA : 2 ≤ A)
    (hl : R ≤ ‖L‖) (he : ∀ t ∈ Icc 0 b, 2 * ‖X t - L‖ ≤ R) :
    EdgeBudget X b J A K := by
  have hp : 0 < R := zero_lt_one.trans_le hr
  have hf (t) (ht : t ∈ Icc 0 b) : R/2 ≤ ‖X t‖ := by
    have h := norm_sub_norm_le L (X t)
    rw [norm_sub_rev] at h
    linarith [he t ht]
  refine ⟨?_, (constant_budget hb.1 hx (half_pos hp) hf).trans ?_⟩
  · nlinarith [hf b (right_mem_Icc.mpr hb.1),norm_nonneg (X b)]
  have hK' : 0 ≤ K := by linarith [hb.1,hb.2]
  field_simp
  linarith [(mul_le_mul_of_nonneg_right (by linarith [hb.2] : 4*b ≤ K) hj.le).trans
    (mul_le_mul_of_nonneg_left (by nlinarith : J ≤ R^2) hK')]

lemma nearby_line (hL : ‖L‖ ≤ 2) (hj : 0 < area L V)
    (ht : 0 ≤ b) (hc : 10*R ≤ area L V) (hd : 10*‖V‖*A ≤ area L V)
    (he : ‖L + b • V - X b‖ ≤ b*R + A) : ‖L + b • V‖ ≤ 2 * ‖X b‖ := by
  have hv : 0 < ‖V‖ := pos_of_mul_pos_right (hj.trans_le (area_le L V)) (norm_nonneg _)
  have hm := line_min L V b
  have hl : b * ‖V‖ ≤ ‖L + b • V‖ + 2 := by
    have h' := norm_sub_norm_le (b • V) (-L)
    rw [norm_neg,sub_neg_eq_add,add_comm (b • V),norm_smul,Real.norm_eq_abs,abs_of_nonneg ht] at h'
    linarith
  have h₁ := mul_le_mul_of_nonneg_left hc ht
  have h₂ := mul_le_mul_of_nonneg_right hl hj.le
  have h₃ := mul_le_mul_of_nonneg_right ((area_le L V).trans
    (mul_le_mul_of_nonneg_right hL hv.le)) (norm_nonneg (L+b • V))
  apply le_of_mul_le_mul_left _ hv
  nlinarith [mul_le_mul_of_nonneg_left h₁ hv.le,
    mul_le_mul_of_nonneg_left ((norm_sub_norm_le (L+b • V) (X b)).trans he) hv.le]

end SixSeven.Flight
