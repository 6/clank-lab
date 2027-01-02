import Flight.Impulse

/-! # Edge impulse via the angle of a scalar projection

The curve whose speed is projected can differ from the physical path. This
lets the same inequality cover both free lines and corrected velocities. -/

noncomputable section
namespace SixSeven.Flight
open NBody Set MeasureTheory
open scoped RealInnerProductSpace
variable [Setting] {a b J C : ℝ} {X : ℝ → Space} {d D : ℝ → ℝ}

theorem angle_budget (hab : a ≤ b) (hJ : 0 < J) (hC : 0 < C)
    (hx : ContinuousOn X (Icc a b)) (hd : ∀ t ∈ Icc a b, HasDerivAt d (D t) t)
    (h : ∀ t ∈ Icc a b, J^2 + (d t)^2 ≤ C * D t * ‖X t‖^2) :
    (∫ t in a..b, 1 / ‖X t‖^2) ≤ C * Real.pi / J := by
  let g := fun t => C * Real.arctan (d t / J) / J
  let G := fun t => C * (1 / (1 + (d t/J)^2) * (D t/J)) / J
  have hg (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt g (G t) t :=
    ((((hd t ht).div_const J).arctan).const_mul C).div_const J
  have hn (t : ℝ) (ht : t ∈ Icc a b) : 0 < ‖X t‖ := by
    by_contra! hn
    have hh := h t ht
    rw [le_antisymm hn (norm_nonneg _)] at hh
    nlinarith [sq_nonneg (d t)]
  have hc : ContinuousOn (fun t => 1 / ‖X t‖^2) (Icc a b) :=
    continuousOn_const.div (hx.norm.pow 2) fun t ht => pow_ne_zero _ (hn t ht).ne'
  refine (intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (g := g) (g' := G)
    hab (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hg t (Ioo_subset_Icc_self ht)).hasDerivWithinAt)
    (hc.integrableOn_Icc) ?_).trans ?_
  · intro t ht
    have he : G t = C * D t / (J^2 + (d t)^2) := by
      unfold G
      field_simp
    rw [he,div_le_div_iff₀ (by have := hn t (Ioo_subset_Icc_self ht); positivity)
      (by positivity),one_mul]
    exact h t (Ioo_subset_Icc_self ht)
  · unfold g
    rw [← sub_div,← mul_sub]
    gcongr
    linarith [Real.arctan_lt_pi_div_two (d b/J), Real.neg_pi_div_two_lt_arctan (d a/J)]

def area (L V : Space) : ℝ := Real.sqrt ((‖L‖ * ‖V‖)^2 - ⟪L,V⟫^2)

lemma area_sq (L V : Space) : area L V ^ 2 = (‖L‖ * ‖V‖)^2 - ⟪L,V⟫^2 := by
  apply Real.sq_sqrt
  apply sub_nonneg.mpr
  rw [←sq_abs ⟪L,V⟫]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm L V) _

lemma line_sq (L V : Space) (t : ℝ) :
    area L V ^ 2 + (⟪L,V⟫ + t*‖V‖^2)^2 = ‖V‖^2 * ‖L + t • V‖^2 := by
  rw [area_sq,norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    mul_pow |t|, sq_abs]
  ring

lemma line_min (L V : Space) (t : ℝ) :
    area L V ≤ ‖V‖ * ‖L + t • V‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,← line_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem line_budget {L V : Space} (hab : a ≤ b) (hJ : 0 < area L V)
    (hC : 0 < C) (hx : ContinuousOn X (Icc a b))
    (hc : ∀ t ∈ Icc a b, ‖L + t • V‖ ≤ C * ‖X t‖) :
    (∫ t in a..b, 1 / ‖X t‖^2) ≤ C^2 * Real.pi / area L V := by
  apply angle_budget (d := fun t => ⟪L,V⟫ + t*‖V‖^2) (D := fun _ => ‖V‖^2)
    hab hJ (sq_pos_of_pos hC) hx
  · intro t _
    simpa using ((hasDerivAt_id' t).mul_const (‖V‖^2)).const_add ⟪L,V⟫
  intro t ht
  rw [line_sq, mul_comm (C^2), mul_assoc, ← mul_pow C]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hc t ht) _) (sq_nonneg _)

theorem line_perturb {L V : Space} (hab : a ≤ b) (hJ : 0 < area L V)
    (hx : ContinuousOn X (Icc a b))
    (he : ∀ t ∈ Icc a b, 2 * ‖V‖ * ‖L + t • V - X t‖ ≤ area L V) :
    (∀ t ∈ Icc a b, area L V ≤ 2 * ‖V‖ * ‖X t‖) ∧
    (∫ t in a..b, 1 / ‖X t‖^2) ≤ 4 * Real.pi / area L V := by
  have hv : 0 < ‖V‖ := by
    by_contra! h
    nlinarith [line_min L V a, mul_nonpos_of_nonpos_of_nonneg h (norm_nonneg (L + a • V))]
  have hc (t : ℝ) (ht : t ∈ Icc a b) : ‖L + t • V‖ ≤ 2 * ‖X t‖ := by
    apply le_of_mul_le_mul_left _ hv
    nlinarith [he t ht,line_min L V t,
      mul_le_mul_of_nonneg_left (norm_sub_norm_le (L+t • V) (X t)) hv.le]
  refine ⟨fun t ht => (line_min L V t).trans ?_,?_⟩
  · rw [mul_comm 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc t ht) hv.le
  · simpa only [show (2:ℝ)^2 = 4 by norm_num] using line_budget hab hJ (by norm_num) hx hc

end SixSeven.Flight
