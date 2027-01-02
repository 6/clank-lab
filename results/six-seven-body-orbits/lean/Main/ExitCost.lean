import Main.VisitGain

noncomputable section
namespace SixSeven
open Set NBody MeasureTheory
open scoped ENNReal

lemma cut_pos {v : ℝ} (hv : 0 < v) : 0 < speedCut v := Real.rpow_pos_of_pos hv _

lemma inverse_s (n : ℕ) {v : ℝ} (hv : 1 ≤ v) : (s n v)⁻¹ ≤ speedCut v ^ 2 := by
  unfold s speedCut
  rw [Real.rpow_neg (by linarith : 0 ≤ v), inv_inv,
    ← Real.rpow_mul_natCast (by linarith : 0 ≤ v)]
  apply Real.rpow_le_rpow_of_exponent_le hv
  norm_num
  linarith [a_upper n]

lemma slow_bound {v D K : ℝ} {n : ℕ} (hv : 0 < v)
    (h : s n v ≤ K * speedCut v * D) :
    speedCut v ^ 2 / v^2 ≤ K * (D * slow n v) := by
  have hs := s_pos n hv
  have he : v ^ (1.20 : ℝ) = speedCut v ^ 3 := by
    rw [speedCut, ← Real.rpow_mul_natCast hv.le]
    norm_num
  unfold slow
  rw [he]
  calc
    _ = s n v * (speedCut v ^ 2 / (s n v * v^2)) := by field_simp
    _ ≤ K * speedCut v * D * (speedCut v ^ 2 / (s n v * v^2)) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

theorem exit_coeff [Setting] {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {c : ℝ} (hc : 0 < c) :
    ∃ A : ℝ, 0 < A ∧ ∀ v : ℝ, 1 ≤ v → ∀ w : Triple n, ∀ u : Config (Fin n),
      exitCost hm v c w u ≤ A * ((max (speedCut v) ‖w.p hm u‖)^2/v^2) := by
  obtain ⟨K,hK⟩ := (Set.finite_range (fun t : Triple n => 1/(2*(t.my hm).μ))).bddAbove
  refine ⟨2*(∑ l, m l)^2/c + (|K|+1),by positivity,fun v hv w u => ?_⟩
  have hp := cut_pos (show 0 < v by linarith)
  have hb : 1/(2*(w.my hm).μ) ≤ |K|+1 :=
    (hK (mem_range_self w)).trans (by linarith [le_abs_self K])
  let p := max (speedCut v) ‖w.p hm u‖
  have h₁ : (s n v)⁻¹ ≤ p^2 := (inverse_s n hv).trans
    (pow_le_pow_left₀ hp.le (le_max_left _ _) _)
  have h₂ : ‖w.p hm u‖^2 ≤ p^2 := pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
  rw [← mul_div_assoc, add_mul, exitCost]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine add_le_add (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₁ (by positivity)))
    (le_trans (le_of_eq ?_) (mul_le_mul hb h₂ (sq_nonneg _) (by positivity)))
  · simp only [div_eq_mul_inv, mul_inv]; ring
  · simp only [div_eq_mul_inv, mul_inv]; ring

end SixSeven
