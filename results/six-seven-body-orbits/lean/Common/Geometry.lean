import Common.Jacobi

noncomputable section
namespace SixSeven.Triple
open NBody
variable {n : ℕ} (t : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) [Setting]

def upper := 1 / Real.sqrt (t.mx hm).μ + 1 / Real.sqrt (t.my hm).μ
def lower := Real.sqrt ((t.mx hm).μ + 4*(t.my hm).μ)

lemma S_nonneg (q : Config (Fin n)) : 0 ≤ t.S hm q := Real.sqrt_nonneg _

lemma lower_pos : 0 < t.lower hm :=
  Real.sqrt_pos.mpr (add_pos (t.mx hm).μ_pos (mul_pos (by norm_num) (t.my hm).μ_pos))

lemma xy_le (q : Config (Fin n)) :
    ‖t.x q‖ + ‖t.y hm q‖ ≤ t.upper hm * t.S hm q := by
  have he := t.S_sq hm q
  rw [Ssq] at he
  have hp := t.S_nonneg hm q
  have hx := (t.mx hm).μ_pos
  have hy := (t.my hm).μ_pos
  unfold upper
  rw [add_mul, one_div, one_div, inv_mul_eq_div, inv_mul_eq_div]
  apply add_le_add
  · rw [le_div_iff₀ (Real.sqrt_pos.mpr hx)]
    apply le_of_sq_le_sq _ hp
    rw [mul_pow,Real.sq_sqrt hx.le]
    linarith [mul_nonneg hy.le (sq_nonneg ‖t.y hm q‖)]
  · rw [le_div_iff₀ (Real.sqrt_pos.mpr hy)]
    apply le_of_sq_le_sq _ hp
    rw [mul_pow,Real.sq_sqrt hy.le]
    linarith [mul_nonneg hx.le (sq_nonneg ‖t.x q‖)]

lemma member_le {l : Fin n} (hl : ¬ t.Outside l) (q : Config (Fin n)) :
    ‖q l - t.cm hm q‖ ≤ t.upper hm * t.S hm q := by
  have h₁ : ‖q t.i - t.g hm q‖ ≤ ‖t.x q‖ := by
    simpa [g,x,PairMass.center] using (t.mx hm).left_norm (q t.j - q t.i)
  have h₂ : ‖q t.j - t.g hm q‖ ≤ ‖t.x q‖ := by
    unfold g
    rw [PairMass.right_center]
    simpa [x] using (t.mx hm).right_norm (q t.j - q t.i)
  have h₃ : ‖t.g hm q - t.cm hm q‖ ≤ ‖t.y hm q‖ := by
    simpa [cm,y,PairMass.center] using (t.my hm).left_norm (q t.k - t.g hm q)
  have h₄ : ‖q t.k - t.cm hm q‖ ≤ ‖t.y hm q‖ := by
    unfold cm
    rw [PairMass.right_center]
    simpa [y] using (t.my hm).right_norm (q t.k - t.g hm q)
  apply le_trans _ (t.xy_le hm q)
  simp only [Outside,not_and_or,not_not] at hl
  rcases hl with rfl|rfl|rfl
  · exact (norm_sub_le_norm_sub_add_norm_sub _ (t.g hm q) _).trans (add_le_add h₁ h₃)
  · exact (norm_sub_le_norm_sub_add_norm_sub _ (t.g hm q) _).trans (add_le_add h₂ h₃)
  · exact h₄.trans (le_add_of_nonneg_left (norm_nonneg _))

lemma S_le {q : Config (Fin n)} {d : ℝ} (hx : ‖t.x q‖ ≤ d)
    (hy : ‖t.y hm q‖ ≤ 2*d) : t.S hm q ≤ t.lower hm * d := by
  have hd := (norm_nonneg _).trans hx
  apply le_of_sq_le_sq _ (mul_nonneg (t.lower_pos hm).le hd)
  rw [S_sq,Ssq,lower,mul_pow,Real.sq_sqrt (add_pos (t.mx hm).μ_pos
    (mul_pos (by norm_num) (t.my hm).μ_pos)).le]
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) (t.mx hm).μ_pos.le
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) (t.my hm).μ_pos.le
  linarith

lemma closest_separation {q : Config (Fin n)} (hc : t.Closest q) :
    t.S hm q / t.lower hm ≤ ‖q t.k - q t.i‖ ∧
    t.S hm q / t.lower hm ≤ ‖q t.k - q t.j‖ := by
  have h₁ : ‖t.g hm q - q t.i‖ ≤ ‖t.x q‖ := by
    simpa [g,x,PairMass.center] using (t.mx hm).left_norm (q t.j - q t.i)
  have h₂ : ‖t.g hm q - q t.j‖ ≤ ‖t.x q‖ := by
    unfold g
    rw [PairMass.right_center]
    simpa [x] using (t.mx hm).right_norm (q t.j - q t.i)
  rw [div_le_iff₀' (t.lower_pos hm),div_le_iff₀' (t.lower_pos hm)]
  constructor
  · apply t.S_le hm hc.1
    rw [y]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (q t.i) _).trans (by
      rw [norm_sub_rev (q t.i)]; linarith [hc.1])
  · apply t.S_le hm hc.2
    rw [y]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (q t.j) _).trans (by
      rw [norm_sub_rev (q t.j)]; linarith [hc.2])

end SixSeven.Triple
