import Edge

/-! Periodic clearance of a shifted lattice row, equation (v). -/
namespace TrianglePacking.Slit
noncomputable section

def d (u : ℝ) : ℝ := |u - round u|
def v (u : ℝ) : ℝ := √(1 - (1/2 - d u)^2) - H

theorem d_le (u : ℝ) : d u ≤ 1/2 := abs_sub_round u

theorem d_zero (u : ℝ) (hu : |u| ≤ 1/2) : d u = |u| := by
  apply le_antisymm
  · simpa [d] using round_le u 0
  unfold d
  by_cases h : round u = 0
  · simp [h]
  have hr : (1 : ℝ) ≤ |(round u : ℝ)| := by exact_mod_cast Int.one_le_abs h
  have := abs_sub_abs_le_abs_sub (round u : ℝ) u
  rw [abs_sub_comm] at this
  linarith

theorem v_period (u : ℝ) (j : ℤ) : v (u+j) = v u := by
  unfold v d
  rw [round_add_intCast]
  push_cast
  ring_nf

theorem clearance_sq (u : ℝ) : (v u+H)^2 + (1/2-d u)^2 = 1 := by
  have hd : 0 ≤ d u := abs_nonneg _
  have h := d_le u
  unfold v
  rw [sub_add_cancel, Real.sq_sqrt (by nlinarith)]
  ring

theorem v_bounds (u : ℝ) : 0 ≤ v u ∧ v u ≤ 1-H ∧ 1-H < 0.134 := by
  have hd : 0 ≤ d u := abs_nonneg _
  have h := d_le u
  have h0 : 0 ≤ v u + H := by unfold v; rw [sub_add_cancel]; exact Real.sqrt_nonneg _
  have hs := clearance_sq u
  have hh := height_sq
  have hl := height_lb
  refine ⟨?_, ?_, by linarith⟩
  · nlinarith
  · nlinarith [sq_nonneg (1/2-d u)]

@[simp] theorem v_zero : v 0 = 0 := by
  have hs := clearance_sq 0
  rw [d_zero _ (by norm_num), abs_zero] at hs
  nlinarith [height_sq, height_lb, (v_bounds 0).1]

theorem d_diff (u w : ℝ) : d u - d w ≤ |u-w| := by
  have hl : d u ≤ |u - round w| := round_le _ _
  have ht := abs_sub_le u w (round w : ℝ)
  unfold d at *
  linarith

private theorem v_diff (u w : ℝ) : (v u-v w)*√3 ≤ |u-w| := by
  have h3 : 0 < √3 := by positivity
  by_cases h : v u ≤ v w
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) h3.le) (abs_nonneg _)
  have hu : 0 ≤ d u := abs_nonneg _
  have hw : 0 ≤ d w := abs_nonneg _
  have hf : 0 ≤ 1-d u-d w := by linarith [d_le u, d_le w]
  have hd := mul_le_mul_of_nonneg_right (d_diff u w) hf
  have ht := mul_le_of_le_one_right (abs_nonneg (u-w)) (by linarith : 1-d u-d w ≤ 1)
  have he : √3 = 2*H := by unfold H; ring
  rw [he]
  nlinarith [clearance_sq u, clearance_sq w, (v_bounds w).1]

theorem v_lip (u w : ℝ) : |v u-v w| ≤ |u-w| / √3 := by
  rw [abs_le]
  constructor
  · rw [neg_le, neg_sub, le_div_iff₀ (by positivity), abs_sub_comm]
    exact v_diff w u
  · rw [le_div_iff₀ (by positivity)]
    exact v_diff u w

theorem v_le (u : ℝ) : v u ≤ |u| / √3 := by
  simpa [abs_of_nonneg (v_bounds u).1] using v_lip u 0

theorem v_continuous : Continuous v := by
  apply LipschitzWith.continuous (K := ⟨1/√3, by positivity⟩)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq]
  change |v x-v y| ≤ (1/√3)*|x-y|
  rw [one_div, inv_mul_eq_div]
  exact v_lip x y

/-- The closest approach to the row immediately below. -/
theorem nearest (u : ℝ) :
    (∀ j : ℤ, 1/2-d u ≤ |j+1/2+u|) ∧ ∃ j : ℤ, |j+1/2+u| = 1/2-d u := by
  constructor
  · intro j
    have h : 1/2 ≤ |(j : ℝ)+round u+1/2| := by
      rcases le_or_gt 0 (j+round u) with h | h
      · have : (0 : ℝ) ≤ j+(round u : ℝ) := by exact_mod_cast h
        exact le_trans (by linarith) (le_abs_self _)
      · have : (j : ℝ)+round u ≤ -1 := by exact_mod_cast (show j + round u ≤ -1 by omega)
        exact le_trans (by linarith) (neg_le_abs _)
    have ht := abs_add_le ((j : ℝ)+1/2+u) ((round u : ℝ)-u)
    rw [show (j : ℝ)+1/2+u+(round u-u) = j+(round u : ℝ)+1/2 by ring,
      abs_sub_comm] at ht
    unfold d
    linarith
  · have h := d_le u
    unfold d at *
    rcases le_total (round u : ℝ) u with hu | hu
    · refine ⟨-round u - 1, ?_⟩
      push_cast
      rw [abs_of_nonneg (sub_nonneg.mpr hu)] at h ⊢
      rw [abs_of_nonpos (by linarith)]
      ring
    · refine ⟨-round u, ?_⟩
      push_cast
      rw [abs_of_nonpos (sub_nonpos.mpr hu)] at h ⊢
      rw [abs_of_nonneg (by linarith)]
      ring

theorem row_clear {u z : ℝ} (hz : 0 ≤ z) :
    (∀ j r : ℤ, 1 ≤ r → unitSep (j+(r : ℝ)/2+u) (r*H+z)) ↔ v u ≤ z := by
  have hh := height_lb
  have hv := (v_bounds u).1
  have hs := clearance_sq u
  constructor
  · intro hc
    obtain ⟨j,hj⟩ := (nearest u).2
    have h := hc j 1 le_rfl
    norm_num [unitSep] at h
    rw [← sq_abs ((j : ℝ)+1/2+u), hj] at h
    nlinarith
  · intro h j r hr
    rcases eq_or_lt_of_le hr with h1 | h1
    · subst r
      norm_num [unitSep]
      have hd := pow_le_pow_left₀ (sub_nonneg.mpr (d_le u)) ((nearest u).1 j) 2
      rw [sq_abs] at hd
      nlinarith
    · have : (2 : ℝ) ≤ r := by exact_mod_cast (show 2 ≤ r by omega)
      exact vertical (by nlinarith)

end
end TrianglePacking.Slit
