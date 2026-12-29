import Mathlib

/-! Separation of two shifted pieces of the triangular lattice (Lemma 3). -/
namespace TrianglePacking.Slit
noncomputable section

def H : ℝ := √3 / 2

lemma height_sq : H ^ 2 = 3 / 4 := by
  unfold H
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

lemma height_lb : 0.866 < H := by
  have : 0 ≤ H := by unfold H; positivity
  nlinarith [height_sq]

/-- Squared Euclidean length of a displacement in Cartesian coordinates. -/
def unitSep (x y : ℝ) : Prop := 1 ≤ x ^ 2 + y ^ 2

lemma unitSep.neg {x y : ℝ} (h : unitSep x y) : unitSep (-x) (-y) := by
  simpa [unitSep] using h

lemma horizontal {x y : ℝ} (h : 1 ≤ x) : unitSep x y := by
  unfold unitSep
  nlinarith [sq_nonneg y]

lemma vertical {x y : ℝ} (h : 1 ≤ y) : unitSep x y := by
  unfold unitSep
  nlinarith [sq_nonneg x]

/-- Subtract the site in X from the site in Y. The common shift cancels.
In (b) the difference of the two column indices is at least one. -/
theorem edge_b {η e : ℝ} (hη : 0 ≤ η) (hη' : η < 1/4)
    (he : e ≤ 0) (hs : unitSep (1-η) e) (j r : ℤ) (hj : 1 ≤ j) :
    unitSep (j + (r : ℝ)/2 - η) (r * H + e) := by
  have h : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hh := height_lb
  rcases le_or_gt 1 r with hr | hr
  · have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    exact horizontal (by linarith)
  by_cases hr0 : r = 0
  · subst r
    norm_num [unitSep] at hs ⊢
    nlinarith
  by_cases hr1 : r = -1
  · subst r
    norm_num [unitSep] at hs ⊢
    nlinarith [height_sq, mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ H) he,
      mul_nonneg (by linarith : 0 ≤ (j : ℝ)-1) (by linarith : 0 ≤ (j : ℝ)-2*η)]
  have : (r : ℝ) ≤ -2 := by exact_mod_cast (show r ≤ -2 by omega)
  unfold unitSep
  have : (r : ℝ) * H + e ≤ -1 := by nlinarith
  nlinarith [sq_nonneg ((j : ℝ) + r / 2 - η)]

/-- Reflection in the real axis sends (j,r) to (j+r,-r). -/
theorem edge_a {η e : ℝ} (hη : 0 ≤ η) (hη' : η < 1/4)
    (he : 0 ≤ e) (hs : unitSep (1-η) e) (j r : ℤ) (hj : 1 ≤ j+r) :
    unitSep (j + (r : ℝ)/2 - η) (r * H + e) := by
  have h := edge_b hη hη' (neg_nonpos.mpr he)
    (by simpa [unitSep] using hs) (j+r) (-r) hj
  push_cast at h
  rw [show (j : ℝ) + r + - (r : ℝ)/2 - η = j + (r : ℝ)/2 - η by ring,
    show -(r : ℝ) * H + -e = -(r * H + e) by ring] at h
  simpa only [unitSep, neg_sq] using h

end
end TrianglePacking.Slit
