import Reduction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace KPR
open Real

/-- First column of (ST)^n. The one-step map is (a,c) ↦ (-c,a+h*c). -/
def col (h : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | n+1 => (-(col h n).2, (col h n).1 + h * (col h n).2)

theorem col_angle (θ : ℝ) (n : ℕ) :
    (col (2 * cos θ) n).1 * sin θ = sin (θ - n * θ) ∧
    (col (2 * cos θ) n).2 * sin θ = sin (n * θ) := by
  induction n with
  | zero => simp [col]
  | succ n ih =>
    simp only [col, Nat.cast_succ, neg_mul, add_mul, one_mul, mul_assoc, ih.1, ih.2]
    constructor
    · rw [show θ - (n * θ + θ) = -(n * θ) by ring, Real.sin_neg]
    · rw [Real.sin_sub, Real.sin_add]
      ring

private theorem nearest (θ : ℝ) (hp : 0 < θ) (hu : θ < π / 2) :
    ∃ n : ℕ, 2 ≤ n ∧ |n * θ - π| ≤ θ / 2 := by
  let n := ⌊π / θ + 1 / 2⌋₊
  have h₁ : (n : ℝ) ≤ π / θ + 1 / 2 := Nat.floor_le (by positivity)
  have h₂ : π / θ + 1 / 2 < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have m₁ := mul_le_mul_of_nonneg_right h₁ hp.le
  have m₂ := mul_lt_mul_of_pos_right h₂ hp
  rw [add_mul, div_mul_cancel₀ _ hp.ne'] at m₁ m₂
  rw [add_mul, one_mul] at m₂
  refine ⟨n, ?_, abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩⟩
  by_contra! hn
  have hk : (n : ℝ) ≤ 1 := by exact_mod_cast (show n ≤ 1 by omega)
  nlinarith [mul_le_mul_of_nonneg_right hk hp.le]

theorem small_entry {h : ℝ} (hpos : 0 < h) (bad : ¬ Allowed (h^2)) :
    ∃ n : ℕ, 0 < h * |(col h n).2| ∧ h * |(col h n).2| < 1 := by
  have hlt : h < 2 := by
    by_contra! hge
    exact bad (Or.inl (by nlinarith))
  let θ := arccos (h / 2)
  have hp : 0 < θ := Real.arccos_pos.mpr (by linarith)
  have hu : θ < π / 2 := Real.arccos_lt_pi_div_two.mpr (by linarith)
  have hc : h = 2 * cos θ := by
    unfold θ
    rw [Real.cos_arccos (by linarith) (by linarith)]
    ring
  obtain ⟨n, hn, hd⟩ := nearest θ hp hu
  have hne : n * θ - π ≠ 0 := by
    intro he
    have hn' : 3 ≤ n := by
      by_contra! hlt'
      have en : n = 2 := by omega
      rw [en] at he
      norm_num at he
      linarith
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have et : θ = π / n := (eq_div_iff hnpos.ne').mpr (by linarith)
    apply bad
    exact Or.inr ⟨n, hn', by rw [hc, et]; ring⟩
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hp (by linarith)
  have he : |(col h n).2| * sin θ = sin |n * θ - π| := by
    rw [← Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith : |n * θ - π| ≤ π),
      Real.sin_sub_pi, abs_neg, ← (col_angle θ n).2, ← hc, abs_mul, abs_of_pos hs]
  refine ⟨n, mul_pos hpos ?_, ?_⟩
  · apply pos_of_mul_pos_left _ hs.le
    rw [he]
    exact sin_pos_of_pos_of_lt_pi (abs_pos.mpr hne) (by linarith)
  · apply lt_of_mul_lt_mul_right _ hs.le
    rw [mul_assoc, he, one_mul]
    have hsin := sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [abs_nonneg (n * θ - π)]) (by linarith) hd
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsin hpos.le)
    have c := cos_lt_cos_of_nonneg_of_le_pi
      (by linarith : 0 ≤ θ / 2) (by linarith : θ ≤ π) (by linarith)
    have s := sin_pos_of_pos_of_lt_pi (by linarith : 0 < θ / 2) (by linarith)
    have dbl := sin_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at dbl
    rw [hc, dbl]
    nlinarith [mul_lt_mul_of_pos_left c s]

#print axioms small_entry
end KPR
