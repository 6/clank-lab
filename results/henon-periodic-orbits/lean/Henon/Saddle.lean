import Henon.Basic

/-!
# The bound on bounded orbits (the paper, Lemma 3) and saddles of 2 × 2 matrices (Lemma 4)
-/

namespace Henon

open Matrix Polynomial

theorem orbit_bound' {a b R : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hR : 0 < R)
    (hroot : a * R ^ 2 = 1 + (1 + b) * R) {x : ℤ → ℝ} (hx : IsOrbit a b x) (hbd : IsBounded x) :
    ∀ n : ℤ, |x n| ≤ R := by
  obtain ⟨c, hc⟩ := hbd
  have hbdd : BddAbove (Set.range fun n => |x n|) := ⟨c, by rintro _ ⟨n, rfl⟩; exact hc n⟩
  set X := ⨆ n, |x n| with hX
  have hle : ∀ n, |x n| ≤ X := fun n => le_ciSup hbdd n
  have hX0 : 0 ≤ X := le_trans (abs_nonneg _) (hle 0)
  have hsq : ∀ n, x n ^ 2 ≤ (1 + (1 + b) * X) / a := by
    intro n
    rw [le_div_iff₀ ha]
    have h := hx n
    have h1 := (abs_le.mp (hle (n - 1)))
    have h2 := (abs_le.mp (hle (n + 1)))
    nlinarith
  have hK : 0 ≤ (1 + (1 + b) * X) / a := by positivity
  have hXK : X ≤ Real.sqrt ((1 + (1 + b) * X) / a) :=
    ciSup_le fun n => Real.abs_le_sqrt (hsq n)
  have hX2 : X ^ 2 ≤ (1 + (1 + b) * X) / a := by
    have := pow_le_pow_left₀ hX0 hXK 2
    rwa [Real.sq_sqrt hK] at this
  rw [le_div_iff₀ ha] at hX2
  have hc1 : 0 < a * R - (1 + b) := by
    by_contra h
    push_neg at h
    nlinarith [mul_le_mul_of_nonneg_left h hR.le]
  have hXR : X ≤ R := by
    by_contra h
    push_neg at h
    nlinarith [mul_pos (sub_pos.mpr h) (add_pos hc1 (mul_pos ha (hR.trans h))),
      mul_pos ha hR]
  intro n
  exact (hle n).trans hXR

theorem saddle_iff' (M : Matrix (Fin 2) (Fin 2) ℝ) (hdet : |M.det| < 1) :
    IsSaddle M ↔ 1 + M.det < |M.trace| := by
  constructor
  · rintro ⟨l₁, l₂, h, h1, h2⟩
    obtain ⟨ht, hd⟩ := trace_det_of_charpoly h
    rw [ht, hd]
    have e1 : 1 < l₁ ^ 2 := (one_lt_sq_iff_one_lt_abs _).mpr h1
    have e2 : l₂ ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).mpr h2
    by_contra hc
    push_neg at hc
    have hc' := abs_le.mp hc
    nlinarith [mul_pos (sub_pos.mpr e1) (sub_pos.mpr e2),
      mul_nonneg (by linarith : 0 ≤ l₁ + l₂ + (1 + l₁ * l₂))
        (by linarith : 0 ≤ (1 + l₁ * l₂) - (l₁ + l₂))]
  · intro h
    set t := M.trace
    set d := M.det
    have hd := abs_lt.mp hdet
    have h1d : 0 < 1 + d := by linarith
    have hdisc : 0 < t ^ 2 - 4 * d := by
      have h2 := pow_lt_pow_left₀ h h1d.le two_ne_zero
      rw [sq_abs] at h2
      nlinarith [sq_nonneg (1 - d)]
    set s := Real.sqrt (t ^ 2 - 4 * d)
    have hs : s ^ 2 = t ^ 2 - 4 * d := Real.sq_sqrt hdisc.le
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    rcases le_or_gt 0 t with ht | ht
    · have htd : 1 + d < t := by rwa [abs_of_nonneg ht] at h
      refine ⟨(t + s) / 2, (t - s) / 2, charpoly_eq_of M _ _ (by ring)
        (by linear_combination (1 / 4) * hs), ?_, ?_⟩
      · rw [lt_abs]; left
        by_contra hc; push_neg at hc
        nlinarith [mul_self_le_mul_self hs0 (by linarith : s ≤ 2 - t)]
      · rw [abs_lt]; constructor
        · by_contra hc; push_neg at hc
          nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ t + 2) (by linarith : t + 2 ≤ s)]
        · by_contra hc; push_neg at hc
          nlinarith [mul_self_le_mul_self hs0 (by linarith : s ≤ t - 2)]
    · have htd : 1 + d < -t := by rwa [abs_of_neg ht] at h
      refine ⟨(t - s) / 2, (t + s) / 2, charpoly_eq_of M _ _ (by ring)
        (by linear_combination (1 / 4) * hs), ?_, ?_⟩
      · rw [lt_abs]; right
        by_contra hc; push_neg at hc
        nlinarith [mul_self_le_mul_self hs0 (by linarith : s ≤ t + 2)]
      · rw [abs_lt]; constructor
        · by_contra hc; push_neg at hc
          nlinarith [mul_self_le_mul_self hs0 (by linarith : s ≤ -2 - t)]
        · by_contra hc; push_neg at hc
          nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ 2 - t) (by linarith : 2 - t ≤ s)]

end Henon
