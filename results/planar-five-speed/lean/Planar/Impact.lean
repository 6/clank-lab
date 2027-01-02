import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scalar estimates for impulse, displacement and spin. All quantities are real.
The hypotheses on the forces and the geometry are inputs to these estimates. -/

set_option autoImplicit false

namespace Planar.Impact

variable {L l F A d g Ae Af s D α q Aj h : ℝ}

/-- The single minimum condition controls both length and squared speed times length. -/
theorem split_gap (hA : 0 < A) (hF : 0 < F)
    (gap : A * F < d * min 1 (g ^ 2)) :
    A * F < d ∧ A * F < d * g ^ 2 := by
  have hd : 0 < d := pos_of_mul_pos_left ((mul_pos hA hF).trans gap)
    (le_min zero_le_one (sq_nonneg g))
  constructor
  · simpa using gap.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) hd.le)
  · exact gap.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) hd.le)

/-- Divide the cross-product inequality by the impulse denominator. -/
theorem scaled_of_cross (hL : 0 < L) (hF : 0 < F) (hA : 0 < A)
    (hd : 0 < d) (he : Ae = d * g) (hf : 0 < Af)
    (cross : A * L * F < Ae * Af) :
    0 < g ∧ A * L * (F / Af) ≤ d * g := by
  rw [he] at cross
  have hg : 0 < g := pos_of_mul_pos_right
    (pos_of_mul_pos_left ((mul_pos (mul_pos hA hL) hF).trans cross) hf.le) hd.le
  have key : A * L * (F / Af) ≤ d * g := by
    rw [← mul_div_assoc, div_le_iff₀ hf]
    exact cross.le
  exact ⟨hg, key⟩

/-- The speed bound alone does not depend on the time or the second length. -/
theorem speed_of_scaled {I : ℝ} (hL : 0 < L) (hA : 0 < A)
    (hg : 0 < g) (hdL : d ≤ L) (key : A * L * I ≤ d * g) :
    I ≤ g / A := by
  apply (le_div_iff₀ hA).mpr
  apply (mul_le_mul_iff_left₀ hL).mp
  calc
    I * A * L = A * L * I := by ring
    _ ≤ d * g := key
    _ ≤ L * g := mul_le_mul_of_nonneg_right hdL hg.le
    _ = g * L := mul_comm _ _

/-- Turn a bound on a nonnegative impulse into simultaneous speed and
displacement bounds. The time parameter need not be positive. -/
theorem of_scaled_impulse {I : ℝ} (hL : 0 < L) (hA : 0 < A) (hd : 0 < d)
    (hg : 0 < g) (hlen : d ≤ min L l) (ht : s * g ≤ L + l)
    (hi : 0 ≤ I) (key : A * L * I ≤ d * g) :
    I ≤ g / A ∧ s * I ≤ 2 * l / A := by
  obtain ⟨hdL, hdl⟩ := le_min_iff.mp hlen
  have hl := hd.trans_le hdl
  refine ⟨speed_of_scaled hL hA hg hdL key, ?_⟩
  · have size : (L + l) * d ≤ 2 * l * L := by
      linarith only [mul_le_mul_of_nonneg_left hdl hL.le,
        mul_le_mul_of_nonneg_left hdL hl.le]
    apply (le_div_iff₀ hA).mpr
    apply (mul_le_mul_iff_left₀ (mul_pos hL hg)).mp
    calc
      s * I * A * (L * g) = (s * g) * (A * L * I) := by ring
      _ ≤ (L + l) * (d * g) := mul_le_mul ht key (by positivity) (by positivity)
      _ = (L + l) * d * g := (mul_assoc _ _ _).symm
      _ ≤ 2 * l * L * g := mul_le_mul_of_nonneg_right size hg.le
      _ = 2 * l * (L * g) := mul_assoc _ _ _

/-- This estimate also applies with the effective denominator `q * Aj`.
The time parameter need not be positive. -/
theorem impulse (hL : 0 < L) (hF : 0 < F) (hA : 0 < A)
    (hd : 0 < d) (he : Ae = d * g) (hf : 0 < Af)
    (hlen : d ≤ min L l) (ht : s * g ≤ L + l)
    (cross : A * L * F < Ae * Af) :
    F / Af ≤ g / A ∧ s * F / Af ≤ 2 * l / A := by
  obtain ⟨hg, key⟩ := scaled_of_cross hL hF hA hd he hf cross
  rw [mul_div_assoc s]
  exact of_scaled_impulse hL hA hd hg hlen ht (div_nonneg hF.le hf.le) key

/-- Impulse and time-weighted impulse under the scalar bootstrap assumptions. -/
theorem bootstrap (hL : 0 < L) (hF : 0 < F) (hA : 0 < A)
    (he : Ae = d * g) (hf : 0 < Af)
    (hlen : d ≤ min L l) (ht : s * g ≤ L + l)
    (gap : A * F < d * min 1 (g ^ 2)) (cross : A * L * F < Ae * Af) :
    F / Af ≤ g / A ∧ s * F / Af ≤ 2 * l / A :=
  impulse hL hF hA ((mul_pos hA hF).trans (split_gap hA hF gap).1)
    he hf hlen ht cross

/-- Move one length factor across the maximum using monotonicity of the
denominator `x ^ α`. This estimate only needs the lower bound on `α`. -/
theorem max_power (hL : 0 < L) (hd : 0 < d) (hlen : d ≤ min L l)
    (ha : 0 ≤ α) (hpow : F = L ^ (1 - α)) :
    d * (max L l) ^ (1 - α) ≤ l * F := by
  obtain ⟨hdL, hdl⟩ := le_min_iff.mp hlen
  have hl := hd.trans_le hdl
  have hm := hL.trans_le (le_max_left L l)
  have prod : d * max L l ≤ l * L := by
    rcases le_total l L with h | h
    · rw [max_eq_left h]
      exact mul_le_mul_of_nonneg_right hdl hL.le
    · rw [max_eq_right h, mul_comm l]
      exact mul_le_mul_of_nonneg_right hdL hl.le
  rw [hpow, Real.rpow_sub hm, Real.rpow_one, Real.rpow_sub hL, Real.rpow_one,
    ← mul_div_assoc, ← mul_div_assoc]
  exact (div_le_div_of_nonneg_right prod (Real.rpow_pos_of_pos hm α).le).trans
    (div_le_div_of_nonneg_left (mul_pos hl hL).le (Real.rpow_pos_of_pos hL α)
      (Real.rpow_le_rpow hL.le (le_max_left L l) ha))

/-- The self-force estimate uses no cross-product hypothesis. Even the sign
of `D` and the upper bound on `α` can be dropped for this upper estimate. -/
theorem self_displacement (hL : 0 < L) (hA : 0 < A)
    (hlen : d ≤ min L l) (ha : 0 < α) (hpow : F = L ^ (1 - α))
    (gap : A * F < d * min 1 (g ^ 2))
    (force : g ^ 2 * D ≤ F * l / d + (max L l) ^ (1 - α)) :
    D ≤ 2 * l / A := by
  have hF : 0 < F := hpow.symm ▸ Real.rpow_pos_of_pos hL _
  obtain ⟨hsmall, hfast⟩ := split_gap hA hF gap
  have hd := (mul_pos hA hF).trans hsmall
  have hl := hd.trans_le (le_min_iff.mp hlen).2
  have bound := max_power hL hd hlen ha.le hpow
  apply (le_div_iff₀ hA).mpr
  apply (mul_le_mul_iff_left₀ ((mul_pos hA hF).trans hfast)).mp
  calc
    D * A * (d * g ^ 2) = (g ^ 2 * D) * d * A := by ring
    _ ≤ (F * l / d + (max L l) ^ (1 - α)) * d * A :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right force hd.le) hA.le
    _ = (F * l + d * (max L l) ^ (1 - α)) * A := by
      rw [add_mul, div_mul_cancel₀ _ hd.ne', mul_comm _ d]
    _ ≤ (F * l + l * F) * A :=
      mul_le_mul_of_nonneg_right (add_le_add le_rfl bound) hA.le
    _ = 2 * l * (A * F) := by ring
    _ ≤ 2 * l * (d * g ^ 2) := mul_le_mul_of_nonneg_left hfast.le (by positivity)

/-- The length-weighted sibling impulse is controlled throughout `0 ≤ h ≤ L`.
The factor `Aj` on the right allows either comparison of `h` with `Aj`. -/
theorem sibling_moment (hL : 0 < L) (hq : 0 < q) (hj : 0 < Aj)
    (hh : 0 ≤ h) (hhL : h ≤ L) (ha : α ≤ 1) (hpow : F = L ^ (1 - α)) :
    h * (h ^ (-α) / q) ≤ Aj * (F / (q * Aj)) := by
  have hF : 0 < F := hpow.symm ▸ Real.rpow_pos_of_pos hL _
  rcases hh.eq_or_lt with hz | hp
  · rw [← hz, zero_mul]
    positivity
  calc
    h * (h ^ (-α) / q) = h ^ (1 - α) / q := by
      rw [sub_eq_add_neg, Real.rpow_add hp, Real.rpow_one, mul_div_assoc]
    _ ≤ F / q := div_le_div_of_nonneg_right
      ((Real.rpow_le_rpow hh hhL (sub_nonneg.mpr ha)).trans_eq hpow.symm) hq.le
    _ = Aj * (F / (q * Aj)) := by field_simp

/-- Above the threshold, the unweighted impulse itself admits comparison. -/
theorem sibling_le (hL : 0 < L) (hq : 0 < q) (hj : 0 < Aj)
    (hjh : Aj ≤ h) (hhL : h ≤ L) (ha : α ≤ 1) (hpow : F = L ^ (1 - α)) :
    h ^ (-α) / q ≤ F / (q * Aj) := by
  have hh := hj.trans_le hjh
  have hi := div_nonneg (Real.rpow_nonneg hh.le (-α)) hq.le
  exact (mul_le_mul_iff_right₀ hj).mp ((mul_le_mul_of_nonneg_right hjh hi).trans
    (sibling_moment hL hq hj hh.le hhL ha hpow))

/-- Reorder the sibling hypothesis to use `q * Aj` as the denominator. -/
theorem sibling_scaled (hL : 0 < L) (hF : 0 < F) (hA : 0 < A)
    (hd : 0 < d) (he : Ae = d * g) (hq : 0 < q) (hj : 0 < Aj)
    (cross : A * L * F < q * Ae * Aj) :
    0 < g ∧ A * L * (F / (q * Aj)) ≤ d * g := by
  rw [mul_comm q Ae, mul_assoc Ae] at cross
  exact scaled_of_cross hL hF hA hd he (mul_pos hq hj) cross

/-- For `Aj ≤ h ≤ L`, the sibling impulse has the same two bounds. -/
theorem sibling_impulse (hL : 0 < L) (hA : 0 < A)
    (he : Ae = d * g) (hq : 0 < q) (hj : 0 < Aj)
    (hlen : d ≤ min L l) (ht : s * g ≤ L + l)
    (gap : A * F < d * min 1 (g ^ 2)) (cross : A * L * F < q * Ae * Aj)
    (hjh : Aj ≤ h) (hhL : h ≤ L) (ha : α < 1) (hpow : F = L ^ (1 - α)) :
    h ^ (-α) / q ≤ g / A ∧ s * h ^ (-α) / q ≤ 2 * l / A := by
  have hF : 0 < F := hpow.symm ▸ Real.rpow_pos_of_pos hL _
  have hd := (mul_pos hA hF).trans (split_gap hA hF gap).1
  have hh := hj.trans_le hjh
  obtain ⟨hg, key⟩ := sibling_scaled hL hF hA hd he hq hj cross
  have hi := div_nonneg (Real.rpow_nonneg hh.le (-α)) hq.le
  have bound := sibling_le hL hq hj hjh hhL ha.le hpow
  rw [mul_div_assoc s]
  exact of_scaled_impulse hL hA hd hg hlen ht hi
    ((mul_le_mul_of_nonneg_left bound (mul_pos hA hL).le).trans key)

/-- Combine a speed bound on one impulse with a moment bound on the other.
For a short lever, the second impulse itself need not be bounded by `g / A`. -/
theorem spin_of_bounds {I J : ℝ} (hA : 0 < A) (hg : 0 < g)
    (hh : 0 ≤ h) (hhj : h ≤ Aj)
    (hi : I ≤ g / A) (hj : h * J ≤ Aj * (g / A)) :
    h * (I + J) ≤ 2 * Aj * g / A := by
  calc
    h * (I + J) = h * I + h * J := mul_add _ _ _
    _ ≤ Aj * (g / A) + Aj * (g / A) :=
      add_le_add ((mul_le_mul_of_nonneg_left hi hh).trans
        (mul_le_mul_of_nonneg_right hhj (div_nonneg hg.le hA.le))) hj
    _ = 2 * Aj * g / A := by ring

/-- If both impulses already obey the speed bound, only `0 ≤ h ≤ Aj`
is needed for the lever length. -/
theorem spin_of_impulses {I J : ℝ} (hA : 0 < A) (hg : 0 < g)
    (hh : 0 ≤ h) (hhj : h ≤ Aj) (hi : I ≤ g / A) (hj : J ≤ g / A) :
    h * (I + J) ≤ 2 * Aj * g / A :=
  spin_of_bounds hA hg hh hhj hi ((mul_le_mul_of_nonneg_left hj hh).trans
    (mul_le_mul_of_nonneg_right hhj (div_nonneg hg.le hA.le)))

/-- For `h ≤ Aj`, weight the sum of the ordinary and sibling impulses
by `h` before applying the sibling estimate. -/
theorem sibling_spin (hL : 0 < L) (hA : 0 < A)
    (he : Ae = d * g) (hf : 0 < Af) (hq : 0 < q) (hj : 0 < Aj)
    (hdL : d ≤ L) (gap : A * F < d * min 1 (g ^ 2))
    (cross : A * L * F < Ae * Af) (sibling : A * L * F < q * Ae * Aj)
    (hh : 0 ≤ h) (hhj : h ≤ Aj) (hhL : h ≤ L)
    (ha : α < 1) (hpow : F = L ^ (1 - α)) :
    h * (F / Af + h ^ (-α) / q) ≤ 2 * Aj * g / A := by
  have hF : 0 < F := hpow.symm ▸ Real.rpow_pos_of_pos hL _
  have hd := (mul_pos hA hF).trans (split_gap hA hF gap).1
  obtain ⟨hg, key⟩ := scaled_of_cross hL hF hA hd he hf cross
  have other := (sibling_scaled hL hF hA hd he hq hj sibling).2
  apply spin_of_bounds hA hg hh hhj (speed_of_scaled hL hA hg hdL key)
  exact (sibling_moment hL hq hj hh hhL ha.le hpow).trans
    (mul_le_mul_of_nonneg_left (speed_of_scaled hL hA hg hdL other) hj.le)

end Planar.Impact
