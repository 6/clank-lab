import Densities
import Tails

/-! Mass in a mesh interval immediately to the left of a forward threshold. -/
namespace Traffic.V2.Offsets
noncomputable section
open Finset Real

variable {δ κ ν : ℝ} {K q l d : ℕ} (hδ : 0 < δ) (hκ : 0 < κ) (hν : 0 < ν)

local notation "F" => f (1 / δ ^ 2) κ (-δ / 4) (point ν K q)

/-- Both cuts are interior CDF values, even when the right cut is the last mesh
point. The interval excludes the atom at that cut. -/
theorem forward_mass_bounds (hl : 0 < q - l) (hq : q ≤ 2 * K) :
    (l : ℝ) * ν * (exp (-κ * (l * ν)) * F) ≤
      ∑ u ∈ Ico (q - l) q, (law K hδ hκ hν).μ u ∧
    (∑ u ∈ Ico (q - l) q, (law K hδ hκ hν).μ u) ≤
      (l : ℝ) * ν * (exp ((1 / δ ^ 2) * (l * ν)) * F) := by
  have hγ : 0 < 1 / δ ^ 2 := by positivity
  have hf := (f_pos (m := -δ / 4) (x := point ν K q) hγ hκ).le
  have hw : point ν K q - point ν K (q - l) = (l : ℝ) * ν := by
    unfold point
    rw [Nat.cast_sub (show l ≤ q by omega)]
    ring
  dsimp only [law]
  rw [sum_interval (Nat.sub_le _ _), cut_eq (by omega) hq, cut_eq hl (by omega),
    ← hw]
  apply cdf_bounds hγ hκ ((point_strictMono hν).monotone (Nat.sub_le _ _))
  intro z hz hz'
  have hv := sub_nonneg.mpr hz'
  have hv' := sub_le_sub_left hz (point ν K q)
  have hs := f_sub (x := point ν K q) (m := -δ / 4) hγ hκ hv
  rw [sub_sub_cancel] at hs
  constructor
  · exact (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hv' (neg_nonpos.mpr hκ.le))) hf).trans hs.1
  · exact hs.2.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hv' hγ.le)) hf)

theorem forward_mass_le (hl : 0 < q - l) (hq : q ≤ 2 * K)
    (hscale : 1 / δ ^ 2 * (l * ν) ≤ 1) :
    (∑ u ∈ Ico (q - l) q, (law K hδ hκ hν).μ u) ≤ exp 2 * (l : ℝ) * ν * F := by
  have hf : 0 ≤ F := (f_pos (by positivity) hκ).le
  refine (forward_mass_bounds hδ hκ hν hl hq).2.trans ?_
  rw [show exp 2 * (l : ℝ) * ν * F = (l : ℝ) * ν * (exp 2 * F) by ring]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith only [hscale])) hf)
    (by positivity)

theorem forward_mass_ge (hd : 0 < q - d) (hq : q ≤ 2 * K)
    (hscale : κ * (d * ν + ν) ≤ 1) :
    exp (-2) * (d : ℝ) * ν * F ≤ ∑ u ∈ Ico (q - d) q, (law K hδ hκ hν).μ u := by
  have hf : 0 ≤ F := (f_pos (by positivity) hκ).le
  refine le_trans ?_ (forward_mass_bounds hδ hκ hν hd hq).1
  rw [show exp (-2) * (d : ℝ) * ν * F = (d : ℝ) * ν * (exp (-2) * F) by ring]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (by linarith only [hscale, mul_pos hκ hν])) hf) (by positivity)

/-- Compare the full interval with its last d atoms without dividing by d. -/
theorem forward_mass_compare (hl : 0 < q - l) (hq : q ≤ 2 * K) (hdl : d ≤ l)
    (hlscale : 1 / δ ^ 2 * (l * ν) ≤ 1) (hdscale : κ * (d * ν + ν) ≤ 1) :
    (d : ℝ) * (∑ u ∈ Ico (q - l) q, (law K hδ hκ hν).μ u) ≤
      exp 4 * (l : ℝ) * ∑ u ∈ Ico (q - d) q, (law K hδ hκ hν).μ u := by
  have hu := forward_mass_le hδ hκ hν hl hq hlscale
  have hb := forward_mass_ge hδ hκ hν (show 0 < q - d by omega) hq hdscale
  refine (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg d)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ exp 4 * (l : ℝ)))
  rw [show exp 2 = exp 4 * exp (-2) by rw [← exp_add]; norm_num]
  exact le_of_eq (by ring)

end
end Traffic.V2.Offsets

#print axioms Traffic.V2.Offsets.forward_mass_bounds
#print axioms Traffic.V2.Offsets.forward_mass_le
#print axioms Traffic.V2.Offsets.forward_mass_ge
#print axioms Traffic.V2.Offsets.forward_mass_compare
