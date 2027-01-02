import Flight.FastTrigger
import Flight.EndpointWeight

/-! # Local torque payment outside the spatial cutoff -/

noncomputable section
namespace SixSeven.Flight
open NBody Set Filter MeasureTheory
open scoped Topology ENNReal

variable {n : ℕ} {m : Fin n → ℝ} {C E v r S Q J w k : ℝ}

def fastFactor (m : Fin n → ℝ) (C E : ℝ) :=
  5120*(∑ i, m i)*4*(C^3+C*E^2)

def fastCost (m : Fin n → ℝ) (C E v : ℝ) :=
  fastFactor m C E * (v^2 * s n v ^ 3 / ((v ^ (0.32:ℝ))^3 * lam n v))

lemma fastCost_nonneg (hm : ∀ i, 0 < m i) (hc : 0 < C) (hv : 0 < v) (E : ℝ) :
    0 ≤ fastCost m C E v := by
  have := Finset.sum_nonneg (s := Finset.univ) fun i _ => (hm i).le
  unfold fastCost fastFactor s lam h
  positivity

theorem fastCost_limit (m : Fin n → ℝ) (C E : ℝ) :
    Tendsto (fastCost m C E) atTop (𝓝 0) := by
  let r := 2 - a n * 3 - (0.32 * 3 + (-1+eps n))
  have hr : r < 0 := by unfold r a eps; split <;> norm_num
  have h := (tendsto_rpow_neg_atTop (neg_pos.mpr hr)).const_mul (fastFactor m C E)
  rw [neg_neg,mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with v hv
  rw [fastCost,lam_eq n hv,s,←Real.rpow_mul_natCast hv.le,←Real.rpow_mul_natCast hv.le]
  rw [show r = (2 + (-a n)*(↑(3:ℕ))) - (0.32*(↑(3:ℕ)) + (-1+eps n)) by unfold r; push_cast; ring, Real.rpow_sub hv,Real.rpow_add hv, Real.rpow_add hv,Real.rpow_two]

lemma spin_by_cube (hm : ∀ i, 0 < m i) (hv : 0 < v) (hQ : 0 < Q)
    (hS : 0 ≤ S) (hs : S ≤ 2*s n v) (hj : lam n v ≤ J)
    (hq : v ^ (0.32:ℝ) ≤ Q*w)
    (hw : w^3 ≤ (C^3+C*E^2)*v^2*s n v*k) :
    spinRate m S Q / J ≤ fastCost m C E v * k := by
  have hm₀ := Finset.sum_nonneg (s := Finset.univ) fun i _ => (hm i).le
  have hs₀ : 0 < s n v := Real.rpow_pos_of_pos hv _
  have hl : 0 < lam n v := mul_pos hv (Real.rpow_pos_of_pos hv _)
  have hJ := hl.trans_le hj
  have hx := Real.rpow_pos_of_pos hv (0.32:ℝ)
  have h₁ := mul_le_mul (pow_le_pow_left₀ hS hs 2) (pow_le_pow_left₀ hx.le hq 3)
    (by positivity) (by positivity)
  rw [mul_pow Q] at h₁
  have h₂ := mul_le_mul_of_nonneg_left hw (show 0 ≤ (2*s n v)^2*Q^3 by positivity)
  rw [mul_assoc] at h₂
  have h₃ := mul_le_mul_of_nonneg_left (h₁.trans h₂) hm₀
  unfold spinRate fastCost fastFactor
  refine (div_le_div_of_nonneg_left (by positivity) hl hj).trans ?_
  field_simp
  linarith

end SixSeven.Flight
