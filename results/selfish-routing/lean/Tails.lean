import Offsets
import Flags

/-! Finite offset probabilities after clipping and rounding down. -/
namespace Traffic.V2.Offsets
noncomputable section
open Finset Real

def law {δ κ ν : ℝ} (K : ℕ) (hδ : 0 < δ) (hκ : 0 < κ) (hν : 0 < ν) : Law ℕ where
  S := S K
  μ := mass (1 / δ ^ 2) κ (-δ / 4) ν K
  prob _ hi := mass_nonneg (by positivity) hκ hν hi
  mass := sum_mass

variable {δ κ ν : ℝ} {K : ℕ} (hδ : 0 < δ) (hκ : 0 < κ) (hν : 0 < ν)

theorem chance_eq (p : ℕ → Prop) [DecidablePred p] :
    (law K hδ hκ hν).chance p =
      ∑ i ∈ (S K).filter p, mass (1 / δ ^ 2) κ (-δ / 4) ν K i := by
  unfold Law.chance Law.avg
  dsimp only [law]
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : p i <;> simp [hi]

theorem chance_left :
    (law K hδ hκ hν).chance (fun i => point ν K i < -δ / 4) ≤
      (1 / δ ^ 2) / (1 / δ ^ 2 + κ) + 1 / δ ^ 2 * ν := by
  rw [chance_eq]
  exact left_tail (by positivity) hκ hν hδ

theorem chance_noncentral (hd : δ ≤ 1 / 100) :
    (law K hδ hκ hν).chance
      (fun i => point ν K i < -δ / 4 + 2 * δ ^ 3 ∨ δ / 8 < point ν K i) ≤
      (1 / δ ^ 2) / (1 / δ ^ 2 + κ) + 1 / δ ^ 2 * ν + 2 * δ + exp (-3 / (8 * δ)) := by
  have hx : -δ / 4 + 2 * δ ^ 3 ≤ K * ν := by
    have h2 : δ ^ 2 ≤ 1 / 10000 := by nlinarith
    have h0 : 0 ≤ (K : ℝ) * ν := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 hδ.le]
  apply ((law K hδ hκ hν).either (fun i => point ν K i < -δ / 4 + 2 * δ ^ 3)
    (fun i => δ / 8 < point ν K i)).trans
  rw [chance_eq, chance_eq]
  apply add_le_add _ (right_tail hκ hν hδ)
  have hs := strip_tail (show 0 < 1 / δ ^ 2 by positivity) hκ hν hδ hx
  rwa [show 2 * (1 / δ ^ 2) * δ ^ 3 = 2 * δ by field_simp] at hs

/-- A fixed positive lower bound, independent of both mesh and left decay. -/
def anchorBound (δ : ℝ) : ℝ :=
  (exp (-1 / (4 * δ)) - exp (-1 / (2 * δ))) / 2

include hδ in
theorem anchorBound_pos : 0 < anchorBound δ := by
  unfold anchorBound
  apply div_pos _ (by norm_num)
  apply sub_pos.mpr
  apply exp_strictMono
  field_simp
  linarith

theorem chance_anchor (hK : 0 < K) (hr : 1 / δ ^ 2 ≤ κ) :
    anchorBound δ ≤ (law K hδ hκ hν).chance (fun i => 0 ≤ point ν K i ∧ point ν K i ≤ δ / 4) := by
  let P := law K hδ hκ hν
  have hcover : P.chance (fun i => 0 ≤ point ν K i) ≤
      P.chance (fun i => 0 ≤ point ν K i ∧ point ν K i ≤ δ / 4) +
      P.chance (fun i => point ν K i > δ / 4) := by
    refine le_trans (P.sub ?_) (P.either _ _)
    intro i _ hi
    exact (le_or_gt (point ν K i) (δ / 4)).imp (fun h => ⟨hi, h⟩) id
  have hγ : 0 < 1 / δ ^ 2 := by positivity
  have hz : point ν K K = 0 := by simp [point]
  have hge := sum_ge_point (γ := 1 / δ ^ 2) (κ := κ) (m := -δ / 4) (K := K)
    hν hK (by omega)
  rw [hz, cdf_right (by linarith : -δ / 4 ≤ 0), sub_sub_cancel] at hge
  have hgt := sum_gt_le hγ hκ hν (m := -δ / 4)
    (show -((K : ℝ) * ν) ≤ δ / 4 from (neg_nonpos.mpr (by positivity)).trans (by positivity))
  rw [cdf_right (by linarith : -δ / 4 ≤ δ / 4), sub_sub_cancel] at hgt
  have e0 : 1 / δ ^ 2 * (-δ / 4 - 0) = -1 / (4 * δ) := by field_simp; ring
  have e1 : 1 / δ ^ 2 * (-δ / 4 - δ / 4) = -1 / (2 * δ) := by field_simp; ring
  rw [e0] at hge
  rw [e1] at hgt
  have half : 1 / 2 ≤ κ / (1 / δ ^ 2 + κ) := by
    rw [le_div_iff₀ (by positivity : 0 < 1 / δ ^ 2 + κ)]
    linarith
  have hp := anchorBound_pos hδ
  unfold anchorBound at hp ⊢
  dsimp only [P] at hcover
  rw [chance_eq, chance_eq, chance_eq, hge] at hcover
  rw [chance_eq]
  linarith [mul_le_mul_of_nonneg_right half
    (show 0 ≤ exp (-1 / (4 * δ)) - exp (-1 / (2 * δ)) by linarith)]

/-- Below the mode, allow one full mesh step for rounding. -/
theorem chance_below {x r : ℝ} (hr : 0 ≤ r) (hx : x + ν ≤ -δ / 4 - r) :
    (law K hδ hκ hν).chance (fun i => point ν K i < x) ≤ exp (-κ * r) := by
  have hγ : 0 < 1 / δ ^ 2 := by positivity
  have hx' : x ≤ (K : ℝ) * ν := by
    have hk : 0 ≤ (K : ℝ) * ν := by positivity
    linarith
  rw [chance_eq]
  apply (sum_lt_le hγ hκ hν hx').trans
  rw [cdf_left hγ hκ (by linarith : x + ν ≤ -δ / 4)]
  refine le_trans (mul_le_of_le_one_left (exp_pos _).le ?_) ?_
  · exact (div_le_one (by positivity : 0 < 1 / δ ^ 2 + κ)).mpr (by linarith)
  · apply exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hx hκ.le]

/-- The spare quadratic term absorbs the rounding error. -/
theorem chance_exception (hd : δ ≤ 1 / 100) (hm : ν ≤ δ ^ 2) :
    (law K hδ hκ hν).chance
      (fun i => point ν K i < log (1 - 2 * δ) - log (1 - δ)) ≤
        exp (-κ * δ * 3 / 4) := by
  have hb : 0 < 1 - δ := by linarith
  have ha : 0 < 1 - 2 * δ := by linarith
  have hg := log_le_sub_one_of_pos (div_pos ha hb)
  rw [log_div ha.ne' hb.ne'] at hg
  have hq : (1 - 2 * δ) / (1 - δ) ≤ 1 - δ - δ ^ 2 := by
    rw [div_le_iff₀ hb]
    linarith [show 0 < δ ^ 3 by positivity]
  rw [show -κ * δ * 3 / 4 = -κ * (3 * δ / 4) by ring]
  exact chance_below hδ hκ hν (by positivity) (by linarith)

theorem chance_low {U : ℝ} (hd : δ ≤ 1 / 100) (hm : ν ≤ δ ^ 2) (hU : 16 ≤ U) :
    (law K hδ hκ hν).chance
      (fun i => point ν K i < log (1 - 2 * δ) - log (U / 2)) ≤
        exp (-κ * log U * 3 / 4) := by
  have hu : 0 < U := by linarith
  have hlu := log_nonneg (show 1 ≤ U by linarith)
  have h2 := log_le_log (by norm_num : (0 : ℝ) < 2 ^ (4 : ℕ))
    (show (2 : ℝ) ^ 4 ≤ U by norm_num; exact hU)
  rw [log_pow] at h2
  norm_num at h2
  have hg := log_le_sub_one_of_pos (show 0 < 1 - 2 * δ by linarith)
  rw [show -κ * log U * 3 / 4 = -κ * (3 * log U / 4) by ring]
  apply chance_below hδ hκ hν (by positivity)
  rw [log_div hu.ne' (by norm_num : (2 : ℝ) ≠ 0)]
  nlinarith

theorem chance_high {n : ℝ} (hd : δ ≤ 1 / 100) (hn : 1 ≤ n) :
    (law K hδ hκ hν).chance (fun i => point ν K i > 20 * log n) ≤ exp (-20 * log n) := by
  have hγ : 1 ≤ 1 / δ ^ 2 := (one_le_div (by positivity : 0 < δ ^ 2)).mpr (by nlinarith)
  have hn' := log_nonneg hn
  have h0 : 0 ≤ (K : ℝ) * ν := by positivity
  rw [chance_eq]
  apply (sum_gt_le_exp (by positivity) hκ hν (by linarith) (by linarith)).trans
  apply exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonpos_right hγ (show -δ / 4 - 20 * log n ≤ 0 by linarith)]

theorem chance_exception_half (hd : δ ≤ 1 / 100) (hm : ν ≤ δ ^ 2) :
    (law K hδ hκ hν).chance
      (fun i => point ν K i < log (1 - 2 * δ) - log (1 - δ)) ≤ exp (-κ * δ / 2) := by
  apply (chance_exception hδ hκ hν hd hm).trans
  exact exp_le_exp.mpr (by linarith [mul_pos hκ hδ])

theorem chance_low_half {U : ℝ} (hd : δ ≤ 1 / 100) (hm : ν ≤ δ ^ 2) (hU : 16 ≤ U) :
    (law K hδ hκ hν).chance
      (fun i => point ν K i < log (1 - 2 * δ) - log (U / 2)) ≤ exp (-κ * log U / 2) := by
  apply (chance_low hδ hκ hν hd hm hU).trans
  exact exp_le_exp.mpr (by linarith [mul_pos hκ (log_pos (show 1 < U by linarith))])

end
end Traffic.V2.Offsets

#print axioms Traffic.V2.Offsets.chance_eq
#print axioms Traffic.V2.Offsets.chance_left
#print axioms Traffic.V2.Offsets.chance_noncentral
#print axioms Traffic.V2.Offsets.anchorBound_pos
#print axioms Traffic.V2.Offsets.chance_anchor
#print axioms Traffic.V2.Offsets.chance_below
#print axioms Traffic.V2.Offsets.chance_exception
#print axioms Traffic.V2.Offsets.chance_low
#print axioms Traffic.V2.Offsets.chance_high
#print axioms Traffic.V2.Offsets.chance_exception_half
#print axioms Traffic.V2.Offsets.chance_low_half
