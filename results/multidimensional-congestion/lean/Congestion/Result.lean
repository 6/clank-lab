import Congestion.UnitLift
import Congestion.WeightedUpper
import Congestion.WeightedLower
import Congestion.PerceivedLift
import Congestion.CyclicLower
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter
open scoped Topology

namespace Congestion

/-- Exact presumed prices of anarchy and a common sharp-leading-term interval
for the perceived prices in the unit and weighted regimes. -/
theorem main {d : ℕ} (hd : 2 ≤ d) : Claim d :=
  main_of_inputs hd
    { unit_pres_resource := unit_pres_resource hd
      unit_pres_game := Cyclic.unit_presumed_witness hd
      weighted_pres_resource := weighted_pres_resource hd
      weighted_pres_games := fun b _ hb => weighted_pres_lower d b hb
      perc_resource := perc_resource hd
      perc_game := Cyclic.unit_perceived_witness hd }

private theorem percLower_normalized {d : ℕ} (hd : 0 < d) :
    percLower d / (d : ℝ) ^ (4 / 3 : ℝ) = (2 : ℝ) ^ (2 / 3 : ℝ) / 3 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hpow : (2 : ℝ) ^ (2 / 3 : ℝ) * 2 ^ (4 / 3 : ℝ) = 4 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show (2 / 3 + 4 / 3 : ℝ) = 2 by norm_num, Real.rpow_two]
    norm_num
  calc
    _ = 4 / (2 : ℝ) ^ (4 / 3 : ℝ) / 3 := by
      unfold percLower scale
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show (1 / 3 : ℝ) * (4 : ℕ) = 4 / 3 by norm_num,
        Real.div_rpow hd'.le (by norm_num : (0 : ℝ) ≤ 2)]
      have hn : 0 < (d : ℝ) ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hd' _
      have htwo : 0 < (2 : ℝ) ^ (4 / 3 : ℝ) := by positivity
      field_simp
    _ = _ := by
      have htwo : 0 < (2 : ℝ) ^ (4 / 3 : ℝ) := by positivity
      field_simp
      linarith

/-- The perceived price of anarchy has the same sharp equivalent in both
weight regimes. The denominator uses a real power of the dimension. -/
theorem perceived_equivalent (regime : Regime) :
    Tendsto
      (fun d : ℕ => sSup (Ratios d regime .perceived) / (d : ℝ) ^ (4 / 3 : ℝ))
      atTop (𝓝 ((2 : ℝ) ^ (2 / 3 : ℝ) / 3)) := by
  let lead := (2 : ℝ) ^ (2 / 3 : ℝ) / 3
  have htail : Tendsto (fun d : ℕ => (d : ℝ) ^ (-(1 / 3) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  have htop : Tendsto (fun d : ℕ => lead + 3 * (d : ℝ) ^ (-(1 / 3) : ℝ)) atTop (𝓝 lead) := by
    simpa using tendsto_const_nhds.add (htail.const_mul (3 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := lead)) htop ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with d hd
    have hp : 0 < d := by omega
    have h := div_le_div_of_nonneg_right ((main hd).2.2.2.2.2.2 regime).1
      (Real.rpow_nonneg (Nat.cast_nonneg d) (4 / 3 : ℝ))
    rwa [percLower_normalized hp] at h
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with d hd
    have hp : 0 < d := by omega
    have hp' : (0 : ℝ) < d := by exact_mod_cast hp
    have h := div_le_div_of_nonneg_right ((main hd).2.2.2.2.2.2 regime).2
      (Real.rpow_nonneg hp'.le (4 / 3 : ℝ))
    have herr : (d : ℝ) / (d : ℝ) ^ (4 / 3 : ℝ) = (d : ℝ) ^ (-(1 / 3) : ℝ) := by
      rw [show (-(1 / 3) : ℝ) = 1 - 4 / 3 by norm_num,
        Real.rpow_sub hp', Real.rpow_one]
    rwa [percUpper, add_div, percLower_normalized hp, mul_div_assoc, herr] at h

end Congestion
