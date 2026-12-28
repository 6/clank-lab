import LawCell

/-! Two scalar bounds on the clipping distance protect all interior
differences at every admissible key, without a dependence on the key. -/
namespace Traffic.V2.LawCell
noncomputable section
open Real WidthMass LevelWeights

variable (s : Params)

def wide (K : ℕ) : Prop :=
  log s.U - log (2 * s.c) - s.m < K * s.ν ∧ -log s.τ < K * s.ν

theorem eventually_wide : ∃ K, ∀ k ≥ K, wide s k := by
  let B := max (log s.U - log (2 * s.c) - s.m) (-log s.τ)
  obtain ⟨K,hK⟩ := exists_nat_gt (B / s.ν)
  refine ⟨K, fun k hk => ?_⟩
  have h : B < (k : ℝ) * s.ν :=
    (div_lt_iff₀ s.hn).mp (hK.trans_le (by exact_mod_cast hk))
  exact ⟨(le_max_left ..).trans_lt h,(le_max_right ..).trans_lt h⟩

theorem protected_cuts {K : ℕ} {T : ℝ} (hw : wide s K) (ht : T ≤ 0)
    (hc : 2 * s.c ≤ exp (T - s.m - s.ν)) : Unclipped s K T := by
  intro l hl hb
  have hc' := (log_le_iff_le_exp (mul_pos (by norm_num) s.hc)).mpr hc
  have hmin : s.τ ≤ (l : ℝ) * s.τ :=
    le_mul_of_one_le_left s.ht.le (by exact_mod_cast hl)
  have hmax : (↑(l + 1) : ℝ) * s.τ ≤ s.U :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) s.ht.le).trans_eq s.cap_eq
  have hpos : 0 < (↑(l + 1) : ℝ) * s.τ := mul_pos (by positivity) s.ht
  unfold edge
  constructor
  · linarith only [hw.1, hc', log_le_log hpos hmax,
      (Band.roundedLog_bounds s.hn ((↑(l + 1) : ℝ) * s.τ)).2]
  · linarith only [hw.2, ht, log_le_log s.ht hmin,
      (Band.roundedLog_bounds s.hn ((l : ℝ) * s.τ)).1]

end
end Traffic.V2.LawCell

#print axioms Traffic.V2.LawCell.eventually_wide
#print axioms Traffic.V2.LawCell.protected_cuts
