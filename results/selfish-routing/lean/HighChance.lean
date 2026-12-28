import Slopes

/-! A one-step allowance in the high-row test costs at most a quadratic
shift of the cutoff. The same tail estimate works for any dominated level. -/
namespace Traffic.V2.Dyadic.Data
open Real

variable (d : Data)

theorem chance_high_offset :
    d.P.chance (fun u => d.C.X u < Schedule.h d.C - log (d.b - d.T.τ)) ≤
      exp (-d.κ * d.δ / 2) := by
  have ha : 0 < 1 - 2 * d.δ := by linarith [d.hs]
  have hb : 0 < d.b - d.T.τ := by linarith [d.limits.1, d.limits.2.1]
  have hsmall : d.δ ^ 2 ≤ d.δ / 100 := by nlinarith [d.hd, d.hs]
  have hg := log_le_sub_one_of_pos (div_pos ha hb)
  rw [log_div ha.ne' hb.ne'] at hg
  have hq : (1 - 2 * d.δ) / (d.b - d.T.τ) ≤ 1 - (d.δ - d.T.τ) := by
    rw [div_le_iff₀ hb]
    have hm := mul_le_mul_of_nonneg_left
      (show d.b - d.T.τ ≤ 1 by linarith [d.limits.2.2, d.T.step_pos])
      (show 0 ≤ d.δ - d.T.τ by linarith [d.fine, d.hd])
    unfold b at hm ⊢
    linarith
  rw [show -d.κ * d.δ / 2 = -d.κ * (d.δ / 2) by ring]
  refine Offsets.chance_below (K := d.clip) d.hd d.hκ d.sizes.hν
    (x := log (1 - 2 * d.δ) - log (d.b - d.T.τ)) (half_pos d.hd).le ?_
  have hmesh : d.C.ν ≤ d.δ ^ 2 := d.sizes.mesh
  linarith [d.fine, d.hd]

theorem chance_high_level (lev : ℕ → ℕ)
    (hlev : ∀ u ∈ d.P.S, (lev u : ℝ) * d.T.τ ≤
      max d.T.τ (exp (Schedule.h d.C - d.C.X u))) :
    d.P.chance (fun u => d.b < (lev u : ℝ) * d.T.τ + d.T.τ) ≤
      exp (-d.κ * d.δ / 2) := by
  refine le_trans (d.P.sub ?_) d.chance_high_offset
  intro u hu hh
  have ht : d.T.τ ≤ d.b - d.T.τ := by linarith [d.limits.1, d.limits.2.1]
  have he : d.b - d.T.τ < exp (Schedule.h d.C - d.C.X u) :=
    (lt_max_iff.mp ((sub_lt_iff_lt_add.mpr hh).trans_le (hlev u hu))).resolve_left ht.not_gt
  have hl := log_lt_log (d.T.step_pos.trans_le ht) he
  rw [log_exp] at hl
  linarith

end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.chance_high_offset
#print axioms Traffic.V2.Dyadic.Data.chance_high_level
