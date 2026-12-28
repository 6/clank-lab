import PairResponse

/-! Keep the actual clock level between the two response cutoffs.
This also covers the earlier part of a pinned interval. -/
namespace Traffic.V2.LevelWeights.Params
noncomputable section
open Real
variable (s : Params) {T X : ℝ} {q : ℕ}

theorem next_clock (weak : Bool)
    (hh : s.p (s.clockLevel weak T X) ≤ s.U/2) :
    exp (T-X-s.ν) ≤ s.p (s.clockLevel weak T X) + s.τ := by
  let l := s.clockLevel weak T X
  have hl : 1 ≤ l := (s.clockLevel_range ..).1
  have hL : l < s.L := by
    have hu : l ≤ s.L := (s.clockLevel_range ..).2
    refine lt_of_le_of_ne hu ?_
    intro he
    change s.p l ≤ _ at hh
    rw [he,p,s.cap_eq] at hh
    linarith only [s.hU,hh]
  have ht : T ≤ X + Band.roundedLog s.ν (s.p (l+1)) := by
    by_contra! he
    have h := (s.le_clockLevel_iff weak T X (l := l+1) (by omega) hL).mpr
      (by split; exact he.le; exact he)
    exact (Nat.lt_succ_self l).not_ge h
  change _ ≤ s.p l + s.τ
  rw [← s.succ,← le_log_iff_exp_le (show 0 < s.p (l+1) by
    rw [s.succ]; exact add_pos_of_nonneg_of_pos (s.p_nn _) s.ht)]
  linarith only [ht,(Band.roundedLog_bounds s.hn (s.p (l+1))).2]

theorem pay_response (hl : 3*s.ξ ≤ s.p q) (hu : s.p q ≤ s.U/2) :
    s.p q ≤ (s.p q + 2*s.c) * s.r q := by
  rcases le_total (s.c + s.ξ) (s.p q) with h|h
  · rw [r,Response.R_one s.hc s.hU h hu,mul_one]
    linarith only [s.hc]
  have hr : s.p q - s.ξ ≤ s.r q * s.c := by
    rw [r,Response.R,Response.cap_one s.hU hu,mul_one]
    exact (div_le_iff₀ s.hc).mp
      (le_min ((div_le_one s.hc).mpr (by linarith only [h])) (le_max_right _ _))
  linarith only [hr,hl,s.hx,mul_nonneg (s.p_nn q) (s.r_unit q).1]

end
end Traffic.V2.LevelWeights.Params

namespace Traffic.V2.Dyadic.Data
noncomputable section
open Real Schedule DyadLaw
variable {d : Data} (a : Scale d) {r : ℝ} {k j B u : ℕ} {z : ℤ} {i : Fin d.g.m}
    (ties : Fin d.g.m → Bool)

def Scale.nearFloor (a : Scale d) (r : ℝ) : Prop :=
  4*a.ξ ≤ exp (log r - d.δ^2 - 20 * log (n d.N) - d.C.ν)

theorem Scale.half_from (ht : d.runningFrom r k j B z) (hi : d.inBlock k B i)
    (hu : ¬d.outer u) :
    a.params.p ((a.atKey k j B z ties).level i u) ≤ a.params.U/2 := by
  rw [a.atKey_eq ties hi]
  refine (a.params.p_clockLevel_le ..).trans (max_le ?_ ?_)
  · linarith only [a.params.tiny,a.params.xc,a.params.cu,a.params.ht]
  exact (exp_le_exp.mpr (sub_le_sub (ht i hi).2 le_rfl)).trans (d.tail_half hu)

theorem Scale.near_range (ht : d.runningFrom r k j B z) (hi : d.inBlock k B i)
    (hfl : a.nearFloor r) (hu : ¬d.outer u) :
    3*a.params.ξ ≤ a.params.p ((a.atKey k j B z ties).level i u) ∧
    a.params.p ((a.atKey k j B z ties).level i u) ≤ a.params.U/2 := by
  have hh := a.half_from ties ht hi hu
  refine ⟨?_,hh⟩
  rw [a.atKey_eq ties hi] at hh ⊢
  have he : 4*a.params.ξ ≤ exp (d.timeAt j z i - d.C.X u - a.params.ν) :=
    le_trans hfl (exp_le_exp.mpr (sub_le_sub (sub_le_sub (ht i hi).1
      (d.outer_bounds hu).2) le_rfl))
  linarith only [he.trans (a.params.next_clock (ties i) hh),a.params.tiny,a.params.ht]

theorem Scale.anchor_from (hc : 4*a.c ≤ r) (hU : 16 ≤ a.params.U)
    (ht : d.runningFrom r k j B z) (hi : d.inBlock k B i) (hu : d.central u) :
    a.params.r ((a.atKey k j B z ties).level i u) = 1 := by
  rw [a.atKey_eq ties hi]
  let t := d.timeAt j z i
  have hh : a.params.p (a.params.clockLevel (ties i) t (d.C.X u)) ≤ a.params.U/2 := by
    refine (a.params.p_clockLevel_le ..).trans (max_le ?_ ?_)
    · linarith only [a.params.tiny,a.params.xc,a.params.cu,a.params.ht]
    have hn : t ≤ 0 := (ht i hi).2.trans (log_nonpos
      (by change 0 ≤ 1-2*d.δ; linarith [d.hs])
      (by change 1-2*d.δ ≤ 1; linarith [d.hd]))
    exact (exp_le_one_iff.mpr (sub_nonpos.mpr (hn.trans hu.1))).trans (by linarith)
  refine Response.R_one a.params.hc a.params.hU ?_ hh
  change 4*a.params.c ≤ r at hc
  have hr : 0 < r := by linarith only [hc,a.params.hc]
  have he : r * (1/2) ≤ exp (t - d.C.X u - a.params.ν) := by
    have h : 1/2 ≤ exp (-d.δ^2 - d.δ/4 - d.C.ν) := by
      refine le_trans ?_ (add_one_le_exp _)
      have hν : d.C.ν ≤ d.δ^2 := d.sizes.mesh
      nlinarith only [hν,d.hd,d.hs]
    refine (mul_le_mul_of_nonneg_left h hr.le).trans ?_
    conv_lhs => lhs; rw [← exp_log hr]
    rw [← exp_add,exp_le_exp]
    change _ ≤ d.timeAt j z i - d.C.X u - d.C.ν
    linarith only [(ht i hi).1,hu.2]
  linarith only [he.trans (a.params.next_clock (ties i) hh),a.params.tiny,
    a.params.xc,a.params.hx,hc]

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.LevelWeights.Params.pay_response
#print axioms Traffic.V2.Dyadic.Data.Scale.near_range
#print axioms Traffic.V2.Dyadic.Data.Scale.anchor_from
