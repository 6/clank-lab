import TickMass
import ClockLevel
import ClipRange

/-! A strict test at a clock key becomes a weak test with one extra tick
of offset. The top and bottom levels include the clipped tails. -/
namespace Traffic.V2.LevelWeights.Params
noncomputable section
open Real Finset Offsets

variable (s : Params) {K i : ℕ} {T : ℝ} {z : ℤ}

private theorem tick_iff {ν : ℝ} (hv : 0 < ν) (hT : T = (z : ℝ)*ν)
    (K i : ℕ) (p : ℝ) :
    point ν K i + Band.roundedLog ν p < T ↔
      point ν K (i+1) + Band.roundedLog ν p ≤ T := by
  let y : ℤ := i - (K:ℤ) + ⌈log p / ν⌉
  have he : point ν K i + Band.roundedLog ν p = (y:ℝ) * ν := by
    unfold point y Band.roundedLog
    push_cast
    ring
  rw [point_succ, add_right_comm, he, hT,
    show (y:ℝ)*ν + ν = ((y+1:ℤ):ℝ)*ν by push_cast; ring,
    mul_lt_mul_iff_left₀ hv, mul_le_mul_iff_left₀ hv]
  exact_mod_cast (show y < z ↔ y+1 ≤ z by omega)

theorem clock_tick (hw : LawCell.wide s K) (hT : T = (z : ℝ)*s.ν)
    (ht : T ≤ 0) (hc : 2*s.c ≤ exp (T-s.m-s.ν)) (hi : i ∈ S K) :
    s.clockLevel false T (point s.ν K i) =
      s.clockLevel true T (point s.ν K (tick K i)) := by
  have h (l : ℕ) (hl : 2 ≤ l) (hL : l ≤ s.L) :
      l ≤ s.clockLevel false T (point s.ν K i) ↔
        l ≤ s.clockLevel true T (point s.ν K (tick K i)) := by
    rw [s.le_clockLevel_iff _ _ _ hl hL, s.le_clockLevel_iff _ _ _ hl hL]
    change point s.ν K i + Band.roundedLog s.ν (s.p l) < T ↔
      point s.ν K (tick K i) + Band.roundedLog s.ν (s.p l) ≤ T
    have hlo : s.τ ≤ s.p l := le_mul_of_one_le_left s.ht.le
      (by exact_mod_cast (by omega : 1 ≤ l))
    by_cases hz : i = 0
    · subst i
      have hu : s.p l ≤ s.U :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hL) s.ht.le).trans_eq s.cap_eq
      have hc' := (log_le_iff_le_exp (mul_pos zero_lt_two s.hc)).mpr hc
      rw [show tick K 0 = 0 from rfl, point_zero]
      have hlt : -(K*s.ν) + Band.roundedLog s.ν (s.p l) < T := by
        linarith only [hw.1, hc', log_le_log (s.ht.trans_le hlo) hu,
          (Band.roundedLog_bounds s.hn (s.p l)).2]
      exact iff_of_true hlt hlt.le
    by_cases hm : i = 2*K
    · subst i
      rw [show tick K (2*K) = 2*K by simp [tick, hz], point_last]
      have hlt : T < K*s.ν + Band.roundedLog s.ν (s.p l) := by
        linarith only [hw.2, ht, log_le_log s.ht hlo, (Band.roundedLog_bounds s.hn (s.p l)).1]
      exact iff_of_false hlt.le.not_gt hlt.not_ge
    have hi' : i < 2*K+1 := mem_range.mp hi
    rw [tick, ite_eq_right hz, min_eq_right (by omega)]
    exact tick_iff s.hn hT _ _ _
  have ha := s.clockLevel_range false T (point s.ν K i)
  have hb := s.clockLevel_range true T (point s.ν K (tick K i))
  apply le_antisymm
  · rcases ha.1.eq_or_lt with h1|h1
    · exact h1.ge.trans hb.1
    exact (h _ h1 ha.2).mp le_rfl
  · rcases hb.1.eq_or_lt with h1|h1
    · exact h1.ge.trans ha.1
    exact (h _ h1 hb.2).mpr le_rfl

theorem clock_mass (hw : LawCell.wide s K) (hT : T = (z : ℝ)*s.ν)
    (ht : T ≤ 0) (hc : 2*s.c ≤ exp (T-s.m-s.ν)) (hm : s.m ≤ 0)
    (hk : 0 < K) (l : ℕ) :
    LawCell.μ s K (fun i => s.clockLevel false T (point s.ν K i)) l ≤
      tickCost s.γ s.κ s.ν *
        LawCell.μ s K (fun i => s.clockLevel true T (point s.ν K i)) l := by
  let F (i : ℕ) := if s.clockLevel true T (point s.ν K i) = l then (1:ℝ) else 0
  have hb := tick_sum s.hg s.hk s.hn hm hk F (fun i => by unfold F; split <;> simp)
  unfold LawCell.μ
  simp only [F, mul_ite, mul_one, mul_zero, ← sum_filter] at hb
  refine le_trans (le_of_eq (sum_congr ?_ fun _ _ => rfl)) hb
  apply filter_congr
  intro i hi
  simp only [s.clock_tick hw hT ht hc hi]

end
end Traffic.V2.LevelWeights.Params

#print axioms Traffic.V2.LevelWeights.Params.clock_tick
#print axioms Traffic.V2.LevelWeights.Params.clock_mass
