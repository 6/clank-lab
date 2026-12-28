import EntryMass
import BlockClock
import Ramp

/-! Resample in the interior of a clock cell. The entire interval
lies on the side with the fixed decay rate. Both tests at equality
then produce the same level. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Finset Real Schedule
open scoped Classical
variable (d : Data) (r T : ℝ) (l : ℕ)

structure Interior : Prop where
  two : 2 ≤ l
  cap : l ≤ d.C.L
  late : T ≤ Schedule.h d.C
  floor : r ≤ l*d.C.τ
  edge : -d.δ/4 + d.δ^3 ≤ Ramp.X d.C.ν T (l*d.C.τ)

def replay : Finset ℕ :=
  d.P.S.filter fun u =>
    Ramp.X d.C.ν T (l*d.C.τ) - d.C.τ/4 < d.C.X u ∧
    d.C.X u ≤ Ramp.X d.C.ν T (l*d.C.τ) - d.C.ν

def payRate := d.C.τ/5 * PinMass.c d.δ r

theorem payRate_pos : 0 < d.payRate r :=
  mul_pos (div_pos d.sizes.ht (by norm_num)) (PinMass.c_pos d.hd _)

variable {d r T l}

theorem Interior.pos (h : d.Interior r T l) : 0 < l*d.C.τ :=
  mul_pos (Nat.cast_pos.mpr (show 0 < l from lt_of_lt_of_le (by decide) h.two)) d.sizes.ht

theorem Interior.one (h : d.Interior r T l) : l*d.C.τ ≤ 1 := by
  have hx := le_trans (le_add_of_nonneg_right (pow_nonneg d.hd.le 3)) h.edge
  apply Band.level_le_one d.hd d.hs hx h.pos (Band.roundedLog_bounds d.sizes.hν _).1
  rw [Ramp.X,sub_add_cancel]
  exact h.late

theorem Interior.replay_mass (h : d.Interior r T l) (hr : 0 < r)
    (hκ : 1/d.δ^2 ≤ d.κ) (hc : 1 < d.clip*d.C.ν) (hc' : 1 - log r < d.clip*d.C.ν)
    (hf : d.C.τ ≤ d.δ^3) (hm : d.C.ν ≤ d.C.τ/100) :
    d.payRate r ≤ ∑ u ∈ d.replay T l, d.P.μ u := by
  let X := Ramp.X d.C.ν T (l*d.C.τ)
  have ha : -d.δ/4 ≤ X - d.C.τ/4 := by
    change -d.δ/4 ≤ Ramp.X _ _ _ - _
    linarith [h.edge,d.sizes.ht]
  have hb : X - d.C.ν ≤ 1 - log r := by
    have hu : T ≤ 0 := h.late.trans (Real.log_nonpos
      (by change 0 ≤ 1 - 2*d.δ; linarith [d.hs])
      (by change 1 - 2*d.δ ≤ 1; linarith [d.hd]))
    unfold X Ramp.X
    linarith [log_le_log hr h.floor,(Band.roundedLog_bounds d.sizes.hν (l*d.C.τ)).1,d.sizes.hν]
  have m := d.interval_mass hκ hc hc' ha hb (by linarith [d.sizes.ht])
  rw [← sum_filter] at m
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith [d.sizes.ht])
    (PinMass.c_pos d.hd r).le) m

theorem Interior.cool (h : d.Interior r T l) (hf : d.C.τ ≤ d.δ^3)
    {u : ℕ} (hu : u ∈ d.replay T l) : ¬d.hot u := by
  have ha : 0 < 1 - 2*d.δ := by linarith [d.hs]
  have hb : 0 < 1 - d.δ := by linarith [d.hs]
  have hg : d.δ ≤ (1 - d.δ - (1 - 2*d.δ)) / (1 - d.δ) :=
    (le_div_iff₀ hb).mpr (by nlinarith [sq_nonneg d.δ])
  apply not_lt.mpr
  change log (1 - 2*d.δ) - log (1-d.δ) ≤ d.C.X u
  linarith only [hg.trans (Band.log_gap ha hb), (mem_filter.mp hu).2.1, h.edge, hf, d.hd, d.sizes.ht]

theorem Interior.clock (h : d.Interior r T l) (a : Scale d) (weak : Bool)
    (hm : d.C.ν ≤ d.C.τ/100) {u : ℕ} (hu : u ∈ d.replay T l) :
    a.params.clockLevel weak T (d.C.X u) = l := by
  obtain ⟨hl,hh⟩ := (mem_filter.mp hu).2
  unfold Ramp.X at hl hh
  have hi : d.C.X u + Band.roundedLog d.C.ν (l*d.C.τ) < T := by
    linarith only [hh,d.sizes.hν]
  apply le_antisymm _ ((a.params.le_clockLevel_iff weak T (d.C.X u) h.two h.cap).mpr ?_)
  · by_contra! hc
    have hL : l+1 ≤ a.params.L := Nat.le_trans hc (a.params.clockLevel_range ..).2
    have hnext := (a.params.le_clockLevel_iff weak T (d.C.X u)
      (show 2 ≤ l+1 by have := h.two; omega) hL).mp hc
    have he : d.C.X u + Band.roundedLog d.C.ν (((l+1:ℕ):ℝ)*d.C.τ) ≤ T := by
      split at hnext
      · exact hnext
      · exact hnext.le
    let p := l*d.C.τ
    have hp : 0 < p := h.pos
    have hq := add_pos hp d.sizes.ht
    have hsmall : p + d.C.τ ≤ 2 := by linarith [show p ≤ 1 from h.one,d.limits.2.1,
      show d.C.τ = d.T.τ from rfl]
    have hgap : d.C.τ/2 ≤ log (p+d.C.τ) - log p :=
      le_trans ((le_div_iff₀ hq).mpr (by nlinarith [d.sizes.ht])) (Band.log_gap hp hq)
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at he
    unfold p at hgap
    linarith only [hl,he,hm,hgap,d.sizes.ht,(Band.roundedLog_bounds d.sizes.hν (l*d.C.τ)).2,
      (Band.roundedLog_bounds d.sizes.hν (l*d.C.τ+d.C.τ)).1]
  · split
    · exact hi.le
    · exact hi

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.Interior.replay_mass
#print axioms Traffic.V2.Dyadic.Data.Interior.cool
#print axioms Traffic.V2.Dyadic.Data.Interior.clock
