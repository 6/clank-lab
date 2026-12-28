import BlockClock
import PinMass
import Ramp

/-! A single donor endpoint, independent of the offsets and the
uniformly random pin. It is below every retained predecessor. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Real Schedule
variable (d : Data) {r : ℝ} {p : ℕ}

def donor := ⌊(d.δ/4) / d.C.τ⌋₊

theorem donor_size :
    d.donor * d.C.τ ≤ d.δ/4 ∧ d.δ/4 < ((d.donor:ℝ)+1) * d.C.τ := by
  have := d.hd
  exact ⟨(le_div_iff₀ d.sizes.ht).mp (Nat.floor_le (by have := d.sizes.ht; positivity)),
    (div_lt_iff₀ d.sizes.ht).mp (Nat.lt_floor_add_one _)⟩

theorem donor_band : d.δ/5 ≤ d.donor*d.C.τ ∧ 2 ≤ d.donor ∧ d.donor ≤ d.C.L := by
  have ht : d.C.τ ≤ d.δ/100 := d.sizes.fine.trans (by
    nlinarith only [d.hd,d.hs] : d.δ^2 ≤ d.δ/100)
  have hb : d.δ/5 ≤ d.donor*d.C.τ := by linarith [d.donor_size.2,d.hd]
  refine ⟨hb,?_,?_⟩
  · suffices (2:ℝ) ≤ d.donor by exact_mod_cast this
    apply le_of_mul_le_mul_right _ d.sizes.ht
    linarith [d.hd]
  suffices (d.donor:ℝ) ≤ d.C.L by exact_mod_cast this
  apply le_of_mul_le_mul_right _ d.sizes.ht
  linarith [d.donor_size.1,d.hs,d.sizes.big]

theorem donor_pin (hs : d.C.τ ≤ r/6) (hr : 8*r ≤ d.δ) (hp : p ∈ PinMass.levels r d.C.τ) :
    1 ≤ p ∧ p ≤ d.donor ∧ (p:ℝ)*d.C.τ ≤ 3*r/2 := by
  obtain ⟨hl,hu⟩ := (PinMass.mem_levels d.sizes.ht hs).mp hp
  refine ⟨?_,?_,hu⟩
  · suffices (1:ℝ) ≤ p by exact_mod_cast this
    apply le_of_mul_le_mul_right _ d.sizes.ht
    linarith [d.sizes.ht]
  suffices (p:ℝ) ≤ d.donor by exact_mod_cast this
  apply le_of_mul_le_mul_right _ d.sizes.ht
  linarith [d.donor_band.1,d.hd]

theorem donor_margin {u : ℕ} (hx : d.C.X u ≤ d.δ/4) :
    d.C.X u + Band.roundedLog d.C.ν (d.donor*d.C.τ) < log d.δ - d.δ^2 := by
  let q := (d.donor:ℝ)*d.C.τ
  have hq : 0 < q := lt_of_lt_of_le (by have := d.hd; positivity) d.donor_band.1
  have hn : q/d.δ ≤ 1/4 := (div_le_iff₀ d.hd).mpr (by
    change (d.donor:ℝ)*d.C.τ ≤ _
    linarith [d.donor_size.1])
  have hlog := log_le_sub_one_of_pos (div_pos hq d.hd)
  rw [log_div hq.ne' d.hd.ne'] at hlog
  have hν : d.C.ν ≤ d.δ^2 := d.sizes.mesh
  have hh : d.δ^2 ≤ d.δ/100 := by nlinarith [d.hd,d.hs]
  linarith only [hlog,hν,hh,d.hs,hn,hx,(Band.roundedLog_bounds d.sizes.hν q).2]

theorem donor_early {u : ℕ} (hx : d.C.X u ≤ d.δ/4) :
    d.C.X u + Band.roundedLog d.C.ν (d.donor*d.C.τ) < log d.δ :=
  (d.donor_margin hx).trans_le (sub_le_self _ (sq_nonneg _))

theorem donor_clock (a : Scale d) (weak : Bool) {t : ℝ} {u : ℕ}
    (ht : log d.δ ≤ t) (hx : d.C.X u ≤ d.δ/4) :
    d.donor ≤ a.params.clockLevel weak t (d.C.X u) := by
  rw [a.params.le_clockLevel_iff _ _ _ d.donor_band.2.1 d.donor_band.2.2]
  have h := (d.donor_early hx).trans_le ht
  split
  · exact h.le
  · exact h

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.donor_band
#print axioms Traffic.V2.Dyadic.Data.donor_margin
#print axioms Traffic.V2.Dyadic.Data.donor_pin
#print axioms Traffic.V2.Dyadic.Data.donor_clock
