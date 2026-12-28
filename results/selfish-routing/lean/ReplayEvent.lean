import ReplayCell
import StampRamp
import DonorRow

/-! A post-step level with nonzero mass, and the level immediately
before it, both have interior cells. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Real Finset Schedule DyadLaw
variable {d : Data} {w : DyadLaw.Sample} {j : ℕ} {i : Fin d.g.m} {z : ℤ} {q : ℕ}
    {r : ℝ}

theorem mass_support (hc : 1 < d.clip*d.C.ν)
    (hχ : d.χ = fun u => Ramp.χ d.δ (d.C.X u))
    (hm : d.keyMass j (i,q) z ≠ 0) :
    -d.δ/4 + d.δ^3 < d.eventX j i z q ∧ d.eventX j i z q < d.δ/4 := by
  apply Ramp.χ_support d.hd
  refine (Ramp.χ_nonneg ..).lt_of_ne ?_
  intro he
  rw [d.keyMass_eq j i z q hc hχ, ← he, mul_zero] at hm
  exact hm rfl

theorem mass_ceiling (hc : 1 < d.clip*d.C.ν)
    (hχ : d.χ = fun u => Ramp.χ d.δ (d.C.X u)) :
    d.keyMass j (i,q) z ≤ d.C.ν * (1/d.δ^2) := by
  have hd := d.hd
  have hv := d.sizes.hν
  by_cases hm : d.keyMass j (i,q) z = 0
  · rw [hm]
    positivity
  have hs := mass_support hc hχ hm
  have hA := Ramp.amplitude_bounds (by positivity : 0 < 1/d.δ^2) d.hκ hv
  have he : exp ((1/d.δ^2)*(-d.δ/4 - d.eventX j i z q)) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (by linarith only [hs.1,show 0 ≤ d.δ^3 by positivity]))
  rw [d.keyMass_eq j i z q hc hχ]
  have ha := mul_nonneg hv.le hA.1
  exact (mul_le_of_le_one_right (mul_nonneg ha (exp_pos _).le) (Ramp.χ_le_one ..)).trans
    ((mul_le_of_le_one_right ha he).trans (mul_le_mul_of_nonneg_left hA.2 hv.le))

theorem interior_event (hc : 1 < d.clip*d.C.ν)
    (hχ : d.χ = fun u => Ramp.χ d.δ (d.C.X u)) (hr : 8*r ≤ d.δ)
    (hy : d.windowAt w i z) (hq : q ∈ Ico 1 d.C.L)
    (hm : d.keyMass (d.speedIndex w) (i,q+1) z ≠ 0) :
    d.Interior r (d.timeAt (d.speedIndex w) z i) q ∧
      d.Interior r (d.timeAt (d.speedIndex w) z i) (q+1) := by
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hq
  have ht := d.sizes.ht
  have hx := mass_support hc hχ hm
  unfold eventX Ramp.X at hx
  let T := d.timeAt (d.speedIndex w) z i
  have hl : log d.δ ≤ T := hy.1
  have hu : T ≤ Schedule.h d.C := hy.2.trans (sub_le_self _ (by positivity))
  have hp := mul_pos (Nat.cast_pos.mpr (show 0 < q by omega) : (0:ℝ) < q) ht
  have hp' := mul_pos (Nat.cast_pos.mpr (show 0 < q+1 by omega) : (0:ℝ) < (q+1:ℕ)) ht
  have hq' : d.δ/2 < ((q+1:ℕ):ℝ)*d.C.τ := by
    by_contra! hb
    have hb' : (((q+1:ℕ):ℝ)*d.C.τ)/d.δ ≤ 1/2 := (div_le_iff₀ d.hd).mpr (by linarith)
    have he := log_le_sub_one_of_pos (div_pos hp' d.hd)
    rw [log_div hp'.ne' d.hd.ne'] at he
    have hv : d.C.ν ≤ d.δ^2 := d.sizes.mesh
    have hv' : d.C.ν ≤ d.δ := by nlinarith [d.hs,d.hd]
    unfold T at hl
    linarith only [hx.2,hb',he,hv',d.hs,hl,
      (Band.roundedLog_bounds d.sizes.hν (((q+1:ℕ):ℝ)*d.C.τ)).2]
  have ht' : d.C.τ ≤ d.δ/100 := by
    have hf : d.C.τ ≤ d.δ^2 := d.sizes.fine
    nlinarith [d.hd,d.hs]
  have hqp : q*d.C.τ ≤ ((q+1:ℕ):ℝ)*d.C.τ :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ q)) ht.le
  have hqp' : ((q+1:ℕ):ℝ)*d.C.τ = q*d.C.τ + d.C.τ := by push_cast; ring
  have hq₂ : 2 ≤ q := by
    by_contra! h
    have h' : q = 1 := by omega
    rw [h'] at hq'
    norm_num at hq'
    linarith
  refine ⟨⟨hq₂,h₂.le,hu,by linarith only [hr,hq',hqp',ht',d.hd],?_⟩,
    ⟨by omega,h₂,hu,by linarith only [hr,hq',d.hd],hx.1.le⟩⟩
  exact hx.1.le.trans (sub_le_sub_left
    (Band.roundedLog_mono d.sizes.hν hp hp' hqp) _)

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.mass_ceiling
#print axioms Traffic.V2.Dyadic.Data.interior_event
