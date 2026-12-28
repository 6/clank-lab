import KeyMass
import Ramp
import Isolated

/-! Compute the entire vector of post-step weights at a fixed stamp.
A positive ramp determines an interior atom. In particular one can
use the same formula on both sides of the clipped offset range. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Real Schedule Finset

variable (d : Data) (j : ℕ) (i : Fin d.g.m) (z : ℤ) (l : ℕ)

def eventX := Ramp.X d.C.ν (d.timeAt j z i) (l*d.C.τ)

theorem eventX_eq (u : ℕ) : d.eventX j i (d.keyAt j (i,l) u) l = d.C.X u := by
  unfold eventX Ramp.X
  rw [show d.timeAt j (d.keyAt j (i,l) u) i = _ from
    keyAt_time j u (i,l) (fun _ => 0)]
  simp [y]

theorem eventX_inside (hc : 1 < d.clip*d.C.ν)
    (hx : 0 < Ramp.χ d.δ (d.eventX j i z l)) :
    ∃ u, 0 < u ∧ u < 2*d.clip ∧ d.keyAt j (i,l) u = z := by
  let r := z + (d.clip:ℤ) - d.position j (i,l)
  have he : d.eventX j i z l = ((r:ℝ) - d.clip)*d.C.ν := by
    change (z:ℝ)*d.C.ν - (j*d.C.ν)*i.val - (d.height l:ℝ)*d.C.ν = _
    unfold r position
    push_cast
    ring
  obtain ⟨h₁,h₂⟩ := Ramp.χ_support d.hd hx
  rw [he,sub_mul] at h₁ h₂
  have h₃ : 0 ≤ d.δ^3 := by have := d.hd; positivity
  have hr : 0 < (r:ℝ) := pos_of_mul_pos_left (by linarith [d.hs]) d.sizes.hν.le
  have hr' : (r:ℝ) < 2*d.clip := lt_of_mul_lt_mul_right
    (by linarith [d.hs]) d.sizes.hν.le
  have hp : (0:ℤ) < r := by exact_mod_cast hr
  have hu : r < 2*(d.clip:ℤ) := by exact_mod_cast hr'
  refine ⟨r.toNat,by omega,by omega,?_⟩
  unfold keyAt
  omega

theorem keyMass_eq (hc : 1 < d.clip*d.C.ν)
    (hχ : d.χ = fun u => Ramp.χ d.δ (d.C.X u)) :
    d.keyMass j (i,l) z =
      d.C.ν * Ramp.amplitude (1/d.δ^2) d.κ d.C.ν *
        exp ((1/d.δ^2)*(-d.δ/4 - d.eventX j i z l)) *
          Ramp.χ d.δ (d.eventX j i z l) := by
  have hχ' : ∀ u, d.C.χ u = Ramp.χ d.δ (d.C.X u) := congrFun hχ
  rcases (Ramp.χ_nonneg d.δ (d.eventX j i z l)).eq_or_lt with hx | hx
  · rw [← hx, mul_zero]
    apply sum_eq_zero
    intro u hu
    have he := (mem_filter.mp hu).2
    rw [hχ', ← d.eventX_eq j i l, he, ← hx, mul_zero]
  obtain ⟨u,hu,hk,rfl⟩ := d.eventX_inside j i z l hc hx
  rw [eventX_eq] at hx
  have hS : u ∈ d.P.S := mem_range.mpr (Nat.lt_succ_of_lt hk)
  have hm : -d.δ/4 ≤ Offsets.point d.C.ν d.clip u :=
    (le_add_of_nonneg_right (by have := d.hd; positivity : 0 ≤ d.δ^3)).trans
      (Ramp.χ_support d.hd hx).1.le
  rw [d.mass_at j (i,l) hS, hχ',eventX_eq]
  exact congrArg (fun v => v * Ramp.χ d.δ (d.C.X u))
    (Ramp.mass_eq (γ := 1/d.δ^2) (κ := d.κ) d.sizes.hν hu hk hm)

theorem eventWeight_eq (hc : 1 < d.clip*d.C.ν)
    (hχ : d.χ = fun u => Ramp.χ d.δ (d.C.X u)) :
    d.eventWeight j i z l = d.C.ν *
      Ramp.w d.δ d.C.ν (Ramp.amplitude (1/d.δ^2) d.κ d.C.ν)
        (d.timeAt j z i) (l*d.C.τ) := by
  rw [eventWeight,keyMass_eq _ _ _ _ _ hc hχ,Ramp.w,eventX]
  ring


theorem eventWeight_zero (hc : 1 < d.clip*d.C.ν)
    (hχ : d.χ = fun u => Ramp.χ d.δ (d.C.X u))
    (ht : d.timeAt j z i ≤ Schedule.h d.C) (hl : d.C.L ≤ l) :
    d.eventWeight j i z l = 0 := by
  have hq := d.sizes.big.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) d.sizes.ht.le)
  have hx : Ramp.χ d.δ (d.eventX j i z l) = 0 := by
    refine le_antisymm (le_of_not_gt fun ha => ?_) (Ramp.χ_nonneg ..)
    have hh := (Ramp.χ_support d.hd ha).1
    unfold eventX Ramp.X at hh
    change d.timeAt j z i ≤ log (1-2*d.δ) at ht
    have hb := (log_nonneg hq).trans (Band.roundedLog_bounds d.sizes.hν _).1
    have h₀ := Real.log_le_sub_one_of_pos (show 0 < 1-2*d.δ by linarith [d.hs])
    linarith only [ht,h₀,hb,hh,d.hd,show 0 ≤ d.δ^3 by have := d.hd; positivity]
  rw [eventWeight,keyMass_eq _ _ _ _ _ hc hχ,hx,mul_zero,mul_zero]

theorem eventWeight_drop (hc : 1 < d.clip*d.C.ν)
    (hχ : d.χ = fun u => Ramp.χ d.δ (d.C.X u))
    (hf : fineClock d.C) (hl : 1 ≤ l) (hu : l ≤ d.C.L) :
    d.eventWeight j i z l - d.eventWeight j i z (l+1) ≤
      d.C.ν * (2 * (1/d.δ^2) * d.C.τ / d.δ^3) := by
  have hp : 0 < (l:ℝ)*d.C.τ := mul_pos (by exact_mod_cast (show 0 < l by omega) : (0:ℝ) < l) d.sizes.ht
  have hmesh : d.C.ν * (l*d.C.τ) ≤ d.C.τ := by
    refine le_trans ?_ hf.2.le
    exact mul_le_mul (le_mul_of_one_le_left hf.1.le (le_add_of_nonneg_left (by positivity)))
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) d.sizes.ht.le)
      hp.le (mul_nonneg (by positivity) hf.1.le)
  have hA := Ramp.amplitude_bounds (by have := d.hd; positivity : 0 < 1/d.δ^2) d.hκ hf.1
  rw [eventWeight_eq _ _ _ _ _ hc hχ,eventWeight_eq _ _ _ _ _ hc hχ,
    Nat.cast_add,Nat.cast_one, add_mul, one_mul, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (Ramp.w_drop d.hd hf.1 hp d.sizes.ht.le hmesh
      hA.1 hA.2 _) hf.1.le

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.keyMass_eq
#print axioms Traffic.V2.Dyadic.Data.eventWeight_eq
#print axioms Traffic.V2.Dyadic.Data.eventWeight_zero
#print axioms Traffic.V2.Dyadic.Data.eventWeight_drop
