import ReplayEvent
import KeptPin

/-! At any key in a retained window all clocks of the block are
running. For a predecessor that passed the cutoff, the entire transfer
from the pin to the current level can be restored by resampling. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Finset Schedule Margins Real DyadLaw
variable {d : Data} {w : DyadLaw.Sample} {x : Fin d.g.m → ℕ} {i : Fin d.g.m}
    {z : ℤ} {r : ℝ} {p u : ℕ}

theorem in_pair (hs : ¬Schedule.skip d.C (d.B w) i) :
    d.inBlock (k d.N w.1) (block d.C.D (k d.N w.1) i) (pred i) ∧
    d.inBlock (k d.N w.1) (block d.C.D (k d.N w.1) i) i :=
  ⟨⟨pred_suffix hs,(pred_block hs).symm⟩,le_of_not_gt (fun h => hs (Or.inl h)),rfl⟩

theorem window_running (hw : w ∈ d.Q.S) (hs : ¬Schedule.skip d.C (d.B w) i)
    (hy : d.windowAt w i z) :
    d.running (k d.N w.1) (d.speedIndex w) (block d.C.D (k d.N w.1) i) z := by
  intro j hj
  have hd := (in_pair hs).2.1
  have hk := k_pos d.N w.1
  have h₁ : (j.val:ℝ) < i.val + (k d.N w.1:ℝ) :=
    by exact_mod_cast Margins.close hk hj.1 hd hj.2
  have h₂ : (i.val:ℝ) < j.val + (k d.N w.1:ℝ) :=
    by exact_mod_cast Margins.close hk hd hj.1 hj.2.symm
  have hkr : (0:ℝ) < k d.N w.1 := by exact_mod_cast hk
  have hv : (d.speedIndex w:ℝ)*d.C.ν * k d.N w.1 < d.δ^2 :=
    (lt_div_iff₀ hkr).mp (ranges d.hd hw).1.2
  have hn : 0 ≤ (d.speedIndex w:ℝ)*d.C.ν := mul_nonneg (Nat.cast_nonneg _) d.sizes.hν.le
  obtain ⟨hl,hu⟩ := hy
  unfold timeAt at hl hu ⊢
  constructor
  · linarith only [hl,hv,mul_le_mul_of_nonneg_left h₁.le hn]
  · linarith only [hu,hv,mul_le_mul_of_nonneg_left h₂.le hn,sq_nonneg d.δ]

theorem Scale.interior_parent (a : Scale d)
    (hχ : d.χ = fun u => Ramp.χ d.δ (d.C.X u)) (hw : w ∈ d.Q.S)
    (hx : x ∈ d.offsets.S) (hn : d.siteWeight w i x z ≠ 0)
    (hτ : d.C.τ ≤ r/6) (hr : 8*r ≤ d.δ) (hp : p ∈ PinMass.levels r d.C.τ)
    (hu : u ∈ Ico p (a.parentLevel w x i z)) :
    d.Interior r (d.timeAt (d.speedIndex w) z (pred i)) u := by
  obtain ⟨hs,hy,_,hc⟩ := siteWeight_ne hn
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hu
  have ht := (window_running hw hs hy (pred i) (in_pair hs).1).2
  have hb := (d.pin_range hτ (by linarith [d.hs]) hp).1.trans h₁
  have hcap := h₂.le.trans (a.parent_bounds hχ hx hn).2.2
  have hfl := ((PinMass.mem_levels d.sizes.ht hτ).mp hp).1.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₁) d.sizes.ht.le)
  refine ⟨hb,hcap,ht,hfl,?_⟩
  have hχ' : 0 < Ramp.χ d.δ (d.C.X (x (pred i))) :=
    lt_of_lt_of_eq hc (congrFun hχ _)
  apply le_trans (Ramp.χ_support d.hd hχ').1.le
  rw [Ramp.X,le_sub_iff_add_le]
  unfold parentLevel frozen at h₂
  rw [a.atKey_eq (winTies i) (in_pair hs).1] at h₂
  have he := (a.params.le_clockLevel_iff _ _ _ hb hcap).mp h₂.le
  split at he
  · exact he
  · exact he.le

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.window_running
#print axioms Traffic.V2.Dyadic.Data.Scale.interior_parent
