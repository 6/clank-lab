import DonorLevel
import StampOwn

/-! Geometry for the adjacent transfer at a retained site. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Real Schedule Finset DyadLaw Margins
variable {d : Data} (a : Scale d) (w : DyadLaw.Sample) (x : Fin d.g.m → ℕ)
    (i : Fin d.g.m) (z : ℤ)

def Scale.parentLevel : ℕ :=
  (a.frozen (k d.N w.1) (d.speedIndex w) i z).level (pred i) (x (pred i))

theorem siteWeight_nn : 0 ≤ d.siteWeight w i x z := by
  unfold siteWeight
  split
  · exact (d.weight _).1
  · exact le_rfl

variable {w i z x}

theorem siteWeight_ne (hn : d.siteWeight w i x z ≠ 0) :
    ¬Schedule.skip d.C (d.B w) i ∧ d.windowAt w i z ∧ d.pairAllowed i x ∧
    0 < d.C.χ (x (pred i)) := by
  unfold siteWeight at hn
  split at hn
  · rename_i h
    exact ⟨h.1,h.2.1,h.2.2,lt_of_le_of_ne (d.weight _).1 (Ne.symm hn)⟩
  exact (hn rfl).elim

theorem pred_suffix (hn : ¬Schedule.skip d.C (d.B w) i) : d.C.D ≤ (pred i).val := by
  have hi := le_of_not_gt (fun h => hn (Or.inl h) : ¬i.val < d.C.D)
  have h := pred_adjacent hn
  by_contra! hu
  have he : i.val - d.C.D = 0 := by omega
  exact hn (Or.inr (Or.inl (by simp [slot,he])))

theorem Scale.baseRow_has (hw : w ∈ d.Q.S) (hx : x ∈ d.offsets.S)
    (i : Fin d.g.m) (z : ℤ) : d.g.has (a.baseRow w x i z) := by
  let f := a.frozen (k d.N w.1) (d.speedIndex w) i z
  have hr : a.params.Ready d.T.D (f.row x) :=
    fun p _ => f.bounds p _ (Fintype.mem_piFinset.mp hx p)
  exact hr.grid a.grid (d.prefix_mem w hw)

theorem Scale.parent_bounds (hχ : d.χ = fun u => Ramp.χ d.δ (d.C.X u))
    (hx : x ∈ d.offsets.S) (hn : d.siteWeight w i x z ≠ 0) :
    a.baseRow w x i z (pred i) = (a.parentLevel w x i z : ℝ)*d.C.τ ∧
    d.donor ≤ a.parentLevel w x i z ∧ a.parentLevel w x i z ≤ d.C.L := by
  obtain ⟨hs,hy,_,hc⟩ := siteWeight_ne hn
  have hd := pred_suffix hs
  refine ⟨ite_eq_right (Nat.not_lt.mpr hd),?_,((a.frozen (k d.N w.1)
    (d.speedIndex w) i z).bounds _ _ (Fintype.mem_piFinset.mp hx (pred i))).2⟩
  have hl : log d.δ ≤ d.timeAt (d.speedIndex w) z i := hy.1
  have hu : d.timeAt (d.speedIndex w) z i ≤ Schedule.h d.C :=
    hy.2.trans (sub_le_self _ (by positivity))
  have hχ' : 0 < Ramp.χ d.δ (d.C.X (x (pred i))) :=
    lt_of_lt_of_eq hc (congrFun hχ _)
  have hcut := (Ramp.χ_support d.hd hχ').2.le
  have hi : (pred i).val ≤ i.val := (Nat.le_succ _).trans (pred_adjacent hs).le
  have hb : block d.C.D (k d.N w.1) (pred i) ≤ block d.C.D (k d.N w.1) i :=
    Nat.div_le_div_right (Nat.sub_le_sub_right hi _)
  simp only [parentLevel,frozen,atKey,ite_eq_right (not_lt.mpr hd)]
  split
  · exact d.donor_clock a _ (hl.trans hu) hcut
  next h =>
    rw [ite_eq_left (le_antisymm hb (le_of_not_gt h))]
    apply d.donor_clock a _ _ hcut
    exact hl.trans (sub_le_sub_left
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi)
        (mul_nonneg (Nat.cast_nonneg _) d.sizes.hν.le)) _)

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.siteWeight_nn
#print axioms Traffic.V2.Dyadic.Data.Scale.baseRow_has
#print axioms Traffic.V2.Dyadic.Data.Scale.parent_bounds
