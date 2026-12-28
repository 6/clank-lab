import PairScreen
import ReplayCell
import KeptPin
import Panel

/-! Restoring two clock cells leaves all other entries equal to
those of the original row, including the constant prefix. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Schedule Margins Function Finset DyadLaw
variable {d : Data} (a : Scale d) {w : DyadLaw.Sample} {x : Fin d.g.m → ℕ}
    {i : Fin d.g.m} {q u c b : ℕ} {z : ℤ} {r : ℝ}

theorem pred_diff (hn : ¬Schedule.skip d.C (d.B w) i) : pred i ≠ i := by
  have h := pred_adjacent hn
  intro he
  rw [he] at h
  omega

theorem Maps.valid (f : Maps d) (hx : x ∈ d.offsets.S) :
    a.params.Ready d.T.D (f.row x) := fun j _ => f.bounds j _ (Fintype.mem_piFinset.mp hx j)

theorem Scale.restore_levels (hn : ¬Schedule.skip d.C (d.B w) i)
    (hm : d.C.ν ≤ d.C.τ/100)
    (hq : d.Interior r (d.timeAt (d.speedIndex w) z i) q)
    (hu : d.Interior r (d.timeAt (d.speedIndex w) z (pred i)) u)
    (hc : c ∈ d.replay (d.timeAt (d.speedIndex w) z i) q)
    (hb : b ∈ d.replay (d.timeAt (d.speedIndex w) z (pred i)) u) :
    let y := (a.frozen (k d.N w.1) (d.speedIndex w) i z).row (replacePair i x c b)
    y i = q ∧ y (pred i) = u := by
  have hi : d.inBlock (k d.N w.1) (block d.C.D (k d.N w.1) i) i :=
    ⟨le_of_not_gt (fun h => hn (Or.inl h)),rfl⟩
  have hj : d.inBlock (k d.N w.1) (block d.C.D (k d.N w.1) i) (pred i) :=
    ⟨pred_suffix hn,(pred_block hn).symm⟩
  constructor
  · simp only [Maps.row,replacePair,update_of_ne (pred_diff hn).symm,update_self,
      frozen,a.atKey_eq (winTies i) hi]
    exact hq.clock a _ hm hc
  · simp only [Maps.row,replacePair,update_self,frozen,a.atKey_eq (winTies i) hj]
    exact hu.clock a _ hm hb

theorem Scale.restore_row (hn : ¬Schedule.skip d.C (d.B w) i)
    (hm : d.C.ν ≤ d.C.τ/100)
    (hq : d.Interior r (d.timeAt (d.speedIndex w) z i) q)
    (hu : d.Interior r (d.timeAt (d.speedIndex w) z (pred i)) u)
    (hc : c ∈ d.replay (d.timeAt (d.speedIndex w) z i) q)
    (hb : b ∈ d.replay (d.timeAt (d.speedIndex w) z (pred i)) u) :
    let y := (a.frozen (k d.N w.1) (d.speedIndex w) i z).row (replacePair i x c b)
    a.params.row d.T.D (d.B w).z y =
      (d.T.panel (n := n d.N) (a.baseRow w x i z) (pred i) i).row u q := by
  obtain ⟨h₁,h₂⟩ := a.restore_levels (x := x) hn hm hq hu hc hb
  have hi : d.T.D ≤ i.val := le_of_not_gt fun j => hn (Or.inl j)
  have hj : d.T.D ≤ (pred i).val := pred_suffix hn
  dsimp only
  change _ = update (update (a.baseRow w x i z) (pred i) (u*d.C.τ)) i (q*d.C.τ)
  funext j
  by_cases h : j = i
  · subst j
    simp only [update_self,LevelWeights.Params.row,
      ite_eq_right (Nat.not_lt.mpr hi),h₁]
    rfl
  by_cases h' : j = pred i
  · subst j
    simp only [update_of_ne h,update_self,LevelWeights.Params.row,
      ite_eq_right (Nat.not_lt.mpr hj),h₂]
    rfl
  simp only [baseRow,LevelWeights.Params.row,Maps.row,replacePair,
    update_of_ne h,update_of_ne h']

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.pred_diff
#print axioms Traffic.V2.Dyadic.Data.Maps.valid
#print axioms Traffic.V2.Dyadic.Data.Scale.restore_levels
#print axioms Traffic.V2.Dyadic.Data.Scale.restore_row
