import ClockLevel
import LowLevel
import ClipRange
import TallLevel

/-! One clock test per site. Both tie orders give the interior mass
comparison and the same upper bound on the lower tail. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open LevelWeights LevelWeights.Params Real

variable {d : Data} (a : Scale d) (f : Maps d)

def Scale.regular (a : Scale d) :=
  LawCell.wide a.params d.clip ∧
  ∀ t l, 1 ≤ l → l ≤ d.T.L →
    WidthMass.Bounds a.params.γ d.κ a.params.m t d.T.τ d.C.ν l

def Maps.active (f : Maps d) (a : Scale d) (i : Fin d.g.m) :=
  ∃ (weak : Bool) (T : ℝ) (z : ℤ), T = (z:ℝ)*d.C.ν ∧ T ≤ 0 ∧
    2 * a.c ≤ exp (T - a.params.m - d.C.ν) ∧
    f.level i = fun u => a.params.clockLevel weak T (d.C.X u)

theorem Maps.clock_cell (hr : a.regular) {i : Fin d.g.m} (h : f.active a i) :
    Cell a.params (f.law a i).μ := by
  obtain ⟨weak,T,z,hT,ht,hc,he⟩ := h
  change Cell a.params (LawCell.μ a.params d.clip (f.level i))
  rw [he]
  exact (a.params.clockLevel_box weak hr.2 hT hc
    (LawCell.protected_cuts a.params hr.1 ht hc)).toCell

theorem Maps.clock_low {i : Fin d.g.m} (h : f.active a i) {t : ℝ} (ht : 0 ≤ t)
    (hξ : 2 * a.ξ ≤ a.params.floorAt t) :
    (f.law a i).chance (fun z => a.params.p z < a.params.floorAt t) ≤ exp (-t) := by
  obtain ⟨weak,T,_,_,_,hc,he⟩ := h
  refine f.low_chance a i hc ?_ ht hξ
  intro u hu hL
  have h1 := (f.bounds i u hu).1
  rw [he] at h1 hL ⊢
  by_contra! lt
  have hnext := (a.params.le_clockLevel_iff weak T (d.C.X u)
    (l := a.params.clockLevel weak T (d.C.X u) + 1) (Nat.succ_le_succ h1)
    (Nat.succ_le_of_lt hL)).mpr (by split; exact lt.le; exact lt)
  exact (Nat.lt_succ_self _).not_ge hnext

theorem Maps.clock_table (hr : a.regular) {e : ℕ → Fin d.g.m} {n : ℕ}
    (hs : ∀ i < n, d.T.D ≤ (e i).val)
    (ho : ∀ i j, i < j → j < n → e i < e j)
    (h : ∀ i < n, f.active a (e i)) :
    Table a.params (f.law a) e d.T.D n d.T.Z :=
  f.table a hs ho fun i hi => f.clock_cell a hr (h i hi)

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.Maps.clock_table
#print axioms Traffic.V2.Dyadic.Data.Maps.clock_low
