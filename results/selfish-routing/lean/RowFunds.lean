import TallLevel
import Light
import RowEdit
import RowPrices
import HighChance

/-! The coarse price allowance pays for all edited rows. A smaller allowance
averaged under the original product law pays both the original row and a
one-step increase, with the same marked set in the two bills. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Finset Function Real TripleLaw LevelWeights LevelWeights.Params ExRoads
open scoped Classical

variable {d : Data} (a : Scale d) (f : Maps d)
  {K J L : ℕ} {c b t : ℝ} {Y : Prices d.g.m}

def markRisk (d : Data) (K : ℕ) := ((K:ℝ)+1) * exp (-d.κ*d.δ/2)

theorem Maps.marked_chance (h : f.bounded a) (K : ℕ) (i : Fin d.g.m) :
    (prod (f.law a)).chance (fun x => i ∈ d.danger a.params K x) ≤ d.markRisk K := by
  let test (z : ℕ) := d.b < a.params.p z + a.params.τ
  let P := prod (f.law a)
  refine (P.sub (p := fun x => i ∈ d.danger a.params K x)
    (q := fun x => ∃ j ∈ d.history K i, test (x j)) ?_).trans ?_
  · intro x _ hi
    obtain ⟨j,hj,_,ht⟩ := (mem_filter.mp hi).2
    exact ⟨j,hj,ht⟩
  refine (P.union (d.history K i) (fun j x => test (x j))).trans ?_
  have one (j : Fin d.g.m) : P.chance (fun x => test (x j)) ≤ exp (-d.κ*d.δ/2) := by
    refine (TripleLaw.marginal (f.law a) j test).trans_le ?_
    unfold Law.chance
    rw [← f.avg a]
    exact d.chance_high_level (f.level j) (h j)
  apply (sum_le_card_nsmul _ _ _ fun j _ => one j).trans
  rw [nsmul_eq_mul, markRisk]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  rw [history, card_strip i.isLt]
  exact_mod_cast show i.val + 1 - (i.val - K) ≤ K+1 by omega

theorem Scale.five (P : Fin d.g.m → Law ℕ) (ht : Tests d.g Y)
    (r : d.MarginsOK K (J+5) L c b t) :
    Five a.params P Y d.T.D d.T.Z (a.screen K J) (d.funds K L t 1) := by
  rintro x hx ⟨u,_,hu,he⟩ l hl
  have hr := d.row_edit (s := a.params) rfl rfl hu hl.le hx he
  exact ⟨hr.grid, le_trans (d.weighted_fund ht r hr) (d.fund_le_funds ht r _)⟩

theorem Scale.afford (ht : Tests d.g Y) (r : d.MarginsOK K (J+5) L c b t)
    {P : Fin d.g.m → Law ℕ} {x y : Fin d.g.m → ℕ}
    (hx : enlarge P d.T.D 3 (a.screen K J) x)
    (hy : a.params.Ready d.T.D y) (he : Edits d.T.D 2 y x)
    (h : ∀ i : Fin d.g.m, d.T.D ≤ i.val → a.params.p (y i) ≤ a.params.p (x i) + a.params.τ)
    {l : ℕ} (hl : l ≤ d.T.Z) :
    a.params.budget Y d.T.D (WalkBudget.z d.g.s l)
      (d.fund Y K L b t (d.danger a.params K x)) y := by
  obtain ⟨u,_,hu,heu⟩ := hx
  have sx := d.sparse_edit (s := a.params) (z' := 1/4) hu (by linarith only [d.limits.1]) heu
  have hr := d.row_edit_danger (s := a.params) rfl rfl sx hl hy he h
  exact ⟨hr.grid, d.weighted_fund ht r hr⟩

theorem Maps.funded (h : f.bounded a) (ht : Tests d.g Y)
    (r : d.MarginsOK K (J+5) L c b t) :
    (prod (f.law a)).avg (fun x => d.fund Y K L b t (d.danger a.params K x)) ≤
      d.funds K L t (d.markRisk K) :=
  d.avg_fund_le_funds ht r _ (d.danger a.params K) (by unfold markRisk; positivity)
    (f.marked_chance a h K)

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.Scale.five
#print axioms Traffic.V2.Dyadic.Data.Scale.afford
#print axioms Traffic.V2.Dyadic.Data.Maps.funded
