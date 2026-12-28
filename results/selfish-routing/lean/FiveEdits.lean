import EditAvg
import FirstLine
import CutLoss
import TotalCost
import RateMean

/-! Three changes for the price comparison and at most two more for
the payment variation. The two sets need not be disjoint. -/
namespace Traffic.V2.LevelWeights.Params
noncomputable section
open Finset Function TripleLaw
open scoped Classical

variable {g : Grid} {D Z n : ℕ} {s : Params} {P : Fin g.m → Law ℕ} {e : ℕ → Fin g.m}
  {Y : Prices g.m} {small : (Fin g.m → ℕ) → Prop} {W : ℝ}

private theorem split_flag (p q : Prop) (z : ℝ) :
    Law.flag (p ∧ q) * z = Law.flag p * (Law.flag q * z) := by
  by_cases h : p <;> simp [h]

/-- The variation uses a coarse allowance on all rows within five edits,
including changes to levels with zero probability under a site's law. -/
def Five (s : Params) (P : Fin g.m → Law ℕ) (Y : Prices g.m) (D Z : ℕ)
    (small : (Fin g.m → ℕ) → Prop) (W : ℝ) :=
  ∀ x, s.Ready D x → enlarge P D 5 small x → ∀ l < Z,
    s.budget Y D (WalkBudget.z g.s l) W x

theorem Table.losses (d : Table s P e D n Z) (ht : Tests g Y)
    (hm : s.ν ≤ s.τ / (s.ξ / 2)) (hW : 0 ≤ W) (hf : Five s P Y D Z small W)
    {l : ℕ} (hl : l < Z) :
    (prod P).avg (fun x => Law.flag (enlarge P D 3 small x) *
      s.losses Y e D n l x) ≤ ((n : ℝ) + n^2) * s.charge W := by
  let b := enlarge P D 3 small
  let z := WalkBudget.z g.s l
  refine CutLoss.bound (prod P) (fun x => s.eligible (x ∘ e) n)
    (s.payments Y e D z) b (s.charge_nn hW) ?_ ?_ ?_
  · exact fun x _ hi => mem_range.mpr ((s.mem_eligible _).mp hi).1
  · intro i hi
    have h := d.start i hi
    simp only [mem_eligible, hi, true_and, comp_apply, split_flag]
    refine edit_avg P (e i) (fun x => Law.flag (s.Paid (x (e i))) *
      max 0 (-s.payments Y e D z x i)) b (s.charge_nn hW)
      (fun _ => mul_nonneg (Law.nn _) (le_max_left _ _)) ?_
    rintro x hx ⟨y, _, ⟨u,hu,hs,hy⟩,xy⟩
    refine single_loss ht hm (d.box i hi) h hW x ?_
    intro a ha hL
    apply hf _ ((d.ready x hx).update _ ha hL) _ l hl
    refine ⟨u,hu,hs,Edits.trans (k := 2) ?_ hy⟩
    exact Edits.two h h fun j hj _ => (update_of_ne hj ..).trans (xy j hj)
  · intro i j hij hj
    have hi := hij.trans hj
    have he := d.sorted i j hij hj
    have h := d.start i hi
    have h' := d.start j hj
    simp only [mem_eligible, hi, hj, true_and, comp_apply]
    simp_rw [split_flag (b _) (_ ∧ _)]
    refine edit_avg_pair P (e i) (e j) he.ne (fun x =>
      Law.flag (s.Paid (x (e i)) ∧ s.Paid (x (e j))) *
        max 0 (-(s.payments Y e D z x i - s.payments Y e D z x j)))
      b (s.charge_nn hW) (fun _ => mul_nonneg (Law.nn _) (le_max_left _ _)) ?_
    rintro x hx ⟨y, _, ⟨u,hu,hs,hy⟩,xy⟩
    refine pair_loss ht hm (d.box i hi) (d.box j hj) h he x ?_
    intro a ha hL c hc hc'
    apply hf _ (((d.ready x hx).update _ ha hL).update _ hc hc') _ l hl
    refine ⟨u,hu,hs,Edits.trans (k := 2) (Edits.two h h' ?_) hy⟩
    intro k hk hk'
    rw [update_of_ne hk', update_of_ne hk, xy k hk hk']

end
end Traffic.V2.LevelWeights.Params

#print axioms Traffic.V2.LevelWeights.Params.Table.losses
