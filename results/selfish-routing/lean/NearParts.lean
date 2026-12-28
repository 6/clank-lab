import NearOrder

/-! The same indexing of the two costs, including zeroed events. -/
namespace Traffic.V2.Dyadic.Data
open Finset Schedule DyadLaw
open scoped Classical
noncomputable section
variable (d : Data) (Y : Prices d.g.m) (w : DyadLaw.Sample)
  (i j : Fin d.g.m) (x : Fin d.g.m → ℕ) {r : ℝ} (hτ : d.C.τ ≤ r/6)

def sent (q : ℕ) :=
  if (j,q) ∈ E d.C x ∧ d.nearby w (j,q) i then
    keep d.C (d.B w) x (j,q) * d.laterAt Y w x (j,q) i else 0

def caught (q : ℕ) :=
  if (j,q) ∈ E d.C x ∧ d.outsideGood x i ∧ d.pinClose w x (r:=r) i (j,q) then
    (PinMass.natLaw d.sizes.ht hτ).avg (fun p => d.back Y w x (j,q) (i,p)) else 0

theorem events_sum (f : Keys.Label d.g.m → ℝ) :
    (∑ e ∈ E d.C x, f e) = ∑ j ∈ d.sites, ∑ q ∈ Icc 2 d.C.L,
      if (j,q) ∈ E d.C x then f (j,q) else 0 := by
  rw [← sum_product']
  let g := fun e : Keys.Label d.g.m => if e ∈ E d.C x then f e else 0
  refine Eq.trans (sum_congr (s₂ := E d.C x) (g := g) rfl fun e he =>
    (ite_eq_left he).symm) ?_
  refine sum_subset (filter_subset _ _) ?_
  exact fun e _ hn => ite_eq_right hn

theorem sent_sum (hw : w ∈ d.Q.S) :
    d.nearCost Y w x =
    d.nearPairs w (fun i j => ∑ q ∈ Icc 2 d.C.L, d.sent Y w i j x q) := by
  rw [← d.near_order w hw]
  · simp only [nearCost,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [d.events_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun q _ => ?_
    by_cases he : (j,q) ∈ E d.C x <;> simp [sent,he,mul_ite]
  · intro i j hj h
    by_contra hn
    apply h
    refine sum_eq_zero fun q _ => ite_eq_right fun he => hn ?_
    obtain ⟨hl,hb,ht⟩ := he.2
    exact closeSites.of_lt (le_trans (mem_filter.mp hj).2 hl.le) hb hl ht

theorem caught_sum (hw : w ∈ d.Q.S) :
    d.pinNear Y w x hτ =
    d.nearPairs w (fun i j => ∑ q ∈ Icc 2 d.C.L, d.caught Y w i j x hτ q) := by
  rw [← d.near_order w hw]
  · unfold pinNear
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : d.outsideGood x i
    · rw [ite_eq_left hi,Law.linear _ _ (fun e l =>
        if d.pinClose w x (r:=r) i e then d.back Y w x e (i,l) else 0),d.events_sum]
      refine sum_congr rfl fun j _ => sum_congr rfl fun q _ => ?_
      by_cases he : (j,q) ∈ E d.C x
      · by_cases hc : d.pinClose w x (r:=r) i (j,q) <;> simp [caught,he,hi,hc,Law.avg]
      · simp [caught,he]
    · simp [hi,caught]
  · intro i j hj h
    by_contra hn
    apply h
    refine sum_eq_zero fun q _ => ite_eq_right fun he => hn ?_
    obtain ⟨_,hd,hl,ht⟩ := he.2.2
    exact (closeSites.of_lt (mem_filter.mp hj).2 hd.2.1 hl ht).swap hd.1

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.sent_sum
#print axioms Traffic.V2.Dyadic.Data.caught_sum
