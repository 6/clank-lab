import Cover
import Bond
import Growth
import Paths
import Site
import Mean
import Soft

/- A conditional refinement of uniform_of_four.
   No inference from any axiom about this model. -/
namespace Potts

structure Bridges (d q : Nat) : Prop where
  transfer : ∀ s t : Odds, s.u*t.v < t.u*s.v → RimTransfer d q s t
  pressure : ∀ t, Small d q t → Branch d q t
  domination : ∀ t : Odds, t.u+t.v ≤ 2*d*t.u → Small d q t →
    ∀ k, ∃ M : Nat, ∀ N ≥ M, Sparse d q t k N
  slicing : ∀ t N, 0 < N → SiteLaw d q t N
  descriptions : ∀ k N, 2 * R d k < N → Descriptions d q k N

theorem comparison_of_transfer {d q : Nat} (hq : 3 ≤ q)
    {s t : Odds} (hf : RimTransfer d q s t) (ho : Ordered d q s) :
    t.u+t.v ≤ 2*d*t.u ∧ ∃ c : Nat, ∀ r : Nat, ∃ M : Nat, ∀ N ≥ M,
      mass d q t N (fun _ => True) ≤ c * mass d q t N (Cross (zero d) r) := by
  have lo := orderedTransfer hf ho
  exact ⟨crossingThreshold (by omega)
    (fun _ _ hr => reachBound (openCost_of_bonds hr (bondPrice _ _ _ _))) lo, lo⟩

theorem paths_of_slicing {d q k N : Nat} {t : Odds}
    (hd : 1000000000 ≤ d) (hq : 3 ≤ q) (hb : Branch d q t) (hs : Sparse d q t k N)
    (hl : SiteLaw d q t N) (hc : Descriptions d q k N) :
    AlongLeaves d q t k N :=
  paths_of_descriptions hd
    (slicedBound hq natMean (fun ha ht => softNumerical hq ha ht hb) hl)
    (bondPrice _ _ _ _) hs hc

theorem uniform_of_bridges {d q : Nat} (hd : 1000000000 ≤ d) (hq : 3 ≤ q)
    (h : Bridges d q) : Claim d q :=
  uniform_of_four hd hq {
    comparison := fun s t he => comparison_of_transfer hq (h.transfer s t he)
    pressure := h.pressure
    domination := h.domination
    paths := fun t k N hn hb hs => paths_of_slicing hd hq hb hs
      (h.slicing t N (by omega)) (h.descriptions k N hn)
  }

#print axioms bondPrice
#print axioms comparison_of_transfer
#print axioms paths_of_slicing
#print axioms uniform_of_bridges
end Potts
