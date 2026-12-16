import Budget
import Slice
import Describe

/- Connect the two constructions directly to the
   original path estimate and to the restricted quantitative obligations. -/
namespace Potts
variable {d q : Nat}

theorem paths {t : Odds} {k N : Nat} (hd : 1000000000 ≤ d) (hq : 3 ≤ q)
    (hn : 2*R d k < N) (hb : Branch d q t) (hs : Sparse d q t k N) :
    AlongLeaves d q t k N :=
  paths_of_slicing hd hq hb hs (siteLaw hq t (by omega)) (descriptions hd hn)

theorem uniform_of_transfer (hd : 1000000000 ≤ d) (hq : 3 ≤ q)
    (transfer : ∀ s t : Odds, s.u*t.v < t.u*s.v → RimTransfer d q s t)
    (h : Estimates d q) : Claim d q :=
  uniform_of_estimates hd hq transfer (fun t _ hn => siteLaw hq t hn)
    (fun _ _ hn => descriptions hd hn) h

#print axioms paths
#print axioms uniform_of_transfer
end Potts
