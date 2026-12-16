import Balance
import CompareRim
import RimSymm
import RimLower
import Finite

/- This comparison is finite and unconditional. -/
namespace Potts
variable {d q : Nat}

theorem rimTransfer (hd : 0 < d) (hq : 0 < q) {s t : Odds}
    (hst : s.u*t.v < t.u*s.v) : RimTransfer d q s t :=
  FK.rim_of_local hd hq hst (fun _ _ x => torusSymmetry hq t x) (crossLower hd hq t)

theorem uniform_of_rows (hd : 1000000000 ≤ d) (hq : 3 ≤ q)
    (h : Estimates d q) : Claim d q :=
  uniform_of_transfer hd hq (fun _ _ he => rimTransfer (by omega) (by omega) he) h

/-- Only the two estimates on putative counterexamples remain. -/
theorem uniform_of_two (hd : 1000000000 ≤ d) (hq : 3 ≤ q)
    (pressure : ∀ t, AtRisk d q t → WorstRow d q t)
    (domination : ∀ t, AtRisk d q t → WorstRow d q t → PackBudget d q t) :
    Claim d q :=
  uniform_of_rows hd hq {
    pressure := fun t ha => (row_iff_worst (by omega) hq).mpr (pressure t ha)
    domination := fun t ha _ => domination t ha (pressure t ha)
  }

/-- Compatibility with the two remaining fields exactly as in Bridges. -/
theorem uniform_of_original_two (hd : 1000000000 ≤ d) (hq : 3 ≤ q)
    (pressure : ∀ t, Small d q t → Branch d q t)
    (domination : ∀ t : Odds, t.u+t.v ≤ 2*d*t.u → Small d q t →
      ∀ k, ∃ M : Nat, ∀ N ≥ M, Sparse d q t k N) :
    Claim d q :=
  uniform_of_rows hd hq (estimates_of_original hd hq pressure domination)

#print axioms rimTransfer
#print axioms uniform_of_original_two
#print axioms uniform_of_two
end Potts
