import Gauge
import BMR

/- One marking, one recursively computed transport. -/
namespace Marin.Paths
open Rigidity
noncomputable section

theorem via_circle {a b : FundamentalGroup UConf fourBase}
    (mark : BMR a b) {m : ℂ} (hm : ∀ z : ℚ, m ≠ z)
    (h : Independent cubic m) (g : RegularGauge cubic m) :
    Function.Injective (fun x => series.mapMatrix (transport (canonical h) x)) :=
  via_bmr mark hm (canonical h) (gauge_local h g) (canonical_circle h)

#print axioms via_circle
end
end Marin.Paths
