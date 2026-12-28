import JointPlan
import RefineChoice

/-! Arbitrarily large makespan ratio for one unit of fluid.
See Reduction for the complete model including the horizon. -/
namespace Traffic

theorem unbounded : Claim := V2.Dyadic.of_plans V2.Dyadic.Family.plans

end Traffic

#print axioms Traffic.unbounded
