import HomStarCoordinates
import HomPruneStep
import HomPrintedComposite
import HomPrintedThreshold

/-! Classification of ordinary graph inputs, with the executable printed relational transfer. -/
namespace HomGraphConclusion
open HomTransfer HomTransfer.EffectiveIso HomHardness HomGraphComposite
variable {h : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj]

omit [DecidableRel H.Adj] in
theorem all_easy_survivors {p a : ℕ} (hp : p.Prime) : easyCoordinate H p a :=
  easy_of_step H hp (HomPruneWord.stepMachine p hp)

theorem prime_power_easy {p a : ℕ} (hp : p.Prime) (e : primeDecision H p a = true) :
    InFP (HomSimpleInputs.problem H (p^a)) :=
  prime_easy_of_coordinate H hp (all_easy_survivors H hp) e

theorem composite_all_easy (m : ℕ) (hm : 0 < m) (e : compositeDecision H m = true) :
    InFP (HomSimpleInputs.problem H m) :=
  composite_easy_of_coordinates H m hm (fun _ _ hp => all_easy_survivors H hp) e

/-- A four-cycle is forbidden in the fixed target. Sources are arbitrary finite simple graphs. -/
theorem prime_power_dichotomy (hsq : SquareFree H) {p a : ℕ} (hp : p.Prime) :
    (primeDecision H p a = true → InFP (HomSimpleInputs.problem H (p^a))) ∧
    (primeDecision H p a = false →
      PolyTuringLe (satProblem p) (HomSimpleInputs.problem H (p^a)) ∧
      PolyTuringLe (HomSimpleInputs.problem H (p^a)) (satProblem p)) :=
  prime_of_easy_coordinate H hsq hp (all_easy_survivors H hp)

/-- Each hard prime occurs once. The tagged family is empty when every coordinate is easy. -/
theorem fixed_modulus_dichotomy (hsq : SquareFree H) (m : ℕ) (hm : 0 < m) :
    (compositeDecision H m = true → InFP (HomSimpleInputs.problem H m)) ∧
    PolyTuringLe (HomSimpleInputs.problem H m) (hardSATFamily m (coordinateDecision H m)) ∧
    PolyTuringLe (hardSATFamily m (coordinateDecision H m)) (HomSimpleInputs.problem H m) :=
  composite_of_easy_coordinates H hsq m hm (fun _ _ hp => all_easy_survivors H hp)

end HomGraphConclusion
#print axioms HomGraphConclusion.all_easy_survivors
#print axioms HomGraphConclusion.prime_power_easy
#print axioms HomGraphConclusion.composite_all_easy
#print axioms HomGraphConclusion.prime_power_dichotomy
#print axioms HomGraphConclusion.fixed_modulus_dichotomy
#print axioms HomPruneWord.stepMachine
#print axioms HomStarJoin.labelledStarMachine
