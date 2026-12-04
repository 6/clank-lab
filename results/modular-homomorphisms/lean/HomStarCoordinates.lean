import HomGraphConclusion
import HomStarFP

/-! On every easy survivor the terminal star forest is counted by a word machine. -/
namespace HomGraphConclusion
open HomTransfer HomHardness HomExplicitSAT HomRelCode HomGraphComposite
open HomGraphEasyAssembly
local instance : Fintype simpleGraphSignature.Symbol := inferInstanceAs (Fintype Unit)

theorem easy_of_step {h p a : ℕ} (H : SimpleGraph (Fin h)) (hp : p.Prime)
    (step : StepMachine p) : easyCoordinate H p a := by
  intro j he
  let T := (HomCost.actualSurvivors (target (forbidden H)) p a)[j]
  exact labelled_graphEasy_survivor_inFP p hp.pos step (HomStarJoin.labelledStarMachine p hp.pos) T he

end HomGraphConclusion
#print axioms HomGraphConclusion.easy_of_step
