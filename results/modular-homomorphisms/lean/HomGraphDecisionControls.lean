import HomGraphConclusion

/-! Closed evaluations of the effective classifier on labelled finite hosts. -/
namespace HomGraphDecisionControls
abbrev complete (n : ℕ) : SimpleGraph (Fin n) := ⊤

#guard HomGraphConclusion.primeDecision (complete 2) 2 1
#guard !HomGraphConclusion.primeDecision (complete 3) 5 1
#guard HomGraphComposite.compositeDecision (complete 0) 1

end HomGraphDecisionControls
