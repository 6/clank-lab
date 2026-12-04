import HomWeightedGraphHardness
import HomPinnedCycleHardness

open HomTransfer HomHardness HomExplicitSAT HomRelCode
namespace HomGraphComposite

theorem cycle_hard {h : ℕ} (H : SimpleGraph (Fin h))
    (p : ℕ) (hprime : p.Prime) (hs : SquareFree H)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (c : Cycle H k)
    (bad : ∀ r, List (Row simpleGraphSignature r h))
    (hbad : target bad = simpleGraphRelations H) :
    PolyTuringLe (satProblem p)
      (pinnedProblem (σ := simpleGraphSignature) [()] bad p) := by
  letI : Fact p.Prime := ⟨hprime⟩
  letI : NeZero p := ⟨hprime.ne_zero⟩
  exact weighted_source_hard p hprime 1 1 one_ne_zero one_ne_zero bad
    (HomHardness.Blocks.CycleMachine.unweightedBIS_polyTuringLe H p hs hk c bad hbad)

end HomGraphComposite
