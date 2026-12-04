import HomCycleCost
namespace HomHardness.Blocks.CycleMachine
open HomTransfer HomRelCode HomExplicitSAT CycleEncoding
local instance : Fintype simpleGraphSignature.Symbol := inferInstanceAs (Fintype Unit)

theorem unweightedBIS_polyTuringLe {h : ℕ} (H : SimpleGraph (Fin h))
    (p : ℕ) (hs : SquareFree H) {k : ℕ} [NeZero k] (hk : 3 ≤ k) (c : Cycle H k)
    (bad : ∀ r, List (Row simpleGraphSignature r h)) (hbad : target bad=simpleGraphRelations H) :
    PolyTuringLe (bisProblem p 1 1)
      (pinnedProblem (σ := simpleGraphSignature) (m := h) [()] bad p) := by
  have hi : Function.Injective (Pins.encode (σ := simpleGraphSignature) (m := h) [()]) :=
    @HomRelCode.prefix_injective (Pins simpleGraphSignature h)
      (Pins.encode (σ := simpleGraphSignature) (m := h) [()])
      (HomRelCode.pins_prefix (σ := simpleGraphSignature) (m := h) [()]
        (fun r => by cases r; simp))
  exact polyTuringLe_of_polyWordMap (bisProblem p 1 1)
    (pinnedProblem (σ := simpleGraphSignature) (m := h) [()] bad p)
    hi (fun g => outputQuery g k c) (fun g => output_value g k H p hk hs c bad hbad)
    (polyWordMap c)
#print axioms unweightedBIS_polyTuringLe
end HomHardness.Blocks.CycleMachine
