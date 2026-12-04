import HomPinnedPathCost
namespace HomHardness.Blocks.PinnedPathMachine
open HomTransfer HomRelCode HomExplicitSAT BipartiteInput GeneralPathEncoding

theorem standard_pins_injective (h : ℕ) :
    Function.Injective (Pins.encode (σ := simpleGraphSignature) (m := h) [()]) := by
  exact @HomRelCode.prefix_injective (Pins simpleGraphSignature h)
    (Pins.encode (σ := simpleGraphSignature) (m := h) [()])
    (HomRelCode.pins_prefix (σ := simpleGraphSignature) (m := h) [()]
      (fun r => by cases r; simp))
local instance : Fintype simpleGraphSignature.Symbol := inferInstanceAs (Fintype Unit)
theorem path_polyTuringLe {h : ℕ} (n : ℕ) (a d : Fin h)
    (bad : ∀ r, List (Row simpleGraphSignature r h)) (p : ℕ)
    (W : BipartiteInput → ℕ)
    (hv : ∀ g, (pinnedProblem (σ := simpleGraphSignature) (m := h) ([()] : List simpleGraphSignature.Symbol) bad p).value (outputQuery g n a d) = W g) :
    PolyTuringLe ⟨BipartiteInput,BipartiteInput.encode,W⟩ (pinnedProblem (σ := simpleGraphSignature) (m := h) ([()] : List simpleGraphSignature.Symbol) bad p) := by
  exact polyTuringLe_of_polyWordMap
    ⟨BipartiteInput,BipartiteInput.encode,W⟩ (pinnedProblem (σ := simpleGraphSignature) (m := h) ([()] : List simpleGraphSignature.Symbol) bad p)
    (standard_pins_injective h) (fun g => outputQuery g n a d) hv (polyWordMap n a d)

theorem weightedBIS_polyTuringLe {h : ℕ}
    (H : SimpleGraph (Fin h)) [DecidableRel H.Adj] (p : ℕ) (hH : H.IsAcyclic)
    (bad : ∀ r, List (Row simpleGraphSignature r h)) (hbad : target bad = simpleGraphRelations H)
    {a b c d : Fin h} (hL : H.Adj a b) (hR : H.Adj c d) (q : H.Walk b c)
    (hp : ((q.cons hL).concat hR).IsPath)
    (hdeg : ∀ z ∈ q.support, (H.degree z : ZMod p) = 1) :
    PolyTuringLe (bisProblem p ((H.degree a : ZMod p)-1) ((H.degree d : ZMod p)-1))
      (pinnedProblem (σ := simpleGraphSignature) (m := h) ([()] : List simpleGraphSignature.Symbol) bad p) := by
  exact path_polyTuringLe (q.length+1) a d bad p
    (weightedBIS p ((H.degree a : ZMod p)-1) ((H.degree d : ZMod p)-1))
    (fun g => output_value g H p hH bad hbad hL hR q hp hdeg)

theorem zero_output_value {h : ℕ} (g : BipartiteInput)
    (H : SimpleGraph (Fin h)) [DecidableRel H.Adj] (p : ℕ) (hH : H.IsAcyclic)
    (bad : ∀ r, List (Row simpleGraphSignature r h)) (hbad : target bad = simpleGraphRelations H)
    {a d : Fin h} (had : H.Adj a d) :
    (pinnedProblem (σ := simpleGraphSignature) (m := h) ([()] : List simpleGraphSignature.Symbol) bad p).value (outputQuery g 0 a d) =
      weightedBIS p ((H.degree a : ZMod p)-1) ((H.degree d : ZMod p)-1) g := by
  change Nat.card (PinnedHom (source (fun _ => (outputRows g 0).map pairRow))
    (target bad) (pinValue (fixAt g 0 a d))) % p = _
  rw [hbad,outputRows_source]
  change Nat.card (PinnedHom (source (encoded g 0 a d).query.rows)
    (simpleGraphRelations H) (pinValue (encoded g 0 a d).fixAt)) % p = _
  rw [Nat.card_congr (encodedEquiv g 0 H a d),Nat.card_congr (coloringEquiv g 0 H a d)]
  exact pathQuery_one_value p hH had g

theorem zero_weightedBIS_polyTuringLe {h : ℕ}
    (H : SimpleGraph (Fin h)) [DecidableRel H.Adj] (p : ℕ) (hH : H.IsAcyclic)
    (bad : ∀ r, List (Row simpleGraphSignature r h)) (hbad : target bad = simpleGraphRelations H)
    {a d : Fin h} (had : H.Adj a d) :
    PolyTuringLe (bisProblem p ((H.degree a : ZMod p)-1) ((H.degree d : ZMod p)-1))
      (pinnedProblem (σ := simpleGraphSignature) (m := h) ([()] : List simpleGraphSignature.Symbol) bad p) := by
  exact path_polyTuringLe 0 a d bad p
    (weightedBIS p ((H.degree a : ZMod p)-1) ((H.degree d : ZMod p)-1))
    (fun g => zero_output_value g H p hH bad hbad had)

#print axioms zero_output_value
#print axioms zero_weightedBIS_polyTuringLe
#print axioms weightedBIS_polyTuringLe
end HomHardness.Blocks.PinnedPathMachine
