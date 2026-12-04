import HomCompositeClosure
import HomPinnedForestHardness

open HomTransfer HomHardness HomExplicitSAT HomRelCode
open HomHardness.Blocks.PinnedPathMachine
namespace HomGraphComposite

/-- GLS's published weighted source theorem, composed with the actual compiled
graph query. The only outside axiom is the explicitly named GLS theorem. -/
theorem weighted_source_hard {h : ℕ} (p : ℕ) (hp : p.Prime)
    (l r : ZMod p) (hl : l ≠ 0) (hr : r ≠ 0)
    (bad : ∀ s, List (Row simpleGraphSignature s h))
    (reduce : PolyTuringLe (bisProblem p l r)
      (pinnedProblem (σ := simpleGraphSignature) [()] bad p)) :
    PolyTuringLe (satProblem p) (pinnedProblem (σ := simpleGraphSignature) [()] bad p) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hb : ∀ g, (bisProblem p l r).value g ≤ p := by
    intro g
    exact (ZMod.val_lt _).le
  exact PolyTuringLe.trans_bounded _ _ _
    (((gls_theorem_1_5 p hp l r).2 ⟨hl,hr⟩).1) reduce p p hb
    (pinned_bound [()] bad hp.pos)

theorem weighted_path_hard {h : ℕ}
    (H : SimpleGraph (Fin h)) [DecidableRel H.Adj] (p : ℕ) (hprime : p.Prime)
    (hH : H.IsAcyclic)
    (bad : ∀ r, List (Row simpleGraphSignature r h))
    (hbad : target bad = simpleGraphRelations H)
    {a b c d : Fin h} (hL : H.Adj a b) (hR : H.Adj c d) (q : H.Walk b c)
    (hp : ((q.cons hL).concat hR).IsPath)
    (hdeg : ∀ z ∈ q.support, (H.degree z : ZMod p) = 1)
    (ha : (H.degree a : ZMod p) ≠ 1) (hd : (H.degree d : ZMod p) ≠ 1) :
    PolyTuringLe (satProblem p) (pinnedProblem (σ := simpleGraphSignature) [()] bad p) := by
  exact weighted_source_hard p hprime _ _ (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hd) bad
    (weightedBIS_polyTuringLe H p hH bad hbad hL hR q hp hdeg)

theorem weighted_edge_hard {h : ℕ}
    (H : SimpleGraph (Fin h)) [DecidableRel H.Adj] (p : ℕ) (hprime : p.Prime)
    (hH : H.IsAcyclic)
    (bad : ∀ r, List (Row simpleGraphSignature r h))
    (hbad : target bad = simpleGraphRelations H)
    {a d : Fin h} (had : H.Adj a d)
    (ha : (H.degree a : ZMod p) ≠ 1) (hd : (H.degree d : ZMod p) ≠ 1) :
    PolyTuringLe (satProblem p) (pinnedProblem (σ := simpleGraphSignature) [()] bad p) := by
  exact weighted_source_hard p hprime _ _ (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hd) bad
    (zero_weightedBIS_polyTuringLe H p hH bad hbad had)

end HomGraphComposite
