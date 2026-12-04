import HomPrunedPinCounts
import HomPinRelabelPoly
import HomSquareFreeExact

open HomTransfer HomHardness HomHardness.CommonInput HomExplicitSAT HomRelCode
open HomTransfer.EffectiveIso
namespace HomGraphComposite
noncomputable section
local instance : Fintype simpleGraphSignature.Symbol := inferInstanceAs (Fintype Unit)

theorem pruning_reverse {h p : ℕ} (H : SimpleGraph (Fin h))
    (pr : HomPrune.Pruning p H) (hp : p.Prime)
    (bad : ∀ s, List (Row simpleGraphSignature s h))
    (hbad : target bad = simpleGraphRelations H) :
    PolyTuringLe (pinnedProblem [()] (prunedBad pr) p) (pinnedProblem [()] bad p) := by
  apply HomPinRelabel.polyTuringLe_of_value_law [()] (by intro r; cases r; simp)
    (prunedBad pr) bad p (pr.embed ∘ pruneLabels pr)
  exact pruningQuery_value H pr hp bad hbad

theorem graph_not_easy_hard {h : ℕ} (H : SimpleGraph (Fin h))
    [DecidableRel H.Adj] (p : ℕ) (hp : p.Prime) (hs : SquareFree H)
    (bad : ∀ s, List (Row simpleGraphSignature s h))
    (hbad : target bad = simpleGraphRelations H)
    (hn : ¬ GraphEasy p (simpleGraphRelations H)) :
    PolyTuringLe (satProblem p) (pinnedProblem [()] bad p) := by
  classical
  by_cases ha : H.IsAcyclic
  · obtain ⟨pr⟩ := HomPrune.pruning_exists p hp.pos H
    have ht : ¬ HomGraphClassify.Stars pr.graph := by
      intro ht
      exact hn ((graphEasy_iff p hp.pos H).mpr ⟨ha,pr,ht⟩)
    exact PolyTuringLe.trans_bounded _ _ _ (pruned_terminal_hard pr hp ha ht)
      (pruning_reverse H pr hp bad hbad) p p
      (pinned_bound _ _ hp.pos) (pinned_bound _ _ hp.pos)
  · obtain ⟨k,hk,⟨c⟩⟩ := exists_cycle_of_not_acyclic ha
    letI : NeZero k := ⟨by omega⟩
    exact cycle_hard H p hp hs hk c bad hbad


theorem finGraph_squareFree {V : Type} {k : ℕ} (G : SimpleGraph V)
    (e : Fin k ≃ V) (hs : SquareFree G) : SquareFree (finGraph G e) := by
  intro a b c d hab hac had hbc hbd hcd hab' hbc' hcd' hda'
  exact hs (e.injective.ne hab) (e.injective.ne hac) (e.injective.ne had)
    (e.injective.ne hbc) (e.injective.ne hbd) (e.injective.ne hcd) hab' hbc' hcd' hda'

theorem actual_survivor_hard {h : ℕ} (H : SimpleGraph (Fin h))
    (hs : SquareFree H) (p a : ℕ) (hp : p.Prime)
    (j : Fin (HomCost.actualSurvivors (simpleGraphRelations H) p a).length)
    (hn : ¬ GraphEasy p (HomCost.actualSurvivors (simpleGraphRelations H) p a)[j].relations) :
    PolyTuringLe (satProblem p)
      (pinnedProblem [()] (survivorBad
        (HomCost.actualSurvivors (simpleGraphRelations H) p a)[j]) p) := by
  classical
  obtain ⟨G,hG,hsG,_⟩ := actualSurvivor_graph H hs p a j
  let T := (HomCost.actualSurvivors (simpleGraphRelations H) p a)[j]
  let e := vertexLabels T.Vertex
  let K := finGraph G e
  have he : target (survivorBad T) = simpleGraphRelations K := by
    rw [survivorBad,target_forbiddenRows]
    change HomRelDigits.labelRelations T.relations e = simpleGraphRelations K
    rw [hG]
    rfl
  have hk : ¬GraphEasy p (simpleGraphRelations K) := by
    intro hk
    apply hn
    rw [hG]
    exact (graphEasy_iso p (graphRelationsIso (finGraphIso G e))).mp hk
  exact graph_not_easy_hard K p hp (finGraph_squareFree G e hsG) (survivorBad T) he hk

theorem survivor_hard_law {h : ℕ} (H : SimpleGraph (Fin h))
    (bad : ∀ s, List (Row simpleGraphSignature s h))
    (hbad : target bad = simpleGraphRelations H) (hs : SquareFree H)
    (p a : ℕ) (hp : p.Prime)
    (j : Fin (HomCost.actualSurvivors (target bad) p a).length)
    (hn : ¬ GraphEasy p (HomCost.actualSurvivors (target bad) p a)[j].relations) :
    PolyTuringLe (satProblem p) (survivorFamily [()] bad p a j) := by
  have hall : ∀ T : Relations simpleGraphSignature (Fin h),
      T = simpleGraphRelations H →
      ∀ j : Fin (HomCost.actualSurvivors T p a).length,
      ¬GraphEasy p (HomCost.actualSurvivors T p a)[j].relations →
      PolyTuringLe (satProblem p)
        (pinnedProblem [()] (survivorBad (HomCost.actualSurvivors T p a)[j]) p) := by
    intro T ht
    subst T
    exact actual_survivor_hard H hs p a hp
  exact hall (target bad) hbad j hn

variable {h : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj]
variable (bad : ∀ r, List (Row simpleGraphSignature r h))
variable (hbad : target bad = simpleGraphRelations H)
include hbad in
theorem squareFree_composite_exact_hard_closed
    (hH : SquareFree H) (m : ℕ) (hm : 0 < m)
    (forward : ∀ p a : ℕ, p.Prime →
      PolyTuringLe (plainProblem (σ := simpleGraphSignature) [()] bad (p^a))
        (taggedFamily (survivorFamily (σ := simpleGraphSignature) [()] bad p a)))
    (backward : ∀ p a : ℕ, p.Prime →
      PolyTuringLe (taggedFamily (survivorFamily (σ := simpleGraphSignature) [()] bad p a))
        (plainProblem (σ := simpleGraphSignature) [()] bad (p^a)))
    (easy : ∀ (p a : ℕ) (_ : p.Prime)
      (j : Fin (HomCost.actualSurvivors (target bad) p a).length),
      GraphEasy p (HomCost.actualSurvivors (target bad) p a)[j].relations →
        InFP (survivorFamily (σ := simpleGraphSignature) [()] bad p a j))
 :
    PolyTuringLe (plainProblem (σ := simpleGraphSignature) [()] bad m)
      (hardSATFamily m (coordinateDecision H m)) ∧
    PolyTuringLe (hardSATFamily m (coordinateDecision H m))
      (plainProblem (σ := simpleGraphSignature) [()] bad m) := by
  exact squareFree_composite_exact H bad hbad hH m hm forward backward easy
    (fun hs p a hp j hn => survivor_hard_law H bad hbad hs p a hp j hn)

end
end HomGraphComposite
