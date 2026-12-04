import HomClassifiedForestHardness
import HomCycleGraphHardness

open HomTransfer HomHardness HomExplicitSAT HomRelCode
namespace HomGraphComposite

/-- Fixed relabelling of any finite terminal target, retaining the literal edge relation. -/
def finGraph {V : Type} {k : ℕ} (G : SimpleGraph V) (e : Fin k ≃ V) :
    SimpleGraph (Fin k) where
  Adj x y := G.Adj (e x) (e y)
  symm := fun _ _ h => h.symm
  loopless := fun _ h => h.ne rfl

def finGraphIso {V : Type} {k : ℕ} (G : SimpleGraph V) (e : Fin k ≃ V) :
    finGraph G e ≃g G where
  toEquiv := e
  map_rel_iff' := by intros; rfl

theorem terminal_graph_hard {h : ℕ}
    (H : SimpleGraph (Fin h)) [DecidableRel H.Adj] (p : ℕ) (hp : p.Prime)
    (ha : H.IsAcyclic) (ht : HomPrune.Terminal p H)
    (hn : ¬ HomGraphClassify.Stars H)
    (bad : ∀ s, List (Row simpleGraphSignature s h))
    (hbad : target bad = simpleGraphRelations H) :
    PolyTuringLe (satProblem p) (pinnedProblem (σ := simpleGraphSignature) [()] bad p) := by
  rcases HomForestStar.terminal_forest_dichotomy p ha ht with hs | hw
  · exact False.elim (hn (HomGraphClassify.stars_iff_components.mpr hs))
  · obtain ⟨x,y,r,hr,hl,hx,hy,hm⟩ := hw
    exact classified_path_hard H p hp ha bad hbad r hr hl hx hy hm

/-- Applies to every finite choice of terminal labels, not only a selected enumeration. -/
theorem terminal_relabel_hard {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (G : SimpleGraph V) (e : Fin k ≃ V) (p : ℕ) (hp : p.Prime)
    (ha : G.IsAcyclic) (ht : HomPrune.Terminal p G)
    (hn : ¬ HomGraphClassify.Stars G)
    (bad : ∀ s, List (Row simpleGraphSignature s k))
    (hbad : target bad = simpleGraphRelations (finGraph G e)) :
    PolyTuringLe (satProblem p) (pinnedProblem (σ := simpleGraphSignature) [()] bad p) := by
  classical
  apply terminal_graph_hard (finGraph G e) p hp
    (HomGraphClassify.acyclic_map (finGraphIso G e).symm ha)
    (HomGraphClassify.terminal_map (finGraphIso G e).symm ht) _ bad hbad
  exact fun hs => hn (HomGraphClassify.stars_map (finGraphIso G e) hs)

noncomputable def pruneLabels {V : Type} [Finite V] {p : ℕ} {G : SimpleGraph V}
    (pr : HomPrune.Pruning p G) : Fin (Nat.card pr.Vertex) ≃ pr.Vertex :=
  @vertexLabels pr.Vertex pr.target_finite

noncomputable def prunedBad {V : Type} [Finite V] {p : ℕ} {G : SimpleGraph V}
    (pr : HomPrune.Pruning p G) :=
  forbiddenRows (simpleGraphRelations pr.graph) (pruneLabels pr)

theorem prunedBad_target {V : Type} [Finite V] {p : ℕ} {G : SimpleGraph V}
    (pr : HomPrune.Pruning p G) :
    target (prunedBad pr) = simpleGraphRelations (finGraph pr.graph (pruneLabels pr)) := by
  rw [prunedBad,target_forbiddenRows]
  rfl

theorem pruned_terminal_hard {V : Type} [Finite V] {p : ℕ}
    {G : SimpleGraph V} (pr : HomPrune.Pruning p G) (hp : p.Prime)
    (ha : G.IsAcyclic) (hn : ¬ HomGraphClassify.Stars pr.graph) :
    PolyTuringLe (satProblem p)
      (pinnedProblem (σ := simpleGraphSignature) [()] (prunedBad pr) p) := by
  classical
  letI := pr.target_finite
  letI := Fintype.ofFinite pr.Vertex
  exact terminal_relabel_hard pr.graph (pruneLabels pr) p hp
    (pr.target_acyclic ha) pr.target_terminal hn (prunedBad pr) (prunedBad_target pr)

end HomGraphComposite
