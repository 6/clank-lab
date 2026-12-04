import HomCompositeClosure
import HomQueryWords
import HomTaggedTransfer

open HomTransfer HomHardness HomExplicitSAT HomRelCode
open HomTransfer.EffectiveIso HomGraphClassify
namespace HomGraphEasyAssembly
noncomputable section

/-- A genuine standard pinned-query code for the specified finite graph. -/
structure Code {V : Type} (G : SimpleGraph V) where
  size : ℕ
  bad : ∀ r, List (Row simpleGraphSignature r size)
  iso : Iso (target bad) (simpleGraphRelations G)

def Code.problem {V : Type} {G : SimpleGraph V} (c : Code G) (p : ℕ) : CountingProblem :=
  pinnedProblem (σ := simpleGraphSignature) [()] c.bad p

def Code.canonical {V : Type} [Finite V] (G : SimpleGraph V) : Code G := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  let e := (Fintype.equivFin V).symm
  refine ⟨Fintype.card V,forbiddenRows (simpleGraphRelations G) e, e,?_⟩
  intro r t
  rw [target_forbiddenRows]
  rfl

theorem Code.problem_bound {V : Type} {G : SimpleGraph V} (c : Code G)
    (p : ℕ) (hp : 0 < p) (x : (c.problem p).Input) : (c.problem p).value x ≤ p :=
  (Nat.mod_lt _ hp).le

/-- The one-step machine includes the exact induced-target label conversion.
Its output is the standard pinned word for the explicit canonical finite labels. -/
def StepMachine (p : ℕ) : Prop :=
  ∀ {V : Type} [Finite V] (G : SimpleGraph V) (D : Set V) (parent : V),
    HomPrune.SiblingLeaves G D parent → Nat.card D = p →
    ∀ c : Code G, PolyTuringLe (c.problem p) ((Code.canonical (G.induce Dᶜ)).problem p)

/-- This is the remaining actual star solver interface, not a new axiom. -/
def StarMachine (p : ℕ) : Prop :=
  ∀ {V : Type} [Finite V] (G : SimpleGraph V),
    G.IsAcyclic → Stars G → ∀ c : Code G, InFP (c.problem p)

theorem pruning_inFP (p : ℕ) (hp : 0 < p)
    (step : StepMachine p) (star : StarMachine p)
    {V : Type} {G : SimpleGraph V} (pr : HomPrune.Pruning p G) :
    ∀ [Finite V], G.IsAcyclic → Stars pr.graph → ∀ c : Code G, InFP (c.problem p) := by
  induction pr with
  | done G ht =>
    intro _ ha hs c
    exact star G ha hs c
  | step G D parent hd hc next ih =>
    intro _ ha hs c
    let d := Code.canonical (G.induce Dᶜ)
    exact HomGraphComposite.inFP_of_reduction _ _ (step G D parent hd hc c)
      (ih (HomPrune.acyclic_induce ha Dᶜ) hs d) p (d.problem_bound p hp)

theorem easy_inFP (p : ℕ) (hp : 0 < p)
    (step : StepMachine p) (star : StarMachine p)
    {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (he : Easy p G) (c : Code G) : InFP (c.problem p) := by
  obtain ⟨ha,pr,hs⟩ := he
  exact pruning_inFP p hp step star pr ha hs c

/-- The original labeled code is retained throughout; no identity of graph
labels or of encodings is inferred merely from equality of answer counts. -/
theorem graphEasy_pinned_inFP (p : ℕ) (hp : 0 < p)
    (step : StepMachine p) (star : StarMachine p)
    {n : ℕ} (bad : ∀ r, List (Row simpleGraphSignature r n))
    (he : GraphEasy p (target bad)) :
    InFP (pinnedProblem (σ := simpleGraphSignature) [()] bad p) := by
  obtain ⟨V,fv,dv,G,hg,⟨e⟩⟩ := he
  letI : Fintype V := fv
  letI : DecidableEq V := dv
  exact easy_inFP p hp step star hg ⟨n,bad,e⟩

/-- The canonical numbering of any relational survivor has a genuine target
isomorphism, including empty targets. -/
def survivorCodeIso (T : WeightedHost simpleGraphSignature) :
    Iso (target (survivorBad T)) T.relations := by
  refine ⟨vertexLabels T.Vertex, ?_⟩
  intro r t
  rw [survivorBad, target_forbiddenRows]
  rfl

/-- Instantiates the classification for the exact standard survivor word oracle. -/
theorem graphEasy_survivor_inFP (p : ℕ) (hp : 0 < p)
    (step : StepMachine p) (star : StarMachine p)
    (T : WeightedHost simpleGraphSignature) (he : GraphEasy p T.relations) :
    InFP (pinnedProblem (σ := simpleGraphSignature) [()] (survivorBad T) p) := by
  apply graphEasy_pinned_inFP p hp step star
  exact (graphEasy_iso p (survivorCodeIso T)).mpr he

/-- The entire actual tagged family is FP once each survivor is classified easy. -/
theorem graphEasy_survivorFamily_inFP (p : ℕ) (hp : 0 < p)
    (step : StepMachine p) (star : StarMachine p)
    (L : List (WeightedHost simpleGraphSignature))
    (he : ∀ i : Fin L.length, GraphEasy p L[i].relations) :
    InFP (HomHardness.CommonInput.taggedFamily (survivorProblem L [()] p)) := by
  apply HomGraphComposite.inFP_tagged
  intro i
  exact graphEasy_survivor_inFP p hp step star L[i] (he i)

end
end HomGraphEasyAssembly
