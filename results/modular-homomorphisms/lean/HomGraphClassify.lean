import HomForestStar
import HomPruneCompose
import HomSpectrumTransport
import HomSurvivorGraph
import Mathlib.Combinatorics.SimpleGraph.Connectivity.WalkCounting

set_option linter.unusedSectionVars false

namespace HomGraphClassify
open SimpleGraph
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

def Stars (G : SimpleGraph V) : Prop :=
  ∀ v, ∃ c, G.Reachable v c ∧ ∀ w, G.Reachable v w → w = c ∨ G.Adj c w

instance starsDecidable (G : SimpleGraph V) [DecidableRel G.Adj] : Decidable (Stars G) :=
  inferInstanceAs (Decidable (∀ v, ∃ c, G.Reachable v c ∧
    ∀ w, G.Reachable v w → w = c ∨ G.Adj c w))

instance acyclicDecidable (G : SimpleGraph V) [DecidableRel G.Adj] :
    Decidable G.IsAcyclic :=
  decidable_of_iff (∀ v w, ∀ a b : G.Path v w, a = b) (SimpleGraph.isAcyclic_iff_path_unique (G := G)).symm

instance siblingDecidable (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Finset V) (c : V) : Decidable (HomPrune.SiblingLeaves G (D : Set V) c) :=
  decidable_of_iff (c ∉ D ∧ ∀ d ∈ D, ∀ y, G.Adj d y ↔ y = c)
    ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.parent_outside,h.adj_iff_parent⟩⟩

theorem terminal_iff (p : ℕ) (G : SimpleGraph V) :
    HomPrune.Terminal p G ↔
      ∀ D : Finset V, ∀ c, ¬(HomPrune.SiblingLeaves G (D : Set V) c ∧ D.card = p) := by
  classical
  constructor
  · intro h D c hs
    exact h ⟨(D : Set V),c,hs.1,by simpa using hs.2⟩
  · intro h ⟨D,c,hs,hc⟩
    exact h D.toFinset c ⟨by simpa using hs, by simpa using hc⟩

instance terminalDecidable (p : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] :
    Decidable (HomPrune.Terminal p G) :=
  decidable_of_iff (∀ D : Finset V, ∀ c,
    ¬(HomPrune.SiblingLeaves G (D : Set V) c ∧ D.card = p)) (terminal_iff p G).symm

/-- Search every legal branch, with a bounded number of deleted batches. -/
def Good (p : ℕ) : ℕ → {V : Type u} → [Fintype V] → [DecidableEq V] → SimpleGraph V → Prop
  | 0, _, _, _, G => HomPrune.Terminal p G ∧ G.IsAcyclic ∧ Stars G
  | k+1, V, _, _, G => (HomPrune.Terminal p G ∧ G.IsAcyclic ∧ Stars G) ∨
      ∃ (D : Finset V) (c : V), HomPrune.SiblingLeaves G (D : Set V) c ∧ D.card = p ∧
        Good p k (G.induce (D : Set V)ᶜ)

instance goodDecidable (p k : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] :
    Decidable (Good p k G) := by
  induction k generalizing V with
  | zero => unfold Good; infer_instance
  | succ k ih =>
    unfold Good
    haveI := fun (D : Finset V) => ih (G := G.induce (D : Set V)ᶜ)
    infer_instance

def goodBit (p : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] : Bool :=
  decide (G.IsAcyclic ∧ Good p (Fintype.card V) G)

theorem goodBit_correct (p : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] :
    goodBit p G = true ↔ G.IsAcyclic ∧ Good p (Fintype.card V) G := by simp [goodBit]

variable {W : Type u} [Fintype W] [DecidableEq W] {G : SimpleGraph V} {K : SimpleGraph W}

theorem stars_map (e : G ≃g K) (h : Stars G) : Stars K := by
  intro v
  obtain ⟨c,hc,hs⟩ := h (e.symm v)
  refine ⟨e c, ?_, ?_⟩
  · simpa using hc.map e.toHom
  · intro w hw
    have hh : G.Reachable (e.symm v) (e.symm w) := hw.map e.symm.toHom
    rcases hs _ hh with he | he
    · exact Or.inl (by simpa using congrArg e he)
    · exact Or.inr (by simpa using e.toHom.map_adj he)

theorem acyclic_map (e : G ≃g K) (h : G.IsAcyclic) : K.IsAcyclic := by
  intro v q hq
  exact h (q.map e.symm.toHom) (hq.map e.symm.injective)

theorem sibling_map (e : G ≃g K) {D : Finset V} {c : V}
    (hs : HomPrune.SiblingLeaves G (D : Set V) c) :
    HomPrune.SiblingLeaves K ((D.map e.toEquiv.toEmbedding : Finset W) : Set W) (e c) := by
  constructor
  · simpa using hs.parent_outside
  · intro d hd y
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hd
    have hh := hs.adj_iff_parent x hx (e.symm y)
    constructor
    · intro hy
      have h0 : G.Adj x (e.symm y) := e.map_rel_iff.mp (by simpa using hy)
      simpa using congrArg e (hh.mp h0)
    · intro hy
      subst y
      exact e.toHom.map_adj ((hs.adj_iff_parent x hx c).mpr rfl)

theorem terminal_map (e : G ≃g K) {p : ℕ} (ht : HomPrune.Terminal p G) :
    HomPrune.Terminal p K := by
  rw [terminal_iff]
  intro D c ⟨hs,hc⟩
  exact (terminal_iff p G).mp ht (D.map e.symm.toEquiv.toEmbedding) (e.symm c)
    ⟨sibling_map e.symm hs, by simpa using hc⟩

def removedIso (e : G ≃g K) (D : Finset V) :
    G.induce (D : Set V)ᶜ ≃g
      K.induce ((D.map e.toEquiv.toEmbedding : Finset W) : Set W)ᶜ where
  toEquiv := e.toEquiv.subtypeEquiv (by intro x; simp)
  map_rel_iff' := by intro x y; exact e.map_rel_iff

theorem good_map (p k : ℕ) (e : G ≃g K) (h : Good p k G) : Good p k K := by
  induction k generalizing V W with
  | zero => exact ⟨terminal_map e h.1, acyclic_map e h.2.1, stars_map e h.2.2⟩
  | succ k ih =>
    rcases h with ht | ⟨D,c,hs,hc,hn⟩
    · exact Or.inl ⟨terminal_map e ht.1, acyclic_map e ht.2.1, stars_map e ht.2.2⟩
    · exact Or.inr ⟨D.map e.toEquiv.toEmbedding,e c,sibling_map e hs,
        by simpa using hc, ih (removedIso e D) hn⟩

theorem good_iso (p k : ℕ) (e : G ≃g K) : Good p k G ↔ Good p k K :=
  ⟨good_map p k e, good_map p k e.symm⟩

theorem goodBit_iso (p : ℕ) [DecidableRel G.Adj] [DecidableRel K.Adj] (e : G ≃g K) :
    goodBit p G = goodBit p K := by
  apply Bool.eq_iff_iff.mpr
  simp only [goodBit_correct]
  rw [Fintype.card_congr e.toEquiv]
  exact and_congr ⟨acyclic_map e, acyclic_map e.symm⟩ (good_iso p _ e)

theorem stars_iff_components : Stars G ↔
    ∀ c : G.ConnectedComponent, HomForestStar.IsStar (G.induce c.supp) := by
  constructor
  · intro h c
    obtain ⟨v,hv⟩ := c.nonempty_supp
    obtain ⟨z,hz,hc⟩ := h v
    have hz' : z ∈ c.supp := (ConnectedComponent.eq.mpr hz).symm.trans hv
    refine ⟨⟨z,hz'⟩,fun w => ?_⟩
    have hr : G.Reachable v w := ConnectedComponent.eq.mp (hv.trans w.property.symm)
    rcases hc w hr with he | he
    · exact Or.inl (Subtype.ext he)
    · exact Or.inr he
  · intro h v
    obtain ⟨c,hc⟩ := h (G.connectedComponentMk v)
    refine ⟨c,ConnectedComponent.eq.mp c.property.symm,?_⟩
    intro w hw
    have hw' : w ∈ (G.connectedComponentMk v).supp :=
      (ConnectedComponent.eq.mpr hw).symm
    rcases hc ⟨w,hw'⟩ with he | he
    · exact Or.inl (congrArg Subtype.val he)
    · exact Or.inr he

/-- The executable search enumerates exactly the bounded semantic pruning trees. -/
theorem good_iff_pruning (p k : ℕ) : Good p k G ↔
    ∃ pr : HomPrune.Pruning p G, pr.steps ≤ k ∧ pr.graph.IsAcyclic ∧ Stars pr.graph := by
  classical
  induction k generalizing V with
  | zero =>
    constructor
    · intro h
      exact ⟨.done G h.1,by simp [HomPrune.Pruning.steps],h.2⟩
    · rintro ⟨pr,hl,ha,hs⟩
      cases pr with
      | done _ ht => exact ⟨ht,ha,hs⟩
      | step _ D c hd hp next => simp [HomPrune.Pruning.steps] at hl
  | succ k ih =>
    constructor
    · rintro (h | ⟨D,c,hd,hp,hn⟩)
      · exact ⟨.done G h.1,by simp [HomPrune.Pruning.steps],h.2⟩
      · obtain ⟨next,hl,ha,hs⟩ := ih.mp hn
        have hp' : Nat.card (D : Set V) = p := by simpa using hp
        refine ⟨.step G (D : Set V) c hd hp' next, ?_, ?_, ?_⟩
        · simp only [HomPrune.Pruning.steps]; omega
        · simpa only [HomPrune.Pruning.graph] using ha
        · simpa only [HomPrune.Pruning.graph] using hs
    · rintro ⟨pr,hl,ha,hs⟩
      cases pr with
      | done _ ht => exact Or.inl ⟨ht,ha,hs⟩
      | step _ D c hd hp next =>
        apply Or.inr
        refine ⟨D.toFinset,c,by simpa using hd,by simpa using hp,?_⟩
        have hnext : next.steps ≤ k := by
          simp only [HomPrune.Pruning.steps] at hl
          omega
        have hn := ih.mpr ⟨next,hnext,ha,hs⟩
        let e : G.induce Dᶜ ≃g G.induce (D.toFinset : Set V)ᶜ :=
          { toEquiv := (Equiv.refl V).subtypeEquiv (by intro x; simp)
            map_rel_iff' := by intro x y; rfl }
        exact good_map p k e hn

def Easy (p : ℕ) (G : SimpleGraph V) : Prop :=
  G.IsAcyclic ∧ ∃ pr : HomPrune.Pruning p G, Stars pr.graph

theorem goodBit_easy (p : ℕ) (hp : 0 < p) [DecidableRel G.Adj] :
    goodBit p G = true ↔ Easy p G := by
  rw [goodBit_correct,good_iff_pruning]
  constructor
  · rintro ⟨ha,pr,_,_,hs⟩
    exact ⟨ha,pr,hs⟩
  · rintro ⟨ha,pr,hs⟩
    exact ⟨ha,pr,by simpa [Nat.card_eq_fintype_card] using pr.steps_le hp,
      pr.target_acyclic ha,hs⟩

theorem easy_iso (p : ℕ) (hp : 0 < p) (e : G ≃g K) : Easy p G ↔ Easy p K := by
  classical
  rw [← goodBit_easy p hp, ← goodBit_easy p hp, goodBit_iso p e]

/-- False returns the exact cycle or terminal residue-path interface used by the gadgets. -/
theorem hard_witness (p : ℕ) (hp : 0 < p) [DecidableRel G.Adj]
    (hb : goodBit p G = false) :
    (∃ m : ℕ, 3 ≤ m ∧ Nonempty (HomTransfer.Cycle G m)) ∨
    ∃ pr : HomPrune.Pruning p G,
      ∃ (_ : Fintype pr.Vertex) (_ : DecidableEq pr.Vertex) (_ : DecidableRel pr.graph.Adj),
      ∃ (x y : pr.Vertex) (r : pr.graph.Walk x y), r.IsPath ∧ 0 < r.length ∧
        pr.graph.degree x % p ≠ 1 ∧ pr.graph.degree y % p ≠ 1 ∧
        ∀ i, 0 < i → i < r.length → pr.graph.degree (r.getVert i) % p = 1 := by
  classical
  by_cases ha : G.IsAcyclic
  · obtain ⟨pr⟩ := HomPrune.pruning_exists p hp G
    letI := pr.target_finite
    letI := Fintype.ofFinite pr.Vertex
    have hn : ¬ Stars pr.graph := by
      intro hs
      have he := (goodBit_easy p hp).mpr ⟨ha,pr,hs⟩
      simp [hb] at he
    have hns : ¬ ∀ c : pr.graph.ConnectedComponent,
        HomForestStar.IsStar (pr.graph.induce c.supp) :=
      fun hs => hn (stars_iff_components.mpr hs)
    obtain hs | hw := HomForestStar.terminal_forest_dichotomy p
      (pr.target_acyclic ha) pr.target_terminal
    · exact False.elim (hns hs)
    · exact Or.inr ⟨pr,inferInstance,inferInstance,inferInstance,hw⟩
  · exact Or.inl (HomTransfer.exists_cycle_of_not_acyclic ha)

/-- Every terminal target stays square-free, so the hard-path gadget's
square-free hypothesis is inherited from the original host. -/
theorem pruning_squareFree {p : ℕ} (pr : HomPrune.Pruning p G)
    (hs : HomTransfer.SquareFree G) : HomTransfer.SquareFree pr.graph := by
  induction pr with
  | done G ht => exact hs
  | step G D parent hl hc next ih => exact ih (hs.induce Dᶜ)

/-- A true classifier supplies a terminal star forest together with both
arbitrary-original-pin transfer and the reverse transfer of terminal pins.
No restriction on which target colours were originally pinned is needed. -/
theorem easy_pinned_witness {p : ℕ} (hp : p.Prime) [DecidableRel G.Adj]
    (hb : goodBit p G = true) :
    ∃ pr : HomPrune.Pruning p G,
      pr.graph.IsAcyclic ∧
      (∀ c : pr.graph.ConnectedComponent,
        HomForestStar.IsStar (pr.graph.induce c.supp)) ∧
      (∀ {X : Type u} [Finite X] (S : SimpleGraph X) (pins : X → Option V),
        Nat.card (HomPrune.PinnedColoring S G pins) ≡ 0 [MOD p] ∨
        ∃ (X' : Type u) (_ : Finite X') (S' : SimpleGraph X')
          (pins' : X' → Option pr.Vertex),
          Nat.card (HomPrune.PinnedColoring S G pins) ≡
            Nat.card (HomPrune.PinnedColoring S' pr.graph pins') [MOD p]) ∧
      (∀ {X : Type u} [Finite X] (S : SimpleGraph X) (pins : X → Option pr.Vertex),
        Nat.card (HomPrune.PinnedColoring S G (fun x => (pins x).map pr.embed)) ≡
          Nat.card (HomPrune.PinnedColoring S pr.graph pins) [MOD p]) := by
  obtain ⟨ha,pr,hs⟩ := (goodBit_easy p hp.pos).mp hb
  classical
  letI := pr.target_finite
  letI := Fintype.ofFinite pr.Vertex
  exact ⟨pr,pr.target_acyclic ha,stars_iff_components.mp hs,
    fun S pins => pr.count_to_terminal hp S pins,
    fun S pins => pr.count_terminal_pins hp S pins⟩

end HomGraphClassify

namespace HomTransfer.EffectiveIso
open HomGraphClassify
local instance : Fintype simpleGraphSignature.Symbol := inferInstanceAs (Fintype Unit)

/-- A semantic graph predicate, independent of the target's vertex labels. -/
def GraphEasy (p : ℕ) {A : Type} (T : Relations simpleGraphSignature A) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B) (K : SimpleGraph B),
    Easy p K ∧ Nonempty (Iso T (simpleGraphRelations K))

theorem graphEasy_iso (p : ℕ) {A B : Type}
    {T : Relations simpleGraphSignature A} {U : Relations simpleGraphSignature B}
    (e : Iso T U) : GraphEasy p T ↔ GraphEasy p U := by
  constructor
  · rintro ⟨C,fc,dc,K,hk,⟨f⟩⟩
    exact ⟨C,fc,dc,K,hk,⟨e.symm.trans f⟩⟩
  · rintro ⟨C,fc,dc,K,hk,⟨f⟩⟩
    exact ⟨C,fc,dc,K,hk,⟨e.trans f⟩⟩

def graphIsoOfRelations {A B : Type} {G : SimpleGraph A} {K : SimpleGraph B}
    (e : Iso (simpleGraphRelations G) (simpleGraphRelations K)) : G ≃g K where
  toEquiv := e.1
  map_rel_iff' := by
    intro x y
    have hh := e.2 () (fun i : Fin 2 => if i = 0 then x else y)
    simpa [simpleGraphRelations] using hh

theorem graphEasy_iff {A : Type} [Fintype A] [DecidableEq A]
    (p : ℕ) (hp : 0 < p) (G : SimpleGraph A) :
    GraphEasy p (simpleGraphRelations G) ↔ Easy p G := by
  constructor
  · rintro ⟨B,fb,db,K,hk,⟨e⟩⟩
    exact (easy_iso p hp (graphIsoOfRelations e)).mpr hk
  · intro h
    exact ⟨A,inferInstance,inferInstance,G,h,⟨Iso.refl _⟩⟩

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def graphRows : Rows (σ := simpleGraphSignature) n := by
  change Unit → (Fin 2 → Fin n) → Bool
  exact fun _ t => decide (G.Adj (t 0) (t 1))

theorem graphRows_relations : relations (graphRows G) = simpleGraphRelations G := by
  funext r t
  cases r
  apply propext
  simp [relations,graphRows,simpleGraphRelations]

def graphGood (p : ℕ) (s : Finset (Fin n)) : Bool :=
  goodBit p (G.induce (s : Set (Fin n)))

theorem graphGood_correct (p : ℕ) (hp : 0 < p)
    (i : Fin (representatives (graphRows G)).length) :
    graphGood G p (indexed (graphRows G) i) = true ↔
      GraphEasy p ((table (graphRows G)).template i).relations := by
  rw [graphGood,goodBit_easy p hp,← graphEasy_iff p hp]
  have he : ((table (graphRows G)).template i).relations =
      simpleGraphRelations (G.induce (indexed (graphRows G) i : Set (Fin n))) := by
    change induced (relations (graphRows G)) (indexed (graphRows G) i) = _
    rw [graphRows_relations G]
    rfl
  rw [he]

/-- The full finite graph classifier specializes the executable/semantic survivor bridge. -/
theorem hostDecision_graph_actual_iff {p a : ℕ} (hp : 0 < p) (hq : 0 < p^a) :
    hostDecision (graphRows G) p a (graphGood G p) = true ↔
      ∀ j : Fin (HomCost.actualSurvivors (simpleGraphRelations G) p a).length,
        GraphEasy p (HomCost.actualSurvivors (simpleGraphRelations G) p a)[j].relations := by
  have hh := hostDecision_actual_iff (graphRows G) hq (GraphEasy p) (graphEasy_iso p)
    (graphGood G p) (graphGood_correct G p hp)
  have he := congrArg (fun T : Relations simpleGraphSignature (Fin n) =>
    ∀ j : Fin (HomCost.actualSurvivors T p a).length,
      GraphEasy p (HomCost.actualSurvivors T p a)[j].relations) (graphRows_relations G)
  exact hh.trans (Iff.of_eq he)

/-- A false global Boolean exhibits an actual positive-coefficient survivor
outside the easy class; this is the complementary semantic classifier. -/
theorem hostDecision_graph_actual_false_iff {p a : ℕ} (hp : 0 < p) (hq : 0 < p^a) :
    hostDecision (graphRows G) p a (graphGood G p) = false ↔
      ∃ j : Fin (HomCost.actualSurvivors (simpleGraphRelations G) p a).length,
        ¬ GraphEasy p (HomCost.actualSurvivors (simpleGraphRelations G) p a)[j].relations := by
  classical
  have ht := hostDecision_graph_actual_iff G hp hq
  cases hb : hostDecision (graphRows G) p a (graphGood G p) with
  | false =>
    simp only [hb, Bool.false_eq_true, false_iff] at ht
    constructor
    · intro _; simpa only [not_forall] using ht
    · intro _; rfl
  | true =>
    have hh := ht.mp hb
    constructor
    · intro hf; cases hf
    · rintro ⟨j,hj⟩; exact (hj (hh j)).elim

end HomTransfer.EffectiveIso
