import HomTerminalGraphHardness

open HomTransfer HomHardness HomExplicitSAT HomRelCode
namespace HomGraphComposite

def optionPin {X V : Type} (pins : X → Option V)
    (x : {x // (pins x).isSome}) : V := (pins x.1).get x.2

theorem optionPin_some {X V : Type} (pins : X → Option V)
    (x : {x // (pins x).isSome}) : pins x.1 = some (optionPin pins x) := by
  exact (Option.some_get x.property).symm

def relationalColoringEquiv {X V : Type}
    (R : Relations simpleGraphSignature X) (G : SimpleGraph V) (pins : X → Option V)
    (hl : ¬ QueryHasLoop R) :
    PinnedHom R (simpleGraphRelations G) (optionPin pins) ≃
      HomPrune.PinnedColoring (simpleQueryGraph R) G pins where
  toFun f := ⟨f.1,(fun {x y} h => (simpleQuery_preserves_iff hl f.1).mp f.2.1 h),by
    intro x v hv
    let xp : {x // (pins x).isSome} := ⟨x,by simp [hv]⟩
    have he := f.2.2 xp
    have hp : optionPin pins xp = v := Option.some.inj ((optionPin_some pins xp).symm.trans hv)
    exact he.trans hp⟩
  invFun f := ⟨f.toFun,(simpleQuery_preserves_iff hl f.toFun).mpr (@f.map_adj),
    fun x => f.pin_eq x.1 (optionPin pins x) (optionPin_some pins x)⟩
  left_inv f := Subtype.ext rfl
  right_inv f := by apply HomPrune.PinnedColoring.ext; rfl

/-- Arbitrary relational rows, including loops and repeated or oriented edges. -/
theorem pruned_relational_counts {V X : Type} [Finite V] [Finite X]
    {p : ℕ} {G : SimpleGraph V} (pr : HomPrune.Pruning p G) (hp : p.Prime)
    (R : Relations simpleGraphSignature X) (pins : X → Option pr.Vertex) :
    Nat.card (PinnedHom R (simpleGraphRelations G)
      (optionPin (fun x => (pins x).map pr.embed))) ≡
      Nat.card (PinnedHom R (simpleGraphRelations pr.graph) (optionPin pins)) [MOD p] := by
  classical
  by_cases hl : QueryHasLoop R
  · have hz : ∀ {A : Type} (H : SimpleGraph A) {P : Set X} (pin : P → A),
        Nat.card (PinnedHom R (simpleGraphRelations H) pin) = 0 := by
      intro A H P pin
      apply Nat.card_eq_zero.mpr
      exact Or.inl ⟨fun f => query_loop_forbids_preserves hl f.1 f.2.1⟩
    rw [hz G _,hz pr.graph _]
  · rw [Nat.card_congr (relationalColoringEquiv R G _ hl),
      Nat.card_congr (relationalColoringEquiv R pr.graph pins hl)]
    exact pr.count_terminal_pins hp (simpleQueryGraph R) pins

abbrev OptionPinned {X V : Type} (R : Relations simpleGraphSignature X)
    (T : Relations simpleGraphSignature V) (pins : X → Option V) :=
  {f : X → V // Preserves R T f ∧ ∀ x v, pins x = some v → f x = v}

def optionPinnedEquiv {X V : Type} (R : Relations simpleGraphSignature X)
    (T : Relations simpleGraphSignature V) (pins : X → Option V) :
    PinnedHom R T (optionPin pins) ≃ OptionPinned R T pins where
  toFun f := ⟨f.1,f.2.1,by
    intro x v hv
    let xp : {x // (pins x).isSome} := ⟨x,by simp [hv]⟩
    have he := f.2.2 xp
    exact he.trans (Option.some.inj ((optionPin_some pins xp).symm.trans hv))⟩
  invFun f := ⟨f.1,f.2.1,fun x => f.2.2 x.1 _ (optionPin_some pins x)⟩
  left_inv f := Subtype.ext rfl
  right_inv f := Subtype.ext rfl

def optionIsoEquiv {X A B : Type} (R : Relations simpleGraphSignature X)
    {T : Relations simpleGraphSignature A} {U : Relations simpleGraphSignature B}
    (e : Iso T U) (pins : X → Option A) :
    OptionPinned R T pins ≃ OptionPinned R U (fun x => (pins x).map e.1) where
  toFun f := ⟨e.1 ∘ f.1,(fun r t ht => (e.2 r (f.1 ∘ t)).mpr (f.2.1 r t ht)),by
    intro x b hb
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hb
    exact congrArg e.1 (f.2.2 x a ha)⟩
  invFun f := ⟨e.1.symm ∘ f.1,(fun r t ht => (e.symm.2 r (f.1 ∘ t)).mpr (f.2.1 r t ht)),by
    intro x a ha
    have hb : (pins x).map e.1 = some (e.1 a) := by simp [ha]
    simpa using congrArg e.1.symm (f.2.2 x (e.1 a) hb)⟩
  left_inv f := Subtype.ext (by funext x; exact e.1.symm_apply_apply _)
  right_inv f := Subtype.ext (by funext x; exact e.1.apply_symm_apply _)

theorem optionIso_card {X A B : Type} (R : Relations simpleGraphSignature X)
    {T : Relations simpleGraphSignature A} {U : Relations simpleGraphSignature B}
    (e : Iso T U) (pins : X → Option A) :
    Nat.card (PinnedHom R T (optionPin pins)) =
      Nat.card (PinnedHom R U (optionPin (fun x => (pins x).map e.1))) := by
  exact Nat.card_congr ((optionPinnedEquiv R T pins).trans
    ((optionIsoEquiv R e pins).trans (optionPinnedEquiv R U _).symm))

/-- One fixed finite pin map suffices for the whole reverse pruning direction. -/
theorem pruned_labelled_counts {V X : Type} [Finite V] [Finite X]
    {p : ℕ} {G : SimpleGraph V} (pr : HomPrune.Pruning p G) (hp : p.Prime)
    (R : Relations simpleGraphSignature X) (pins : X → Option (Fin (Nat.card pr.Vertex))) :
    Nat.card (PinnedHom R (simpleGraphRelations G)
      (optionPin (fun x => (pins x).map (pr.embed ∘ pruneLabels pr)))) ≡
      Nat.card (PinnedHom R (target (prunedBad pr)) (optionPin pins)) [MOD p] := by
  have hc := pruned_relational_counts pr hp R (fun x => (pins x).map (pruneLabels pr))
  have he := optionIso_card R (graphRelationsIso (finGraphIso pr.graph (pruneLabels pr))) pins
  change Nat.card (PinnedHom R (simpleGraphRelations (finGraph pr.graph (pruneLabels pr)))
      (optionPin pins)) = Nat.card (PinnedHom R (simpleGraphRelations pr.graph)
      (optionPin (fun x => (pins x).map (pruneLabels pr)))) at he
  rw [prunedBad_target,he]
  have hm : (fun x => (pins x).map (pr.embed ∘ pruneLabels pr)) =
      (fun x => ((pins x).map (pruneLabels pr)).map pr.embed) := by
    funext x; cases pins x <;> rfl
  have hcard := congrArg (fun q : X → Option V =>
    Nat.card (PinnedHom R (simpleGraphRelations G) (optionPin q))) hm
  dsimp only at hcard
  exact hcard.symm ▸ hc

noncomputable def pruningQuery {h p : ℕ} {H : SimpleGraph (Fin h)}
    (pr : HomPrune.Pruning p H)
    (g : Pins simpleGraphSignature (Nat.card pr.Vertex)) : Pins simpleGraphSignature h :=
  ⟨g.query,fun x => (g.fixAt x).map (pr.embed ∘ pruneLabels pr)⟩

theorem pruningQuery_value {h p : ℕ} (H : SimpleGraph (Fin h))
    (pr : HomPrune.Pruning p H) (hp : p.Prime)
    (bad : ∀ s, List (Row simpleGraphSignature s h))
    (hbad : target bad = simpleGraphRelations H)
    (g : Pins simpleGraphSignature (Nat.card pr.Vertex)) :
    (pinnedProblem [()] bad p).value (pruningQuery pr g) =
      (pinnedProblem [()] (prunedBad pr) p).value g := by
  change Nat.card (PinnedHom (source g.query.rows) (target bad)
    (optionPin (fun x => (g.fixAt x).map (pr.embed ∘ pruneLabels pr)))) % p = _
  rw [hbad]
  exact pruned_labelled_counts pr hp (source g.query.rows) g.fixAt

end HomGraphComposite
