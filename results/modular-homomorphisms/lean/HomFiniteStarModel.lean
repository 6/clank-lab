import HomGraphEasyAssembly
import HomStarTransport

open HomTransfer HomGraphClassify
namespace HomGraphEasyAssembly
noncomputable section

/-- Finite reindexing of component and leaf labels preserves the actual star graph. -/
def starIndexIso {I : Type} {A : I → Type} {k : ℕ} (e : Fin k ≃ I)
    (leaf : Fin k → ℕ) (f : ∀ i, Fin (leaf i) ≃ A (e i)) :
    HomStarForest.graph (fun i => Fin (leaf i)) ≃g HomStarForest.graph A where
  toEquiv := Equiv.sigmaCongr e (fun i => Equiv.optionCongr (f i))
  map_rel_iff' := by
    rintro ⟨i,a⟩ ⟨j,b⟩
    by_cases hij : i = j
    · subst j
      change @HomStarForest.Adj I A ⟨e i, (Equiv.optionCongr (f i)) a⟩
        ⟨e i, (Equiv.optionCongr (f i)) b⟩ ↔ @HomStarForest.Adj (Fin k) (fun i => Fin (leaf i)) ⟨i,a⟩ ⟨i,b⟩
      rw [HomStarForest.edge_lift, HomStarForest.edge_lift]
      cases a <;> cases b <;> simp [HomStarConstraint.Adj]
    · exact iff_of_false
        (fun h => hij (e.injective (HomStarForest.edge_fst h)))
        (fun h => hij (HomStarForest.edge_fst h))

/-- Isolated components, empty forests, and zero leaf counts are all retained. -/
theorem finiteStarIso {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (ha : G.IsAcyclic) (hs : Stars G) :
    ∃ (k : ℕ) (leaf : Fin k → ℕ),
      Nonempty (G ≃g HomStarForest.graph (fun i => Fin (leaf i))) := by
  let hc := (stars_iff_components (G := G)).mp hs
  let e := (Fintype.equivFin G.ConnectedComponent).symm
  let leaf := fun i : Fin (Fintype.card G.ConnectedComponent) =>
    Fintype.card (HomStarTransport.Leaf hc (e i))
  let f := fun i : Fin (Fintype.card G.ConnectedComponent) =>
    (Fintype.equivFin (HomStarTransport.Leaf hc (e i))).symm
  exact ⟨_,leaf,⟨((starIndexIso e leaf f).trans (HomStarTransport.starForestIso ha hc)).symm⟩⟩

/-- The physical star solver may be supplied only on literal Fin-labelled targets,
with a finite-star graph isomorphism and the exact original forbidden-row list. -/
def LabelledStarMachine (p : ℕ) : Prop :=
  ∀ {h k : ℕ} (H : SimpleGraph (Fin h)) (leaf : Fin k → ℕ),
    Nonempty (H ≃g HomStarForest.graph (fun i => Fin (leaf i))) →
    ∀ (bad : ∀ r, List (HomExplicitSAT.Row simpleGraphSignature r h)),
      Iso (HomExplicitSAT.target bad) (simpleGraphRelations H) →
      HomHardness.InFP (HomRelCode.pinnedProblem (σ := simpleGraphSignature) [()] bad p)

/-- The code labels themselves induce the required Fin-labelled graph.
No query relabeling is necessary: both its rows and its pins are unchanged. -/
theorem starMachine_of_labelled (p : ℕ) (star : LabelledStarMachine p) : StarMachine p := by
  classical
  intro V _ G ha hs c
  letI : Fintype V := Fintype.ofFinite V
  let H : SimpleGraph (Fin c.size) := G.comap c.iso.1
  let e : H ≃g G := ⟨c.iso.1, by intro a b; rfl⟩
  obtain ⟨k,leaf,⟨es⟩⟩ := finiteStarIso G ha hs
  apply star H leaf ⟨e.trans es⟩ c.bad
  exact ⟨Equiv.refl _, fun r t => c.iso.2 r t⟩

/-- Final classification-to-standard-word FP assembly, with exactly the two
remaining machine interfaces: one pruning step and the explicit star solver. -/
theorem labelled_graphEasy_pinned_inFP (p : ℕ) (hp : 0 < p)
    (step : StepMachine p) (star : LabelledStarMachine p)
    {n : ℕ} (bad : ∀ r, List (HomExplicitSAT.Row simpleGraphSignature r n))
    (he : HomTransfer.EffectiveIso.GraphEasy p (HomExplicitSAT.target bad)) :
    HomHardness.InFP (HomRelCode.pinnedProblem (σ := simpleGraphSignature) [()] bad p) :=
  graphEasy_pinned_inFP p hp step (starMachine_of_labelled p star) bad he

theorem labelled_graphEasy_survivor_inFP (p : ℕ) (hp : 0 < p)
    (step : StepMachine p) (star : LabelledStarMachine p)
    (T : WeightedHost simpleGraphSignature)
    (he : HomTransfer.EffectiveIso.GraphEasy p T.relations) :
    HomHardness.InFP (HomRelCode.pinnedProblem (σ := simpleGraphSignature) [()]
      (HomRelCode.survivorBad T) p) :=
  graphEasy_survivor_inFP p hp step (starMachine_of_labelled p star) T he

theorem labelled_graphEasy_survivorFamily_inFP (p : ℕ) (hp : 0 < p)
    (step : StepMachine p) (star : LabelledStarMachine p)
    (L : List (WeightedHost simpleGraphSignature))
    (he : ∀ i : Fin L.length, HomTransfer.EffectiveIso.GraphEasy p L[i].relations) :
    HomHardness.InFP (HomHardness.CommonInput.taggedFamily
      (HomRelCode.survivorProblem L [()] p)) :=
  graphEasy_survivorFamily_inFP p hp step (starMachine_of_labelled p star) L he

end
end HomGraphEasyAssembly
