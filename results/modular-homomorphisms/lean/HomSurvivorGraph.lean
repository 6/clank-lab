import HomNormalizedCost
import HomCycleExistence
import HomSimpleQueries

open HomTransfer
namespace HomTransfer
namespace Iso
universe u v w z
variable {σ : Signature.{u}} {A : Type v} {B : Type w} {X : Type z}
/-- Relabelling a target transports every pin, including repeated pin values. -/
def pinnedEquiv {T : Relations σ A} {U : Relations σ B} (e : Iso T U)
    (S : Relations σ X) {P : Set X} (pin : P → A) :
    PinnedHom S T pin ≃ PinnedHom S U (e.1 ∘ pin) where
  toFun f := ⟨e.1 ∘ f.1,
    (fun r t ht => (e.2 r (f.1 ∘ t)).mpr (f.2.1 r t ht)),
    fun x => congrArg e.1 (f.2.2 x)⟩
  invFun f := ⟨e.1.symm ∘ f.1,
    (fun r t ht => by
      have hh := (e.symm.2 r (f.1 ∘ t)).mpr (f.2.1 r t ht)
      exact hh),
    fun x => by simpa using congrArg e.1.symm (f.2.2 x)⟩
  left_inv f := Subtype.ext (by funext x; exact e.1.symm_apply_apply _)
  right_inv f := Subtype.ext (by funext x; exact e.1.apply_symm_apply _)

theorem pinned_card {T : Relations σ A} {U : Relations σ B} (e : Iso T U)
    (S : Relations σ X) {P : Set X} (pin : P → A) :
    Nat.card (PinnedHom S T pin) = Nat.card (PinnedHom S U (e.1 ∘ pin)) :=
  Nat.card_congr (e.pinnedEquiv S pin)
end Iso

local instance : Fintype simpleGraphSignature.Symbol := inferInstanceAs (Fintype Unit)

section Rows
variable {V : Type} [Finite V] (H : SimpleGraph V)
noncomputable section
local instance : Fintype V := Fintype.ofFinite V
/-- The selected representative is literally an induced graph on its chosen subset. -/
def representativeGraph (i : Fin (numInduced (simpleGraphRelations H))) :
    SimpleGraph ((allInducedByTuples (simpleGraphRelations H)).template i).Vertex :=
  H.induce (chosenSubset (orderedClass (simpleGraphRelations H)
    (classTotalTuples (simpleGraphRelations H)) i) : Set V)

theorem representativeGraph_relations (i : Fin (numInduced (simpleGraphRelations H))) :
    ((allInducedByTuples (simpleGraphRelations H)).template i).relations =
      simpleGraphRelations (representativeGraph H i) := rfl

theorem representativeGraph_squareFree (hs : SquareFree H)
    (i : Fin (numInduced (simpleGraphRelations H))) : SquareFree (representativeGraph H i) :=
  hs.induce _

/-- Every positive normal-form survivor retains the literal induced-graph type;
no arbitrary relational target is introduced by normalization. -/
theorem actualSurvivor_graph (hs : SquareFree H) (p a : ℕ)
    (i : Fin (HomCost.actualSurvivors (simpleGraphRelations H) p a).length) :
    ∃ G : SimpleGraph (HomCost.actualSurvivors (simpleGraphRelations H) p a)[i].Vertex,
      (HomCost.actualSurvivors (simpleGraphRelations H) p a)[i].relations =
        simpleGraphRelations G ∧ SquareFree G ∧
      ∃ s : Finset V, Nonempty (G ≃g H.induce (s : Set V)) := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  change ∃ G : SimpleGraph (survivorList (simpleGraphRelations H) (p ^ a))[i].Vertex,
    (survivorList (simpleGraphRelations H) (p ^ a))[i].relations =
      simpleGraphRelations G ∧ SquareFree G ∧
      ∃ s : Finset V, Nonempty (G ≃g H.induce (s : Set V))
  have hw : ∀ j : SurvivorIndex (simpleGraphRelations H) (p ^ a),
      ∃ G : SimpleGraph (weightedSurvivor (simpleGraphRelations H) (p ^ a) j).Vertex,
        (weightedSurvivor (simpleGraphRelations H) (p ^ a) j).relations =
          simpleGraphRelations G ∧ SquareFree G ∧
        ∃ s : Finset V, Nonempty (G ≃g H.induce (s : Set V)) := by
    intro j
    refine ⟨representativeGraph H j.1, rfl, representativeGraph_squareFree H hs _, ?_⟩
    exact ⟨chosenSubset (orderedClass (simpleGraphRelations H)
      (classTotalTuples (simpleGraphRelations H)) j.1), ⟨SimpleGraph.Iso.refl⟩⟩
  exact (survivorList_get (simpleGraphRelations H) (p ^ a) i).symm ▸ hw _

/-- Graph isomorphism gives exactly the relational isomorphism used by recovery. -/
def graphRelationsIso {A B : Type*} {G : SimpleGraph A} {K : SimpleGraph B}
    (e : G ≃g K) : Iso (simpleGraphRelations G) (simpleGraphRelations K) :=
  ⟨e.toEquiv, fun _ _ => e.map_rel_iff⟩

/-- A survivor is a concrete induced square-free graph, with a certified relabelling. -/
theorem actualSurvivor_induced (hs : SquareFree H) (p a : ℕ)
    (i : Fin (HomCost.actualSurvivors (simpleGraphRelations H) p a).length) :
    ∃ s : Finset V, SquareFree (H.induce (s : Set V)) ∧
      Nonempty (Iso (HomCost.actualSurvivors (simpleGraphRelations H) p a)[i].relations
        (simpleGraphRelations (H.induce (s : Set V)))) := by
  obtain ⟨G, hG, _, s, ⟨e⟩⟩ := actualSurvivor_graph H hs p a i
  refine ⟨s, hs.induce _, ?_⟩
  rw [hG]
  exact ⟨graphRelationsIso e⟩

/-- Exact ordinary and pinned count transport from an actual survivor to its
induced graph, followed by legal simple-query sanitation. Loops are answered zero. -/
theorem actualSurvivor_query_transport (hs : SquareFree H) (p a : ℕ)
    (i : Fin (HomCost.actualSurvivors (simpleGraphRelations H) p a).length) :
    ∃ s : Finset V,
      ∃ e : Iso (HomCost.actualSurvivors (simpleGraphRelations H) p a)[i].relations
          (simpleGraphRelations (H.induce (s : Set V))),
        SquareFree (H.induce (s : Set V)) ∧
        (∀ (X : Type) (S : Relations simpleGraphSignature X),
          HomTransfer.homCount S (HomCost.actualSurvivors (simpleGraphRelations H) p a)[i].relations =
            simpleQueryCount S (H.induce (s : Set V))) ∧
        (∀ (X : Type) (S : Relations simpleGraphSignature X) (P : Set X)
            (pin : P → (HomCost.actualSurvivors (simpleGraphRelations H) p a)[i].Vertex),
          Nat.card (PinnedHom S (HomCost.actualSurvivors (simpleGraphRelations H) p a)[i].relations pin) =
            simpleQueryPinnedCount S (H.induce (s : Set V)) (e.1 ∘ pin)) := by
  obtain ⟨s, hs', ⟨e⟩⟩ := actualSurvivor_induced H hs p a i
  refine ⟨s, e, hs', ?_, ?_⟩
  · intro X S
    exact (e.hom_card S).trans (query_count_eq_simpleQueryCount S _)
  · intro X S P pin
    exact (e.pinned_card S pin).trans (pinnedQuery_count_eq_simpleQueryPinnedCount S _ _)

/-- On the survivor's existing vertex type, its relation is exactly a simple
square-free graph relation. Thus no pin relabelling or source-size change is needed. -/
theorem actualSurvivor_simple_queries (hs : SquareFree H) (p a : ℕ)
    (i : Fin (HomCost.actualSurvivors (simpleGraphRelations H) p a).length) :
    ∃ G : SimpleGraph (HomCost.actualSurvivors (simpleGraphRelations H) p a)[i].Vertex,
      (HomCost.actualSurvivors (simpleGraphRelations H) p a)[i].relations =
        simpleGraphRelations G ∧ SquareFree G ∧
      (∀ (X : Type) (S : Relations simpleGraphSignature X),
        HomTransfer.homCount S (HomCost.actualSurvivors (simpleGraphRelations H) p a)[i].relations =
          simpleQueryCount S G) ∧
      (∀ (X : Type) (S : Relations simpleGraphSignature X) (P : Set X)
          (pin : P → (HomCost.actualSurvivors (simpleGraphRelations H) p a)[i].Vertex),
        Nat.card (PinnedHom S (HomCost.actualSurvivors (simpleGraphRelations H) p a)[i].relations pin) =
          simpleQueryPinnedCount S G pin) := by
  obtain ⟨G, hG, hsG, _⟩ := actualSurvivor_graph H hs p a i
  refine ⟨G, hG, hsG, ?_, ?_⟩
  · intro X S
    rw [hG]
    exact query_count_eq_simpleQueryCount S G
  · intro X S P pin
    rw [hG]
    exact pinnedQuery_count_eq_simpleQueryPinnedCount S G pin

/-- The actual inverse-recovery tree already recovers the sanitized simple pinned
query on this same survivor graph, with its original pins unchanged. -/
theorem actual_recoverTree_simple_correct {p a : ℕ} (hp : p.Prime)
    (i : Fin (HomCost.actualSurvivors (simpleGraphRelations H) p a).length)
    (G : SimpleGraph (HomCost.actualSurvivors (simpleGraphRelations H) p a)[i].Vertex)
    (hG : (HomCost.actualSurvivors (simpleGraphRelations H) p a)[i].relations =
      simpleGraphRelations G)
    (S : HomCost.PinnedQuery simpleGraphSignature
      (HomCost.actualSurvivors (simpleGraphRelations H) p a)[i].Vertex) :
    Nat.ModEq p
      ((HomCost.recoverTree (HomCost.actualSurvivors (simpleGraphRelations H) p a)
        (HomCost.actualDiagonals (simpleGraphRelations H) hp) i S).eval
        (HomCost.Query.ask fun _ _ R => HomTransfer.homCount R (simpleGraphRelations H)))
      (simpleQueryPinnedCount S.source.rows G S.pin) := by
  have h := HomCost.actual_recoverTree_correct (simpleGraphRelations H) hp i S
  rw [hG, pinnedQuery_count_eq_simpleQueryPinnedCount] at h
  exact h

/-- The graph dichotomy applies to every actual survivor: an acyclic target or an
actual injective cycle with at least three vertices, with square-freeness retained. -/
theorem actualSurvivor_forest_or_cycle (hs : SquareFree H) (p a : ℕ)
    (i : Fin (HomCost.actualSurvivors (simpleGraphRelations H) p a).length) :
    ∃ G : SimpleGraph (HomCost.actualSurvivors (simpleGraphRelations H) p a)[i].Vertex,
      (HomCost.actualSurvivors (simpleGraphRelations H) p a)[i].relations =
        simpleGraphRelations G ∧ SquareFree G ∧
      (G.IsAcyclic ∨ ∃ n : ℕ, 3 ≤ n ∧ NeZero n ∧ Nonempty (Cycle G n)) := by
  classical
  obtain ⟨G, hG, hsG, _⟩ := actualSurvivor_graph H hs p a i
  refine ⟨G, hG, hsG, ?_⟩
  by_cases ha : G.IsAcyclic
  · exact Or.inl ha
  · exact Or.inr (exists_cycle_neZero_of_not_acyclic ha)
end
end Rows
end HomTransfer

#print axioms HomTransfer.Iso.pinnedEquiv
#print axioms HomTransfer.representativeGraph_relations
#print axioms HomTransfer.actualSurvivor_graph

#print axioms HomTransfer.actualSurvivor_query_transport
#print axioms HomTransfer.actualSurvivor_simple_queries
#print axioms HomTransfer.actual_recoverTree_simple_correct
#print axioms HomTransfer.actualSurvivor_forest_or_cycle
