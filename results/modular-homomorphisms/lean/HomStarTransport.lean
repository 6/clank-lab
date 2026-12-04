import HomStarForest
import HomForestStar
import Mathlib.Logic.Equiv.Option

open SimpleGraph SimpleGraph.Walk Classical
open scoped BigOperators

namespace HomStarTransport

variable {W : Type*} {H : SimpleGraph W}

/-- In a forest, two distinct neighbors of the same vertex cannot be adjacent. -/
theorem no_leaf_edge (hH : H.IsAcyclic) {c x y : W}
    (hx : H.Adj c x) (hy : H.Adj c y) : ¬ H.Adj x y := by
  intro he
  have hp : (hy.toWalk.cons hx.symm).IsPath := by
    simp [SimpleGraph.Adj.toWalk, cons_isPath_iff, hx.ne.symm, he.ne, hy.ne]
  have eq := hH.path_unique ⟨hy.toWalk.cons hx.symm, hp⟩ (Path.singleton he)
  have hl := congrArg (fun p : H.Path x y => p.val.length) eq
  simp [SimpleGraph.Adj.toWalk] at hl

noncomputable def center
    (hs : ∀ c : H.ConnectedComponent, HomForestStar.IsStar (H.induce c.supp))
    (c : H.ConnectedComponent) : c.supp := (hs c).choose

def Leaf (hs : ∀ c : H.ConnectedComponent, HomForestStar.IsStar (H.induce c.supp))
    (c : H.ConnectedComponent) := {x : c.supp // x ≠ center hs c}

noncomputable instance leafFintype [Fintype W]
    (hs : ∀ c : H.ConnectedComponent, HomForestStar.IsStar (H.induce c.supp))
    (c : H.ConnectedComponent) : Fintype (Leaf hs c) := by
  unfold Leaf
  infer_instance

noncomputable def decode
    (hs : ∀ c : H.ConnectedComponent, HomForestStar.IsStar (H.induce c.supp))
    (z : (c : H.ConnectedComponent) × Option (Leaf hs c)) : W :=
  (Equiv.optionSubtypeNe (center hs z.1) z.2).1

theorem decode_component
    (hs : ∀ c : H.ConnectedComponent, HomForestStar.IsStar (H.induce c.supp))
    (z : (c : H.ConnectedComponent) × Option (Leaf hs c)) :
    H.connectedComponentMk (decode hs z) = z.1 :=
  (Equiv.optionSubtypeNe (center hs z.1) z.2).2

noncomputable def vertexEquiv
    (hs : ∀ c : H.ConnectedComponent, HomForestStar.IsStar (H.induce c.supp)) :
    ((c : H.ConnectedComponent) × Option (Leaf hs c)) ≃ W :=
  Equiv.ofBijective (decode hs) (by
    constructor
    · rintro ⟨c, a⟩ ⟨d, b⟩ he
      have hcd : c = d :=
        (decode_component hs ⟨c, a⟩).symm.trans
          ((congrArg H.connectedComponentMk he).trans (decode_component hs ⟨d, b⟩))
      subst d
      have he' : Equiv.optionSubtypeNe (center hs c) a =
          Equiv.optionSubtypeNe (center hs c) b := Subtype.ext he
      exact congrArg (Sigma.mk c) ((Equiv.optionSubtypeNe (center hs c)).injective he')
    · intro w
      let c := H.connectedComponentMk w
      let x : c.supp := ⟨w, rfl⟩
      refine ⟨⟨c, (Equiv.optionSubtypeNe (center hs c)).symm x⟩, ?_⟩
      change ((Equiv.optionSubtypeNe (center hs c))
        ((Equiv.optionSubtypeNe (center hs c)).symm x)).1 = w
      rw [Equiv.apply_symm_apply])

theorem local_adjacency (hH : H.IsAcyclic)
    (hs : ∀ c : H.ConnectedComponent, HomForestStar.IsStar (H.induce c.supp))
    (c : H.ConnectedComponent) (a b : Option (Leaf hs c)) :
    H.Adj (decode hs ⟨c, a⟩) (decode hs ⟨c, b⟩) ↔ HomStarConstraint.Adj a b := by
  have hc : ∀ x : c.supp, x = center hs c ∨ (H.induce c.supp).Adj (center hs c) x :=
    (hs c).choose_spec
  have hn : ∀ x : Leaf hs c, H.Adj (center hs c).1 x.1.1 :=
    fun x => (hc x.1).resolve_left x.2
  cases a with
  | none =>
    cases b with
    | none => simp [decode, HomStarConstraint.Adj]
    | some b => simp [decode, HomStarConstraint.Adj, hn b]
  | some a =>
    cases b with
    | none => simp [decode, HomStarConstraint.Adj, (hn a).symm]
    | some b =>
      have hnot := no_leaf_edge hH (hn a) (hn b)
      simp [decode, HomStarConstraint.Adj, hnot]

/-- Every acyclic graph satisfying the literal radius-one component
condition is isomorphic to the explicit disjoint-star model.
No inhabitedness of the whole graph or positive leaf count is assumed. -/
noncomputable def starForestIso (hH : H.IsAcyclic)
    (hs : ∀ c : H.ConnectedComponent, HomForestStar.IsStar (H.induce c.supp)) :
    HomStarForest.graph (Leaf hs) ≃g H where
  toEquiv := vertexEquiv hs
  map_rel_iff' := by
    rintro ⟨c, a⟩ ⟨d, b⟩
    change H.Adj (decode hs ⟨c, a⟩) (decode hs ⟨d, b⟩) ↔ HomStarForest.Adj ⟨c, a⟩ ⟨d, b⟩
    by_cases hcd : c = d
    · subst d
      exact (local_adjacency hH hs c a b).trans HomStarForest.edge_lift.symm
    · have htarget : ¬ HomStarForest.Adj (⟨c, a⟩ :
          (c : H.ConnectedComponent) × Option (Leaf hs c)) ⟨d, b⟩ :=
        fun h => hcd (HomStarForest.edge_fst h)
      have hsource : ¬ H.Adj (decode hs ⟨c, a⟩) (decode hs ⟨d, b⟩) := by
        intro he
        apply hcd
        exact (decode_component hs ⟨c, a⟩).symm.trans
          ((ConnectedComponent.connectedComponentMk_eq_of_adj he).trans (decode_component hs ⟨d, b⟩))
      exact iff_of_false hsource htarget

abbrev PinnedHoms {V : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (P : Set V) (pin : P → W) :=
  {f : G →g H // ∀ x : P, f x = pin x}

/-- Postcomposition by a genuine graph isomorphism transports all pins. -/
def pinnedEquiv {V Z : Type*} {G : SimpleGraph V} {K : SimpleGraph Z}
    (e : H ≃g K) (P : Set V) (pin : P → W) :
    PinnedHoms G H P pin ≃ PinnedHoms G K P (fun x => e (pin x)) where
  toFun f := ⟨⟨fun x => e (f.1 x), by
    intro x y h
    exact e.map_rel_iff.mpr (f.1.map_rel' h)⟩, by
      intro x
      exact congrArg e (f.2 x)⟩
  invFun f := ⟨⟨fun x => e.symm (f.1 x), by
    intro x y h
    exact e.symm.map_rel_iff.mpr (f.1.map_rel' h)⟩, by
      intro x
      change e.symm (f.1 x) = pin x
      rw [f.2 x]
      exact e.symm_apply_apply _⟩
  left_inv f := by
    apply Subtype.ext
    ext x
    exact e.symm_apply_apply (f.1 x)
  right_inv f := by
    apply Subtype.ext
    ext x
    exact e.apply_symm_apply (f.1 x)

theorem pinned_count_transport {V : Type*} {G : SimpleGraph V}
    (hH : H.IsAcyclic)
    (hs : ∀ c : H.ConnectedComponent, HomForestStar.IsStar (H.induce c.supp))
    (P : Set V) (pin : P → W) :
    Nat.card (PinnedHoms G H P pin) =
      Nat.card (HomStarForest.PinnedGraphHoms G P
        (fun x => (starForestIso hH hs).symm (pin x))) :=
  Nat.card_congr (pinnedEquiv (starForestIso hH hs).symm P pin)

private theorem univ_canonical {X : Type*} [Finite X] (F : Fintype X) :
    @Finset.univ X F = @Finset.univ X (Fintype.ofFinite X) :=
  congrArg (fun F : Fintype X => @Finset.univ X F) (Subsingleton.elim _ _)

set_option maxHeartbeats 1000000 in
theorem arbitrary_star_forest_formula {V : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} (hH : H.IsAcyclic)
    (hs : ∀ c : H.ConnectedComponent, HomForestStar.IsStar (H.induce c.supp))
    (b : ∀ c : G.ConnectedComponent, c.supp → Bool)
    (hb : ∀ c, HomStarConstraint.IsColoring (G.induce c.supp) (b c))
    (P : Set V) (pin : P → W) :
    Nat.card (PinnedHoms G H P pin) =
      ∏ c : G.ConnectedComponent, ∑ i : H.ConnectedComponent,
        ((∏ x : c.supp, HomStarForest.vertexFactor P
          (fun x => (starForestIso hH hs).symm (pin x)) i (b c x) x) +
        (∏ x : c.supp, HomStarForest.vertexFactor P
          (fun x => (starForestIso hH hs).symm (pin x)) i (!(b c x)) x)) :=
  by
    rw [pinned_count_transport hH hs P pin]
    have ht := HomStarForest.graph_pinned_polynomial_formula (A := Leaf hs) b hb P
      (fun x => (starForestIso hH hs).symm (pin x))
    have hGinst : HomStarForest.componentFintype G =
        (inferInstance : Fintype G.ConnectedComponent) := Subsingleton.elim _ _
    have hHinst : HomStarForest.componentFintype H =
        (inferInstance : Fintype H.ConnectedComponent) := Subsingleton.elim _ _
    simpa only [hGinst, hHinst, univ_canonical] using ht

end HomStarTransport

#print axioms HomStarTransport.starForestIso
#print axioms HomStarTransport.pinned_count_transport
#print axioms HomStarTransport.arbitrary_star_forest_formula
