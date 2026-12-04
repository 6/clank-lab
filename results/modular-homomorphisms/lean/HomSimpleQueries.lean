import HomAnchor
import HomCycle

namespace HomTransfer

open scoped BigOperators

universe u v w
variable {A : Type u} {B : Type v} {X : Type w}

/-- The ordered tuple with the given endpoints. -/
def edgeTuple {Y : Type*} (x y : Y) : Fin 2 → Y :=
  Fin.cases x (fun _ => y)

private theorem fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by omega

private theorem edgeTuple_eta {Y : Type*} (t : Fin 2 → Y) :
    edgeTuple (t 0) (t 1) = t := by
  funext i
  obtain rfl | rfl := fin_two_cases i <;> rfl

/-- A source query can have ordered edges and repeated endpoints. -/
def orderedEdge {Y : Type*} (S : Relations simpleGraphSignature Y) (x y : Y) : Prop :=
  S () (edgeTuple x y)

/-- Diagonal tuples represent loops, which cannot map into a simple graph. -/
def QueryHasLoop {Y : Type*} (S : Relations simpleGraphSignature Y) : Prop :=
  ∃ x, orderedEdge S x x

/-- A finite ordered edge list detects loops by inspecting only its entries. -/
theorem queryHasLoop_iff_list {Y : Type*} (S : Relations simpleGraphSignature Y)
    (edges : List (Y × Y)) (hedges : ∀ x y, (x, y) ∈ edges ↔ orderedEdge S x y) :
    QueryHasLoop S ↔ ∃ e ∈ edges, e.1 = e.2 := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨(x, x), (hedges _ _).mpr hx, rfl⟩
  · rintro ⟨⟨x, y⟩, he, heq⟩
    change x = y at heq
    subst y
    exact ⟨x, (hedges _ _).mp he⟩

/-- Symmetrize the binary query and discard diagonal tuples. Edges are propositions
on vertex pairs, so duplicate images of tuples do not add edges. -/
def simpleQueryGraph {Y : Type*} (S : Relations simpleGraphSignature Y) : SimpleGraph Y where
  Adj x y := x ≠ y ∧ (orderedEdge S x y ∨ orderedEdge S y x)
  symm := fun _ _ h => ⟨h.1.symm, h.2.symm⟩
  loopless := fun _ h => h.1 rfl

/-- An edge survives exactly when a distinct endpoint pair occurs in either
order in the input list. This description tolerates repeated input entries. -/
theorem simpleQuery_adj_iff_list {Y : Type*} (S : Relations simpleGraphSignature Y)
    (edges : List (Y × Y)) (hedges : ∀ x y, (x, y) ∈ edges ↔ orderedEdge S x y) (x y : Y) :
    (simpleQueryGraph S).Adj x y ↔ x ≠ y ∧ ((x, y) ∈ edges ∨ (y, x) ∈ edges) := by
  change (x ≠ y ∧ (orderedEdge S x y ∨ orderedEdge S y x)) ↔ _
  rw [hedges, hedges]

/-- An ordinary homomorphism between simple graphs. -/
abbrev SimpleQueryHom (G : SimpleGraph X) (H : SimpleGraph A) :=
  {f : X → A // ∀ ⦃x y⦄, G.Adj x y → H.Adj (f x) (f y)}

/-- An ordinary graph homomorphism fixing arbitrary prescribed vertices. -/
abbrev SimpleQueryPinnedHom (G : SimpleGraph X) (H : SimpleGraph A)
    {P : Set X} (pin : P → A) :=
  {f : X → A // (∀ ⦃x y⦄, G.Adj x y → H.Adj (f x) (f y)) ∧
    ∀ x : P, f x.1 = pin x}

theorem query_loop_forbids_preserves {S : Relations simpleGraphSignature X} {H : SimpleGraph A}
    (hloop : QueryHasLoop S) (f : X → A) : ¬ Preserves S (simpleGraphRelations H) f := by
  rintro hf
  obtain ⟨x, hx⟩ := hloop
  exact (show H.Adj (f x) (f x) from hf () _ hx).ne rfl

/-- For a loopless query, symmetrization of the source preserves all homomorphisms. -/
theorem simpleQuery_preserves_iff {S : Relations simpleGraphSignature X} {H : SimpleGraph A}
    (hloop : ¬ QueryHasLoop S) (f : X → A) :
    Preserves S (simpleGraphRelations H) f ↔
      (∀ ⦃x y⦄, (simpleQueryGraph S).Adj x y → H.Adj (f x) (f y)) := by
  constructor
  · intro hf x y he
    rcases he.2 with h | h
    · exact hf () _ h
    · exact (show H.Adj (f y) (f x) from hf () _ h).symm
  · rintro hf ⟨⟩ t ht
    have ht' : orderedEdge S (t (0 : Fin 2)) (t (1 : Fin 2)) := by
      simpa only [orderedEdge, edgeTuple_eta] using ht
    have hxy : t (0 : Fin 2) ≠ t (1 : Fin 2) := by
      intro he
      rw [← he] at ht'
      exact hloop ⟨_, ht'⟩
    exact hf ⟨hxy, Or.inl ht'⟩

/-- Symmetrization leaves the same vertex maps and all pins intact. -/
def simpleQueryPinnedEquiv {S : Relations simpleGraphSignature X} {H : SimpleGraph A}
    (hloop : ¬ QueryHasLoop S) {P : Set X} (pin : P → A) :
    PinnedHom S (simpleGraphRelations H) pin ≃ SimpleQueryPinnedHom (simpleQueryGraph S) H pin where
  toFun f := ⟨f.1, (simpleQuery_preserves_iff hloop f.1).mp f.2.1, f.2.2⟩
  invFun f := ⟨f.1, (simpleQuery_preserves_iff hloop f.1).mpr f.2.1, f.2.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- The reduction answers a query with a loop locally and otherwise queries a simple graph. -/
noncomputable def simpleQueryCount (S : Relations simpleGraphSignature X) (H : SimpleGraph A) : ℕ := by
  classical
  exact if QueryHasLoop S then 0 else Nat.card (SimpleQueryHom (simpleQueryGraph S) H)

/-- The reduction for arbitrary pins. The loop test ignores the pins. -/
noncomputable def simpleQueryPinnedCount (S : Relations simpleGraphSignature X) (H : SimpleGraph A)
    {P : Set X} (pin : P → A) : ℕ := by
  classical
  exact if QueryHasLoop S then 0 else Nat.card (SimpleQueryPinnedHom (simpleQueryGraph S) H pin)

theorem query_count_eq_simpleQueryCount (S : Relations simpleGraphSignature X) (H : SimpleGraph A) :
    Nat.card {f // Preserves S (simpleGraphRelations H) f} = simpleQueryCount S H := by
  classical
  by_cases h : QueryHasLoop S
  · rw [simpleQueryCount, if_pos h]
    exact Nat.card_eq_zero.mpr (Or.inl ⟨fun f => query_loop_forbids_preserves h f.1 f.2⟩)
  · rw [simpleQueryCount, if_neg h]
    exact Nat.card_congr (Equiv.subtypeEquivRight (simpleQuery_preserves_iff h))

theorem pinnedQuery_count_eq_simpleQueryPinnedCount (S : Relations simpleGraphSignature X)
    (H : SimpleGraph A) {P : Set X} (pin : P → A) :
    Nat.card (PinnedHom S (simpleGraphRelations H) pin) = simpleQueryPinnedCount S H pin := by
  classical
  by_cases h : QueryHasLoop S
  · rw [simpleQueryPinnedCount, if_pos h]
    exact Nat.card_eq_zero.mpr (Or.inl ⟨fun f => query_loop_forbids_preserves h f.1 f.2.1⟩)
  · rw [simpleQueryPinnedCount, if_neg h]
    exact Nat.card_congr (simpleQueryPinnedEquiv h pin)

/-- An ordered quotient edge is precisely an original edge with both endpoints
replaced by their equivalence classes. -/
theorem quotientQuery_orderedEdge_iff (S : Relations simpleGraphSignature X) (g : X → X → Prop)
    (q r : Quotient (Relation.EqvGen.setoid g)) :
    orderedEdge (quotientRelations S g) q r ↔
      ∃ x y, orderedEdge S x y ∧ Quotient.mk _ x = q ∧ Quotient.mk _ y = r := by
  constructor
  · rintro ⟨t, ht, hq⟩
    refine ⟨t (0 : Fin 2), t (1 : Fin 2), ?_, congrFun hq (0 : Fin 2), congrFun hq (1 : Fin 2)⟩
    simpa only [orderedEdge, edgeTuple_eta] using ht
  · rintro ⟨x, y, he, hx, hy⟩
    refine ⟨edgeTuple x y, he, ?_⟩
    funext i
    obtain rfl | rfl := fin_two_cases i
    · exact hx
    · exact hy

/-- A quotient query has a loop exactly when some original edge is collapsed.
The equivalence closure includes identifications reached through chains. -/
theorem quotientQuery_hasLoop_iff (S : Relations simpleGraphSignature X) (g : X → X → Prop) :
    QueryHasLoop (quotientRelations S g) ↔
      ∃ x y, orderedEdge S x y ∧ Relation.EqvGen g x y := by
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨x, y, he, hx, hy⟩ := (quotientQuery_orderedEdge_iff S g q q).mp hq
    exact ⟨x, y, he, Quotient.exact (hx.trans hy.symm)⟩
  · rintro ⟨x, y, he, hxy⟩
    exact ⟨_, (quotientQuery_orderedEdge_iff S g _ _).mpr
      ⟨x, y, he, rfl, (Quotient.sound hxy).symm⟩⟩

/-- Every term in the anchor inclusion-exclusion sum is either zero from a loop
or the count of maps from an ordinary finite simple graph. -/
theorem anchorPair_card_eq_simpleQuery_sum [Fintype A] [Finite X] [Finite B]
    (G : SimpleGraph X) (T : SimpleGraph A) (H : SimpleGraph B)
    {P : Set X} (pin : P → A) :
    (Nat.card (AnchorPair (simpleGraphRelations G) (simpleGraphRelations T)
      (simpleGraphRelations H) pin) : ℤ) =
      ∑ F ∈ (unorderedAnchorPairs A).powerset, (-1 : ℤ) ^ F.card *
        (simpleQueryCount (anchorQuotient (simpleGraphRelations G) (simpleGraphRelations T)
          pin F) H : ℤ) := by
  rw [anchorPair_card_eq_quotient_sum]
  apply Finset.sum_congr rfl
  intro F _
  rw [query_count_eq_simpleQueryCount]

/-- The ordered adjacency entries of a graph. The edge-list encoding may
store both orientations, so this bounds the length of an undirected list too. -/
abbrev OrderedGraphEdges {Y : Type*} (G : SimpleGraph Y) :=
  {e : Y × Y // G.Adj e.1 e.2}

private theorem natCard_zmod (n : ℕ) [NeZero n] : Nat.card (ZMod n) = n := by
  rw [Nat.card_eq_fintype_card, ZMod.card]

/-- The gadget has a cycle and its pinned leaves for every input vertex. -/
theorem cycleGadget_vertex_count [Finite X] (n : ℕ) [NeZero n] :
    Nat.card (CycleGadgetVertex X n) = 2 * n * Nat.card X := by
  simp only [CycleGadgetVertex, Nat.card_prod, Nat.card_sum, natCard_zmod]
  ring

/-- There is one pin for each cycle index in each copy. -/
theorem cycleGadget_pin_count [Finite X] (n : ℕ) [NeZero n] :
    Nat.card (cycleGadgetPinSet X n) = n * Nat.card X := by
  let e : X × ZMod n ≃ cycleGadgetPinSet X n :=
    Equiv.ofBijective (fun p : X × ZMod n => ⟨(p.1, .inr p.2), p.1, p.2, rfl⟩) (by
      constructor
      · intro p q he
        have hh : (p.1, Sum.inr p.2) = ((q.1, Sum.inr q.2) : CycleGadgetVertex X n) :=
          congrArg Subtype.val he
        exact Prod.ext (congrArg (fun e : CycleGadgetVertex X n => e.1) hh)
          (Sum.inr.inj (congrArg (fun e : CycleGadgetVertex X n => e.2) hh))
      · rintro ⟨z, hz⟩
        obtain ⟨x, i, rfl⟩ := hz
        exact ⟨(x, i), rfl⟩)
  rw [← Nat.card_congr e, Nat.card_prod, natCard_zmod, Nat.mul_comm]

private def cycleGadget_edgeCode {n : ℕ} (G : SimpleGraph X) (h3 : 3 ≤ n) :
    ((Bool × Bool) × (X × ZMod n)) ⊕ OrderedGraphEdges G →
      OrderedGraphEdges (cycleGadget G h3)
  | .inl ((false, false), x, i) => ⟨((x, .inl i), (x, .inl (i + 1))), CycleGadgetAdj.cycle x i⟩
  | .inl ((false, true), x, i) => ⟨((x, .inl (i + 1)), (x, .inl i)), CycleGadgetAdj.cycleRev x i⟩
  | .inl ((true, false), x, i) => ⟨((x, .inl i), (x, .inr i)), CycleGadgetAdj.leaf x i⟩
  | .inl ((true, true), x, i) => ⟨((x, .inr i), (x, .inl i)), CycleGadgetAdj.leafRev x i⟩
  | .inr e => ⟨((e.1.1, .inl 0), (e.1.2, .inl 0)), CycleGadgetAdj.source e.2⟩

/-- Listing the cycle, leaf, and original root edges costs at most four
directed entries per cycle index, plus the ordered adjacency list of the input. -/
theorem cycleGadget_ordered_edges_le [Finite X] {n : ℕ} [NeZero n]
    (G : SimpleGraph X) (h3 : 3 ≤ n) :
    Nat.card (OrderedGraphEdges (cycleGadget G h3)) ≤
      4 * n * Nat.card X + Nat.card (OrderedGraphEdges G) := by
  have hsurj : Function.Surjective (cycleGadget_edgeCode G h3) := by
    rintro ⟨⟨x, y⟩, h⟩
    change CycleGadgetAdj G x y at h
    cases h with
    | cycle v i => exact ⟨.inl ((false, false), v, i), rfl⟩
    | cycleRev v i => exact ⟨.inl ((false, true), v, i), rfl⟩
    | leaf v i => exact ⟨.inl ((true, false), v, i), rfl⟩
    | leafRev v i => exact ⟨.inl ((true, true), v, i), rfl⟩
    | @source u v h => exact ⟨.inr ⟨(u, v), h⟩, rfl⟩
  calc
    _ ≤ Nat.card (((Bool × Bool) × (X × ZMod n)) ⊕ OrderedGraphEdges G) :=
      by
        letI := Fintype.ofFinite (OrderedGraphEdges G)
        letI := Fintype.ofFinite (OrderedGraphEdges (cycleGadget G h3))
        letI := Fintype.ofFinite X
        simpa only [Nat.card_eq_fintype_card] using Fintype.card_le_of_surjective _ hsurj
    _ = _ := by
      have hbool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
      simp only [Nat.card_sum, Nat.card_prod, hbool, natCard_zmod]
      ring

/-- For fixed cycle length, the total number of vertex, pin and ordered edge
records is linear in the corresponding sparse graph encoding. -/
theorem cycleGadget_encoding_size_le [Finite X] {n : ℕ} [NeZero n]
    (G : SimpleGraph X) (h3 : 3 ≤ n) :
    Nat.card (CycleGadgetVertex X n) + Nat.card (cycleGadgetPinSet X n) +
      Nat.card (OrderedGraphEdges (cycleGadget G h3)) ≤
      7 * n * Nat.card X + Nat.card (OrderedGraphEdges G) := by
  rw [cycleGadget_vertex_count, cycleGadget_pin_count]
  calc
    _ ≤ 2 * n * Nat.card X + n * Nat.card X + (4 * n * Nat.card X + Nat.card (OrderedGraphEdges G)) :=
      Nat.add_le_add_left (cycleGadget_ordered_edges_le G h3) _
    _ = _ := by ring

#print axioms queryHasLoop_iff_list
#print axioms simpleQuery_adj_iff_list
#print axioms simpleQueryPinnedEquiv
#print axioms query_count_eq_simpleQueryCount
#print axioms pinnedQuery_count_eq_simpleQueryPinnedCount
#print axioms quotientQuery_orderedEdge_iff
#print axioms quotientQuery_hasLoop_iff
#print axioms anchorPair_card_eq_simpleQuery_sum
#print axioms cycleGadget_encoding_size_le

end HomTransfer
