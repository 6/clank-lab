import HomObserved
import HomRelDigits

open HomTransfer HomRelDigits HomDigits
open scoped BigOperators

namespace HomCost

universe u

variable {σ : Signature.{u}} {X A : Type}

noncomputable section
open Classical

/-- A concrete finite source. Its row lists enumerate the actual relation subtypes. -/
structure Query (σ : Signature.{u}) where
  Vertex : Type
  finite : Finite Vertex
  rows : Relations σ Vertex

instance (Q : Query σ) : Finite Q.Vertex := Q.finite

def Query.of [Finite X] (R : Relations σ X) : Query σ := ⟨X, inferInstance, R⟩

/-- This lists each ordered row once, including rows whose coordinates repeat. -/
def Query.rowList (Q : Query σ) (r : σ.Symbol) : List {row // Q.rows r row} :=
  letI := Fintype.ofFinite Q.Vertex
  letI := Fintype.ofFinite {row // Q.rows r row}
  Finset.univ.toList

theorem Query.rowList_length (Q : Query σ) (r : σ.Symbol) :
    (Q.rowList r).length = Nat.card {row // Q.rows r row} := by
  letI := Fintype.ofFinite Q.Vertex
  letI := Fintype.ofFinite {row // Q.rows r row}
  simp [Query.rowList]

/-- Size in vertex labels and rows. For fixed arities each row has fixed length. -/
def Query.size [Fintype σ.Symbol] (Q : Query σ) : ℕ :=
  Nat.card Q.Vertex + totalTuples Q.rows

theorem Query.size_eq_lists [Fintype σ.Symbol] (Q : Query σ) :
    Q.size = Nat.card Q.Vertex + ∑ r, (Q.rowList r).length := by
  simp only [Query.size, totalTuples, Query.rowList_length]

/-- The vertices and the explicit list of partial pins supplement the relation lists. -/
structure PinnedQuery (σ : Signature.{u}) (A : Type) where
  source : Query σ
  domain : Set source.Vertex
  pin : domain → A

def PinnedQuery.of [Finite X] (R : Relations σ X) {P : Set X} (pin : P → A) :
    PinnedQuery σ A := ⟨Query.of R, P, pin⟩

def PinnedQuery.pinList (Q : PinnedQuery σ A) : List (Q.source.Vertex × A) :=
  letI := Fintype.ofFinite Q.source.Vertex
  letI := Fintype.ofFinite Q.domain
  Finset.univ.toList.map (fun x => (x.val, Q.pin x))

theorem PinnedQuery.pinList_length (Q : PinnedQuery σ A) :
    Q.pinList.length = Nat.card Q.domain := by
  letI := Fintype.ofFinite Q.source.Vertex
  letI := Fintype.ofFinite Q.domain
  simp [PinnedQuery.pinList]

def PinnedQuery.size [Fintype σ.Symbol] (Q : PinnedQuery σ A) : ℕ :=
  Q.source.size + Q.pinList.length

theorem PinnedQuery.size_le [Fintype σ.Symbol] (Q : PinnedQuery σ A) :
    Q.size ≤ 2 * Q.source.size := by
  rw [PinnedQuery.size, PinnedQuery.pinList_length]
  have h : Nat.card Q.domain ≤ Nat.card Q.source.Vertex := Nat.card_le_card_of_injective (Subtype.val : Q.domain → Q.source.Vertex)
    Subtype.val_injective
  have hsize : Nat.card Q.source.Vertex ≤ Q.source.size := Nat.le_add_right _ _
  omega

/-- Every target row has a preimage from a row of the source structure. -/
theorem quotient_row_card_le [Finite X] (R : Relations σ X) (g : X → X → Prop)
    (r : σ.Symbol) : Nat.card {t // quotientRelations R g r t} ≤ Nat.card {t // R r t} := by
  letI := Fintype.ofFinite X
  let f : {t // R r t} → {t // quotientRelations R g r t} :=
    fun t => ⟨Quotient.mk _ ∘ t.val, ⟨t.val, t.property, rfl⟩⟩
  apply Nat.card_le_card_of_surjective f
  rintro ⟨t, ⟨s, hs, rfl⟩⟩
  exact ⟨⟨s, hs⟩, rfl⟩

theorem anchor_union_row_card_le [Finite X] [Finite A]
    (S : Relations σ X) (T : Relations σ A) (r : σ.Symbol) :
    Nat.card {t // anchorUnion S T r t} ≤ Nat.card {t // T r t} + Nat.card {t // S r t} := by
  letI := Fintype.ofFinite X
  letI := Fintype.ofFinite A
  let f : ({t // T r t} ⊕ {t // S r t}) → {t // anchorUnion S T r t} :=
    Sum.elim
      (fun t => ⟨Sum.inl ∘ t.val, Or.inl ⟨t.val, t.property, rfl⟩⟩)
      (fun t => ⟨Sum.inr ∘ t.val, Or.inr ⟨t.val, t.property, rfl⟩⟩)
  have hf : Function.Surjective f := by
    rintro ⟨t, ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩⟩
    · exact ⟨Sum.inl ⟨s, hs⟩, rfl⟩
    · exact ⟨Sum.inr ⟨s, hs⟩, rfl⟩
  simpa [Nat.card_sum] using Nat.card_le_card_of_surjective f hf

/-- The vertex or row image can collapse, and each resulting row comes from one summand. -/
theorem anchor_size_le [Fintype σ.Symbol] [Finite X] [Finite A]
    (S : Relations σ X) (T : Relations σ A) {P : Set X} (pin : P → A) (F : Finset (Finset A)) :
    (Query.of (anchorQuotient S T pin F)).size ≤ (Query.of S).size + (Query.of T).size := by
  letI := Fintype.ofFinite X
  letI := Fintype.ofFinite A
  have hv := Nat.card_le_card_of_surjective
    (Quotient.mk (Relation.EqvGen.setoid (anchorIdentifications pin F))) Quotient.mk_surjective
  rw [Nat.card_sum] at hv
  have ht : totalTuples (anchorQuotient S T pin F) ≤ totalTuples T + totalTuples S := by
    unfold totalTuples
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun r _ =>
      (quotient_row_card_le (anchorUnion S T) (anchorIdentifications pin F) r).trans
        (anchor_union_row_card_le S T r))
  change Nat.card (Quotient (Relation.EqvGen.setoid (anchorIdentifications pin F))) +
    totalTuples (anchorQuotient S T pin F) ≤
    Nat.card X + totalTuples S + (Nat.card A + totalTuples T)
  omega

theorem digit_row_card_le [LinearOrder A] {n b : ℕ} (S : Relations σ (Fin n))
    (guess : Fin b → DifferenceGuess A n) (r : σ.Symbol) :
    Nat.card {t // queryRelations S guess r t} ≤ (b + 1) * Nat.card {t // S r t} := by
  let f : (Fin (b + 1) × {t // S r t}) → {t // queryRelations S guess r t} :=
    fun ⟨i, t⟩ => ⟨copyMap guess i ∘ t.val, ⟨i, t.val, t.property, rfl⟩⟩
  have hf : Function.Surjective f := by
    rintro ⟨t, ⟨i, s, hs, rfl⟩⟩
    exact ⟨⟨i, ⟨s, hs⟩⟩, rfl⟩
  simpa [Nat.card_prod] using Nat.card_le_card_of_surjective f hf

/-- Each copied row has at most one image, so one digit quotient has linear size. -/
theorem digit_size_le [Fintype σ.Symbol] [LinearOrder A] {n b : ℕ}
    (S : Relations σ (Fin n)) (guess : Fin b → DifferenceGuess A n) :
    (Query.of (queryRelations S guess)).size ≤ (b + 1) * (Query.of S).size := by
  have ht : totalTuples (queryRelations S guess) ≤ (b + 1) * totalTuples S := by
    unfold totalTuples
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun r _ => digit_row_card_le S guess r)
  have hv := queryVertices_card_le guess
  change Nat.card (QueryVertices guess) + totalTuples (queryRelations S guess) ≤
    (b + 1) * (Nat.card (Fin n) + totalTuples S)
  have hn : Nat.card (Fin n) = n := by simp [Nat.card_eq_fintype_card]
  rw [hn, Nat.mul_add]
  exact Nat.add_le_add hv ht

/-- Consistency leaves one pin location per pinned quotient vertex. -/
theorem digit_pinned_size_le [Fintype σ.Symbol] [LinearOrder A] {n b : ℕ}
    (S : Relations σ (Fin n)) {P : Set (Fin n)} (pin : P → A)
    (guess : Fin b → DifferenceGuess A n) :
    (PinnedQuery.of (queryRelations S guess) (selectPin (queryPins pin guess))).size ≤
      2 * (b + 1) * (Query.of S).size := by
  rw [Nat.mul_assoc]
  exact (PinnedQuery.size_le _).trans (Nat.mul_le_mul_left _ (digit_size_le S guess))

end

end HomCost
