import HomTransfer
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Relation

namespace HomTransfer

universe u v w z
variable {σ : Signature.{u}} {A : Type v} {B : Type w} {X : Type z}

open Function Relation
open scoped BigOperators

/-- Quotient relations contain precisely the images of the original ordered tuples. -/
def quotientRelations {Y : Type*} (R : Relations σ Y) (g : Y → Y → Prop) :
    Relations σ (Quotient (EqvGen.setoid g)) :=
  fun r t => ∃ s, R r s ∧ (Quotient.mk (EqvGen.setoid g)) ∘ s = t

private theorem constantOnClosure {Y : Type*} {g : Y → Y → Prop} {f : Y → B}
    (h : ∀ a b, g a b → f a = f b) {a b : Y} (hab : EqvGen g a b) : f a = f b := by
  induction hab with
  | rel a b hab => exact h a b hab
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Every map from the quotient corresponds to exactly one map of the original structure
that identifies each generating pair. -/
def quotientHomEquiv {Y : Type*} (R : Relations σ Y) (g : Y → Y → Prop)
    (U : Relations σ B) :
    {f // Preserves (quotientRelations R g) U f} ≃
      {f // Preserves R U f ∧ ∀ a b, g a b → f a = f b} where
  toFun f := ⟨f.1 ∘ Quotient.mk (EqvGen.setoid g),
    fun r t ht => f.2 r _ ⟨t, ht, rfl⟩,
    fun a b hab => congrArg f.1 (Quotient.sound (EqvGen.rel a b hab))⟩
  invFun f := ⟨Quotient.lift f.1 (fun _ _ h => constantOnClosure f.2.2 h), by
    rintro r _ ⟨t, ht, rfl⟩
    exact f.2.1 r t ht⟩
  left_inv f := by
    apply Subtype.ext
    funext q
    obtain ⟨a, rfl⟩ := Quotient.mk_surjective q
    rfl
  right_inv f := Subtype.ext rfl

/-- The disjoint union has precisely the tuples from the two summands. -/
def anchorUnion (S : Relations σ X) (T : Relations σ A) : Relations σ (A ⊕ X) :=
  fun r t => (∃ s, T r s ∧ Sum.inl ∘ s = t) ∨ (∃ s, S r s ∧ Sum.inr ∘ s = t)

/-- Glue every pinned source vertex to its anchor image, and identify both members
of each selected unordered pair. -/
def anchorIdentifications {P : Set X} (pin : P → A)
    (pairs : Finset (Finset A)) (a b : A ⊕ X) : Prop :=
  (∃ x : P, a = .inr x.1 ∧ b = .inl (pin x)) ∨
    ∃ e ∈ pairs, ∃ i ∈ e, ∃ j ∈ e, a = .inl i ∧ b = .inl j

/-- The finite relational instance used in one forced-equality query. -/
def anchorQuotient (S : Relations σ X) (T : Relations σ A) {P : Set X} (pin : P → A)
    (pairs : Finset (Finset A)) :
    Relations σ (Quotient (EqvGen.setoid (anchorIdentifications pin pairs))) :=
  quotientRelations (anchorUnion S T) (anchorIdentifications pin pairs)

instance finiteAnchorQuotient [Finite A] [Finite X] {P : Set X} (pin : P → A)
    (pairs : Finset (Finset A)) :
    Finite (Quotient (EqvGen.setoid (anchorIdentifications pin pairs))) := by
  letI : Fintype A := Fintype.ofFinite A
  letI : Fintype X := Fintype.ofFinite X
  exact Finite.of_surjective _ Quotient.mk_surjective

/-- An anchor map and a source map which agree at pins, before imposing injectivity. -/
abbrev GluedAnchorPair (S : Relations σ X) (T : Relations σ A) (U : Relations σ B)
    {P : Set X} (pin : P → A) :=
  {p : (A → B) × (X → B) // Preserves T U p.1 ∧
    Preserves S U p.2 ∧ ∀ x : P, p.2 x.1 = p.1 (pin x)}

/-- The selected finite set is collapsed to one color. -/
def pairConstant (f : A → B) (e : Finset A) : Prop :=
  ∀ i ∈ e, ∀ j ∈ e, f i = f j

private def unionHomEquiv (S : Relations σ X) (T : Relations σ A) (U : Relations σ B)
    {P : Set X} (pin : P → A) (pairs : Finset (Finset A)) :
    {f // Preserves (anchorUnion S T) U f ∧
      ∀ a b, anchorIdentifications pin pairs a b → f a = f b} ≃
    {f : GluedAnchorPair S T U pin // ∀ e ∈ pairs, pairConstant f.1.1 e} where
  toFun f :=
    ⟨⟨(f.1 ∘ Sum.inl, f.1 ∘ Sum.inr),
      fun r t ht => f.2.1 r _ (Or.inl ⟨t, ht, rfl⟩),
      fun r t ht => f.2.1 r _ (Or.inr ⟨t, ht, rfl⟩),
      fun x => f.2.2 _ _ (Or.inl ⟨x, rfl, rfl⟩)⟩,
      fun e he i hi j hj => f.2.2 _ _ (Or.inr ⟨e, he, i, hi, j, hj, rfl, rfl⟩)⟩
  invFun f := ⟨Sum.elim f.1.1.1 f.1.1.2, by
    intro r t ht
    rcases ht with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · exact f.1.2.1 r s hs
    · exact f.1.2.2.1 r s hs, by
    intro a b h
    rcases h with ⟨x, rfl, rfl⟩ | ⟨e, he, i, hi, j, hj, rfl, rfl⟩
    · exact f.1.2.2.2 x
    · exact f.2 e he i hi j hj⟩
  left_inv f := Subtype.ext (funext fun a => by cases a <;> rfl)
  right_inv f := Subtype.ext (Subtype.ext rfl)

/-- The quotient query counts exactly the glued maps that collapse all selected pairs. -/
def anchorQuotientHomEquiv (S : Relations σ X) (T : Relations σ A) (U : Relations σ B)
    {P : Set X} (pin : P → A) (pairs : Finset (Finset A)) :
    {f // Preserves (anchorQuotient S T pin pairs) U f} ≃
    {f : GluedAnchorPair S T U pin // ∀ e ∈ pairs, pairConstant f.1.1 e} :=
  (quotientHomEquiv (anchorUnion S T) (anchorIdentifications pin pairs) U).trans
    (unionHomEquiv S T U pin pairs)

/-- The finite set of all unordered pairs of distinct anchor vertices. -/
noncomputable def unorderedAnchorPairs (A : Type v) [Fintype A] : Finset (Finset A) := by
  classical
  exact Finset.univ.powerset.filter fun s => s.card = 2

private theorem injective_iff_no_pairConstant [Fintype A] (f : A → B) :
    Injective f ↔ ∀ e ∈ unorderedAnchorPairs A, ¬pairConstant f e := by
  classical
  have mem (e : Finset A) : e ∈ unorderedAnchorPairs A ↔ e.card = 2 := by
    simp [unorderedAnchorPairs]
  constructor
  · intro hf e he hc
    obtain ⟨i, j, hne, rfl⟩ := Finset.card_eq_two.mp ((mem e).mp he)
    exact hne (hf (hc i (by simp) j (by simp)))
  · intro h i j hij
    by_contra hne
    have he := (mem ({i, j} : Finset A)).mpr (Finset.card_pair hne)
    apply h {i, j} he
    simp only [pairConstant, Finset.mem_insert, Finset.mem_singleton]
    rintro a (rfl | rfl) b (rfl | rfl)
    · rfl
    · exact hij
    · exact hij.symm
    · rfl

private def anchorPairEquivAvoid [Fintype A]
    (S : Relations σ X) (T : Relations σ A) (U : Relations σ B)
    {P : Set X} (pin : P → A) :
    AnchorPair S T U pin ≃
    {f : GluedAnchorPair S T U pin // ∀ e ∈ unorderedAnchorPairs A, ¬pairConstant f.1.1 e} where
  toFun f := ⟨⟨f.1, f.2.1, f.2.2.2.1, f.2.2.2.2⟩,
    (injective_iff_no_pairConstant _).mp f.2.2.1⟩
  invFun f := ⟨f.1.1, f.1.2.1, (injective_iff_no_pairConstant _).mpr f.2,
    f.1.2.2.1, f.1.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem cardIndicator {Y : Type*} [Fintype Y] (p : Y → Prop) [DecidablePred p] :
    (Nat.card {y // p y} : ℤ) = ∑ y, if p y then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]

/-- Inclusion–exclusion for finitely many forbidden properties, as an integer count. -/
theorem finite_avoid_count {Y I : Type*} [Fintype Y] (E : Finset I)
    (bad : I → Y → Prop) :
    (Nat.card {y // ∀ e ∈ E, ¬bad e y} : ℤ) =
      ∑ F ∈ E.powerset, (-1 : ℤ) ^ F.card * (Nat.card {y // ∀ e ∈ F, bad e y} : ℤ) := by
  classical
  let w (e : I) (y : Y) : ℤ := if bad e y then 1 else 0
  have prodIndicator (F : Finset I) (y : Y) :
      (∏ e ∈ F, w e y) = if ∀ e ∈ F, bad e y then 1 else 0 := by
    simp only [w, Finset.prod_ite_zero, Finset.prod_const_one]
  have expansion (y : Y) :
      (if ∀ e ∈ E, ¬bad e y then 1 else 0 : ℤ) =
        ∑ F ∈ E.powerset, (-1 : ℤ) ^ F.card * (∏ e ∈ F, w e y) := by
    have hexpand := Finset.prod_sub (fun _ : I => (1 : ℤ)) (fun e => w e y) E
    simp only [Finset.prod_const_one, mul_one] at hexpand
    rw [← hexpand]
    by_cases h : ∀ e ∈ E, ¬bad e y
    · rw [if_pos h]
      exact (Finset.prod_eq_one (fun e he => by simp [w, h e he])).symm
    · rw [if_neg h]
      push_neg at h
      obtain ⟨e, he, hb⟩ := h
      exact (Finset.prod_eq_zero he (by simp [w, hb])).symm
  rw [cardIndicator]
  calc
    _ = ∑ y : Y, ∑ F ∈ E.powerset, (-1 : ℤ) ^ F.card * (∏ e ∈ F, w e y) :=
      Finset.sum_congr rfl fun y _ => expansion y
    _ = ∑ F ∈ E.powerset, ∑ y : Y, (-1 : ℤ) ^ F.card * (∏ e ∈ F, w e y) :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro F _
      rw [← Finset.mul_sum, cardIndicator]
      simp only [prodIndicator]

/-- The integer alternating sum of unpinned quotient queries counts exactly the
compatible pairs of a source map and an injective anchor map. -/
theorem anchorPair_card_eq_quotient_sum [Fintype A] [Finite X] [Finite B]
    (S : Relations σ X) (T : Relations σ A) (U : Relations σ B)
    {P : Set X} (pin : P → A) :
    (Nat.card (AnchorPair S T U pin) : ℤ) =
      ∑ F ∈ (unorderedAnchorPairs A).powerset, (-1 : ℤ) ^ F.card *
        (Nat.card {f // Preserves (anchorQuotient S T pin F) U f} : ℤ) := by
  classical
  letI : Fintype (GluedAnchorPair S T U pin) := Fintype.ofFinite _
  rw [Nat.card_congr (anchorPairEquivAvoid S T U pin)]
  rw [finite_avoid_count]
  apply Finset.sum_congr rfl
  intro F _
  rw [Nat.card_congr (anchorQuotientHomEquiv S T U pin F)]

end HomTransfer

#print axioms HomTransfer.quotientHomEquiv
#print axioms HomTransfer.anchorQuotientHomEquiv
#print axioms HomTransfer.finite_avoid_count
#print axioms HomTransfer.anchorPair_card_eq_quotient_sum
