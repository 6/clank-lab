import HomNormalForm
import Mathlib.Data.Finset.Sort

namespace HomTransfer

universe u v w z

variable {σ : Signature.{u}} {A : Type v} {B : Type w} {C : Type z}

namespace Iso

def refl (T : Relations σ A) : Iso T T := ⟨Equiv.refl A, fun _ _ => Iff.rfl⟩

def symm {T : Relations σ A} {U : Relations σ B} (e : Iso T U) : Iso U T :=
  ⟨e.1.symm, fun r t => by
    have h : e.1 ∘ (e.1.symm ∘ t) = t := funext fun i => e.1.apply_symm_apply (t i)
    rw [← e.2 r (e.1.symm ∘ t), h]⟩

def trans {T : Relations σ A} {U : Relations σ B} {V : Relations σ C}
    (e : Iso T U) (f : Iso U V) : Iso T V :=
  ⟨e.1.trans f.1, fun r t => (f.2 r (e.1 ∘ t)).trans (e.2 r t)⟩


theorem hom_card {T : Relations σ A} {U : Relations σ B} (e : Iso T U)
    {X : Type*} (S : Relations σ X) : Nat.card (Hom S T) = Nat.card (Hom S U) :=
  Nat.card_congr (Equiv.subtypeEquiv (Equiv.arrowCongr (Equiv.refl X) e.1)
    (fun f => ⟨fun h r t ht => (e.2 r (f ∘ t)).mpr (h r t ht),
      fun h r t ht => (e.2 r (f ∘ t)).mp (h r t ht)⟩))

end Iso

def inducedSetoid (H : Relations σ A) : Setoid (Finset A) where
  r s t := Nonempty (Iso (induced H s) (induced H t))
  iseqv := ⟨fun _ => ⟨Iso.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

/-- Classes of all labelled induced subsets, including the empty subset. -/
def InducedClass (H : Relations σ A) : Type v := Quotient (inducedSetoid H)

instance [Finite A] (H : Relations σ A) : Finite (InducedClass H) :=
  letI := Fintype.ofFinite A
  Quotient.finite (inducedSetoid H)

noncomputable instance [Finite A] (H : Relations σ A) : Fintype (InducedClass H) :=
  Fintype.ofFinite _

def inducedClass (H : Relations σ A) (s : Finset A) : InducedClass H :=
  Quotient.mk (inducedSetoid H) s

noncomputable def chosenSubset {H : Relations σ A} (a : InducedClass H) : Finset A :=
  Quotient.out a

@[simp] theorem inducedClass_chosenSubset {H : Relations σ A} (a : InducedClass H) :
    inducedClass H (chosenSubset a) = a := Quotient.out_eq a

theorem inducedClass_eq_iff {H : Relations σ A} {s t : Finset A} :
    inducedClass H s = inducedClass H t ↔ Nonempty (Iso (induced H s) (induced H t)) :=
  ⟨fun h => @Quotient.exact _ (inducedSetoid H) _ _ h,
    fun h => @Quotient.sound _ (inducedSetoid H) _ _ h⟩

noncomputable def inducedClassIso (H : Relations σ A) (s : Finset A) :
    Iso (induced H s) (induced H (chosenSubset (inducedClass H s))) :=
  Classical.choice (inducedClass_eq_iff.mp (inducedClass_chosenSubset _).symm)

theorem natCard_finset (s : Finset A) : Nat.card (↥s) = s.card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]

theorem chosenSubset_card (H : Relations σ A) (s : Finset A) :
    (chosenSubset (inducedClass H s)).card = s.card := by
  rw [← natCard_finset s, ← natCard_finset (chosenSubset _)]
  exact (Nat.card_congr (inducedClassIso H s).1).symm

/-- Flatten a subset of a labelled induced structure back to the original labels. -/
def flattenSubset {s : Finset A} (t : Finset (↥s)) : Finset A :=
  t.map ⟨Subtype.val, Subtype.val_injective⟩

theorem flattenSubset_card {s : Finset A} (t : Finset (↥s)) :
    (flattenSubset t).card = t.card := Finset.card_map _

private def flattenMap {s : Finset A} (t : Finset (↥s)) (x : ↥t) : ↥(flattenSubset t) :=
  ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩

noncomputable def flattenIso (H : Relations σ A) {s : Finset A} (t : Finset (↥s)) :
    Iso (induced (induced H s) t) (induced H (flattenSubset t)) :=
  ⟨Equiv.ofBijective (flattenMap t)
    ⟨fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun y : ↥(flattenSubset t) => y.val) h)), fun y => by
      obtain ⟨a, ha, ea⟩ := Finset.mem_map.mp y.2
      exact ⟨⟨a, ha⟩, Subtype.ext ea⟩⟩, fun _ _ => Iff.rfl⟩

section Finite

variable [Finite A] (H : Relations σ A)

noncomputable abbrev numInduced : ℕ := Fintype.card (InducedClass H)

private noncomputable def classKey (secondary : InducedClass H → ℕ)
    (a : InducedClass H) : ℕ ×ₗ (ℕ ×ₗ Fin (numInduced H)) :=
  toLex ((chosenSubset a).card, toLex (secondary a, Fintype.equivFin (InducedClass H) a))

private theorem classKey_injective (secondary : InducedClass H → ℕ) :
    Function.Injective (classKey H secondary) := by
  intro a b he
  apply (Fintype.equivFin (InducedClass H)).injective
  exact congrArg (fun k => (ofLex (ofLex k).2).2) he

private noncomputable def classOrder (secondary : InducedClass H → ℕ) :
    LinearOrder (InducedClass H) := LinearOrder.lift' (classKey H secondary)
      (classKey_injective H secondary)

noncomputable def orderedClass (secondary : InducedClass H → ℕ)
    (i : Fin (numInduced H)) : InducedClass H :=
  letI := classOrder H secondary
  Fintype.orderIsoFinOfCardEq (InducedClass H) rfl i

noncomputable def classIndex (secondary : InducedClass H → ℕ)
    (a : InducedClass H) : Fin (numInduced H) :=
  letI := classOrder H secondary
  (Fintype.orderIsoFinOfCardEq (InducedClass H) rfl).symm a

@[simp] theorem orderedClass_classIndex (secondary : InducedClass H → ℕ) (a : InducedClass H) :
    orderedClass H secondary (classIndex H secondary a) = a :=
  letI := classOrder H secondary
  (Fintype.orderIsoFinOfCardEq (InducedClass H) rfl).apply_symm_apply a

@[simp] theorem classIndex_orderedClass (secondary : InducedClass H → ℕ)
    (i : Fin (numInduced H)) : classIndex H secondary (orderedClass H secondary i) = i :=
  letI := classOrder H secondary
  (Fintype.orderIsoFinOfCardEq (InducedClass H) rfl).symm_apply_apply i

private theorem classIndex_lt_of_key_lt (secondary : InducedClass H → ℕ) {a b : InducedClass H}
    (h : classKey H secondary a < classKey H secondary b) :
    classIndex H secondary a < classIndex H secondary b :=
  letI := classOrder H secondary
  (Fintype.orderIsoFinOfCardEq (InducedClass H) rfl).symm.lt_iff_lt.mpr h

private theorem classKey_lt_of_index_lt (secondary : InducedClass H → ℕ)
    {i j : Fin (numInduced H)} (h : i < j) :
    classKey H secondary (orderedClass H secondary i) <
      classKey H secondary (orderedClass H secondary j) :=
  letI := classOrder H secondary
  (Fintype.orderIsoFinOfCardEq (InducedClass H) rfl).lt_iff_lt.mpr h

theorem classIndex_lt_of_card_lt (secondary : InducedClass H → ℕ) {a b : InducedClass H}
    (h : (chosenSubset a).card < (chosenSubset b).card) :
    classIndex H secondary a < classIndex H secondary b :=
  classIndex_lt_of_key_lt H secondary (Prod.Lex.left _ _ h)

theorem classIndex_lt_of_secondary_lt (secondary : InducedClass H → ℕ) {a b : InducedClass H}
    (hc : (chosenSubset a).card = (chosenSubset b).card) (h : secondary a < secondary b) :
    classIndex H secondary a < classIndex H secondary b := by
  apply classIndex_lt_of_key_lt H secondary
  exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨hc, Prod.Lex.left _ _ h⟩)

noncomputable def inducedIndex (secondary : InducedClass H → ℕ) (s : Finset A) :
    Fin (numInduced H) :=
  classIndex H secondary (inducedClass H s)

private noncomputable def indexedSubset (secondary : InducedClass H → ℕ)
    (i : Fin (numInduced H)) : Finset A :=
  chosenSubset (orderedClass H secondary i)

private noncomputable def inducedTemplate (secondary : InducedClass H → ℕ)
    (i : Fin (numInduced H)) : Template.{u, v} σ := by
  classical
  exact {
    Vertex := ↥(indexedSubset H secondary i)
    fintype := inferInstance
    decEq := inferInstance
    relations := induced H (indexedSubset H secondary i) }

private noncomputable def omittedSubset (secondary : InducedClass H → ℕ)
    (i : Fin (numInduced H)) (omitted : (inducedTemplate H secondary i).Omitted) : Finset A := by
  classical
  exact flattenSubset (Finset.univ \ omitted.1)

/-- The induced-subset quotient provides a certified representative table for every finite H.
Vertex cardinality comes first, then the supplied class statistic, then a finite tie-break. -/
noncomputable def inducedTable (secondary : InducedClass H → ℕ) :
    RepresentativeTable.{u, v} σ (numInduced H) where
  template := inducedTemplate H secondary
  representative i omitted := inducedIndex H secondary (omittedSubset H secondary i omitted)
  before i omitted := by
    classical
    unfold inducedIndex
    nth_rw 2 [← classIndex_orderedClass H secondary i]
    apply classIndex_lt_of_card_lt H secondary
    rw [chosenSubset_card, omittedSubset, flattenSubset_card]
    have hlt := properContribution_card_lt omitted.2
    change Nat.card (↥(Finset.univ \ omitted.1)) <
      Nat.card (↥(chosenSubset (orderedClass H secondary i))) at hlt
    simpa only [natCard_finset] using hlt
  inducedIso i omitted := by
    classical
    change Iso _ (induced H
      (chosenSubset (orderedClass H secondary
        (classIndex H secondary (inducedClass H (omittedSubset H secondary i omitted))))))
    rw [orderedClass_classIndex]
    exact (flattenIso H (Finset.univ \ omitted.1)).trans
        (inducedClassIso H (omittedSubset H secondary i omitted))
  distinct i j h := by
    apply (classIndex_orderedClass H secondary i).symm.trans
    rw [← classIndex_orderedClass H secondary j]
    apply congrArg (classIndex H secondary)
    change Nonempty (Iso (induced H (indexedSubset H secondary i))
      (induced H (indexedSubset H secondary j))) at h
    exact (inducedClass_chosenSubset _).symm.trans
      ((inducedClass_eq_iff.mpr h).trans (inducedClass_chosenSubset _))

/-- The row for each labelled subset comes with an isomorphism from that induced structure. -/
noncomputable def inducedTableIso (secondary : InducedClass H → ℕ) (s : Finset A) :
    Iso (induced H s) ((inducedTable H secondary).template (inducedIndex H secondary s)).relations := by
  change Iso _ (induced H
    (chosenSubset (orderedClass H secondary (classIndex H secondary (inducedClass H s)))))
  rw [orderedClass_classIndex]
  exact inducedClassIso H s

theorem inducedIndex_eq_iff (secondary : InducedClass H → ℕ) (s t : Finset A) :
    inducedIndex H secondary s = inducedIndex H secondary t ↔
      Nonempty (Iso (induced H s) (induced H t)) := by
  unfold inducedIndex
  constructor
  · intro he
    apply inducedClass_eq_iff.mp
    simpa only [orderedClass_classIndex] using congrArg (orderedClass H secondary) he
  · exact fun h => congrArg (classIndex H secondary) (inducedClass_eq_iff.mpr h)

theorem inducedIndex_lt_of_card_lt (secondary : InducedClass H → ℕ)
    {s t : Finset A} (h : s.card < t.card) :
    inducedIndex H secondary s < inducedIndex H secondary t := by
  apply classIndex_lt_of_card_lt
  simpa only [chosenSubset_card] using h

/-- Choose only vertex cardinality as the meaningful sorting statistic. -/
noncomputable def allInduced : RepresentativeTable.{u, v} σ (numInduced H) :=
  inducedTable H (fun _ => 0)


noncomputable def classTotalTuples [Fintype σ.Symbol] (a : InducedClass H) : ℕ :=
  totalTuples (induced H (chosenSubset a))

noncomputable def allInducedByTuples [Fintype σ.Symbol] :
    RepresentativeTable.{u, v} σ (numInduced H) :=
  inducedTable H (classTotalTuples H)

theorem totalTuples_iso [Fintype σ.Symbol] [Finite B] {T : Relations σ A}
    {U : Relations σ B} (e : Iso T U) : totalTuples T = totalTuples U :=
  le_antisymm
    (totalTuples_le_of_injective (fun r t ht => (e.2 r t).mpr ht) e.1.injective)
    (totalTuples_le_of_injective (fun r t ht => (e.symm.2 r t).mpr ht) e.1.symm.injective)

theorem classTotalTuples_of_subset [Fintype σ.Symbol] (s : Finset A) :
    classTotalTuples H (inducedClass H s) = totalTuples (induced H s) :=
  (totalTuples_iso (inducedClassIso H s)).symm

/-- Exact host comparison used by the descending anchor solve. -/
theorem allInducedByTuples_before [Fintype σ.Symbol] {i j : Fin (numInduced H)}
    (h : i < j) :
    let left := (allInducedByTuples H).template i
    let right := (allInducedByTuples H).template j
    Nat.card left.Vertex < Nat.card right.Vertex ∨
      (Nat.card left.Vertex = Nat.card right.Vertex ∧
        (totalTuples left.relations < totalTuples right.relations ∨
          (totalTuples left.relations = totalTuples right.relations ∧
            IsEmpty (Iso right.relations left.relations)))) := by
  let secondary := classTotalTuples H
  let s := indexedSubset H secondary i
  let t := indexedSubset H secondary j
  change Nat.card (↥s) < Nat.card (↥t) ∨
    (Nat.card (↥s) = Nat.card (↥t) ∧
      (totalTuples (induced H s) < totalTuples (induced H t) ∨
        (totalTuples (induced H s) = totalTuples (induced H t) ∧
          IsEmpty (Iso (induced H t) (induced H s)))))
  rw [natCard_finset s, natCard_finset t]
  have hk := classKey_lt_of_index_lt H secondary h
  change toLex (s.card, toLex (totalTuples (induced H s), _)) <
    toLex (t.card, toLex (totalTuples (induced H t), _)) at hk
  obtain hcard | ⟨hcard, hrest⟩ := Prod.Lex.toLex_lt_toLex.mp hk
  · exact Or.inl hcard
  · refine Or.inr ⟨hcard, ?_⟩
    obtain htuples | ⟨htuples, _⟩ := Prod.Lex.toLex_lt_toLex.mp hrest
    · exact Or.inl htuples
    · refine Or.inr ⟨htuples, ⟨fun e => ?_⟩⟩
      exact (ne_of_gt h) ((allInducedByTuples H).distinct j i ⟨e⟩)


/-- Starting from one labelled induced target, the concrete sweep yields a normalized
coefficient vector whose homomorphism evaluation equals the target count modulo q. -/
theorem sweep_induced_counts [Fintype σ.Symbol] {X : Type*} (S : Relations σ X) [Fintype X]
    {q : ℕ} (hq : 0 < q) (s : Finset A) :
    let tab := allInducedByTuples H
    let i := inducedIndex H (classTotalTuples H) s
    let out := tab.sweep q (numInduced H) le_rfl (RepresentativeTable.unitCoefficient i)
    Int.ModEq (q : ℤ) (tab.evaluation S out) (Nat.card (Hom S (induced H s)) : ℤ) ∧
      ∀ j, tab.InRange q out j := by
  let tab := allInducedByTuples H
  let i := inducedIndex H (classTotalTuples H) s
  have hn := tab.sweep_normal_form S hq (RepresentativeTable.unitCoefficient i)
  have he : tab.evaluation S (RepresentativeTable.unitCoefficient i) =
      (Nat.card (Hom S (induced H s)) : ℤ) := by
    classical
    unfold RepresentativeTable.evaluation RepresentativeTable.unitCoefficient
    simp only [ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact congrArg Int.ofNat ((inducedTableIso H (classTotalTuples H) s).hom_card S).symm
  rw [he] at hn
  exact hn

/-- The full label set, with its inherited relations, is isomorphic to H itself. -/
noncomputable def fullSubsetIso [Fintype A] :
    Iso (induced H (Finset.univ : Finset A)) H :=
  ⟨Equiv.ofBijective Subtype.val
      ⟨Subtype.val_injective, fun x => ⟨⟨x, Finset.mem_univ x⟩, rfl⟩⟩,
    fun _ _ => Iff.rfl⟩

/-- The original target is isomorphic to the row selected by the full vertex set. -/
noncomputable def fullTableIso [Fintype A] [Fintype σ.Symbol] :
    Iso H ((allInducedByTuples H).template
      (inducedIndex H (classTotalTuples H) (Finset.univ : Finset A))).relations :=
  (fullSubsetIso H).symm.trans (inducedTableIso H (classTotalTuples H) Finset.univ)

/-- The full-H starting vector and its normalization have the required oracle congruence. -/
theorem sweep_full_counts [Fintype A] [Fintype σ.Symbol] {X : Type*} (S : Relations σ X) [Fintype X]
    {q : ℕ} (hq : 0 < q) :
    let tab := allInducedByTuples H
    let i := inducedIndex H (classTotalTuples H) (Finset.univ : Finset A)
    let out := tab.sweep q (numInduced H) le_rfl (RepresentativeTable.unitCoefficient i)
    Int.ModEq (q : ℤ) (tab.evaluation S out) (Nat.card (Hom S H) : ℤ) ∧
      ∀ j, tab.InRange q out j := by
  have h := sweep_induced_counts H S hq (Finset.univ : Finset A)
  rw [(fullSubsetIso H).hom_card S] at h
  exact h

end Finite

end HomTransfer

#print axioms HomTransfer.inducedIndex_eq_iff
#print axioms HomTransfer.inducedTableIso
#print axioms HomTransfer.classTotalTuples_of_subset
#print axioms HomTransfer.allInducedByTuples_before
#print axioms HomTransfer.sweep_full_counts
