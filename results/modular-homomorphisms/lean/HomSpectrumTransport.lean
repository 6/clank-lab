import HomEffectiveTable
import HomNormalizedCost

namespace HomTransfer.EffectiveIso
open scoped BigOperators
noncomputable section
universe u
variable {σ : Signature.{u}} [Fintype σ.Symbol] {n : ℕ} (H : Rows (σ := σ) n)

abbrev semanticTable := allInducedByTuples (relations H)
def toSemantic (i : Fin (representatives H).length) : Fin (numInduced (relations H)) :=
  inducedIndex (relations H) (classTotalTuples (relations H)) (indexed H i)
def semanticSubset (j : Fin (numInduced (relations H))) : Finset (Fin n) :=
  chosenSubset (orderedClass (relations H) (classTotalTuples (relations H)) j)
def fromSemantic (j : Fin (numInduced (relations H))) : Fin (representatives H).length :=
  index H (semanticSubset H j)
def toSemanticIso (i : Fin (representatives H).length) :
    Iso ((table H).template i).relations ((semanticTable H).template (toSemantic H i)).relations :=
  inducedTableIso (relations H) (classTotalTuples (relations H)) (indexed H i)
def fromSemanticIso (j : Fin (numInduced (relations H))) :
    Iso ((semanticTable H).template j).relations ((table H).template (fromSemantic H j)).relations :=
  canonicalIso H (semanticSubset H j)

def enumerationEquiv : Fin (representatives H).length ≃ Fin (numInduced (relations H)) where
  toFun := toSemantic H
  invFun := fromSemantic H
  left_inv i := (table H).distinct _ _
    ⟨(fromSemanticIso H (toSemantic H i)).symm.trans (toSemanticIso H i).symm⟩
  right_inv j := (semanticTable H).distinct _ _
    ⟨(toSemanticIso H (fromSemantic H j)).symm.trans (fromSemanticIso H j).symm⟩

def autoEquiv {A B : Type*} {T : Relations σ A} {U : Relations σ B} (e : Iso T U) :
    Iso T T ≃ Iso U U where
  toFun f := e.symm.trans (f.trans e)
  invFun g := e.trans (g.trans e.symm)
  left_inv f := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change e.1.symm (e.1 (f.1 (e.1.symm (e.1 x)))) = f.1 x
    simp
  right_inv g := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change e.1 (e.1.symm (g.1 (e.1 (e.1.symm x)))) = g.1 x
    simp

theorem period_transport (q : ℕ) (i : Fin (representatives H).length) :
    (table H).period q i = (semanticTable H).period q (enumerationEquiv H i) := by
  unfold RepresentativeTable.period
  rw [Nat.card_congr (autoEquiv (toSemanticIso H i))]
  rfl

theorem evaluation_transport {X : Type*} (S : Relations σ X)
    (c : Fin (numInduced (relations H)) → ℤ) :
    (table H).evaluation S (fun i => c (enumerationEquiv H i)) =
      (semanticTable H).evaluation S c := by
  unfold RepresentativeTable.evaluation
  have he : ∀ i, (table H).homCount S i =
      (semanticTable H).homCount S (enumerationEquiv H i) := by
    intro i
    exact congrArg Int.ofNat ((toSemanticIso H i).hom_card S)
  simp_rw [he]
  exact (enumerationEquiv H).sum_comp (fun j => c j * (semanticTable H).homCount S j)

theorem coefficient_transport {q : ℕ} (hq : 0 < q)
    (i : Fin (representatives H).length) :
    normalCoefficients H q i = normalizedCoefficient (relations H) q (enumerationEquiv H i) := by
  have heq : normalCoefficients H q =
      fun i => normalizedCoefficient (relations H) q (enumerationEquiv H i) := by
    apply normalCoefficients_unique H hq
    · intro j
      change 0 ≤ _ ∧ _ < _
      rw [period_transport H]
      exact normalizedCoefficient_range (relations H) hq _
    · intro X hX S
      letI : Fintype X := Fintype.ofFinite X
      rw [evaluation_transport H]
      exact (sweep_full_counts (relations H) S hq).1
  exact congrFun heq i

def positiveEquiv {q : ℕ} (hq : 0 < q) :
    {i : Fin (representatives H).length // 0 < normalCoefficients H q i} ≃
      SurvivorIndex (relations H) q where
  toFun i := ⟨enumerationEquiv H i.val, by
    rw [← coefficient_transport H hq]
    have hi := i.property
    omega⟩
  invFun j := ⟨(enumerationEquiv H).symm j.val, by
    rw [coefficient_transport H hq, Equiv.apply_symm_apply]
    have hj := j.property
    omega⟩
  left_inv i := Subtype.ext ((enumerationEquiv H).symm_apply_apply i.val)
  right_inv j := Subtype.ext ((enumerationEquiv H).apply_symm_apply j.val)

theorem actualList_eq (p a : ℕ) :
    HomCost.actualSurvivors (relations H) p a = survivorList (relations H) (p^a) := by
  unfold HomCost.actualSurvivors
  have hf : Fintype.ofFinite (Fin n) = (inferInstance : Fintype (Fin n)) := Subsingleton.elim _ _
  rw [hf]

def actualIndexEquiv (p a : ℕ) :
    Fin (HomCost.actualSurvivors (relations H) p a).length ≃ SurvivorIndex (relations H) (p^a) :=
  (finCongr ((congrArg List.length (actualList_eq H p a)).trans
    (survivorList_length (relations H) (p^a)))).trans (survivorOrder (relations H) (p^a)).toEquiv

private theorem get_congr {α : Type*} {L K : List α} (h : L = K) (i : Fin L.length) :
    L[i] = K[(⟨i.val, by simpa only [← h] using i.isLt⟩ : Fin K.length)] := by
  subst K
  rfl

theorem actual_get (p a : ℕ) (i : Fin (HomCost.actualSurvivors (relations H) p a).length) :
    (HomCost.actualSurvivors (relations H) p a)[i] =
      weightedSurvivor (relations H) (p^a) (actualIndexEquiv H p a i) :=
  (get_congr (actualList_eq H p a) i).trans (survivorList_get (relations H) (p^a) _)

def executableActualEquiv {p a : ℕ} (hq : 0 < p^a) :
    {i : Fin (representatives H).length // 0 < normalCoefficients H (p^a) i} ≃
      Fin (HomCost.actualSurvivors (relations H) p a).length :=
  (positiveEquiv H hq).trans (actualIndexEquiv H p a).symm

theorem matched_actual {p a : ℕ} (hq : 0 < p^a)
    (i : {i : Fin (representatives H).length // 0 < normalCoefficients H (p^a) i}) :
    (HomCost.actualSurvivors (relations H) p a)[executableActualEquiv H hq i].coefficient =
      (normalCoefficients H (p^a) i.val).toNat ∧
    Nonempty (Iso ((table H).template i.val).relations
      (HomCost.actualSurvivors (relations H) p a)[executableActualEquiv H hq i].relations) := by
  rw [actual_get]
  have he : actualIndexEquiv H p a (executableActualEquiv H hq i) = positiveEquiv H hq i :=
    (actualIndexEquiv H p a).apply_symm_apply _
  rw [he]
  constructor
  · exact congrArg Int.toNat (coefficient_transport H hq i.val).symm
  · exact ⟨toSemanticIso H i.val⟩

theorem actual_distinct (p a : ℕ)
    (i j : Fin (HomCost.actualSurvivors (relations H) p a).length)
    (h : Nonempty (Iso (HomCost.actualSurvivors (relations H) p a)[i].relations
      (HomCost.actualSurvivors (relations H) p a)[j].relations)) : i = j := by
  rw [actual_get, actual_get] at h
  have he := (semanticTable H).distinct _ _ h
  apply (actualIndexEquiv H p a).injective
  exact Subtype.ext he

theorem matched_actual_integer {p a : ℕ} (hq : 0 < p^a)
    (i : {i : Fin (representatives H).length // 0 < normalCoefficients H (p^a) i}) :
    ((HomCost.actualSurvivors (relations H) p a)[executableActualEquiv H hq i].coefficient : ℤ) =
      normalCoefficients H (p^a) i.val := by
  rw [(matched_actual H hq i).1, Int.toNat_of_nonneg (le_of_lt i.property)]

theorem unique_actual_match {p a : ℕ} (hq : 0 < p^a)
    (i : {i : Fin (representatives H).length // 0 < normalCoefficients H (p^a) i}) :
    ∃! j : Fin (HomCost.actualSurvivors (relations H) p a).length,
      ((HomCost.actualSurvivors (relations H) p a)[j].coefficient : ℤ) =
        normalCoefficients H (p^a) i.val ∧
      Nonempty (Iso ((table H).template i.val).relations
        (HomCost.actualSurvivors (relations H) p a)[j].relations) := by
  refine ⟨executableActualEquiv H hq i,
    ⟨matched_actual_integer H hq i, (matched_actual H hq i).2⟩, ?_⟩
  intro j hj
  obtain ⟨e⟩ := hj.2
  obtain ⟨f⟩ := (matched_actual H hq i).2
  exact actual_distinct H p a j _ ⟨e.symm.trans f⟩

theorem unique_executable_match {p a : ℕ} (hq : 0 < p^a)
    (j : Fin (HomCost.actualSurvivors (relations H) p a).length) :
    ∃! i : {i : Fin (representatives H).length // 0 < normalCoefficients H (p^a) i},
      ((HomCost.actualSurvivors (relations H) p a)[j].coefficient : ℤ) =
        normalCoefficients H (p^a) i.val ∧
      Nonempty (Iso ((table H).template i.val).relations
        (HomCost.actualSurvivors (relations H) p a)[j].relations) := by
  let i := (executableActualEquiv H hq).symm j
  have hj : executableActualEquiv H hq i = j := (executableActualEquiv H hq).apply_symm_apply j
  have hi := matched_actual_integer H hq i
  have hiso := (matched_actual H hq i).2
  rw [hj] at hi hiso
  refine ⟨i, ⟨hi, hiso⟩, ?_⟩
  intro k hk
  apply Subtype.ext
  obtain ⟨e⟩ := hk.2
  obtain ⟨f⟩ := hiso
  exact (table H).distinct _ _ ⟨e.trans f.symm⟩

/-- Isomorphism-invariant semantic survivor predicates transfer to the executable
host-only decision, once their finite row Boolean classifier is supplied. -/
theorem hostDecision_actual_iff {p a : ℕ} (hq : 0 < p^a)
    (P : ∀ {A : Type}, Relations σ A → Prop)
    (hIso : ∀ {A B : Type} {T : Relations σ A} {U : Relations σ B},
      Iso T U → (P T ↔ P U))
    (good : Finset (Fin n) → Bool)
    (hg : ∀ i, good (indexed H i) = true ↔ P ((table H).template i).relations) :
    hostDecision H p a good = true ↔
      ∀ j : Fin (HomCost.actualSurvivors (relations H) p a).length,
        P (HomCost.actualSurvivors (relations H) p a)[j].relations := by
  rw [hostDecision_iff]
  constructor
  · intro h j
    let i := (executableActualEquiv H hq).symm j
    obtain ⟨_, ⟨e⟩⟩ := matched_actual H hq i
    have hj : executableActualEquiv H hq i = j := (executableActualEquiv H hq).apply_symm_apply j
    rw [hj] at e
    exact (hIso e).mp ((hg i.val).mp (h i.val i.property))
  · intro h i hi
    obtain ⟨_, ⟨e⟩⟩ := matched_actual H hq ⟨i, hi⟩
    exact (hg i).mpr ((hIso e).mpr (h _))

#print axioms HomTransfer.EffectiveIso.coefficient_transport
#print axioms HomTransfer.EffectiveIso.matched_actual
#print axioms HomTransfer.EffectiveIso.unique_actual_match
#print axioms HomTransfer.EffectiveIso.unique_executable_match
#print axioms HomTransfer.EffectiveIso.hostDecision_actual_iff
end
end HomTransfer.EffectiveIso
