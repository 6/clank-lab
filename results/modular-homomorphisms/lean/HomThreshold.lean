import HomNormalizedCost

namespace HomTransfer
universe u v w
variable {σ : Signature.{u}} {A : Type v} {B : Type w}
noncomputable section

def Iso.autoEquiv {H : Relations σ A} {T : Relations σ B} (e : Iso H T) : Iso H H ≃ Iso T T where
  toFun f := (e.symm.trans f).trans e
  invFun g := (e.trans g).trans e.symm
  left_inv f := by
    apply Subtype.ext
    ext x
    simp [Iso.trans, Iso.symm]
  right_inv g := by
    apply Subtype.ext
    ext x
    simp [Iso.trans, Iso.symm]

theorem Iso.auto_card {H : Relations σ A} {T : Relations σ B} (e : Iso H T) :
    Nat.card (Iso H H) = Nat.card (Iso T T) := Nat.card_congr e.autoEquiv

variable {A : Type} [Fintype A] [Fintype σ.Symbol]

def fullIndex (H : Relations σ A) : Fin (numInduced H) :=
  inducedIndex H (classTotalTuples H) (Finset.univ : Finset A)

omit [Fintype σ.Symbol] in
theorem auto_card_pos (H : Relations σ A) : 0 < Nat.card (Iso H H) := by
  letI : Nonempty (Iso H H) := ⟨Iso.refl H⟩
  exact Nat.card_pos

theorem normalizedCoefficient_above (H : Relations σ A) {p a : ℕ} (hp : p.Prime)
    (ha : padicValNat p (Nat.card (Iso H H)) < a) :
    normalizedCoefficient H (p ^ a) = RepresentativeTable.unitCoefficient (fullIndex H) := by
  letI : Fact p.Prime := ⟨hp⟩
  apply RepresentativeTable.sweep_unit_stable _ (pow_pos hp.pos a)
  rw [← (fullTableIso H).auto_card]
  exact fun hd => (not_le_of_gt ha) ((padicValNat_dvd_iff_le (Nat.ne_of_gt (auto_card_pos H))).1 hd)


theorem survivorIndex_eq_full_above (H : Relations σ A) {p a : ℕ} (hp : p.Prime)
    (ha : padicValNat p (Nat.card (Iso H H)) < a) (i : SurvivorIndex H (p ^ a)) :
    i.1 = fullIndex H := by
  have hi := i.2
  rw [congrFun (normalizedCoefficient_above H hp ha) i.1] at hi
  simp only [RepresentativeTable.unitCoefficient] at hi
  split_ifs at hi with he
  · exact he
  · norm_num at hi

def survivorIndexEquivUnit (H : Relations σ A) {p a : ℕ} (hp : p.Prime)
    (ha : padicValNat p (Nat.card (Iso H H)) < a) :
    SurvivorIndex H (p ^ a) ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨fullIndex H, by
    rw [congrFun (normalizedCoefficient_above H hp ha) (fullIndex H)]
    simp [RepresentativeTable.unitCoefficient]⟩
  left_inv i := Subtype.ext (survivorIndex_eq_full_above H hp ha i).symm
  right_inv i := by cases i; rfl

theorem survivorList_length_above (H : Relations σ A) {p a : ℕ} (hp : p.Prime)
    (ha : padicValNat p (Nat.card (Iso H H)) < a) :
    (survivorList H (p ^ a)).length = 1 := by
  rw [survivorList_length, numSurvivors,
    Fintype.card_congr (survivorIndexEquivUnit H hp ha)]
  simp

theorem survivorList_above (H : Relations σ A) {p a : ℕ} (hp : p.Prime)
    (ha : padicValNat p (Nat.card (Iso H H)) < a)
    (i : Fin (survivorList H (p ^ a)).length) :
    (survivorList H (p ^ a))[i].coefficient = 1 ∧
      Nonempty (Iso H (survivorList H (p ^ a))[i].relations) := by
  have hw (j : SurvivorIndex H (p ^ a)) :
      (weightedSurvivor H (p ^ a) j).coefficient = 1 ∧
      Nonempty (Iso H (weightedSurvivor H (p ^ a) j).relations) := by
    have hj := survivorIndex_eq_full_above H hp ha j
    constructor
    · change (normalizedCoefficient H (p ^ a) j.1).toNat = 1
      rw [congrFun (normalizedCoefficient_above H hp ha) j.1]
      simp [RepresentativeTable.unitCoefficient, hj]
    · change Nonempty (Iso H ((allInducedByTuples H).template j.1).relations)
      rw [hj]
      exact ⟨fullTableIso H⟩
  exact (survivorList_get H (p ^ a) i).symm ▸ hw _

theorem survivorList_below (H : Relations σ A) {p a : ℕ} (hp : p.Prime)
    (ha : a ≤ padicValNat p (Nat.card (Iso H H)))
    (i : Fin (survivorList H (p ^ a)).length) :
    IsEmpty (Iso H (survivorList H (p ^ a))[i].relations) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hw (j : SurvivorIndex H (p ^ a)) : IsEmpty (Iso H (weightedSurvivor H (p ^ a) j).relations) := by
    refine ⟨fun e => ?_⟩
    have hj : j.1 = fullIndex H := (allInducedByTuples H).distinct _ _
      ⟨e.symm.trans (fullTableIso H)⟩
    have hd : p ^ a ∣ Nat.card (Iso ((allInducedByTuples H).template j.1).relations
        ((allInducedByTuples H).template j.1).relations) := by
      rw [hj]
      exact (fullTableIso H).auto_card ▸
        (padicValNat_dvd_iff_le (Nat.ne_of_gt (auto_card_pos H))).2 ha
    have he : (allInducedByTuples H).period (p ^ a) j.1 = 1 := by
      unfold RepresentativeTable.period coefficientPeriod
      rw [Nat.gcd_eq_left_iff_dvd.mpr hd, Nat.div_self (pow_pos hp.pos a)]
    have hr := normalizedCoefficient_nat_range H (pow_pos hp.pos a) j.1
    rw [he] at hr
    have hpos := j.2
    omega
  exact (survivorList_get H (p ^ a) i).symm ▸ hw _

end
end HomTransfer
#print axioms HomTransfer.normalizedCoefficient_above

#print axioms HomTransfer.survivorList_length_above
#print axioms HomTransfer.survivorList_above
#print axioms HomTransfer.survivorList_below

namespace HomCost
open HomTransfer
universe u
variable {σ : Signature.{u}} [Fintype σ.Symbol]
noncomputable section

theorem actualSurvivors_length_above {A : Type} [Finite A] (H : Relations σ A)
    {p a : ℕ} (hp : p.Prime) (ha : padicValNat p (Nat.card (Iso H H)) < a) :
    (actualSurvivors H p a).length = 1 := by
  letI := Fintype.ofFinite A
  exact survivorList_length_above H hp ha

theorem actualSurvivors_above {A : Type} [Finite A] (H : Relations σ A)
    {p a : ℕ} (hp : p.Prime) (ha : padicValNat p (Nat.card (Iso H H)) < a)
    (i : Fin (actualSurvivors H p a).length) :
    (actualSurvivors H p a)[i].coefficient = 1 ∧
      Nonempty (Iso H (actualSurvivors H p a)[i].relations) := by
  letI := Fintype.ofFinite A
  exact survivorList_above H hp ha i

theorem actualSurvivors_below {A : Type} [Finite A] (H : Relations σ A)
    {p a : ℕ} (hp : p.Prime) (ha : a ≤ padicValNat p (Nat.card (Iso H H)))
    (i : Fin (actualSurvivors H p a).length) :
    IsEmpty (Iso H (actualSurvivors H p a)[i].relations) := by
  letI := Fintype.ofFinite A
  exact survivorList_below H hp ha i

theorem actual_contains_original_iff {A : Type} [Finite A] (H : Relations σ A)
    {p a : ℕ} (hp : p.Prime) :
    (∃ i : Fin (actualSurvivors H p a).length,
      Nonempty (Iso H (actualSurvivors H p a)[i].relations)) ↔
      padicValNat p (Nat.card (Iso H H)) < a := by
  constructor
  · rintro ⟨i, ⟨e⟩⟩
    by_contra h
    exact (actualSurvivors_below H hp (by omega) i).false e
  · intro ha
    have hl := actualSurvivors_length_above H hp ha
    exact ⟨⟨0, by omega⟩, (actualSurvivors_above H hp ha _).2⟩

omit [Fintype σ.Symbol] in
theorem auto_card_empty {A : Type} [IsEmpty A] (H : Relations σ A) :
    Nat.card (Iso H H) = 1 := by
  letI : Unique (Iso H H) := ⟨⟨Iso.refl H⟩, fun _ => Subsingleton.elim _ _⟩
  simp

theorem actualSurvivors_empty {A : Type} [Finite A] [IsEmpty A] (H : Relations σ A)
    {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    (actualSurvivors H p a).length = 1 ∧
    ∀ i : Fin (actualSurvivors H p a).length,
      (actualSurvivors H p a)[i].coefficient = 1 ∧
        Nonempty (Iso H (actualSurvivors H p a)[i].relations) := by
  have hv : padicValNat p (Nat.card (Iso H H)) < a := by
    rw [auto_card_empty H]
    simpa using ha
  exact ⟨actualSurvivors_length_above H hp hv, actualSurvivors_above H hp hv⟩
end
end HomCost
#print axioms HomCost.actual_contains_original_iff
#print axioms HomCost.actualSurvivors_empty
