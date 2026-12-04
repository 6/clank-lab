import HomRepresentative
import HomObserved
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace HomTransfer

open scoped BigOperators
noncomputable section
universe u
variable {σ : Signature.{u}} [Fintype σ.Symbol] {A : Type} [Fintype A]

/-- The actual canonical coefficient vector obtained from H. -/
def normalizedCoefficient (H : Relations σ A) (q : ℕ) : Fin (numInduced H) → ℤ :=
  (allInducedByTuples H).sweep q (numInduced H) le_rfl
    (RepresentativeTable.unitCoefficient
      (inducedIndex H (classTotalTuples H) (Finset.univ : Finset A)))

theorem normalizedCoefficient_range (H : Relations σ A) {q : ℕ} (hq : 0 < q)
    (i : Fin (numInduced H)) :
    0 ≤ normalizedCoefficient H q i ∧
      normalizedCoefficient H q i < ((allInducedByTuples H).period q i : ℤ) := by
  exact (sweep_full_counts H (induced H (∅ : Finset A)) hq).2 i

/-- A survivor is exactly a nonzero normalized coefficient. -/
def SurvivorIndex (H : Relations σ A) (q : ℕ) :=
  {i : Fin (numInduced H) // 0 < (normalizedCoefficient H q i).toNat}

instance (H : Relations σ A) (q : ℕ) : Fintype (SurvivorIndex H q) :=
  inferInstanceAs (Fintype {i : Fin (numInduced H) // 0 < (normalizedCoefficient H q i).toNat})

instance (H : Relations σ A) (q : ℕ) : LinearOrder (SurvivorIndex H q) :=
  inferInstanceAs (LinearOrder {i : Fin (numInduced H) // 0 < (normalizedCoefficient H q i).toNat})

def numSurvivors (H : Relations σ A) (q : ℕ) : ℕ := Fintype.card (SurvivorIndex H q)

def survivorOrder (H : Relations σ A) (q : ℕ) :
    Fin (numSurvivors H q) ≃o SurvivorIndex H q :=
  Fintype.orderIsoFinOfCardEq _ rfl

def weightedSurvivor (H : Relations σ A) (q : ℕ) (i : SurvivorIndex H q) :
    WeightedHost.{u, 0} σ where
  Vertex := ((allInducedByTuples H).template i.1).Vertex
  finite := inferInstance
  relations := ((allInducedByTuples H).template i.1).relations
  coefficient := (normalizedCoefficient H q i.1).toNat

def survivorList (H : Relations σ A) (q : ℕ) : List (WeightedHost.{u, 0} σ) :=
  List.ofFn fun i : Fin (numSurvivors H q) => weightedSurvivor H q (survivorOrder H q i)

@[simp] theorem survivorList_length (H : Relations σ A) (q : ℕ) :
    (survivorList H q).length = numSurvivors H q := List.length_ofFn

@[simp] theorem survivorList_get (H : Relations σ A) (q : ℕ)
    (i : Fin (survivorList H q).length) :
    (survivorList H q)[i] = weightedSurvivor H q
      (survivorOrder H q ⟨i.val, by simpa using i.isLt⟩) := by
  exact List.getElem_ofFn _

theorem survivorList_ordered (H : Relations σ A) (q : ℕ)
    (i j : Fin (survivorList H q).length) (h : j < i) :
    HostBefore (survivorList H q)[j] (survivorList H q)[i] := by
  simp only [survivorList_get]
  apply allInducedByTuples_before
  exact (survivorOrder H q).strictMono h


theorem normalizedCoefficient_nat_range (H : Relations σ A) {q : ℕ} (hq : 0 < q)
    (i : Fin (numInduced H)) :
    (normalizedCoefficient H q i).toNat < (allInducedByTuples H).period q i := by
  have h := normalizedCoefficient_range H hq i
  exact_mod_cast (show ((normalizedCoefficient H q i).toNat : ℤ) <
      ((allInducedByTuples H).period q i : ℤ) by rw [Int.toNat_of_nonneg h.1]; exact h.2)

theorem survivorList_positive (H : Relations σ A) (q : ℕ)
    (i : Fin (survivorList H q).length) : 0 < (survivorList H q)[i].coefficient := by
  simp only [survivorList_get]
  exact (survivorOrder H q _).2

theorem survivorList_sum (H : Relations σ A) (q : ℕ) (f : Fin (numInduced H) → ℕ) :
    (∑ j : Fin (survivorList H q).length,
      (survivorList H q)[j].coefficient * f (survivorOrder H q ⟨j.val, by simpa using j.isLt⟩).1) =
      ∑ i, (normalizedCoefficient H q i).toNat * f i := by
  classical
  simp only [survivorList_get]
  let e : Fin (survivorList H q).length ≃ SurvivorIndex H q :=
    (finCongr (survivorList_length H q)).trans (survivorOrder H q).toEquiv
  change (∑ j, (normalizedCoefficient H q (e j).1).toNat * f (e j).1) = _
  rw [e.sum_comp (fun i : SurvivorIndex H q => (normalizedCoefficient H q i.1).toNat * f i.1)]
  trans (∑ i ∈ Finset.univ.filter (fun i => 0 < (normalizedCoefficient H q i).toNat),
    (normalizedCoefficient H q i).toNat * f i)
  · exact (Finset.sum_subtype (p := fun i => 0 < (normalizedCoefficient H q i).toNat)
      (F := inferInstanceAs (Fintype (SurvivorIndex H q)))
      (Finset.univ.filter (fun i => 0 < (normalizedCoefficient H q i).toNat)) (by simp)
      (fun i => (normalizedCoefficient H q i).toNat * f i)).symm
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs with h
    · rfl
    · have hz : (normalizedCoefficient H q i).toNat = 0 := by omega
      simp [hz]

theorem weightedSurvivor_nondivisible (H : Relations σ A) {p a : ℕ} (hp : p.Prime)
    (i : SurvivorIndex H (p ^ a)) :
    ¬ p ^ a ∣ (weightedSurvivor H (p ^ a) i).coefficient *
      Nat.card (Iso (weightedSurvivor H (p ^ a) i).relations
        (weightedSurvivor H (p ^ a) i).relations) := by
  change ¬ p ^ a ∣ (normalizedCoefficient H (p ^ a) i.1).toNat *
    Nat.card (Iso ((allInducedByTuples H).template i.1).relations
      ((allInducedByTuples H).template i.1).relations)
  have h := normalizedCoefficient_nat_range H (pow_pos hp.pos a) i.1
  exact fun hd => (Nat.ne_of_gt i.2)
    ((coefficient_weight_dvd_iff_zero (pow_pos hp.pos a) h).1 hd)

theorem survivor_diagonal_nondivisible (H : Relations σ A) {p a : ℕ} (hp : p.Prime)
    (i : Fin (survivorList H (p ^ a)).length) :
    ¬ p ^ a ∣ (survivorList H (p ^ a))[i].coefficient *
      Nat.card (Iso (survivorList H (p ^ a))[i].relations
        (survivorList H (p ^ a))[i].relations) := by
  exact (survivorList_get H (p ^ a) i).symm ▸
    weightedSurvivor_nondivisible H (a := a) hp _

noncomputable def survivorList_diagonal (H : Relations σ A) {p a : ℕ} (hp : p.Prime)
    (i : Fin (survivorList H (p ^ a)).length) :
    SurvivorDiagonal p a (survivorList H (p ^ a))[i] := by
  letI : Fact p.Prime := ⟨hp⟩
  let n := (survivorList H (p ^ a))[i].coefficient *
    Nat.card (Iso (survivorList H (p ^ a))[i].relations
      (survivorList H (p ^ a))[i].relations)
  have hnd : ¬ p ^ a ∣ n := survivor_diagonal_nondivisible H hp i
  have hn : n ≠ 0 := by intro h; exact hnd (h ▸ dvd_zero _)
  have hv : padicValNat p n < a := by
    by_contra h
    exact hnd ((padicValNat_dvd_iff_le hn).2 (by omega))
  refine ⟨padicValNat p n, n / p ^ padicValNat p n, hv,
    (Nat.mul_div_cancel' pow_padicValNat_dvd).symm, ?_⟩
  intro hd
  apply pow_succ_padicValNat_not_dvd (p := p) hn
  obtain ⟨k, hk⟩ := hd
  refine ⟨k, ?_⟩
  calc n = p ^ padicValNat p n * (n / p ^ padicValNat p n) :=
      (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
    _ = p ^ (padicValNat p n + 1) * k := by rw [hk, pow_succ]; ac_rfl


theorem survivorList_normalized (H : Relations σ A) {q : ℕ} (hq : 0 < q)
    (i : Fin (survivorList H q).length) :
    (survivorList H q)[i].coefficient < coefficientPeriod q
      (Nat.card (Iso (survivorList H q)[i].relations (survivorList H q)[i].relations)) := by
  have hw (j : SurvivorIndex H q) : (weightedSurvivor H q j).coefficient <
      coefficientPeriod q (Nat.card (Iso (weightedSurvivor H q j).relations
        (weightedSurvivor H q j).relations)) := normalizedCoefficient_nat_range H hq j.1
  exact (survivorList_get H q i).symm ▸ hw _

theorem survivorList_hom_sum (H : Relations σ A) (q : ℕ)
    {X : Type} [Finite X] (R : Relations σ X) :
    (∑ j : Fin (survivorList H q).length,
      (survivorList H q)[j].coefficient * homCount R (survivorList H q)[j].relations) =
      ∑ i, (normalizedCoefficient H q i).toNat *
        homCount R ((allInducedByTuples H).template i).relations := by
  classical
  rw [← survivorList_sum H q (fun i => homCount R ((allInducedByTuples H).template i).relations)]
  apply Finset.sum_congr rfl
  intro j _
  convert congrArg (fun host : WeightedHost.{u, 0} σ => host.coefficient * homCount R host.relations)
    (survivorList_get H q j) using 1
  rw [survivorList_get]
  rfl

theorem survivorList_mixture (H : Relations σ A) {q : ℕ} (hq : 0 < q)
    (X : Type) [Finite X] (R : Relations σ X) :
    Nat.ModEq q (homCount R H)
      (∑ j : Fin (survivorList H q).length,
        (survivorList H q)[j].coefficient * homCount R (survivorList H q)[j].relations) := by
  classical
  letI := Fintype.ofFinite X
  rw [survivorList_hom_sum]
  apply Int.natCast_modEq_iff.mp
  have hm := (sweep_full_counts H R hq).1.symm
  have hs : ((∑ i, (normalizedCoefficient H q i).toNat *
      homCount R ((allInducedByTuples H).template i).relations : ℕ) : ℤ) =
      (allInducedByTuples H).evaluation R (normalizedCoefficient H q) := by
    simp only [Nat.cast_sum, Nat.cast_mul, RepresentativeTable.evaluation,
      RepresentativeTable.homCount]
    apply Finset.sum_congr rfl
    intro i _
    rw [Int.toNat_of_nonneg (normalizedCoefficient_range H hq i).1]
    rfl
  rw [hs]
  exact hm

end
end HomTransfer

#print axioms HomTransfer.normalizedCoefficient_range
#print axioms HomTransfer.survivorList_ordered

#print axioms HomTransfer.survivorList_diagonal

#print axioms HomTransfer.survivorList_mixture
