import HomAnchor
import HomNormalForm
import Mathlib.Data.Finset.Max
import Mathlib.Data.Prod.Lex

namespace HomTransfer.RepresentativeTable

universe u w
open scoped BigOperators

variable {σ : Signature.{u}} {n : ℕ} (tab : RepresentativeTable.{u, w} σ n)

private def emptyRelations : Relations σ PEmpty.{w + 1} := fun _ _ => False

private def emptyPin (A : Type w) : (∅ : Set PEmpty.{w + 1}) → A :=
  fun x => PEmpty.elim x.1

private theorem emptyPinned_card (T : Relations σ A) :
    Nat.card (PinnedHom emptyRelations T (emptyPin A)) = 1 := by
  let e : PinnedHom emptyRelations T (emptyPin A) ≃ Unit := {
    toFun := fun _ => ()
    invFun := fun _ => ⟨PEmpty.elim, fun _ _ h => h.elim, fun x => x.1.elim⟩
    left_inv := fun _ => Subtype.ext (funext fun x => x.elim)
    right_inv := fun _ => rfl }
  rw [Nat.card_congr e]
  simp

private noncomputable def anchorCount (i j : Fin n) : ℤ :=
  Nat.card (AnchorPair emptyRelations (tab.template i).relations
    (tab.template j).relations (emptyPin (tab.template i).Vertex))

private theorem anchorCount_self (i : Fin n) :
    tab.anchorCount i i =
      Nat.card (Iso (tab.template i).relations (tab.template i).relations) := by
  unfold anchorCount
  rw [anchorPair_card, emptyPinned_card, mul_one]

private theorem sum_modEq {α : Type*} (s : Finset α) {q : ℤ} {f g : α → ℤ}
    (h : ∀ x ∈ s, Int.ModEq q (f x) (g x)) :
    Int.ModEq q (∑ x ∈ s, f x) (∑ x ∈ s, g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Int.ModEq]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

private theorem weighted_anchorCount (i : Fin n) (c : Fin n → ℤ) :
    ∑ j, c j * tab.anchorCount i j =
      ∑ F ∈ (unorderedAnchorPairs (tab.template i).Vertex).powerset,
        (-1 : ℤ) ^ F.card * tab.evaluation
          (anchorQuotient emptyRelations (tab.template i).relations
            (emptyPin (tab.template i).Vertex) F) c := by
  simp only [anchorCount, anchorPair_card_eq_quotient_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro F _
  unfold evaluation
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold homCount
  ring

private noncomputable def anchorKey [Fintype σ.Symbol] (i : Fin n) : ℕ ×ₗ ℕ :=
  toLex (Nat.card (tab.template i).Vertex, totalTuples (tab.template i).relations)

private theorem anchorCount_eq_zero [Fintype σ.Symbol] {i j : Fin n}
    (hji : j ≠ i) (hkey : tab.anchorKey j ≤ tab.anchorKey i) :
    tab.anchorCount i j = 0 := by
  unfold anchorKey at hkey
  have hzero : Nat.card (AnchorPair emptyRelations (tab.template i).relations
      (tab.template j).relations (emptyPin (tab.template i).Vertex)) = 0 := by
    apply anchorPair_card_eq_zero_of_earlier_host
    rcases Prod.Lex.toLex_le_toLex.mp hkey with hsmall | ⟨hcard, htuples⟩
    · exact Or.inl hsmall
    · refine Or.inr ⟨hcard, ?_⟩
      rcases lt_or_eq_of_le htuples with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, ⟨fun e => hji (tab.distinct i j ⟨e⟩).symm⟩⟩
  simp [anchorCount, hzero]

private theorem reduced_eq_of_weighted_modEq {q autCount : ℕ} (hq : 0 < q) {c d : ℤ}
    (hc : 0 ≤ c ∧ c < (coefficientPeriod q autCount : ℤ))
    (hd : 0 ≤ d ∧ d < (coefficientPeriod q autCount : ℤ))
    (h : Int.ModEq (q : ℤ) (c * (autCount : ℤ)) (d * (autCount : ℤ))) :
    c = d := by
  have hcancel := h.cancel_right_div_gcd (Int.natCast_pos.mpr hq)
  have hperiod : Int.ModEq (coefficientPeriod q autCount : ℤ) c d := by
    simpa only [coefficientPeriod, Int.natCast_ediv, Int.gcd_natCast_natCast] using hcancel
  unfold Int.ModEq at hperiod
  rwa [Int.emod_eq_of_lt hc.1 hc.2, Int.emod_eq_of_lt hd.1 hd.2] at hperiod

/-- Reduced coefficients are determined by their unpinned homomorphism-count function
modulo any positive modulus. The queried sources include the finite anchor quotients. -/
theorem reduced_coefficients_unique [Fintype σ.Symbol] {q : ℕ} (hq : 0 < q)
    (c d : Fin n → ℤ) (hc : ∀ i, tab.InRange q c i) (hd : ∀ i, tab.InRange q d i)
    (h : ∀ (X : Type w) [Finite X] (S : Relations σ X),
      Int.ModEq (q : ℤ) (tab.evaluation S c) (tab.evaluation S d)) : c = d := by
  classical
  by_contra hne
  let differing := Finset.univ.filter (fun j => c j ≠ d j)
  have hnonempty : differing.Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image differing tab.anchorKey hnonempty
  have hweighted : Int.ModEq (q : ℤ)
      (∑ j, c j * tab.anchorCount i j) (∑ j, d j * tab.anchorCount i j) := by
    rw [tab.weighted_anchorCount i c, tab.weighted_anchorCount i d]
    apply sum_modEq
    intro F _
    exact (h _ (anchorQuotient emptyRelations (tab.template i).relations
      (emptyPin (tab.template i).Vertex) F)).mul_left _
  have hoff : ∀ j ∈ Finset.univ.erase i, c j * tab.anchorCount i j = d j * tab.anchorCount i j := by
    intro j hj
    by_cases hjdiff : c j = d j
    · rw [hjdiff]
    · have hjkey := hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjdiff⟩)
      rw [tab.anchorCount_eq_zero (Finset.mem_erase.mp hj).1 hjkey, mul_zero, mul_zero]
  have hsum := Finset.sum_congr rfl hoff
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ i), hsum] at hweighted
  have hdiagonal : Int.ModEq (q : ℤ) (c i * tab.anchorCount i i)
      (d i * tab.anchorCount i i) := Int.ModEq.add_left_cancel (Int.ModEq.refl _) hweighted
  rw [tab.anchorCount_self] at hdiagonal
  exact (Finset.mem_filter.mp hi).2 (reduced_eq_of_weighted_modEq hq (hc i) (hd i) hdiagonal)

end HomTransfer.RepresentativeTable

#print axioms HomTransfer.RepresentativeTable.reduced_coefficients_unique
