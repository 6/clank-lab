import PadicCircuits.MarkedClusters
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Adding rational disks and critical multiplicities in the marked-trace proof. -/

open scoped Classical
noncomputable section

namespace LocalFewnomial

/-- Each occurrence of a critical root can be charged to at most one disk. -/
theorem sum_disjoint_root_counts {ι K : Type*} (B : Finset ι) (Z : Multiset K)
    (inside : ι → K → Prop)
    (hd : ∀ i ∈ B, ∀ j ∈ B, ∀ z, inside i z → inside j z → i = j) :
    ∑ i ∈ B, (Z.filter (inside i)).card ≤ Z.card := by
  induction Z using Multiset.induction_on with
  | empty => simp
  | cons z Z ih =>
    have lone : (B.filter fun i => inside i z).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      obtain ⟨hiB, hi⟩ := Finset.mem_filter.mp hi
      obtain ⟨hjB, hj⟩ := Finset.mem_filter.mp hj
      exact hd i hiB j hjB z hi hj
    have hinc (i : ι) : ((z ::ₘ Z).filter (inside i)).card =
        (if inside i z then 1 else 0) + (Z.filter (inside i)).card := by
      by_cases hi : inside i z <;> simp [hi, Nat.add_comm]
    simp only [hinc, Finset.sum_add_distrib, Multiset.card_cons]
    have hsum : (∑ i ∈ B, if inside i z then 1 else 0) = (B.filter fun i => inside i z).card := by
      simp
    omega

/-- Count source parameters by their occupied disks, and charge the
larger-disk terms to the single global multiset of critical roots. -/
theorem card_le_of_disk_counts {ι α K : Type*} [DecidableEq ι]
    (S : Finset α) (B : Finset ι) (π : α → ι) (hmaps : (S : Set α).MapsTo π B)
    (Z : Multiset K) (inside : ι → K → Prop)
    (hlocal : ∀ i ∈ B, (S.filter fun x => π x = i).card ≤ 16 + 2 * (Z.filter (inside i)).card)
    (hd : ∀ i ∈ B, ∀ j ∈ B, ∀ z, inside i z → inside j z → i = j) :
    S.card ≤ 16 * B.card + 2 * Z.card := by
  calc
    S.card = ∑ i ∈ B, (S.filter fun x => π x = i).card := Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ i ∈ B, (16 + 2 * (Z.filter (inside i)).card) := Finset.sum_le_sum hlocal
    _ = 16 * B.card + 2 * ∑ i ∈ B, (Z.filter (inside i)).card := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      simp [Nat.mul_comm]
    _ ≤ _ := by gcongr; exact sum_disjoint_root_counts B Z inside hd

/-- Accumulating one possible exceptional depth and the open-depth bound
per marked trace gives the announced uniform numerical constant. -/
theorem marked_trace_budget {ι α K γ : Type*} [DecidableEq ι] [DecidableEq γ]
    (S : Finset α) (B : Finset ι) (T : Finset γ) (π : α → ι) (τ : ι → γ)
    (hπ : (S : Set α).MapsTo π B) (hτ : (B : Set ι).MapsTo τ T)
    (Z : Multiset K) (inside : ι → K → Prop) (m L : ℕ)
    (hT : T.card + 2 ≤ 3 * m) (hZ : Z.card + 1 ≤ m)
    (hdepth : ∀ t ∈ T, (B.filter fun i => τ i = t).card ≤ 2 * (L + 1) + 3)
    (hlocal : ∀ i ∈ B, (S.filter fun x => π x = i).card ≤ 16 + 2 * (Z.filter (inside i)).card)
    (hd : ∀ i ∈ B, ∀ j ∈ B, ∀ z, inside i z → inside j z → i = j) :
    S.card ≤ 256 * m * (1 + L) := by
  have hB : B.card ≤ T.card * (2 * (L + 1) + 3) := calc
    B.card = ∑ t ∈ T, (B.filter fun i => τ i = t).card := Finset.card_eq_sum_card_fiberwise hτ
    _ ≤ ∑ _t ∈ T, (2 * (L + 1) + 3) := Finset.sum_le_sum hdepth
    _ = _ := by simp
  have hB' := hB.trans (Nat.mul_le_mul_right _ (show T.card ≤ 3 * m by omega))
  have hS := card_le_of_disk_counts S B π hπ Z inside hlocal hd
  nlinarith [Nat.zero_le (m * L)]

end LocalFewnomial
