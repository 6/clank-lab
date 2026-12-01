import Init.Grind.Ring.Field
import Init.Data.Nat.Gcd
import Init.Data.List.Perm
import Init.Omega

namespace BsdCyclicFixedSha

section Hecke

open Lean.Grind

variable {F : Type u} [Field F]

/-- The recurrence applies to the totals in the residue field. -/
theorem hecke_succ_total (S : Nat → F) (a c : F)
    (first : S 1 = (a - 1) * c)
    (step : ∀ n, S (n + 2) = a * S (n + 1)) (n : Nat) :
    S (n + 1) = a ^ n * ((a - 1) * c) := by
  induction n with
  | zero => simpa [Semiring.pow_zero, Semiring.one_mul] using first
  | succ n ih =>
    rw [step n, ih, Semiring.pow_succ, CommSemiring.mul_comm (a ^ n) a,
      Semiring.mul_assoc]

/-- The level zero total and all consecutive primitive differences starting at level two. -/
theorem hecke_primitive_nonzero (S : Nat → F) (a c : F)
    (ha : a ≠ 0) (ha1 : a ≠ 1) (hc : c ≠ 0)
    (base : S 0 = c) (first : S 1 = (a - 1) * c)
    (step : ∀ n, S (n + 2) = a * S (n + 1)) :
    S 0 ≠ 0 ∧ ∀ n : Nat,
      S (n + 2) - S (n + 1) = a ^ n * (a - 1) ^ (2 : Nat) * c ∧
      S (n + 2) - S (n + 1) ≠ 0 := by
  refine ⟨base.symm ▸ hc, fun n => ?_⟩
  have identity : S (n + 2) - S (n + 1) = a ^ n * (a - 1) ^ (2 : Nat) * c := by
    rw [step n, hecke_succ_total S a c first step n]
    grind
  have power_ne_zero (j : Nat) : a ^ j ≠ 0 := by
    induction j with
    | zero => exact fun h => Field.zero_ne_one (by simpa [Semiring.pow_zero] using h.symm)
    | succ n ih =>
      rw [Semiring.pow_succ]
      exact fun h => (Field.of_mul_eq_zero h).elim ih ha
  refine ⟨identity, ?_⟩
  have hn := power_ne_zero n
  intro h
  rw [identity] at h
  grind

end Hecke

section Diagonal

/-- Primality in the divisor formulation. -/
def Prime (p : Nat) : Prop :=
  1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

private theorem divisor_of_prime_power {p n d : Nat} (hp : Prime p)
    (hd : d ∣ p ^ n) : ∃ s ≤ n, d = p ^ s := by
  have hp0 : 0 < p := Nat.zero_lt_of_lt hp.1
  induction n generalizing d with
  | zero => exact ⟨0, by omega, Nat.dvd_one.mp (by simpa using hd)⟩
  | succ n ih =>
    by_cases hpd : p ∣ d
    · obtain ⟨e, rfl⟩ := hpd
      rw [Nat.pow_succ, Nat.mul_comm (p ^ n) p] at hd
      obtain ⟨s, hs, rfl⟩ := ih (Nat.dvd_of_mul_dvd_mul_left hp0 hd)
      exact ⟨s + 1, Nat.succ_le_succ hs, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    · have hg : p.gcd d = 1 :=
        (hp.2 _ (Nat.gcd_dvd_left p d)).resolve_right
          (fun h => hpd (h ▸ Nat.gcd_dvd_right p d))
      have hd1 : d = 1 :=
        (Nat.gcd_eq_right_iff_dvd.mpr hd).symm.trans (Nat.gcd_pow_left_of_gcd_eq_one hg)
      exact ⟨0, Nat.zero_le _, hd1⟩

/-- Order of the kth power of a generator of a cyclic group of size N. -/
def cyclicPowerOrder (N k : Nat) : Nat :=
  N / N.gcd k

theorem cyclicPowerOrder_dvd_iff {N k m : Nat} (hN : 0 < N) :
    cyclicPowerOrder N k ∣ m ↔ N ∣ k * m := by
  have hg := Nat.gcd_pos_of_pos_left k hN
  unfold cyclicPowerOrder
  rw [← Nat.mul_dvd_mul_iff_left hg, Nat.mul_comm (N.gcd k) (N / N.gcd k),
    Nat.div_mul_cancel (Nat.gcd_dvd_left N k)]
  exact Nat.dvd_gcd_mul_iff_dvd_mul

/-- The kth power is raised to m on both the tower and the tame generator. -/
def diagonalAnnihilates (p n t k m : Nat) : Prop :=
  p ^ n ∣ k * m ∧ p ^ t ∣ k * m

/-- For t ≤ n the order from the tower component is the full diagonal order.
The divisibility characterization also implies it is the least positive annihilator. -/
theorem diagonalPowerOrder_dvd_iff {p n t k m : Nat} (hp : 0 < p) (ht : t ≤ n) :
    cyclicPowerOrder (p ^ n) k ∣ m ↔ diagonalAnnihilates p n t k m := by
  rw [cyclicPowerOrder_dvd_iff (Nat.pow_pos hp), diagonalAnnihilates]
  exact ⟨fun h => ⟨h, Nat.pow_dvd_of_le_of_pow_dvd ht h⟩, And.left⟩

/-- Tame-trivial powers form the subgroup with orders dividing p^(n-t). -/
theorem tame_trivial_iff_order_dvd {p n t k : Nat} (hp : 0 < p) (ht : t ≤ n) :
    p ^ t ∣ k ↔ cyclicPowerOrder (p ^ n) k ∣ p ^ (n - t) := by
  have hpow : p ^ t * p ^ (n - t) = p ^ n := by
    rw [← Nat.pow_add, Nat.add_sub_of_le ht]
  rw [cyclicPowerOrder_dvd_iff (Nat.pow_pos hp), ← hpow]
  exact (Nat.mul_dvd_mul_iff_right (Nat.pow_pos hp)).symm

/-- A tame-trivial power has exponent divisible by p^t. All other powers have
full diagonal order p^s with n - t + 1 ≤ s ≤ n. -/
theorem diagonal_power_dichotomy {p n t k : Nat} (hp : Prime p) (ht : t < n) :
    p ^ t ∣ k ∨
      ∃ s, n - t + 1 ≤ s ∧ s ≤ n ∧ cyclicPowerOrder (p ^ n) k = p ^ s := by
  by_cases htame : p ^ t ∣ k
  · exact Or.inl htame
  have hp0 : 0 < p := Nat.zero_lt_of_lt hp.1
  obtain ⟨s, hs, hord⟩ := divisor_of_prime_power hp
    (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left (p ^ n) k) :
      cyclicPowerOrder (p ^ n) k ∣ p ^ n)
  refine Or.inr ⟨s, ?_, hs, hord⟩
  apply Nat.le_of_not_gt
  intro hsmall
  apply htame
  apply (tame_trivial_iff_order_dvd hp0 (Nat.le_of_lt ht)).mpr
  change cyclicPowerOrder (p ^ n) k = p ^ s at hord
  rw [hord]
  exact Nat.pow_dvd_pow p (by omega)

private theorem le_sum_of_mem {m : Nat} {orders : List Nat} (hm : m ∈ orders) :
    m ≤ orders.sum := by
  induction orders with
  | nil => cases hm
  | cons a tail ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hm with rfl | htail
    · omega
    · have := ih htail
      omega

/-- A finite list of exceptional character orders excludes no mixed power
at any level n ≥ t + orders.sum + 1. The bound works for every k, including k = 0. -/
theorem diagonal_avoids_finite_exceptions {p t : Nat} (hp : Prime p)
    (orders : List Nat) :
    ∀ n ≥ t + orders.sum + 1, ∀ k, ¬ p ^ t ∣ k →
      cyclicPowerOrder (p ^ n) k ∉ orders := by
  intro n hn k htame hm
  obtain ⟨s, hs, _, hord⟩ :=
    (diagonal_power_dichotomy (n := n) (k := k) hp (by omega)).resolve_left htame
  have hle := le_sum_of_mem hm
  rw [hord] at hle
  have hlt := Nat.lt_pow_self (n := s) hp.1
  omega

end Diagonal

section Packing

/-- The positive exponents of the independent cyclic factors supplied by one prime.
Exponent zero specifies a trivial second factor. -/
def slotFactors (slot : Nat × Nat) : List Nat :=
  if slot.2 = 0 then [slot.1] else [slot.1, slot.2]

def packedFactors (slots : List (Nat × Nat)) : List Nat :=
  slots.flatMap slotFactors

/-- Sort each adjacent pair, padding the last singleton with exponent zero. -/
def pairFactors : List Nat → List (Nat × Nat)
  | [] => []
  | [a] => [(a, 0)]
  | a :: b :: tail =>
      (if b ≤ a then (a, b) else (b, a)) :: pairFactors tail

private theorem pairing_preserves_factors :
    ∀ exponents : List Nat, (∀ a ∈ exponents, 0 < a) →
      (packedFactors (pairFactors exponents)).Perm exponents
  | [], _ => .nil
  | [a], _ => by simp [pairFactors, packedFactors, slotFactors]
  | a :: b :: tail, h => by
    have ha := h a (by simp)
    have hb := h b (by simp)
    have ih := pairing_preserves_factors tail (fun c hc => h c (by simp [hc]))
    by_cases hba : b ≤ a
    · simpa [pairFactors, packedFactors, slotFactors, hba, Nat.ne_of_gt hb] using
        (ih.cons b).cons a
    · simpa [pairFactors, packedFactors, slotFactors, hba, Nat.ne_of_gt ha] using
        ((ih.cons a).cons b).trans (List.Perm.swap a b tail)

private theorem pairing_has_ordered_slots :
    ∀ exponents (slot : Nat × Nat), slot ∈ pairFactors exponents → slot.2 ≤ slot.1
  | [], _, h => by simp [pairFactors] at h
  | [a], slot, h => by
    have : slot = (a, 0) := by simpa [pairFactors] using h
    subst slot
    exact Nat.zero_le a
  | a :: b :: tail, slot, h => by
    rcases List.mem_cons.mp h with rfl | htail
    · split <;> omega
    · exact pairing_has_ordered_slots tail slot htail

private theorem pairing_count :
    ∀ exponents : List Nat, (pairFactors exponents).length = (exponents.length + 1) / 2
  | [] => rfl
  | [_] => by simp [pairFactors]
  | _ :: _ :: tail => by
    simp only [pairFactors, List.length_cons, pairing_count tail]
    omega

private theorem packed_factor_count_le (slots : List (Nat × Nat)) :
    (packedFactors slots).length ≤ 2 * slots.length := by
  induction slots with
  | nil => decide
  | cons slot tail ih =>
    simp only [packedFactors, List.flatMap_cons, List.length_append, List.length_cons] at *
    have hslot : (slotFactors slot).length ≤ 2 := by
      unfold slotFactors
      split <;> simp
    omega

/-- Capacity bound when each ramified prime can supply at most two generators. -/
theorem ramification_lower_bound {d r : Nat} (capacity : d ≤ 2 * r) :
    (d + 1) / 2 ≤ r := by omega

/-- The construction preserves the input factors up to permutation and is minimal
among all packings into slots with at most two factors. Here d is the list length. -/
theorem optimal_ramification_packing (exponents : List Nat)
    (positive : ∀ a ∈ exponents, 0 < a) :
    let slots := pairFactors exponents
    (∀ slot ∈ slots, slot.2 ≤ slot.1) ∧
    (packedFactors slots).Perm exponents ∧
    slots.length = (exponents.length + 1) / 2 ∧
    ∀ other : List (Nat × Nat), (packedFactors other).Perm exponents →
      (exponents.length + 1) / 2 ≤ other.length := by
  refine ⟨pairing_has_ordered_slots exponents, pairing_preserves_factors exponents positive,
    pairing_count exponents, ?_⟩
  intro other same
  have hbound := packed_factor_count_le other
  rw [same.length_eq] at hbound
  exact ramification_lower_bound hbound

end Packing

end BsdCyclicFixedSha

#print axioms BsdCyclicFixedSha.hecke_succ_total
#print axioms BsdCyclicFixedSha.hecke_primitive_nonzero
#print axioms BsdCyclicFixedSha.cyclicPowerOrder_dvd_iff
#print axioms BsdCyclicFixedSha.diagonalPowerOrder_dvd_iff
#print axioms BsdCyclicFixedSha.tame_trivial_iff_order_dvd
#print axioms BsdCyclicFixedSha.diagonal_power_dichotomy
#print axioms BsdCyclicFixedSha.diagonal_avoids_finite_exceptions
#print axioms BsdCyclicFixedSha.ramification_lower_bound
#print axioms BsdCyclicFixedSha.optimal_ramification_packing
