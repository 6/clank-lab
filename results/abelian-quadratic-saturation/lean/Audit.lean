import Challenge
import Problem99

/-!
# The theorem in the statement's terms

This file connects the definitions in `Challenge.lean` to the count used in
the proof and checks the axioms of the final theorems.
-/

namespace AbelianSaturation

open Saturation

noncomputable local instance : DecidableEq (Alphabet → Nat) := Classical.decEq _

theorem prefixCount_add (w : Word) (c : Alphabet) (i d : ℕ) :
    prefixCount w c (i + d) =
      prefixCount w c i + ((List.range d).map fun t => w (i + t)).count c := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, prefixCount, ih, List.range_succ, List.map_append,
      List.count_append]
    simp [List.count_singleton', eq_comm]
    omega

theorem inventory_eq_parikh (w : Word) (i d : ℕ) :
    inventory w i d = parikh w i d := by
  funext c
  simp only [inventory, parikh, prefixCount_add]
  omega

theorem nodup_eraseDups' {α : Type*} [BEq α] [LawfulBEq α] (xs : List α) :
    xs.eraseDups.Nodup := by
  induction h : xs.length using Nat.strong_induction_on generalizing xs with
  | h n ih =>
    cases xs with
    | nil => simp
    | cons a xs =>
      rw [List.eraseDups_cons, List.nodup_cons, List.mem_eraseDups]
      refine ⟨by simp, ih _ ?_ _ rfl⟩
      have hlen := List.length_filter_le (fun b => !b == a) xs
      simp only [List.length_cons] at h
      omega

theorem mem_inventories (w : Word) (a n : ℕ) (v : Alphabet → ℕ) :
    v ∈ inventories w a n ↔ v ∈ windowVectors w a n := by
  simp only [inventories, windowVectors, List.mem_flatMap, List.mem_range, List.mem_map,
    Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    inventory_eq_parikh]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩
    exact ⟨(i, j + 1), ⟨⟨hi, by omega⟩, by omega, by omega⟩, rfl⟩
  · rintro ⟨⟨i, d⟩, ⟨⟨hi, _⟩, hd, hid⟩, rfl⟩
    exact ⟨i, hi, d - 1, by omega, by simp only; congr 1; omega⟩

theorem card_windowVectors (w : Word) (a n : ℕ) :
    (windowVectors w a n).card = (inventories w a n).eraseDups.length := by
  rw [← List.toFinset_card_of_nodup (nodup_eraseDups' _)]
  congr 1
  ext v
  rw [List.mem_toFinset, List.mem_eraseDups, mem_inventories]

set_option exponentiation.threshold 1024 in
/-- An explicit word over 1,025 letters: every window of length `n` has at least
`n² / (16·2¹⁰²⁴ + 68)` different Parikh vectors among its nonempty factors. -/
theorem exists_word_bound :
    ∃ w : ℕ → Fin 1025, ∀ a n : ℕ,
      n ^ 2 ≤ (16 * 2 ^ 1024 + 68) * (windowVectors w a n).card := by
  obtain ⟨w, hw⟩ := problem_99_bound
  refine ⟨w, fun a n => ?_⟩
  have h := hw a n
  rw [← card_windowVectors] at h
  rw [pow_two]
  exact_mod_cast h

set_option exponentiation.threshold 1024 in
/-- Fici and Puzynina, Problem 99, on a fixed alphabet of 1,025 letters. -/
theorem exists_quadraticallySaturated :
    ∃ w : ℕ → Fin 1025, QuadraticallySaturated w := by
  obtain ⟨w, hw⟩ := exists_word_bound
  exact ⟨w, 16 * 2 ^ 1024 + 68, by positivity, hw⟩

/--
info: 'AbelianSaturation.exists_word_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exists_word_bound

/--
info: 'AbelianSaturation.exists_quadraticallySaturated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exists_quadraticallySaturated

end AbelianSaturation
