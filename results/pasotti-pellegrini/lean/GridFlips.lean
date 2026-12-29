import GridCells
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring

/-!
# Partition the cube and pair its two parts

The vertices are actual subsets. The equivalence for a fixed direction
will index the columns of the signed matrix by its rows.
-/
namespace GridParity.Cube
open Finset
variable {I : Type*} [DecidableEq I] {s : Finset I}

def flip (i : I) (t : Finset I) := if i ∈ t then t.erase i else insert i t

@[simp] lemma mem_flip (i : I) (t : Finset I) : i ∈ flip i t ↔ i ∉ t := by
  by_cases h : i ∈ t <;> simp [flip,h]

lemma off {i j : I} (h : j ≠ i) (t : Finset I) : j ∈ flip i t ↔ j ∈ t := by
  by_cases hi : i ∈ t <;> simp [flip,hi,h]

@[simp] lemma twice (i : I) (t : Finset I) : flip i (flip i t) = t := by
  ext j
  by_cases h : j = i
  · subst j; simp
  · rw [off h, off h]

lemma commute (i j : I) (t : Finset I) : flip i (flip j t) = flip j (flip i t) := by
  by_cases hij : i = j
  · rw [hij]
  ext k
  by_cases h : k = i
  · subst k; rw [mem_flip, off hij, off hij, mem_flip]
  by_cases hj : k = j
  · subst k; rw [off h, mem_flip, mem_flip, off h]
  rw [off h, off hj, off hj, off h]

lemma parity (i : I) (t : Finset I) : Even (flip i t).card ↔ ¬ Even t.card := by
  by_cases h : i ∈ t
  · rw [flip, ite_eq_left h, ← card_erase_add_one h, Nat.even_add_one, not_not]
  rw [flip, ite_eq_right h, card_insert_of_notMem h, Nat.even_add_one]

lemma contained (i : s) {t : Finset I} (h : t ⊆ s) : flip i.val t ⊆ s := by
  intro j hj
  by_cases he : j = i.val
  · exact he.symm ▸ i.property
  exact h ((off he _).mp hj)

def left (s : Finset I) := s.powerset.filter fun t => Even t.card
def right (s : Finset I) := s.powerset.filter fun t => ¬ Even t.card

def partner (i : s) : ↥(left s) ≃ ↥(right s) where
  toFun x := ⟨flip i.val x.val, mem_filter.mpr ⟨mem_powerset.mpr
    (contained i (mem_powerset.mp (mem_filter.mp x.property).1)), by
      rw [parity, not_not]; exact (mem_filter.mp x.property).2⟩⟩
  invFun y := ⟨flip i.val y.val, mem_filter.mpr ⟨mem_powerset.mpr
    (contained i (mem_powerset.mp (mem_filter.mp y.property).1)),
    (parity _ _).mpr (mem_filter.mp y.property).2⟩⟩
  left_inv x := Subtype.ext (twice _ _)
  right_inv y := Subtype.ext (twice _ _)

omit [DecidableEq I] in
lemma halves (s : Finset I) : (left s).val + (right s).val = s.powerset.val := by
  rw [left, right, filter_val, filter_val, Multiset.filter_add_not]

lemma row_count (o : s) (hs : 2 ≤ s.card) :
    Fintype.card ↥(left s) = 2 ^ (s.card - 2) * 2 := by
  have he := Fintype.card_congr (partner o)
  rw [Fintype.card_coe, Fintype.card_coe] at he
  have hc := congrArg Multiset.card (halves s)
  rw [Multiset.card_add, ← Finset.card, ← Finset.card, ← Finset.card,
    card_powerset, ← he] at hc
  have hp : 2 ^ s.card = 2 ^ (s.card - 2) * 4 := by
    rw [show (4 : ℕ) = 2^2 from rfl, ← pow_add, Nat.sub_add_cancel hs]
  rw [Fintype.card_coe]
  omega

variable {R : Type*} [CommRing R]

/-- Negate the entry when an odd number of earlier directions are present. -/
def signed (r : I → ℕ) (X : I → R) (t : Finset I) (j : I) : R :=
  if Even (t.filter fun k => r k < r j).card then X j else -X j

lemma sign_flip (r : I → ℕ) (X : I → R) (t : Finset I) (i j : I) :
    signed r X (flip i t) j = if r i < r j then -signed r X t j else signed r X t j := by
  let P (k : I) := r k < r j
  have hf : (flip i t).filter P =
      if r i < r j then flip i (t.filter P) else t.filter P := by
    ext k
    by_cases hk : k = i
    · subst k
      by_cases hi : r i < r j <;> simp [P,hi]
    split <;> simp only [mem_filter, off hk]
  unfold signed
  rw [hf]
  by_cases hi : r i < r j
  · by_cases h : Even (t.filter fun k => r k < r j).card <;> simp [P, hi, parity, h]
  rw [ite_eq_right hi, ite_eq_right hi]

omit [DecidableEq I] in
lemma sign_sq (r : I → ℕ) (X : I → R) (t : Finset I) (i : I) :
    signed r X t i * signed r X t i = X i ^ 2 := by
  unfold signed
  split <;> simp [sq]

lemma cross (r : I → ℕ) (hr : Function.Injective r) (X : I → R) (t : Finset I)
    {i j : I} (h : i ≠ j) :
    signed r X t i * signed r X (flip j (flip i t)) j +
    signed r X t j * signed r X (flip j (flip i t)) i = 0 := by
  simp only [sign_flip, lt_self_iff_false, ite_false]
  rcases lt_or_gt_of_ne (hr.ne h) with hl | hl <;> simp [hl, not_lt.mpr hl.le, mul_comm]

end GridParity.Cube
