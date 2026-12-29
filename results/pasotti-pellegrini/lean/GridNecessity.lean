import GridResult

/-!
# Necessity of the divisor condition

Inside a fixed residue class, the quotient on division by d separates
endpoints. There are v/d possible quotients, an odd number. Counting both
ends of each internal edge therefore leaves at least one unused quotient.
-/

namespace BacherPrimePower
open Finset
variable {n : ℕ}

lemma internal {x y : ZMod (2*n+1)} {d l : ℕ} (hd : d ∣ 2*n+1)
    (h : zmodDist (2*n+1) x y = l) (hl : d ∣ l) : x.val % d = y.val % d := by
  let f := ZMod.castHom hd (ZMod d)
  have hz : f (l : ZMod (2*n+1)) = 0 := by
    rw [map_natCast, ZMod.natCast_eq_zero_iff]
    exact hl
  have he : f x = f y := by
    rcases eq_sub_or_sub_of_zmodDist h with hs | hs
    · rw [← hs, map_sub, sub_eq_zero] at hz
      exact hz
    rw [← hs, map_sub, sub_eq_zero] at hz
    exact hz.symm
  have hf (z : ZMod (2*n+1)) : f z = z.val := ZMod.cast_eq_val z
  rw [hf,hf] at he
  exact (ZMod.natCast_eq_natCast_iff _ _ d).mp he

lemma capacity {x y : Fin n → ZMod (2*n+1)}
    (h : Function.Injective (Sum.elim x y)) {d r : ℕ} (hd : d ∣ 2*n+1)
    (s : Finset (Fin n)) (hs : ∀ i ∈ s, (x i).val % d = r ∧ (y i).val % d = r) :
    2 * s.card + 1 ≤ (2*n+1) / d := by
  let f := Sum.elim x y
  have hr (a) (ha : a ∈ s.disjSum s) : (f a).val % d = r := by
    rcases mem_disjSum.mp ha with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
    · exact (hs i hi).1
    · exact (hs i hi).2
  have hc : (s.disjSum s).card ≤ (range ((2*n+1) / d)).card := by
    refine card_le_card_of_injOn (fun a => (f a).val / d) ?_ ?_
    · intro a _
      apply mem_range.mpr
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_div_cancel' hd]; exact (f a).val_lt)
    intro a ha b hb he
    change (f a).val / d = (f b).val / d at he
    apply h
    apply ZMod.val_injective
    change (f a).val = (f b).val
    rw [← Nat.mod_add_div (f a).val d, ← Nat.mod_add_div (f b).val d,
      hr a ha, hr b hb, he]
  rw [card_disjSum, card_range] at hc
  have ho : Odd (d * ((2*n+1) / d)) := by rw [Nat.mul_div_cancel' hd]; exact ⟨n,rfl⟩
  have := Nat.odd_iff.mp (Nat.odd_mul.mp ho).2
  omega

theorem divisor_condition {x y : Fin n → ZMod (2*n+1)}
    (h : Function.Injective (Sum.elim x y)) (L : Fin n → ℕ)
    (hl : ∀ i, zmodDist (2*n+1) (x i) (y i) = L i)
    (d : ℕ) (hd : d ∣ 2*n+1) :
    (univ.filter fun i => d ∣ L i).card ≤ (2*n+1-d) / 2 := by
  let s := univ.filter fun i => d ∣ L i
  let g (i : Fin n) := (x i).val % d
  have hp := Nat.pos_of_dvd_of_pos hd (by omega : 0 < 2*n+1)
  have hc (r) (_ : r ∈ range d) :
      2 * (s.filter fun j => g j = r).card + 1 ≤ (2*n+1) / d := by
    apply capacity h (r := r) hd
    intro i hi
    obtain ⟨his, he⟩ := mem_filter.mp hi
    exact ⟨he, (internal hd (hl i) (mem_filter.mp his).2).symm.trans he⟩
  have hsum := sum_le_sum hc
  have he : (s.filter fun i => g i ∈ range d) = s :=
    filter_true_of_mem (fun _ _ => mem_range.mpr (Nat.mod_lt _ hp))
  rw [sum_add_distrib, ← mul_sum, sum_card_fiberwise_eq_card_filter, he,
    sum_const, sum_const, card_range, smul_eq_mul, smul_eq_mul,
    mul_one, Nat.mul_div_cancel' hd] at hsum
  change s.card ≤ _
  omega

#print axioms divisor_condition
end BacherPrimePower
