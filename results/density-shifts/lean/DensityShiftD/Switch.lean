import Mathlib

/-!
# One switch: a parity class of the cube `X + {0,1}^d`
-/

namespace DensityShiftD

open Finset

variable {d : ℕ}

/-- The cells of the switch at `X` in state `β`: an even number of raised coordinates for
`true`, an odd number for `false`. -/
def IsSw (β : Bool) (X z : Fin d → ℤ) : Prop :=
  (∀ i, z i = X i ∨ z i = X i + 1) ∧ (Even (univ.filter fun i => z i = X i + 1).card ↔ β = true)

instance (β : Bool) (X : Fin d → ℤ) : DecidablePred (IsSw β X) := fun z => by
  unfold IsSw; infer_instance

/-- Indicator of a switch. -/
def swv (β : Bool) (X z : Fin d → ℤ) : ℤ := if IsSw β X z then 1 else 0

/-- State `true` minus state `false`. -/
def dsw (X z : Fin d → ℤ) : ℤ :=
  ∏ i, ((if z i = X i then 1 else 0) - (if z i = X i + 1 then 1 else 0))

lemma dsw_eq (X z : Fin d → ℤ) : swv true X z - swv false X z = dsw X z := by
  by_cases h : ∀ i, z i = X i ∨ z i = X i + 1
  · have h1 : dsw X z = (-1) ^ (univ.filter fun i => z i = X i + 1).card := by
      unfold dsw
      rw [← Finset.prod_const, Finset.prod_filter]
      refine Finset.prod_congr rfl fun i _ => ?_
      rcases h i with h | h <;> simp [h]
    rw [h1]; unfold swv IsSw
    rcases Nat.even_or_odd (univ.filter fun i => z i = X i + 1).card with he | ho
    · rw [he.neg_one_pow]; simp [h, he]
    · rw [ho.neg_one_pow]
      have := Nat.not_even_iff_odd.2 ho
      simp [h, this]
  · have h1 : dsw X z = 0 := by
      push Not at h; obtain ⟨i, hi⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi.1, hi.2])
    rw [h1]; simp [swv, IsSw, h]

lemma swv_eq (β : Bool) (X z : Fin d → ℤ) :
    swv β X z = swv false X z + (if β then 1 else 0) * dsw X z := by
  rw [← dsw_eq]; cases β <;> simp

lemma dsw_ne {X z : Fin d → ℤ} (h : dsw X z ≠ 0) (i : Fin d) : z i = X i ∨ z i = X i + 1 := by
  by_contra hc
  push Not at hc
  exact h (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hc.1, hc.2]))

lemma sum_dsw (X : Fin d → ℤ) (J : Fin d → Finset ℤ) :
    ∑ z ∈ Fintype.piFinset J, dsw X z =
      ∏ i, ((if X i ∈ J i then 1 else 0) - (if X i + 1 ∈ J i then 1 else 0) : ℤ) := by
  unfold dsw
  rw [← Finset.prod_univ_sum J
    (fun i x => ((if x = X i then 1 else 0) - (if x = X i + 1 then 1 else 0) : ℤ))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.sum_sub_distrib]; simp

/-- A cube that contains the upper ends sees a switch only at its corner. -/
lemma sum_dsw_low (X u : Fin d → ℤ) (s : ℤ) (h : ∀ i, X i + 1 < u i + s) :
    ∑ z ∈ Fintype.piFinset (fun i => Ico (u i) (u i + s)), dsw X z =
      if u = (fun i => X i + 1) then (-1) ^ d else 0 := by
  rw [sum_dsw]
  split_ifs with hu
  · subst hu
    rw [Finset.prod_congr rfl (g := fun _ => (-1 : ℤ))]
    · simp
    · intro i _; have := h i; simp only [mem_Ico] at *
      rw [if_neg (by omega), if_pos (by omega)]; norm_num
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have := h i; simp only [mem_Ico]
    by_cases h1 : u i ≤ X i
    · rw [if_pos (by omega), if_pos (by omega)]; norm_num
    · rw [if_neg (by omega), if_neg (by omega)]; norm_num

lemma sum_dsw_high (X u : Fin d → ℤ) (s : ℤ) (h : ∀ i, u i ≤ X i) :
    ∑ z ∈ Fintype.piFinset (fun i => Ico (u i) (u i + s)), dsw X z =
      if (fun i => u i + s) = (fun i => X i + 1) then 1 else 0 := by
  rw [sum_dsw]
  split_ifs with hu
  · refine Finset.prod_eq_one fun i _ => ?_
    have h1 := congrFun hu i; have h2 := h i; simp only [mem_Ico] at *
    rw [if_pos (by omega), if_neg (by omega)]; norm_num
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have := h i; simp only [mem_Ico]
    by_cases h1 : u i + s ≤ X i
    · rw [if_neg (by omega), if_neg (by omega)]; norm_num
    · rw [if_pos (by omega), if_pos (by omega)]; norm_num

/-- A switch has at most `2^(d-1)` cells. -/
lemma card_sw_le (hd : 0 < d) (β : Bool) (X : Fin d → ℤ) (S : Finset (Fin d → ℤ))
    (hS : ∀ z ∈ S, IsSw β X z) : S.card ≤ 2 ^ (d - 1) := by
  classical
  let i0 : Fin d := ⟨0, hd⟩
  have hcard : (Fintype.piFinset (Function.update (fun i => ({X i, X i + 1} : Finset ℤ)) i0
      {X i0})).card = 2 ^ (d - 1) := by
    rw [Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0),
      Finset.prod_congr rfl (g := fun _ => 2)]
    · simp [Finset.card_erase_of_mem]
    · intro j hj
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]; simp
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun z => Function.update z i0 (X i0)) ?_ ?_
  · intro z hz
    simp only [Finset.mem_coe, Fintype.mem_piFinset]
    intro j
    by_cases hj : j = i0
    · subst hj; simp
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
      simpa using (hS z hz).1 j
  · intro z hz z' hz' h
    have hj : ∀ j, j ≠ i0 → z j = z' j := fun j hj => by
      have := congrFun h j; simpa [hj] using this
    have h1 := hS z hz; have h2 := hS z' hz'
    have h3 : z i0 = z' i0 := by
      by_contra hc
      have hpar := h1.2.trans h2.2.symm
      have key : ∀ y : Fin d → ℤ, (univ.filter fun i => y i = X i + 1).card =
          (if y i0 = X i0 + 1 then 1 else 0) +
            ((univ.erase i0).filter fun i => y i = X i + 1).card := by
        intro y
        rw [Finset.card_filter, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
          ← Finset.card_filter]
      have hsame : ((univ.erase i0).filter fun i => z i = X i + 1) =
          ((univ.erase i0).filter fun i => z' i = X i + 1) :=
        Finset.filter_congr fun i hi => by rw [hj i (Finset.ne_of_mem_erase hi)]
      rw [key z, key z', hsame] at hpar
      rcases h1.1 i0 with a | a <;> rcases h2.1 i0 with b | b
      · exact hc (a.trans b.symm)
      · have a' : ¬ z i0 = X i0 + 1 := by omega
        simp only [a', b, if_true, if_false] at hpar
        simp only [Nat.even_iff] at hpar; omega
      · have b' : ¬ z' i0 = X i0 + 1 := by omega
        simp only [a, b', if_true, if_false] at hpar
        simp only [Nat.even_iff] at hpar; omega
      · exact hc (a.trans b.symm)
    ext j
    by_cases h4 : j = i0
    · rw [h4]; exact h3
    · exact hj j h4

end DensityShiftD
