import Star.Counting
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
Lemma 2 of the paper. A state has center label `c`, a list `A` of remaining arms and an
interval of `k` offsets from the arms already removed. `Spider.Bad k c A` says it is bad.
-/

namespace SubdividedStar

open Spider

/-- The central sums of a state. -/
def centralSums (k c : ℕ) (A : List Arm) : Set ℕ := {x | ∃ t, offsets k A t ∧ x = c + t}

/-- The number `L` of the paper: `k * 3 ^ r` minus the number of distinct central sums. -/
noncomputable def loss (k c : ℕ) (A : List Arm) : ℤ :=
  k * 3 ^ A.length - (centralSums k c A).ncard

theorem le_loss {k c m : ℕ} {A : List Arm} (L : List ℕ) (hL : ∀ t, offsets k A t → t ∈ L)
    (hm : L.length + m ≤ k * 3 ^ A.length) : (m : ℤ) ≤ loss k c A := by
  have h : (centralSums k c A).ncard ≤ L.length := by
    have hs : centralSums k c A ⊆ ((L.map (c + ·)).toFinset : Set ℕ) := by
      rintro x ⟨t, ht, rfl⟩
      simpa using hL t ht
    calc _ ≤ _ := Set.ncard_le_ncard hs (Finset.finite_toSet _)
      _ ≤ _ := by rw [Set.ncard_coe_finset]; exact (List.toFinset_card_le _).trans (by simp)
  unfold loss
  have : ((L.length + m : ℕ) : ℤ) ≤ ((k * 3 ^ A.length : ℕ) : ℤ) := by exact_mod_cast hm
  push_cast at this
  omega

/-- An enumeration of the offsets with as many entries as there are central sums. -/
theorem exists_list (k c : ℕ) (A : List Arm) :
    ∃ L : List ℕ, (∀ t, offsets k A t → t ∈ L) ∧ L.length = (centralSums k c A).ncard := by
  have hf : (centralSums k c A).Finite :=
    (Finset.finite_toSet ((spread k (shifts A)).map (c + ·)).toFinset).subset (by
      rintro x ⟨t, ht, rfl⟩
      simpa using mem_spread.mpr (offsets_iff.mp ht))
  refine ⟨hf.toFinset.toList.map (· - c), fun t ht => ?_, ?_⟩
  · exact List.mem_map.mpr ⟨c + t, by simpa using ⟨t, ht, rfl⟩, by omega⟩
  · rw [List.length_map, Finset.length_toList, Set.ncard_eq_toFinset_card _ hf]

/-- In a bad state `L ≤ 3 r + c - 5`. -/
theorem loss_le {k c : ℕ} {A : List Arm} (bad : Bad k c A) :
    loss k c A ≤ 3 * A.length + c - 5 := by
  obtain ⟨L, hL, hl⟩ := exists_list k c A
  have h := center_count bad.1 L hL
  have hb : k * 3 ^ A.length + 4 ≤ total k c A := bad.2
  have hc := bad.1.1
  have h' : k * 3 ^ A.length + 5 ≤ c + (centralSums k c A).ncard + 3 * A.length := by omega
  zify at h'
  unfold loss
  omega

/-- In the initial bad state, with `k = 1` and all `n` arms, `L ≤ 3 n - 4`. -/
theorem loss_le_initial {n c : ℕ} {A : List Arm} (len : A.length = n) (bad : Bad 1 c A) :
    loss 1 c A ≤ 3 * n - 4 := by
  subst len
  obtain ⟨L, hL, hl⟩ := exists_list 1 c A
  have h := center_count_one bad.1 L hL
  have hb : 1 * 3 ^ A.length + 4 ≤ total 1 c A := bad.2
  have h' : 1 * 3 ^ A.length + 4 ≤ (centralSums 1 c A).ncard + 3 * A.length := by omega
  zify at h'
  unfold loss
  push_cast
  omega

theorem loss_nonneg (k c : ℕ) (A : List Arm) : 0 ≤ loss k c A :=
  le_loss (m := 0) (spread k (shifts A)) (fun _ h => mem_spread.mpr (offsets_iff.mp h))
    (by simp [Nat.mul_comm])

theorem loss_perm {k c : ℕ} {A B : List Arm} (h : A.Perm B) : loss k c A = loss k c B := by
  have e : centralSums k c A = centralSums k c B := by
    ext x
    simp only [centralSums, offsets_iff, shifts_perm h]
  rw [loss, loss, e, h.length_eq]

theorem pair_le_loss {k c u v : ℕ} {A B : List Arm} (hp : ShiftPair (shifts A) u v)
    (hv : u ≤ v) (hd : v - u ≤ k) :
    ((k - (v - u) : ℕ) : ℤ) * 3 ^ B.length ≤ loss k c (A ++ B) := by
  obtain ⟨L, hL, len⟩ := overlap hp hd hv
  obtain ⟨M, hM, m⟩ := extend_enumeration (B := B) hL
  have := le_loss (c := c) (m := (k - (v - u)) * 3 ^ B.length) M hM (by
    rw [m, List.length_append, pow_add, ← mul_assoc, ← len, add_mul])
  exact_mod_cast this

/-- One of the numbers `a_i`, `b_i`, `s_i` that is smaller than `k` makes `L` large. -/
theorem le_loss_of_small {k c i d : ℕ} {A : List Arm} (hi : i < A.length)
    (hd : d ∈ diffs A[i]) : ((k : ℤ) - d) * 3 ^ (A.length - 1) ≤ loss k c A := by
  by_cases h : d ≤ k
  · obtain ⟨u, hu⟩ := one_pair hd
    have key := pair_le_loss (k := k) (c := c) (B := A.eraseIdx i) hu (by omega) (by omega)
    rw [loss_perm (List.getElem_cons_eraseIdx_perm hi).symm]
    rw [List.length_eraseIdx_of_lt hi, Nat.add_sub_cancel_left, Nat.cast_sub h] at key
    exact key
  · exact (mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity)).trans (loss_nonneg k c A)

/-- Two of these numbers on different arms that differ by less than `k` make `L` large. -/
theorem le_loss_of_close {k c i j d e : ℕ} {A : List Arm} (hi : i < A.length)
    (hj : j < A.length) (hij : j ≠ i) (hd : d ∈ diffs A[i]) (he : e ∈ diffs A[j]) :
    ((k : ℤ) - |(d : ℤ) - e|) * 3 ^ (A.length - 2) ≤ loss k c A := by
  by_cases h : |(d : ℤ) - e| ≤ k
  · have mem : A[j] ∈ A.eraseIdx i := List.mem_eraseIdx_iff_getElem.mpr ⟨j, hj, hij, rfl⟩
    have pm : A.Perm (A[i] :: A[j] :: (A.eraseIdx i).erase A[j]) :=
      (List.getElem_cons_eraseIdx_perm hi).symm.trans ((List.perm_cons_erase mem).cons _)
    have len : ((A.eraseIdx i).erase A[j]).length = A.length - 2 := by
      have := pm.length_eq
      simp only [List.length_cons] at this
      omega
    obtain ⟨u, v, hp, eq⟩ := two_pair hd he
    have eq' : (u : ℤ) + d = v + e := by exact_mod_cast eq
    rw [loss_perm pm, ← len]
    have cast : (k : ℤ) - |(d : ℤ) - e| = ((k - (max u v - min u v) : ℕ) : ℤ) := by
      rcases le_total u v with huv | huv
      · rw [max_eq_right huv, min_eq_left huv]
        rw [abs_of_nonneg (by omega)] at h ⊢
        omega
      · rw [max_eq_left huv, min_eq_right huv]
        rw [abs_of_nonpos (by omega)] at h ⊢
        omega
    rw [cast]
    rw [show |(d : ℤ) - e| = ((max u v - min u v : ℕ) : ℤ) by
      have := cast; rcases le_total u v with huv | huv <;>
      simp only [huv, max_eq_right, min_eq_left, max_eq_left, min_eq_right] <;>
      first | (rw [abs_of_nonneg (by omega)]; omega) | (rw [abs_of_nonpos (by omega)]; omega)] at h
    rcases le_total u v with huv | huv
    · rw [max_eq_right huv, min_eq_left huv] at h ⊢
      exact pair_le_loss (A := [_, _]) hp huv (by exact_mod_cast h)
    · rw [max_eq_left huv, min_eq_right huv] at h ⊢
      exact pair_le_loss (A := [_, _]) (pair_symm hp) huv (by exact_mod_cast h)
  · exact (mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity)).trans (loss_nonneg k c A)

/-- Lemma 2 of the paper, with `r = A.length` arms left. In the initial state `k = 1` and
`r = n`. -/
theorem lemma_two {k c : ℕ} {A : List Arm} (bad : Bad k c A) :
    loss k c A ≤ 3 * A.length + c - 5 ∧
    (k = 1 → loss k c A ≤ 3 * A.length - 4) ∧
    (∀ (i : ℕ) (hi : i < A.length), ∀ d ∈ diffs A[i],
      ((k : ℤ) - d) * 3 ^ (A.length - 1) ≤ loss k c A) ∧
    (∀ (i j : ℕ) (hi : i < A.length) (hj : j < A.length), j ≠ i →
      ∀ d ∈ diffs A[i], ∀ e ∈ diffs A[j],
        ((k : ℤ) - |(d : ℤ) - e|) * 3 ^ (A.length - 2) ≤ loss k c A) :=
  ⟨loss_le bad, fun h => by subst h; exact loss_le_initial rfl bad,
    fun _ hi _ hd => le_loss_of_small hi hd,
    fun _ _ hi hj hij _ hd _ he => le_loss_of_close hi hj hij hd he⟩

end SubdividedStar
