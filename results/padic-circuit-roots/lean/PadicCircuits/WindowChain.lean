import PadicCircuits.WindowCount

/-! Elementary bounds on the chain count `chainCount p L 1`, the number of terms
`a₁ = 1, a_{j+1} = a_j + p ^ a_j` that are at most `L`. -/

namespace LocalFewnomial.Window

theorem chainCount_step {p L a : ℕ} (h : a ≤ L) :
    chainCount p L a = 1 + chainCount p L (a + max (p ^ a) 1) := by
  rw [chainCount]; simp [not_lt.mpr h]

theorem chainCount_le_aux (p L : ℕ) :
    ∀ n a, L + 1 - a = n → chainCount p L a ≤ L + 1 - a := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a hn
    by_cases h : L < a
    · rw [chainCount_of_lt h]; exact Nat.zero_le _
    · have hm : 1 ≤ max (p ^ a) 1 := le_max_right _ _
      rw [chainCount_step (not_lt.mp h)]
      have := ih (L + 1 - (a + max (p ^ a) 1)) (by omega) _ rfl
      omega

/-- The chain count never exceeds the number of integers in `[a, L]`. -/
theorem chainCount_le (p L a : ℕ) : chainCount p L a ≤ L + 1 - a :=
  chainCount_le_aux p L _ a rfl

/-- The window constant is never above the logarithmic constant `L = ⌊log_p(2m)⌋`. -/
theorem chainCount_one_le (p L : ℕ) : chainCount p L 1 ≤ L := by
  have := chainCount_le p L 1
  omega

theorem chainCount_mono_aux (p : ℕ) {L L' : ℕ} (hL : L ≤ L') :
    ∀ n a, L' + 1 - a = n → chainCount p L a ≤ chainCount p L' a := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a hn
    by_cases h : L < a
    · rw [chainCount_of_lt h]; exact Nat.zero_le _
    · have hm : 1 ≤ max (p ^ a) 1 := le_max_right _ _
      rw [chainCount_step (not_lt.mp h), chainCount_step (show a ≤ L' by omega)]
      have := ih (L' + 1 - (a + max (p ^ a) 1)) (by omega) _ rfl
      omega

theorem chainCount_mono (p : ℕ) {L L' : ℕ} (hL : L ≤ L') (a : ℕ) :
    chainCount p L a ≤ chainCount p L' a :=
  chainCount_mono_aux p hL _ a rfl

/-- The power tower `p ↑↑ k`: `tower p 0 = 1` and `tower p (k+1) = p ^ tower p k`. -/
def tower (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => p ^ tower p k

theorem chainCount_le_of_lt_iterate {p : ℕ} (hp : 0 < p) (L : ℕ) :
    ∀ (k a : ℕ), L < (fun x => x + p ^ x)^[k] a → chainCount p L a ≤ k := by
  intro k
  induction k with
  | zero =>
    intro a h
    rw [chainCount_of_lt (by simpa using h)]
  | succ k ih =>
    intro a h
    by_cases ha : L < a
    · rw [chainCount_of_lt ha]; exact Nat.zero_le _
    · rw [chainCount_of_le hp (not_lt.mp ha)]
      rw [Function.iterate_succ_apply] at h
      have := ih _ h
      omega

theorem tower_le_iterate {p : ℕ} (hp : 0 < p) (k : ℕ) :
    tower p k ≤ (fun x => x + p ^ x)^[k] 1 := by
  induction k with
  | zero => simp [tower]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    show p ^ tower p k ≤ _ + p ^ _
    have := Nat.pow_le_pow_right hp ih
    omega

/-- The tower-log bound: if `L < p ↑↑ k` then `chainCount p L 1 ≤ k`. So the window
constant is at most the least `k` with `L < p ↑↑ k`, which is `1 + log*_p L` for `L ≥ 1`. -/
theorem chainCount_one_le_of_lt_tower {p L k : ℕ} (hp : 0 < p) (h : L < tower p k) :
    chainCount p L 1 ≤ k :=
  chainCount_le_of_lt_iterate hp L k 1 (h.trans_le (tower_le_iterate hp k))

end LocalFewnomial.Window
