import Route

namespace Potts

private theorem dyadicBounds (d : Nat) (hd : 1000000000 ≤ d) :
    ∃ k : Nat, 1000000000 * 2^k ≤ d ∧ d < 1000000000 * 2^(k+1) := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases h : d < 1000000000 * 2
    · exact ⟨0, by simpa only [Nat.pow_zero, Nat.mul_one] using hd,
        by simpa only [Nat.pow_one] using h⟩
    · obtain ⟨k, hlo, hhi⟩ := ih (d / 2) (by omega) (by omega)
      refine ⟨k + 1, ?_, ?_⟩
      · rw [Nat.pow_succ]
        omega
      · rw [Nat.pow_succ, Nat.pow_succ]
        rw [Nat.pow_succ] at hhi
        omega

private theorem succLeTwoPow (k : Nat) : k + 1 ≤ 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

theorem skipCostWeak {d : Nat} (hd : 1000000000 ≤ d) :
    1000 * (2*d)^43 ≤ 2^(d/500000) := by
  obtain ⟨k, hlo, hhi⟩ := dyadicBounds d hd
  have hbase : 2*d ≤ 2^(32+k) := by
    rw [Nat.pow_add]
    calc
      2*d ≤ (2*1000000000*2) * 2^k := by
        rw [Nat.pow_succ] at hhi
        omega
      _ ≤ 2^32 * 2^k := Nat.mul_le_mul_right _ (by decide)
  have hdiv : 2000 * 2^k ≤ d / 500000 := by
    apply (Nat.le_div_iff_mul_le (by decide)).2
    calc
      (2000 * 2^k) * 500000 = 1000000000 * 2^k := by omega
      _ ≤ d := hlo
  have hexp : 10 + (32+k)*43 ≤ d/500000 := calc
    _ ≤ 2000 * (k+1) := by omega
    _ ≤ 2000 * 2^k := Nat.mul_le_mul_left 2000 (succLeTwoPow k)
    _ ≤ _ := hdiv
  calc
    1000 * (2*d)^43 ≤ 2^10 * (2^(32+k))^43 :=
      Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hbase 43)
    _ = 2^(10 + (32+k)*43) := by rw [Nat.pow_add 2 10 ((32+k)*43), Nat.pow_mul]
    _ ≤ 2^(d/500000) := Nat.pow_le_pow_right (by decide) hexp

theorem skipCost {d : Nat} (hd : 1000000000 ≤ d) :
    1000 * (2*d)^43 ≤ 2^(d/125000) :=
  Nat.le_trans (skipCostWeak hd) (Nat.pow_le_pow_right (by decide) (by omega))

-- Bernoulli's lower bound for (1 - 1/1000)^j with denominators cleared.
private theorem shortBernoulli (j : Nat) :
    (1000-j) * 1000^j ≤ 1000 * 999^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    have hstep : (1000-(j+1)) * 1000 ≤ (1000-j) * 999 := by omega
    rw [Nat.pow_succ, Nat.pow_succ]
    calc
      (1000-(j+1)) * (1000^j * 1000) =
          ((1000-(j+1)) * 1000) * 1000^j := by ac_rfl
      _ ≤ ((1000-j) * 999) * 1000^j := Nat.mul_le_mul_right _ hstep
      _ = ((1000-j) * 1000^j) * 999 := by ac_rfl
      _ ≤ (1000 * 999^j) * 999 := Nat.mul_le_mul_right _ ih
      _ = 1000 * (999^j * 999) := Nat.mul_assoc ..

theorem tiltShort {j : Nat} (hj : j ≤ 41) : 1000^j ≤ 2 * 999^j := by
  apply Nat.le_of_mul_le_mul_left (c := 500) ?_ (by decide)
  calc
    500 * 1000^j ≤ (1000-j) * 1000^j := Nat.mul_le_mul_right _ (by omega)
    _ ≤ 1000 * 999^j := shortBernoulli j
    _ = 500 * (2 * 999^j) := by rw [← Nat.mul_assoc]

-- Bernoulli's lower bound for (1 + 1/999)^m with denominators cleared.
private theorem longBernoulli (m : Nat) :
    (999+m) * 999^m ≤ 999 * 1000^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hstep : (999+(m+1)) * 999 ≤ (999+m) * 1000 := by omega
    rw [Nat.pow_succ, Nat.pow_succ]
    calc
      (999+(m+1)) * (999^m * 999) =
          ((999+(m+1)) * 999) * 999^m := by ac_rfl
      _ ≤ ((999+m) * 1000) * 999^m := Nat.mul_le_mul_right _ hstep
      _ = ((999+m) * 999^m) * 1000 := by ac_rfl
      _ ≤ (999 * 1000^m) * 1000 := Nat.mul_le_mul_right _ ih
      _ = 999 * (1000^m * 1000) := Nat.mul_assoc ..

private theorem tiltBlock : 2 * 999^1000 ≤ 1000^1000 := by
  apply Nat.le_of_mul_le_mul_left (c := 999) ?_ (by decide)
  calc
    999 * (2 * 999^1000) = (999*2) * 999^1000 := (Nat.mul_assoc ..).symm
    _ ≤ (999+1000) * 999^1000 := Nat.mul_le_mul_right _ (by decide)
    _ ≤ 999 * 1000^1000 := longBernoulli 1000

private theorem blockPow (a b m q r : Nat) :
    a^q * b^(m*q+r) = (a*b^m)^q * b^r := by
  rw [Nat.pow_add b (m*q) r, Nat.pow_mul b m q, Nat.mul_pow a (b^m) q, Nat.mul_assoc]

theorem tiltLong (n : Nat) : 2^(n/1000) * 999^n ≤ 1000^n := by
  let q := n / 1000
  let r := n % 1000
  have hn : 1000 * q + r = n := Nat.div_add_mod n 1000
  change 2^q * 999^n ≤ 1000^n
  calc
    2^q * 999^n = (2 * 999^1000)^q * 999^r :=
      (congrArg (fun i : Nat => 2^q * 999^i) hn.symm).trans (blockPow 2 999 1000 q r)
    _ ≤ (1000^1000)^q * 1000^r :=
      Nat.mul_le_mul (Nat.pow_le_pow_left tiltBlock q) (Nat.pow_le_pow_left (by decide) r)
    _ = 1000^n :=
      (congrArg (· * 1000^r) (Nat.pow_mul 1000 1000 q).symm).trans
        ((Nat.pow_add 1000 (1000*q) r).symm.trans (congrArg (1000 ^ ·) hn))

end Potts
