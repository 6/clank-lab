import HomOriginalDigits
import HomFixedTraversal

/-! A bit-length bound for one digit, including the input copy, leaf costs and final halt. -/
namespace HomPhysicalTransfer
open HomHardness.Blocks.CounterScan

def digitTime {X : Type} (pairs : List X) (K b : ℕ) : ℕ :=
  (K+14)*(pairs.length+14)^b + 2*b+32

theorem digit_time_bound {X : Type} (pairs : List X) (K b n N : ℕ) (hn : n≤N) :
    20*(N+1)+1+(nestedBudget pairs n (K*(N+1)^2) b+b*(2*n+1)+1)+1 ≤
      digitTime pairs K b*(1+N)^(b+2) := by
  have hq : 1 ≤ (N+1)^2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hpow : (n+1)^b ≤ (N+1)^b := Nat.pow_le_pow_left (by omega) _
  have hscale : K*(N+1)^2+14 ≤ (K+14)*(N+1)^2 := by nlinarith
  have hnest : nestedBudget pairs n (K*(N+1)^2) b ≤
      ((K+14)*(pairs.length+14)^b)*(N+1)^(b+2) := by
    calc
      _ ≤ (K*(N+1)^2+14)*(pairs.length+14)^b*(n+1)^b := nestedBudget_bound _ _ _ _
      _ ≤ ((K+14)*(N+1)^2)*(pairs.length+14)^b*(N+1)^b :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ hscale) hpow
      _ = _ := by rw [pow_add]; ring
  have hg : N+1 ≤ (N+1)^(b+2) := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hc : 2*n+1 ≤ 2*((N+1)^(b+2)) := by omega
  have hb := Nat.mul_le_mul_left b hc
  have hp : 1 ≤ (N+1)^(b+2) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [digitTime,show 1+N=N+1 by omega]
  nlinarith

end HomPhysicalTransfer
#print axioms HomPhysicalTransfer.digit_time_bound
