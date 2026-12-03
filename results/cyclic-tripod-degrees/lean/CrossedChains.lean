import Lean.Elab.Tactic.Omega
import Init.Data.Int.Pow

namespace CyclicTripod

/-- The third-margin balances at the two chains of unit labels. The reset equations
are the balances at the initial positive and negative labels. Only indices `j < r`
represent labels. -/
def CrossedBalances (r : Nat) (a b : Nat → Int) (c : Int) : Prop :=
  (∀ j, j + 1 < r → a j = 2 * a (j + 1)) ∧
  (∀ j, j + 1 < r → b j = 2 * b (j + 1)) ∧
  2 * a 0 = b (r - 1) + c ∧
  2 * b 0 = a (r - 1) + c

private theorem chainStep (f : Nat → Int) {n d j : Nat}
    (step : ∀ i, i < n → f i = 2 * f (i + 1)) (h : j + d ≤ n) :
    f j = (2 : Int) ^ d * f (j + d) := by
  induction d generalizing j with
  | zero => simp
  | succ d ih =>
    have hIndex : j + 1 + d = j + (d + 1) := by omega
    rw [step j (by omega), ih (j := j + 1) (by omega), hIndex, Int.pow_succ]
    rw [← Int.mul_assoc, Int.mul_comm 2 ((2 : Int) ^ d)]

private theorem powTwoHead (r : Nat) (hr : 1 ≤ r) :
    (2 : Int) ^ r = 2 * (2 : Int) ^ (r - 1) := by
  have hIndex : r = (r - 1) + 1 := by omega
  calc
    (2 : Int) ^ r = (2 : Int) ^ ((r - 1) + 1) := congrArg (fun n => (2 : Int) ^ n) hIndex
    _ = 2 * (2 : Int) ^ (r - 1) := by rw [Int.pow_succ, Int.mul_comm]

/-- The balances determine both chains and the reset from the final positive
coefficient, and every integer choice of that coefficient gives a solution. -/
theorem crossedBalances_iff {r : Nat} (hr : 1 ≤ r) (a b : Nat → Int) (c : Int) :
    CrossedBalances r a b c ↔
      a (r - 1) = b (r - 1) ∧
      (∀ j, j < r → a j = (2 : Int) ^ (r - 1 - j) * a (r - 1)) ∧
      (∀ j, j < r → b j = (2 : Int) ^ (r - 1 - j) * a (r - 1)) ∧
      c = ((2 : Int) ^ r - 1) * a (r - 1) := by
  constructor
  · rintro ⟨stepA, stepB, resetA, resetB⟩
    have chain (f : Nat → Int) (step : ∀ j, j + 1 < r → f j = 2 * f (j + 1))
        (j : Nat) (hj : j < r) : f j = (2 : Int) ^ (r - 1 - j) * f (r - 1) := by
      have h := chainStep f (n := r - 1) (d := r - 1 - j) (j := j)
        (fun i hi => step i (by omega)) (by omega)
      rwa [show j + (r - 1 - j) = r - 1 by omega] at h
    have scaledA : (2 : Int) ^ r * a (r - 1) = b (r - 1) + c := by
      have first := chain a stepA 0 (by omega)
      simp only [Nat.sub_zero] at first
      rw [powTwoHead r hr, Int.mul_assoc, ← first]
      exact resetA
    have scaledB : (2 : Int) ^ r * b (r - 1) = a (r - 1) + c := by
      have first := chain b stepB 0 (by omega)
      simp only [Nat.sub_zero] at first
      rw [powTwoHead r hr, Int.mul_assoc, ← first]
      exact resetB
    have difference : ((2 : Int) ^ r + 1) * (a (r - 1) - b (r - 1)) = 0 := by
      rw [Int.add_mul, Int.mul_sub, Int.one_mul]
      omega
    have powerPositive : (0 : Int) < (2 : Int) ^ r := Int.pow_pos (by decide)
    have agree : a (r - 1) = b (r - 1) := by
      exact Int.sub_eq_zero.mp ((Int.mul_eq_zero.mp difference).resolve_left (by omega))
    refine ⟨agree, chain a stepA, fun j hj => ?_, ?_⟩
    · rw [chain b stepB j hj, ← agree]
    · rw [Int.sub_mul, Int.one_mul]
      omega
  · rintro ⟨agree, chainA, chainB, reset⟩
    have chain (f : Nat → Int)
        (formula : ∀ j, j < r → f j = (2 : Int) ^ (r - 1 - j) * a (r - 1))
        (j : Nat) (hj : j + 1 < r) : f j = 2 * f (j + 1) := by
      rw [formula j (by omega), formula (j + 1) hj]
      have hIndex : r - 1 - j = (r - 1 - (j + 1)) + 1 := by omega
      rw [hIndex, Int.pow_succ, Int.mul_comm _ 2, Int.mul_assoc]
    have initialA : 2 * a 0 = (2 : Int) ^ r * a (r - 1) := by
      rw [chainA 0 (by omega), powTwoHead r hr, Int.mul_assoc, Nat.sub_zero]
    have initialB : 2 * b 0 = (2 : Int) ^ r * a (r - 1) := by
      rw [chainB 0 (by omega), powTwoHead r hr, Int.mul_assoc, Nat.sub_zero]
    refine ⟨chain a chainA, chain b chainB, ?_, ?_⟩
    · rw [initialA, ← agree, reset, Int.sub_mul, Int.one_mul]
      omega
    · rw [initialB, reset, Int.sub_mul, Int.one_mul]
      omega

/-- The all-off-diagonal endpoint has coefficient zero, and the all-diagonal
endpoint has coefficient one at both final labels. -/
def IsEndpoint (r : Nat) (a b : Nat → Int) (c : Int) : Prop :=
  ((∀ j, j < r → a j = 0 ∧ b j = 0) ∧ c = 0) ∨
  ((∀ j, j < r → a j = (2 : Int) ^ (r - 1 - j) ∧ b j = (2 : Int) ^ (r - 1 - j)) ∧
    c = (2 : Int) ^ r - 1)

/-- Bounding the final positive-chain coefficient between zero and one is
sufficient to classify the integral solutions. Both endpoints satisfy the balances. -/
theorem crossedEndpoints_iff {r : Nat} (hr : 1 ≤ r) (a b : Nat → Int) (c : Int) :
    CrossedBalances r a b c ∧ 0 ≤ a (r - 1) ∧ a (r - 1) ≤ 1 ↔
      IsEndpoint r a b c := by
  constructor
  · rintro ⟨balances, nonnegative, atMostOne⟩
    obtain ⟨_, chainA, chainB, reset⟩ := (crossedBalances_iff hr a b c).mp balances
    have choices : a (r - 1) = 0 ∨ a (r - 1) = 1 := by omega
    rcases choices with zero | one
    · exact Or.inl ⟨fun j hj => by simp [chainA j hj, chainB j hj, zero], by simp [reset, zero]⟩
    · exact Or.inr ⟨fun j hj => by simp [chainA j hj, chainB j hj, one], by simp [reset, one]⟩
  · intro endpoint
    have lastInRange : r - 1 < r := by omega
    rcases endpoint with ⟨zero, reset⟩ | ⟨one, reset⟩
    · have last := zero (r - 1) lastInRange
      refine ⟨(crossedBalances_iff hr a b c).mpr ?_, by omega, by omega⟩
      refine ⟨last.1.trans last.2.symm, ?_, ?_, by simp [reset, last.1]⟩
      · intro j hj
        simp [(zero j hj).1, last.1]
      · intro j hj
        simp [(zero j hj).2, last.1]
    · have last : a (r - 1) = 1 ∧ b (r - 1) = 1 := by
        simpa using one (r - 1) lastInRange
      refine ⟨(crossedBalances_iff hr a b c).mpr ?_, by omega, by omega⟩
      refine ⟨last.1.trans last.2.symm, ?_, ?_, by simp [reset, last.1]⟩
      · intro j hj
        simp [(one j hj).1, last.1]
      · intro j hj
        simp [(one j hj).2, last.1]

/-- The actual multiplicity box for the two chains and the reset coefficient. -/
def InMultiplicityBox (r : Nat) (a b : Nat → Int) (c : Int) : Prop :=
  (∀ j, j < r → (0 ≤ a j ∧ a j ≤ (2 : Int) ^ (r - 1 - j)) ∧
                  (0 ≤ b j ∧ b j ≤ (2 : Int) ^ (r - 1 - j))) ∧
  0 ≤ c ∧ c ≤ (2 : Int) ^ r - 1

/-- Exactly the two endpoints solve the unit-label balances in the full box. -/
theorem boxedCrossedBalances_iff {r : Nat} (hr : 1 ≤ r) (a b : Nat → Int) (c : Int) :
    CrossedBalances r a b c ∧ InMultiplicityBox r a b c ↔ IsEndpoint r a b c := by
  constructor
  · rintro ⟨balances, box⟩
    have lastInRange : r - 1 < r := by omega
    have last : 0 ≤ a (r - 1) ∧ a (r - 1) ≤ 1 := by
      simpa using (box.1 (r - 1) lastInRange).1
    exact (crossedEndpoints_iff hr a b c).mp ⟨balances, last⟩
  · intro endpoint
    refine ⟨((crossedEndpoints_iff hr a b c).mpr endpoint).1, ?_⟩
    have resetNonnegative : (0 : Int) ≤ (2 : Int) ^ r - 1 := by
      have positive : (0 : Int) < (2 : Int) ^ r := Int.pow_pos (by decide)
      omega
    rcases endpoint with ⟨zero, reset⟩ | ⟨one, reset⟩
    · refine ⟨?_, by rw [reset]; exact Int.le_refl _, by simpa [reset] using resetNonnegative⟩
      intro j hj
      have powerNonnegative : (0 : Int) ≤ (2 : Int) ^ (r - 1 - j) := Int.pow_nonneg (by decide)
      rw [(zero j hj).1, (zero j hj).2]
      exact ⟨⟨Int.le_refl _, powerNonnegative⟩, ⟨Int.le_refl _, powerNonnegative⟩⟩
    · refine ⟨?_, by simpa [reset] using resetNonnegative, by rw [reset]; exact Int.le_refl _⟩
      intro j hj
      have powerNonnegative : (0 : Int) ≤ (2 : Int) ^ (r - 1 - j) := Int.pow_nonneg (by decide)
      rw [(one j hj).1, (one j hj).2]
      exact ⟨⟨powerNonnegative, Int.le_refl _⟩, ⟨powerNonnegative, Int.le_refl _⟩⟩

#print axioms crossedBalances_iff
#print axioms crossedEndpoints_iff
#print axioms boxedCrossedBalances_iff

end CyclicTripod
