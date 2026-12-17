import Reduction

/- Finite tree balancing. -/
noncomputable section

namespace LineCase

universe u
variable {X : Type u}

open scoped Classical BigOperators
open Finset

/-- A greedy sign choice for two real numbers, independent of the bound. -/
private theorem balancePair (c b : ℝ) :
    ∃ e : ℝ, |e| = 1 ∧
      ∀ B : ℝ, |c| ≤ B → |b| ≤ B → |c + e * b| ≤ B := by
  by_cases hc : 0 ≤ c <;> by_cases hb : 0 ≤ b
  · refine ⟨-1, by norm_num, ?_⟩
    intro B hcB hbB
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hcB).1, (abs_le.mp hcB).2,
      (abs_le.mp hbB).1, (abs_le.mp hbB).2]
  · refine ⟨1, by norm_num, ?_⟩
    intro B hcB hbB
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hcB).1, (abs_le.mp hcB).2,
      (abs_le.mp hbB).1, (abs_le.mp hbB).2]
  · refine ⟨1, by norm_num, ?_⟩
    intro B hcB hbB
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hcB).1, (abs_le.mp hcB).2,
      (abs_le.mp hbB).1, (abs_le.mp hbB).2]
  · refine ⟨-1, by norm_num, ?_⟩
    intro B hcB hbB
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hcB).1, (abs_le.mp hcB).2,
      (abs_le.mp hbB).1, (abs_le.mp hbB).2]

/-- Greedily append one summand at a time, using the same signs for every bound. -/
private theorem balanceSum (T : Finset X) (b : X → ℝ) (c : ℝ) :
    ∃ s : X → ℝ, (∀ y, |s y| = 1) ∧
      ∀ B : ℝ, |c| ≤ B → (∀ y ∈ T, |b y| ≤ B) →
        |c + ∑ y ∈ T, s y * b y| ≤ B := by
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 1, fun _ => by norm_num, fun B hc _ => by simpa using hc⟩
  | @insert y T hy ih =>
    obtain ⟨s, hs, hbound⟩ := ih
    obtain ⟨e, he, hpair⟩ := balancePair (c + ∑ z ∈ T, s z * b z) (b y)
    let s' : X → ℝ := fun z => if z = y then e else s z
    refine ⟨s', ?_, ?_⟩
    · intro z
      by_cases h : z = y <;> simp [s', h, he, hs]
    · intro B hc hb
      have hsum : ∑ z ∈ T, s' z * b z = ∑ z ∈ T, s z * b z := by
        apply Finset.sum_congr rfl
        intro z hz
        have hne : z ≠ y := fun h => hy (h ▸ hz)
        simp [s', hne]
      rw [Finset.sum_insert hy, hsum]
      have h := hpair B (hbound B hc (fun z hz => hb z (Finset.mem_insert_of_mem hz)))
        (hb y (Finset.mem_insert_self y T))
      simpa [s', add_left_comm, add_comm, add_assoc] using h

/-- Compute provisional weights bottom-up with independent signs on the edges. -/
private theorem provisional (S : ℕ → Finset X) (par : ℕ → X → X)
    (a : ℕ → X → ℝ) (N : ℕ)
    (hp : ∀ i, ∀ x ∈ S (i+1), par i x ∈ S i)
    (hz : ∀ i, N ≤ i → S i = ∅) :
    ∃ d v : ℕ → X → ℝ, (∀ i y, |d i y| = 1) ∧
      (∀ i, ∀ x ∈ S i, v i x = a i x +
        ∑ y ∈ S (i+1), if par i y = x then d i y * v (i+1) y else 0) ∧
      (∀ i, ∀ x ∈ S i, ∀ B : ℝ, 0 ≤ B →
        (∀ j, i ≤ j → ∀ y ∈ S j, |a j y| ≤ B) → |v i x| ≤ B) := by
  induction N generalizing S par a with
  | zero =>
    refine ⟨fun _ _ => 1, fun _ _ => 0, fun _ _ => by norm_num, ?_, ?_⟩
    · intro i x hx
      simp [hz i (Nat.zero_le i)] at hx
    · intro i x hx
      simp [hz i (Nat.zero_le i)] at hx
  | succ N ih =>
    obtain ⟨d, v, hd, hv, hb⟩ :=
      ih (fun i => S (i+1)) (fun i => par (i+1)) (fun i => a (i+1))
        (fun i => hp (i+1)) (fun i hi => hz (i+1) (Nat.succ_le_succ hi))
    have hlocal (x : X) := balanceSum (S 1)
      (fun y => if par 0 y = x then v 0 y else 0) (a 0 x)
    choose s hs hsb using hlocal
    let d' : ℕ → X → ℝ
      | 0, y => s (par 0 y) y
      | i+1, y => d i y
    let v' : ℕ → X → ℝ
      | 0, x => a 0 x + ∑ y ∈ S 1, s x y * (if par 0 y = x then v 0 y else 0)
      | i+1, x => v i x
    refine ⟨d', v', ?_, ?_, ?_⟩
    · intro i y
      cases i with
      | zero => exact hs _ _
      | succ i => exact hd i y
    · intro i x hx
      cases i with
      | zero =>
        change a 0 x + (∑ y ∈ S 1, s x y * (if par 0 y = x then v 0 y else 0)) =
          a 0 x + ∑ y ∈ S 1, if par 0 y = x then s (par 0 y) y * v 0 y else 0
        congr 1
        apply Finset.sum_congr rfl
        intro y hy
        by_cases h : par 0 y = x <;> simp [h]
      | succ i => exact hv i x hx
    · intro i x hx B hB ha
      cases i with
      | zero =>
        apply hsb x B (ha 0 (Nat.zero_le 0) x hx)
        intro y hy
        by_cases h : par 0 y = x
        · simpa [h] using hb 0 y hy B hB
            (fun j _ z hz' => ha (j+1) (Nat.zero_le _) z hz')
        · simpa [h] using hB
      | succ i =>
        exact hb i x hx B hB (fun j hj y hy => ha (j+1) (Nat.succ_le_succ hj) y hy)

/-- Balance every subtree by propagating the provisional edge signs from the roots. -/
theorem balanced (S : ℕ → Finset X) (par : ℕ → X → X) (a : ℕ → X → ℝ)
    (N : ℕ) (hp : ∀ i, ∀ x ∈ S (i+1), par i x ∈ S i) (hz : ∀ i, N ≤ i → S i = ∅) :
    ∃ ε w : ℕ → X → ℝ, (∀ i x, |ε i x| = 1) ∧
      (∀ i, ∀ x ∈ S i, w i x = ε i x * a i x +
        ∑ y ∈ S (i+1), if par i y = x then w (i+1) y else 0) ∧
      (∀ i, ∀ x ∈ S i, ∀ B : ℝ, 0 ≤ B →
        (∀ j, i ≤ j → ∀ y ∈ S j, |a j y| ≤ B) → |w i x| ≤ B) := by
  obtain ⟨d, v, hd, hv, hb⟩ := provisional S par a N hp hz
  let ε : ℕ → X → ℝ := Nat.rec (fun _ => 1) (fun i prev y => prev (par i y) * d i y)
  have hε (i : ℕ) (x : X) : |ε i x| = 1 := by
    induction i generalizing x with
    | zero => norm_num [ε]
    | succ i ih =>
      change |ε i (par i x) * d i x| = 1
      rw [abs_mul, ih, hd, one_mul]
  refine ⟨ε, fun i x => ε i x * v i x, hε, ?_, ?_⟩
  · intro i x hx
    change ε i x * v i x = ε i x * a i x +
      ∑ y ∈ S (i+1), if par i y = x then ε (i+1) y * v (i+1) y else 0
    rw [hv i x hx, mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro y hy
    change ε i x * (if par i y = x then d i y * v (i+1) y else 0) =
      if par i y = x then (ε i (par i y) * d i y) * v (i+1) y else 0
    by_cases h : par i y = x <;> simp [h, mul_assoc]
  · intro i x hx B hB ha
    rw [abs_mul, hε, one_mul]
    exact hb i x hx B hB ha


end LineCase

end
