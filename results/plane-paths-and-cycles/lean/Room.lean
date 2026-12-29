import Block

namespace TwoAnchors

def remBound (c : ℕ) :=
  c*(c+1)*((2*density+1)*spanSize density (2*c))*((2*density+1)*spanSize density (2*c))

def gridBound (c p : ℕ) :=
  2*density*(c*(c+1)*spanSize density (2*c)*spanSize density (2*p))

def limit (c p : ℕ) := 2^137*c^3*p

theorem span_estimate (c : ℕ) (hc : 0 < c) : spanSize density (2*c) ≤ 20*density*c := by
  unfold spanSize density
  omega

theorem cover_bound (c p : ℕ) (hc : 0 < c) (hp : c ≤ p) :
    4096*remBound c ≤ limit c p := by
  have h : (2*density+1)*spanSize density (2*c) ≤ (3*density)*(20*density*c) :=
    Nat.mul_le_mul (by unfold density; omega) (span_estimate c hc)
  unfold remBound limit
  calc
    _ ≤ 4096*(c*(2*c)*((3*density)*(20*density*c))*((3*density)*(20*density*c))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) h) h)
    _ = (4096*7200*density^4)*c^3*c := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) hp

theorem grid_bound (c p : ℕ) (hc : 0 < c) (hp : c ≤ p) :
    gridBound c p ≤ limit c p := by
  unfold gridBound limit
  calc
    _ ≤ 2*density*(c*(2*c)*(20*density*c)*(20*density*p)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (by omega)) (span_estimate c hc)) (span_estimate p (by omega)))
    _ = (1600*density^3)*c^3*p := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

theorem room {c p n : ℕ} (hc : 0 < c) (hp : c ≤ p) (hn : limit c p < n) :
    4096 ≤ n ∧ remBound c + 2 ≤ 3*(2*(n/4096)) ∧ gridBound c p < n := by
  have h := (cover_bound c p hc hp).trans_lt hn
  have pos : 0 < remBound c := by
    unfold remBound spanSize
    have a : 0 < density := by decide
    have b := Nat.mul_pos (Nat.mul_pos (show 0 < 4 by decide) a) (Nat.succ_pos (2*(2*c)))
    have q := Nat.mul_pos (Nat.succ_pos (2*density)) b
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hc (Nat.succ_pos _)) q) q
  exact ⟨by omega, by omega, (grid_bound c p hc hp).trans_lt hn⟩

#print axioms room
end TwoAnchors
