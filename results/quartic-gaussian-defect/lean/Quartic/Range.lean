import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace QuarticRange

def parameters (n : ℕ) : ℕ := (n + 2).choose 2

def forcedDefect (n k : ℕ) : ℕ := (k - (n + 1)).choose 2

def blockCapacity (n : ℕ) : ℕ := 11 * (n / 8).choose 2

def Admissible (n k : ℕ) : Prop := 0 < k ∧ k * parameters n ≤ (n + 4).choose 4

theorem two_mul_choose_two (t : ℕ) : 2 * t.choose 2 = t * (t - 1) := by
  rw [Nat.choose_two_right]
  have h : 2 ∣ t * (t - 1) := by
    rcases Nat.even_or_odd t with h | h
    · obtain ⟨u, hu⟩ := h
      exact ⟨u * (t - 1), by rw [hu]; ring⟩
    · obtain ⟨u, hu⟩ := h
      exact ⟨t * u, by rw [show t - 1 = 2 * u by omega]; ring⟩
  exact Nat.mul_div_cancel' h

theorem twenty_four_mul_choose_four (n : ℕ) :
    24 * (n + 4).choose 4 = (n + 3) * (n + 4) * ((n + 2) * (n + 1)) := by
  have h := Nat.add_choose_mul_factorial_mul_factorial n 4
  change (n + 4).choose 4 * n.factorial * 24 = (n + 4).factorial at h
  rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ] at h
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos n)
  calc
    _ = (n + 4).choose 4 * n.factorial * 24 := by ac_rfl
    _ = _ := h
    _ = _ := by ring

theorem admissible_iff (n k : ℕ) :
    Admissible n k ↔ 0 < k ∧ 12 * k ≤ (n + 3) * (n + 4) := by
  unfold Admissible
  apply and_congr_right
  intro _
  have hmul :
      24 * (k * parameters n) = 12 * k * ((n + 2) * (n + 1)) := by
    have h := two_mul_choose_two (n + 2)
    change 2 * parameters n = (n + 2) * (n + 1) at h
    rw [← h]
    ring
  constructor
  · intro h
    have scaled := Nat.mul_le_mul_left 24 h
    rw [hmul, twenty_four_mul_choose_four] at scaled
    exact Nat.le_of_mul_le_mul_right scaled (by positivity)
  · intro h
    have scaled := Nat.mul_le_mul_right ((n + 2) * (n + 1)) h
    rw [← hmul, ← twenty_four_mul_choose_four] at scaled
    exact Nat.le_of_mul_le_mul_left scaled (by decide)

theorem parameter_bound_le_block_capacity (n : ℕ) (hn : 944 ≤ n) :
    (n + 3) * (n + 4) ≤ 12 * blockCapacity n := by
  let t := n / 8
  have ht : 118 ≤ t := by dsimp [t]; omega
  have hdiv : n ≤ 8 * t + 7 := by dsimp [t]; omega
  have hleft : n + 3 ≤ 8 * t + 10 := by omega
  have hright : n + 4 ≤ 8 * t + 11 := by omega
  have hchoose := two_mul_choose_two t
  change (n + 3) * (n + 4) ≤ 12 * (11 * t.choose 2)
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le ht
  rw [hs] at hchoose hleft hright ⊢
  rw [show 118 + s - 1 = 117 + s by omega] at hchoose
  have hpoly : (8 * (118 + s) + 10) * (8 * (118 + s) + 11) ≤
      66 * ((118 + s) * (117 + s)) := by nlinarith
  change (n + 3) * (n + 4) ≤ 12 * (11 * (118 + s).choose 2)
  calc
    _ ≤ (8 * (118 + s) + 10) * (8 * (118 + s) + 11) :=
      Nat.mul_le_mul hleft hright
    _ ≤ 66 * ((118 + s) * (117 + s)) := hpoly
    _ = 12 * (11 * (118 + s).choose 2) := by rw [← hchoose]; ring

theorem block_capacity_of_admissible (n k : ℕ) (hn : 944 ≤ n)
    (h : Admissible n k) : k ≤ blockCapacity n := by
  have hle := ((admissible_iff n k).mp h).2.trans (parameter_bound_le_block_capacity n hn)
  exact Nat.le_of_mul_le_mul_left hle (by decide)

theorem components_le_parameters {n k : ℕ} (h : Admissible n k) : k ≤ parameters n := by
  have hfit := ((admissible_iff n k).mp h).2
  have hp := two_mul_choose_two (n + 2)
  change 2 * parameters n = (n + 2) * (n + 1) at hp
  have hs : (n + 3) * (n + 4) ≤ 6 * ((n + 2) * (n + 1)) := by nlinarith
  rw [← hp] at hs
  have hh : 12 * k ≤ 12 * parameters n := by
    exact hfit.trans (by simpa only [← Nat.mul_assoc] using hs)
  exact Nat.le_of_mul_le_mul_left hh (by decide)

theorem first_ray_admissible (n : ℕ) (hn : 8 ≤ n) : Admissible n (n + 3) := by
  apply (admissible_iff _ _).mpr
  refine ⟨by omega, ?_⟩
  rw [Nat.mul_comm 12]
  exact Nat.mul_le_mul_left (n + 3) (by omega)

theorem cutoff_control : Admissible 943 74655 ∧ blockCapacity 943 < 74655 := by
  rw [admissible_iff]
  decide

end QuarticRange
