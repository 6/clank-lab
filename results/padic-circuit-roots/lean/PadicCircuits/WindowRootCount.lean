import PadicCircuits.WindowLift
import PadicCircuits.RootCount
import Mathlib.Data.Set.Card

/-! The window headline for the full set of eligible roots and its corollaries. -/

namespace LocalFewnomial

variable {p n : ℕ} [Fact p.Prime]

/-- The main bound with the window constant: at most `256 (n+1) (1 + chainCount p ⌊log_p(2n+2)⌋ 1)` positive
nonsingular roots. -/
theorem eligible_root_count_window (hp : Odd p) (hn : 1 ≤ n) (F : CircuitSystem p n) :
    {x | F.eligible x}.Finite ∧
    {x | F.eligible x}.ncard ≤
      256 * (n + 1) * (1 + Window.chainCount p (Nat.log p (2 * n + 2)) 1) := by
  classical
  let B := 256 * (n + 1) * (1 + Window.chainCount p (Nat.log p (2 * n + 2)) 1)
  have hf : {x | F.eligible x}.Finite := by
    by_contra hi
    obtain ⟨s, hsub, hcard⟩ := Set.Infinite.exists_subset_card_eq hi (B + 1)
    have h := uniformOddCircuitBound_window p hp n hn F s (fun _ hx => hsub hx)
    change s.card ≤ B at h
    omega
  refine ⟨hf, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hf]
  exact uniformOddCircuitBound_window p hp n hn F hf.toFinset (fun _ hx => hf.mem_toFinset.mp hx)

/-- The window constant bound is never above the logarithmic bound of `eligible_root_count`. -/
theorem window_bound_le_published (p n : ℕ) :
    256 * (n + 1) * (1 + Window.chainCount p (Nat.log p (2 * n + 2)) 1) ≤
      256 * (n + 1) * (1 + Nat.log p (2 * n + 2)) :=
  Nat.mul_le_mul_left _ (Nat.add_le_add_left (Window.chainCount_one_le _ _) 1)

theorem three_le_of_odd_prime' (hp : Odd p) : 3 ≤ p := by
  have h₂ := (Fact.out : p.Prime).two_le
  obtain ⟨a, ha⟩ := hp
  omega

/-- Linear bound when the prime is at least the dimension plus one, from the window headline. -/
theorem eligible_root_count_window_large_prime (hp : Odd p) (hn : 1 ≤ n) (F : CircuitSystem p n)
    (hpn : n + 1 ≤ p) : {x | F.eligible x}.ncard ≤ 512 * (n + 1) := by
  have hp₃ := three_le_of_odd_prime' hp
  have hsq : 2 * n + 2 < p ^ 2 := by
    have h := Nat.mul_le_mul_left p hp₃
    nlinarith
  have hlog2 := (Nat.log_lt_iff_lt_pow (b := p) (by omega : 1 < p) (by omega)).2 hsq
  have hlog : Nat.log p (2 * n + 2) < 1 + p := by omega
  have hC := Window.chainCount_one_le_one (by omega : 0 < p) hlog
  calc
    _ ≤ _ := (eligible_root_count_window hp hn F).2
    _ ≤ 256 * (n + 1) * 2 := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by omega

/-- Linear bound `768 (n+1)` for every odd prime while `⌊log_p(2n+2)⌋ < 85`. -/
theorem eligible_root_count_window_three (hp : Odd p) (hn : 1 ≤ n) (F : CircuitSystem p n)
    (hL : Nat.log p (2 * n + 2) < 85) : {x | F.eligible x}.ncard ≤ 768 * (n + 1) := by
  have hp₃ := three_le_of_odd_prime' hp
  have h81 : 81 ≤ p ^ (1 + p) :=
    calc 81 = 3 ^ 4 := by norm_num
      _ ≤ p ^ 4 := Nat.pow_le_pow_left hp₃ 4
      _ ≤ p ^ (1 + p) := Nat.pow_le_pow_right (by omega) (by omega)
  have hC := Window.chainCount_one_le_two (L := Nat.log p (2 * n + 2)) (by omega : 0 < p)
    (by omega)
  calc
    _ ≤ _ := (eligible_root_count_window hp hn F).2
    _ ≤ 256 * (n + 1) * 3 := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by omega

/-- The same `768 (n+1)` bound for every odd prime and every `n` with `2n + 2 < 3 ^ 85`. -/
theorem eligible_root_count_window_three_uniform (hp : Odd p) (hn : 1 ≤ n)
    (F : CircuitSystem p n) (hsize : 2 * n + 2 < 3 ^ 85) :
    {x | F.eligible x}.ncard ≤ 768 * (n + 1) := by
  apply eligible_root_count_window_three hp hn F
  have h3 := Nat.log_lt_of_lt_pow (b := 3) (by omega) hsize
  exact (Nat.log_anti_left (by decide : 1 < 3) (three_le_of_odd_prime' hp)).trans_lt h3

/-- The tower-log form: if `⌊log_p(2n+2)⌋ < p ↑↑ k` there are at most `256 (n+1) (1+k)`
eligible roots. -/
theorem eligible_root_count_window_tower (hp : Odd p) (hn : 1 ≤ n) (F : CircuitSystem p n)
    (k : ℕ) (hk : Nat.log p (2 * n + 2) < Window.tower p k) :
    {x | F.eligible x}.ncard ≤ 256 * (n + 1) * (1 + k) :=
  (eligible_root_count_window hp hn F).2.trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Window.chainCount_one_le_of_lt_tower
      (three_le_of_odd_prime' hp |>.trans_lt' (by norm_num)) hk) 1))

end LocalFewnomial
