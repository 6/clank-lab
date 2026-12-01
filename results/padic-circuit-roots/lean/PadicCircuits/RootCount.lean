import PadicCircuits.CircuitBound
import Mathlib.Data.Set.Card

/-! Consequences for the full set of eligible roots, including an absolute bound
and the linear estimate when the prime is at least the dimension plus one. -/

namespace LocalFewnomial

variable {p n : ℕ} [Fact p.Prime]

theorem eligible_root_count (hp : Odd p) (hn : 1 ≤ n) (F : CircuitSystem p n) :
    {x | F.eligible x}.Finite ∧
    {x | F.eligible x}.ncard ≤ 256 * (n + 1) * (1 + Nat.log p (2 * n + 2)) := by
  classical
  let B := 256 * (n + 1) * (1 + Nat.log p (2 * n + 2))
  have hf : {x | F.eligible x}.Finite := by
    by_contra hi
    obtain ⟨s, hsub, hcard⟩ := Set.Infinite.exists_subset_card_eq hi (B + 1)
    have h := uniformOddCircuitBound p hp n hn F s (fun _ hx => hsub hx)
    change s.card ≤ B at h
    omega
  refine ⟨hf, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hf]
  exact uniformOddCircuitBound p hp n hn F hf.toFinset (fun _ hx => hf.mem_toFinset.mp hx)

private theorem three_le_of_odd_prime (hp : Odd p) : 3 ≤ p := by
  have h₂ := (Fact.out : p.Prime).two_le
  obtain ⟨a, ha⟩ := hp
  omega

/-- A single dimension-only bound for every odd prime. -/
theorem eligible_root_count_uniform (hp : Odd p) (hn : 1 ≤ n) (F : CircuitSystem p n) :
    {x | F.eligible x}.ncard ≤ 256 * (n + 1) * (1 + Nat.log 3 (2 * n + 2)) := by
  apply (eligible_root_count hp hn F).2.trans
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Nat.log_anti_left (by decide : 1 < 3) (three_le_of_odd_prime hp)) 1)

/-- The known lower bound has linear order in this range of primes. -/
theorem eligible_root_count_large_prime (hp : Odd p) (hn : 1 ≤ n) (F : CircuitSystem p n)
    (hpn : n + 1 ≤ p) : {x | F.eligible x}.ncard ≤ 512 * (n + 1) := by
  have hp₃ := three_le_of_odd_prime hp
  have hsq : 2 * n + 2 < p ^ 2 := by
    have h := Nat.mul_le_mul_left p hp₃
    nlinarith
  have hlog := (Nat.log_lt_iff_lt_pow (b := p) (by omega : 1 < p) (by omega)).2 hsq
  calc
    _ ≤ _ := (eligible_root_count hp hn F).2
    _ ≤ 256 * (n + 1) * 2 := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by omega

end LocalFewnomial
