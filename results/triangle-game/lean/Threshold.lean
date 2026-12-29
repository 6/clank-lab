import MakerWins
import StarDone

/-!
# The threshold bias of the triangle game
-/

namespace StarGame

open Filter Topology

/-- **The threshold bias of the Chvátal–Erdős triangle game is `(√2 + o(1)) √n`.** For every `ε > 0` and `n` large,
Breaker wins on `n` vertices with every bias `q ≥ (√2 + ε) √n`, and with no bias `q ≤ (√2 - ε) √n`. The second half is
due to Chvátal and Erdős (1978). -/
theorem threshold {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ q : ℕ,
    ((√2 + ε) * √n ≤ q → BreakerWins n q) ∧ ((q : ℝ) ≤ (√2 - ε) * √n → ¬ BreakerWins n q) :=
  threshold_of (fun _ h => breaker_wins_all h) hε

/-- The threshold bias: the least `q` with which Breaker wins on `n` vertices. By `wins_mono` he wins with every larger
one, too. -/
noncomputable def bias (n : ℕ) : ℕ := sInf {q | BreakerWins n q}

/-- The threshold bias divided by `√n` tends to `√2`. -/
theorem bias_tendsto : Tendsto (fun n : ℕ => (bias n : ℝ) / √n) atTop (𝓝 √2) := by
  rw [Metric.tendsto_atTop]
  intro ε ε0
  obtain ⟨n₀, H⟩ := threshold (half_pos ε0)
  refine ⟨max n₀ (⌈(2 / ε) ^ 2⌉₊ + 1), fun n hn => ?_⟩
  have h1 : (2 / ε) ^ 2 < n := by
    have h2 := Nat.le_ceil ((2 / ε) ^ 2)
    have h3 : ((⌈(2 / ε) ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ n := Nat.cast_le.2 ((le_max_right _ _).trans hn)
    push_cast at h3; linarith
  have big : 2 / ε < √n := Real.lt_sqrt_of_sq_lt h1
  have s0 : 0 < √n := lt_trans (by positivity) big
  have one : 1 < ε / 2 * √n := by
    rw [div_lt_iff₀ ε0] at big; linarith
  have G := H n ((le_max_left _ _).trans hn)
  have mem : ⌈(√2 + ε / 2) * √n⌉₊ ∈ {q | BreakerWins n q} := (G _).1 (Nat.le_ceil _)
  have up : (bias n : ℝ) < (√2 + ε / 2) * √n + 1 :=
    lt_of_le_of_lt (Nat.cast_le.2 (Nat.sInf_le mem)) (Nat.ceil_lt_add_one (by positivity))
  have low : (√2 - ε / 2) * √n < bias n := not_le.1 fun h => (G _).2 h (Nat.sInf_mem ⟨_, mem⟩)
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ s0]; nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ s0]; nlinarith

end StarGame
