/-!
# Machine-checked arithmetic inequalities for Griggs's Nesting Conjecture

Zero external dependencies (pure Lean 4 core). Every theorem below is proved
without `sorry` or custom axioms and verified by `lean GriggsBalancedFlow.lean`.

**Scope:** This file machine-checks ONLY the finite and elementary arithmetic
inequalities (Hall-condition bounds, submodularity gaps, pigeonhole bounds,
quadratic discriminants, and Menger bounds) cited in
the accompanying paper (`paper/paper.pdf`). It does NOT formalize
posets, normalized matching, network flows, matroid partitioning, alternating-path
switching, or nested chain decompositions.
-/

namespace GriggsBalancedFlow

/-! ## Theorem 1: Balanced Integral-Flow Hall Condition -/

/-- Exact equivalence between `t * (r0 - t) < r1` and `t * (r0 - t - 1) < k * r0`
    when `r1 = k * r0 + t` and `t < r0`. -/
theorem thm1_cond_equiv (r0 k t : Nat) (ht : t < r0) :
    t * (r0 - t) < k * r0 + t ↔ t * (r0 - t - 1) < k * r0 := by
  have h1 : t * (r0 - t - 1) + t = t * (r0 - t) := by
    have hsub : (r0 - t - 1) + 1 = r0 - t := by omega
    calc t * (r0 - t - 1) + t = t * (r0 - t - 1) + t * 1 := by rw [Nat.mul_one]
      _ = t * ((r0 - t - 1) + 1) := (Nat.mul_add t (r0 - t - 1) 1).symm
      _ = t * (r0 - t) := by rw [hsub]
  omega

/-- Theorem 1 (Core Hall Inequality):
    For `r0 >= 1`, `r1 = k * r0 + t` with `0 <= t < r0`, if `t * (r0 - t) < r1`,
    then for every `1 <= s`:
      `r0 * (k * (s - 1) + min (s - 1) t) < r1 * s`.
    Dividing by `r0` yields `k * (s - 1) + min (s - 1) t < ceil(r1 * s / r0)`. -/
theorem thm1_hall_ineq (r0 k t s : Nat) (ht : t < r0) (hs1 : 1 ≤ s)
    (hcond : t * (r0 - t) < k * r0 + t) :
    r0 * (k * (s - 1) + min (s - 1) t) < (k * r0 + t) * s := by
  have hbase : r0 * (k * (s - 1)) + r0 * min (s - 1) t = r0 * (k * (s - 1) + min (s - 1) t) := by
    rw [Nat.mul_add]
  have hrhs : (k * r0 + t) * s = r0 * (k * (s - 1)) + k * r0 + t * s := by
    have hs_eq : s = (s - 1) + 1 := by omega
    calc (k * r0 + t) * s
        = k * r0 * s + t * s := Nat.add_mul (k * r0) t s
      _ = k * r0 * ((s - 1) + 1) + t * s := by rw [← hs_eq]
      _ = k * r0 * (s - 1) + k * r0 * 1 + t * s := by rw [Nat.mul_add]
      _ = r0 * (k * (s - 1)) + k * r0 + t * s := by
            rw [Nat.mul_one, Nat.mul_comm k r0, Nat.mul_assoc]
  suffices h : r0 * min (s - 1) t < k * r0 + t * s by omega
  by_cases hst : s - 1 ≤ t
  · rw [Nat.min_eq_left hst]
    have hmul : (r0 - t) * (s - 1) ≤ (r0 - t) * t := Nat.mul_le_mul_left (r0 - t) hst
    have hcomm : (r0 - t) * t = t * (r0 - t) := Nat.mul_comm (r0 - t) t
    have hexpand : r0 * (s - 1) = (r0 - t) * (s - 1) + t * (s - 1) := by
      have : r0 = (r0 - t) + t := by omega
      conv => lhs; rw [this]
      rw [Nat.add_mul]
    have hts : t * (s - 1) + t = t * s := by
      have : s = (s - 1) + 1 := by omega
      conv => rhs; rw [this]
      rw [Nat.mul_add, Nat.mul_one]
    omega
  · have hst' : t ≤ s - 1 := by omega
    rw [Nat.min_eq_right hst']
    have hsge : t + 1 ≤ s := by omega
    have hts : t * (t + 1) ≤ t * s := Nat.mul_le_mul_left t hsge
    have hts_exp : t * (t + 1) = t * t + t := by rw [Nat.mul_add, Nat.mul_one]
    have hlhs : r0 * t = t * (r0 - t) + t * t := by
      have : r0 = (r0 - t) + t := by omega
      conv => lhs; rw [this]
      rw [Nat.add_mul, Nat.mul_comm (r0 - t) t]
    omega

/-- Corollary 1a: Theorem 1 holds for ALL `1 <= r0 <= 5` and ALL `r1 > r0`. -/
theorem thm1_all_r0_le_5 (r0 r1 : Nat) (hr0_lo : 1 ≤ r0) (hr0_hi : r0 ≤ 5) (hr1 : r0 < r1) :
    (r1 % r0) * (r0 - r1 % r0) < r1 := by
  have hmod : r1 % r0 < r0 := Nat.mod_lt r1 (by omega)
  have h1 : r0 = 1 ∨ r0 = 2 ∨ r0 = 3 ∨ r0 = 4 ∨ r0 = 5 := by omega
  rcases h1 with rfl | rfl | rfl | rfl | rfl
  · have : r1 % 1 = 0 := by omega
    rw [this]; omega
  · have : r1 % 2 = 0 ∨ r1 % 2 = 1 := by omega
    rcases this with h | h <;> (rw [h]; omega)
  · have : r1 % 3 = 0 ∨ r1 % 3 = 1 ∨ r1 % 3 = 2 := by omega
    rcases this with h | h | h <;> (rw [h]; omega)
  · have : r1 % 4 = 0 ∨ r1 % 4 = 1 ∨ r1 % 4 = 2 ∨ r1 % 4 = 3 := by omega
    rcases this with h | h | h | h <;> (rw [h]; omega)
  · have : r1 % 5 = 0 ∨ r1 % 5 = 1 ∨ r1 % 5 = 2 ∨ r1 % 5 = 3 ∨ r1 % 5 = 4 := by omega
    rcases this with h | h | h | h | h <;> (rw [h]; omega)

/-- Elementary AM-GM in `Nat`: for `t <= r0`, `4 * (t * (r0 - t)) <= r0 * r0`. -/
theorem nat_four_mul_le_sq (r0 t : Nat) (ht : t ≤ r0) :
    4 * (t * (r0 - t)) ≤ r0 * r0 := by
  have hsq : ∀ a b : Nat, 4 * (a * b) ≤ (a + b) * (a + b) := by
    intro a b
    have hcore : ∀ x d : Nat, 4 * (x * (x + d)) ≤ ((x + x) + d) * ((x + x) + d) := by
      intro x d
      have h1 : x * (x + d) = x * x + x * d := Nat.mul_add x x d
      have h2 : (x + x) * d = x * d + x * d := Nat.add_mul x x d
      have h3 : d * (x + x) = x * d + x * d := by rw [Nat.mul_comm, h2]
      have h4 : (x + x) * (x + x) = x * x + x * x + (x * x + x * x) := by
        rw [Nat.add_mul, Nat.mul_add]
      have h5 : ((x + x) + d) * ((x + x) + d) = (x + x) * (x + x) + (x + x) * d + (d * (x + x) + d * d) := by
        calc ((x + x) + d) * ((x + x) + d)
            = (x + x) * ((x + x) + d) + d * ((x + x) + d) := Nat.add_mul _ _ _
          _ = ((x + x) * (x + x) + (x + x) * d) + (d * (x + x) + d * d) := by
                rw [Nat.mul_add (x + x), Nat.mul_add d]
      omega
    by_cases h : a ≤ b
    · have hb : a + b = (a + a) + (b - a) := by omega
      have hba : a + (b - a) = b := by omega
      have := hcore a (b - a)
      rw [hba, ← hb] at this
      exact this
    · have hb : a + b = (b + b) + (a - b) := by omega
      have hab : b + (a - b) = a := by omega
      have := hcore b (a - b)
      rw [hab, ← hb, Nat.mul_comm b a] at this
      exact this
  have := hsq t (r0 - t)
  have hsum : t + (r0 - t) = r0 := by omega
  rw [hsum] at this
  exact this

/-- Corollary 1b: Theorem 1 holds whenever `4 * r1 > r0 * r0` (i.e. `r1 > r0^2 / 4`). -/
theorem thm1_quadratic_threshold (r0 r1 : Nat) (hr0 : 1 ≤ r0) (hquad : r0 * r0 < 4 * r1) :
    (r1 % r0) * (r0 - r1 % r0) < r1 := by
  have ht : r1 % r0 ≤ r0 := Nat.le_of_lt (Nat.mod_lt r1 (by omega))
  have hamgm := nat_four_mul_le_sq r0 (r1 % r0) ht
  omega

/-- Corollary 1c: Theorem 1 strictly subsumes Chang–Li (arXiv:1709.01768v1) Theorem 2.6 (`t <= k`)
    AND proves its symmetric upper strip (`r0 - 1 - k <= t < r0`). -/
theorem thm1_subsumes_changli_and_mirror (r0 k t : Nat) (hk : 1 ≤ k) (ht : t < r0)
    (hstrip : t ≤ k ∨ r0 ≤ t + k + 1) :
    t * (r0 - t) < k * r0 + t := by
  rcases hstrip with hlo | hhi
  · have h1 : t * (r0 - t - 1) ≤ k * (r0 - t - 1) := Nat.mul_le_mul_right _ hlo
    have h2 : k * (r0 - t - 1) < k * r0 := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    exact (thm1_cond_equiv r0 k t ht).2 (by omega)
  · have h1 : r0 - t - 1 ≤ k := by omega
    have h2 : t * (r0 - t - 1) ≤ t * k := Nat.mul_le_mul_left t h1
    have h3 : t * k < r0 * k := Nat.mul_lt_mul_of_pos_right ht (by omega)
    have h4 : r0 * k = k * r0 := Nat.mul_comm r0 k
    exact (thm1_cond_equiv r0 k t ht).2 (by omega)

/-! ## Theorem 2: Exact Strip `r1 = k * r0 + (k + 1)` with `(k+1)(k+2) <= r0 < (k+1)(k+3)` -/

/-- Theorem 2a: For `r1 = k * r0 + (k + 1)` and `(k + 1) * (k + 2) <= r0 < (k + 1) * (k + 3)`,
    the ONLY subset size `1 <= s` where a balanced flow can tie Hall's condition is `s = k + 2`. -/
theorem thm2_unique_tie_size (r0 k s : Nat) (hk : 1 ≤ k)
    (hlo : (k + 1) * (k + 2) ≤ r0) (hhi : r0 < (k + 1) * (k + 3))
    (hs1 : 1 ≤ s) (hne : s ≠ k + 2) :
    r0 * (k * (s - 1) + min (s - 1) (k + 1)) < (k * r0 + (k + 1)) * s := by
  have hr0_ge : k + 2 ≤ r0 := by
    have : 2 * (k + 2) ≤ (k + 1) * (k + 2) := Nat.mul_le_mul_right (k + 2) (by omega)
    omega
  have hrhs : (k * r0 + (k + 1)) * s = r0 * (k * (s - 1)) + k * r0 + (k + 1) * s := by
    have hs_eq : s = (s - 1) + 1 := by omega
    calc (k * r0 + (k + 1)) * s
        = k * r0 * s + (k + 1) * s := Nat.add_mul _ _ _
      _ = k * r0 * ((s - 1) + 1) + (k + 1) * s := by rw [← hs_eq]
      _ = k * r0 * (s - 1) + k * r0 * 1 + (k + 1) * s := by rw [Nat.mul_add]
      _ = r0 * (k * (s - 1)) + k * r0 + (k + 1) * s := by
            rw [Nat.mul_one, Nat.mul_comm k r0, Nat.mul_assoc]
  rw [Nat.mul_add]
  suffices h : r0 * min (s - 1) (k + 1) < k * r0 + (k + 1) * s by omega
  by_cases hlt : s < k + 2
  · have hsm : s - 1 ≤ k + 1 := by omega
    rw [Nat.min_eq_left hsm]
    have hsk : s - 1 ≤ k := by omega
    have h1 : r0 * (s - 1) ≤ r0 * k := Nat.mul_le_mul_left r0 hsk
    have h2 : r0 * k = k * r0 := Nat.mul_comm r0 k
    have h3 : 0 < (k + 1) * s := Nat.mul_pos (by omega) (by omega)
    omega
  · have hsge : k + 3 ≤ s := by omega
    have hsm : k + 1 ≤ s - 1 := by omega
    rw [Nat.min_eq_right hsm]
    have h1 : (k + 1) * (k + 3) ≤ (k + 1) * s := Nat.mul_le_mul_left (k + 1) hsge
    have h2 : r0 * (k + 1) = k * r0 + r0 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm r0 k]
    omega

/-- Theorem 2b (Pigeonhole Inequality): For all `k >= 0` and `r0 >= (k + 1) * (k + 2)`,
    the number of disjoint BIG `(k+1)`-bases `r0 / (k + 1)` strictly exceeds the
    maximum number of disjoint violating `(k+2)`-sets `r0 / (k + 2)`. -/
theorem thm2_pigeonhole (r0 k : Nat) (hlo : (k + 1) * (k + 2) ≤ r0) :
    r0 / (k + 2) < r0 / (k + 1) := by
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega)]
  have hq : (r0 / (k + 2)) * (k + 2) ≤ r0 := Nat.div_mul_le_self r0 (k + 2)
  have hq_ge : k + 1 ≤ r0 / (k + 2) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    exact hlo
  have hexp : (r0 / (k + 2) + 1) * (k + 1) = (r0 / (k + 2)) * (k + 1) + (k + 1) := by
    rw [Nat.add_mul, Nat.one_mul]
  have hexp2 : (r0 / (k + 2)) * (k + 2) = (r0 / (k + 2)) * (k + 1) + (r0 / (k + 2)) := by
    have : k + 2 = (k + 1) + 1 := by omega
    conv => lhs; rw [this]
    rw [Nat.mul_add, Nat.mul_one]
  omega

/-- Theorem 2c (Submodularity Obstruction): If `1 <= a < k + 2` and `b = 2 * (k + 2) - a`
    (so `b >= k + 3`), then for `(k + 1) * (k + 2) <= r0 < (k + 1) * (k + 3)`,
    NMP gives `ceil(r1 * a / r0) + ceil(r1 * b / r0) >= 2 * (k * (k + 2) + 1) + 1`. -/
theorem thm2_submodularity_gap (r0 k a : Nat) (hk : 1 ≤ k)
    (hlo : (k + 1) * (k + 2) ≤ r0) (hhi : r0 < (k + 1) * (k + 3))
    (ha1 : 1 ≤ a) (ha2 : a < k + 2) :
    let r1 := k * r0 + (k + 1)
    let b := 2 * (k + 2) - a
    let cA := (r1 * a + r0 - 1) / r0
    let cB := (r1 * b + r0 - 1) / r0
    2 * (k * (k + 2) + 1) < cA + cB := by
  intro r1 b cA cB
  have hr0_pos : 0 < r0 := by
    have : 0 < (k + 1) * (k + 2) := Nat.mul_pos (by omega) (by omega)
    omega
  have hcA : k * a + 1 ≤ cA := by
    dsimp [cA]
    rw [Nat.le_div_iff_mul_le hr0_pos]
    have h1 : (k * a + 1) * r0 = k * r0 * a + r0 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm a r0, ← Nat.mul_assoc]
    have h2 : r1 * a = k * r0 * a + (k + 1) * a := Nat.add_mul (k * r0) (k + 1) a
    have h3 : 1 ≤ (k + 1) * a := Nat.mul_pos (by omega) (by omega)
    omega
  have hb_ge : k + 3 ≤ b := by omega
  have hcB : k * b + 2 ≤ cB := by
    dsimp [cB]
    rw [Nat.le_div_iff_mul_le hr0_pos]
    have h1 : (k * b + 2) * r0 = k * r0 * b + 2 * r0 := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm b r0, ← Nat.mul_assoc]
    have h2 : r1 * b = k * r0 * b + (k + 1) * b := Nat.add_mul (k * r0) (k + 1) b
    have h3 : (k + 1) * (k + 3) ≤ (k + 1) * b := Nat.mul_le_mul_left (k + 1) hb_ge
    omega
  have hab : k * a + k * b = 2 * (k * (k + 2)) := by
    rw [← Nat.mul_add]
    have : a + b = 2 * (k + 2) := by omega
    rw [this, Nat.mul_left_comm]
  omega

/-- Theorem 2d (Size-(k+2) block branch, `s <= k`):
    When one block has size `k+2`, `k-1` blocks have size `k+1`, and the rest have size `k`,
    any `s-1` blocks (for `1 <= s <= k`) have total size at most `k*(s-1) + s`, which is
    strictly less than `ceil(r1 * s / r0)` since `r0 * (k*(s-1) + s) < (k*r0 + k + 1) * s`. -/
theorem thm2_size_k_plus_2_s_le_k (r0 k s : Nat) (hk : 1 ≤ k)
    (hs1 : 1 ≤ s) (hsk : s ≤ k) :
    r0 * (k * (s - 1) + s) < (k * r0 + (k + 1)) * s := by
  have h1 : k * (s - 1) + s = k * s - (k - s) := by
    have : k * (s - 1) + k = k * s := by
      have hs : s = (s - 1) + 1 := by omega
      conv => rhs; rw [hs]
      rw [Nat.mul_add, Nat.mul_one]
    omega
  have h2 : k * (s - 1) + s ≤ k * s := by omega
  have h3 : r0 * (k * (s - 1) + s) ≤ r0 * (k * s) := Nat.mul_le_mul_left r0 h2
  have h4 : (k * r0 + (k + 1)) * s = r0 * (k * s) + (k + 1) * s := by
    rw [Nat.add_mul, Nat.mul_comm k r0, Nat.mul_assoc]
  have h5 : 0 < (k + 1) * s := Nat.mul_pos (by omega) (by omega)
  omega

/-- Theorem 2e (Size-(k+2) block branch, `s = k + 1`, intersection `1 <= a <= k`):
    If `|S| = k + 1`, `|S1| = k + 2`, and `a = |S ∩ S1|` satisfies `1 <= a <= k`,
    then `b = |S ∪ S1| = 2*k + 3 - a >= k + 3`, and for `(k+1)*(k+2) <= r0 < (k+1)*(k+3)`:
      `ceil(r1 * a / r0) + ceil(r1 * b / r0) >= 2*k^2 + 3*k + 3 > 2*k^2 + 3*k + 2`. -/
theorem thm2_s_eq_k_plus_1_submod_a_pos (r0 k a : Nat) (hk : 1 ≤ k)
    (hlo : (k + 1) * (k + 2) ≤ r0) (hhi : r0 < (k + 1) * (k + 3))
    (ha1 : 1 ≤ a) (ha2 : a ≤ k) :
    let r1 := k * r0 + (k + 1)
    let b := 2 * k + 3 - a
    let cA := (r1 * a + r0 - 1) / r0
    let cB := (r1 * b + r0 - 1) / r0
    (k * (k + 1) + 1) + (k * (k + 2) + 1) < cA + cB := by
  intro r1 b cA cB
  have hr0_pos : 0 < r0 := by
    have : 0 < (k + 1) * (k + 2) := Nat.mul_pos (by omega) (by omega)
    omega
  have hcA : k * a + 1 ≤ cA := by
    dsimp [cA]
    rw [Nat.le_div_iff_mul_le hr0_pos]
    have h1 : (k * a + 1) * r0 = k * r0 * a + r0 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm a r0, ← Nat.mul_assoc]
    have h2 : r1 * a = k * r0 * a + (k + 1) * a := Nat.add_mul (k * r0) (k + 1) a
    have h3 : 1 ≤ (k + 1) * a := Nat.mul_pos (by omega) (by omega)
    omega
  have hb_ge : k + 3 ≤ b := by omega
  have hcB : k * b + 2 ≤ cB := by
    dsimp [cB]
    rw [Nat.le_div_iff_mul_le hr0_pos]
    have h1 : (k * b + 2) * r0 = k * r0 * b + 2 * r0 := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm b r0, ← Nat.mul_assoc]
    have h2 : r1 * b = k * r0 * b + (k + 1) * b := Nat.add_mul (k * r0) (k + 1) b
    have h3 : (k + 1) * (k + 3) ≤ (k + 1) * b := Nat.mul_le_mul_left (k + 1) hb_ge
    omega
  have hab : k * a + k * b = k * (k + 1) + k * (k + 2) := by
    rw [← Nat.mul_add, ← Nat.mul_add]
    have : a + b = (k + 1) + (k + 2) := by omega
    rw [this]
  omega

/-- Theorem 2f (Size-(k+2) block branch, `s = k + 1`, disjoint `a = 0`):
    If `|S ∪ S1| = 2*k + 3`, then NMP gives `ceil(r1 * (2*k + 3) / r0) >= k*(2*k + 3) + 2`,
    which strictly exceeds `|U1 ∪ {u_m}| = (k + 1)^2 + 1 = k^2 + 2*k + 2`. -/
theorem thm2_s_eq_k_plus_1_submod_a_zero (r0 k : Nat) (hk : 1 ≤ k)
    (hlo : (k + 1) * (k + 2) ≤ r0) (hhi : r0 < (k + 1) * (k + 3)) :
    let r1 := k * r0 + (k + 1)
    let cU := (r1 * (2 * k + 3) + r0 - 1) / r0
    (k + 1) * (k + 1) + 1 < cU := by
  intro r1 cU
  have hr0_pos : 0 < r0 := by
    have : 0 < (k + 1) * (k + 2) := Nat.mul_pos (by omega) (by omega)
    omega
  have hcU : k * (2 * k + 3) + 2 ≤ cU := by
    dsimp [cU]
    rw [Nat.le_div_iff_mul_le hr0_pos]
    have h1 : (k * (2 * k + 3) + 2) * r0 = k * r0 * (2 * k + 3) + 2 * r0 := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 * k + 3) r0, ← Nat.mul_assoc]
    have h2 : r1 * (2 * k + 3) = k * r0 * (2 * k + 3) + (k + 1) * (2 * k + 3) :=
      Nat.add_mul (k * r0) (k + 1) (2 * k + 3)
    have h3 : (k + 1) * (k + 3) ≤ (k + 1) * (2 * k + 3) :=
      Nat.mul_le_mul_left (k + 1) (by omega)
    omega
  have hsq : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
  have hlin : k * (2 * k + 3) = 2 * (k * k) + 3 * k := by
    rw [Nat.mul_add, Nat.mul_left_comm]; omega
  have hkk : 1 ≤ k * k := Nat.mul_pos hk hk
  omega

/-- Theorem 3a: For `(6, 9, r2, 6)`, `s = 4` is the unique tie size for balanced flows. -/
theorem thm3_69_unique_tie (s : Nat) (hs1 : 1 ≤ s) (hs2 : s ≤ 6) (hne : s ≠ 4) :
    6 * ((s - 1) + min (s - 1) 3) < 9 * s := by
  omega

/-- Corollary (All `r0 <= 6`): Every `(r0, r1)` with `1 <= r0 <= 6` and `r0 < r1` is covered
    by Theorem 1 (`t * (r0 - t) < r1`), Theorem 2 (`(6, 8)`), or Theorem 3 (`(6, 9)`). -/
theorem all_r0_le_6_covered (r0 r1 : Nat) (hr0_lo : 1 ≤ r0) (hr0_hi : r0 ≤ 6) (hr1 : r0 < r1) :
    (r1 % r0) * (r0 - r1 % r0) < r1 ∨ (r0 = 6 ∧ r1 = 8) ∨ (r0 = 6 ∧ r1 = 9) := by
  by_cases h5 : r0 ≤ 5
  · exact Or.inl (thm1_all_r0_le_5 r0 r1 hr0_lo h5 hr1)
  · have hr0_eq : r0 = 6 := by omega
    subst hr0_eq
    by_cases h8 : r1 = 8
    · exact Or.inr (Or.inl ⟨rfl, h8⟩)
    · by_cases h9 : r1 = 9
      · exact Or.inr (Or.inr ⟨rfl, h9⟩)
      · left
        have : r1 % 6 = 0 ∨ r1 % 6 = 1 ∨ r1 % 6 = 2 ∨ r1 % 6 = 3 ∨ r1 % 6 = 4 ∨ r1 % 6 = 5 := by omega
        rcases this with h | h | h | h | h | h <;> (rw [h]; omega)

/-- Elementary quadratic positivity in `Nat`: for `1 <= a <= 7` and any `s : Nat`,
    `a * s < s * s + 2 * a` (equivalently `4*(s^2 - a*s + 2*a) = (2*s - a)^2 + a*(8 - a) > 0`). -/
theorem quad_pos_le_7 (a s : Nat) (ha1 : 1 ≤ a) (ha7 : a ≤ 7) :
    a * s < s * s + 2 * a := by
  by_cases hs : s ≤ 7
  · have : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hlt : a * s < s * s := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega

/-- Unpadded Rank-3 Hall Inequality, Subcase 1 (`r0 = a < b = r3 < r1`, `1 <= a <= 7`):
    Writing `r1 = k * b + t` (`k >= 1`, `t < b`), for every `1 <= s <= a`:
      `a * (k * (s - 1) + min (s - 1) t) < (k * b + t) * s`. -/
theorem unpadded_hall_r0_smaller (a b k t s : Nat)
    (ha1 : 1 ≤ a) (ha7 : a ≤ 7) (hab : a + 1 ≤ b) (hk : 1 ≤ k)
    (hs1 : 1 ≤ s) (hsa : s ≤ a) :
    a * (k * (s - 1) + min (s - 1) t) < (k * b + t) * s := by
  have hquad := quad_pos_le_7 a s ha1 ha7
  have hkb : k * a * (s - 1) + (a + s) ≤ k * b * s := by
    have h1 : k * (a + 1) ≤ k * b := Nat.mul_le_mul_left k hab
    have h2 : k * (a + 1) * s ≤ k * b * s := Nat.mul_le_mul_right s h1
    have h3 : k * (a + 1) * s = k * a * s + k * s := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
    have h4 : k * a * s = k * a * (s - 1) + k * a := by
      have hs : s = (s - 1) + 1 := by omega
      conv => lhs; rw [hs]
      rw [Nat.mul_add, Nat.mul_one]
    have h5 : a ≤ k * a := Nat.le_mul_of_pos_left a hk
    have h6 : s ≤ k * s := Nat.le_mul_of_pos_left s hk
    omega
  have hlhs : a * (k * (s - 1) + min (s - 1) t) = k * a * (s - 1) + a * min (s - 1) t := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm a k]
  have hrhs : (k * b + t) * s = k * b * s + t * s := Nat.add_mul (k * b) t s
  rw [hlhs, hrhs]
  by_cases hst : s - 1 ≤ t
  · rw [Nat.min_eq_left hst]
    have h1 : (s - 1) * s ≤ t * s := Nat.mul_le_mul_right s hst
    have h2 : (s - 1) * s + s = s * s := by
      calc (s - 1) * s + s = (s - 1) * s + 1 * s := by rw [Nat.one_mul]
        _ = ((s - 1) + 1) * s := (Nat.add_mul (s - 1) 1 s).symm
        _ = s * s := by
          have : (s - 1) + 1 = s := by omega
          rw [this]
    have h3 : a * (s - 1) + a = a * s := by
      have hs : s = (s - 1) + 1 := by omega
      conv => rhs; rw [hs]
      rw [Nat.mul_add, Nat.mul_one]
    omega
  · have hst' : t ≤ s - 1 := by omega
    rw [Nat.min_eq_right hst']
    have h1 : (a - s) * t ≤ (a - s) * (s - 1) := Nat.mul_le_mul_left (a - s) hst'
    have h2 : (a - s) * t + t * s = a * t := by
      have ha : a = (a - s) + s := by omega
      conv => rhs; rw [ha]
      rw [Nat.add_mul, Nat.mul_comm s t]
    have h3 : (a - s) * (s - 1) + s * (s - 1) = a * (s - 1) := by
      have ha : a = (a - s) + s := by omega
      conv => rhs; rw [ha]
      rw [Nat.add_mul]
    have h4 : s * (s - 1) + s = s * s := by
      calc s * (s - 1) + s = s * (s - 1) + s * 1 := by rw [Nat.mul_one]
        _ = s * ((s - 1) + 1) := (Nat.mul_add s (s - 1) 1).symm
        _ = s * s := by
          have : (s - 1) + 1 = s := by omega
          rw [this]
    have h5 : a * (s - 1) + a = a * s := by
      have hs : s = (s - 1) + 1 := by omega
      conv => rhs; rw [hs]
      rw [Nat.mul_add, Nat.mul_one]
    omega

/-- Unpadded Rank-3 Hall Inequality, Subcase 2 (`r3 = a < b = r0 < r1`, `1 <= a <= 7`):
    Writing `r1 = k * a + t` (`k >= 1`, `t < a`), for every `1 <= j <= a`:
      `(k * a + t) * (j - 1) < b * (k * j + (j + t - a))` (when `j + t >= a`) and
      `(k * a + t) * (j - 1) < b * (k * j)` (when `j + t <= a`). -/
theorem unpadded_hall_r3_smaller (a b k t j : Nat)
    (ha1 : 1 ≤ a) (ha7 : a ≤ 7) (hab : a + 1 ≤ b) (hk : 1 ≤ k)
    (hj1 : 1 ≤ j) (hja : j ≤ a) :
    (k * a + t) * (j - 1) < b * (k * j + (j + t - a)) := by
  have hquad := quad_pos_le_7 a j ha1 ha7
  have hkb : k * a * (j - 1) + (a + j) ≤ b * (k * j) := by
    have h1 : (a + 1) * (k * j) ≤ b * (k * j) := Nat.mul_le_mul_right (k * j) hab
    have h2 : (a + 1) * (k * j) = k * a * j + k * j := by
      rw [Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc, Nat.mul_comm a k]
    have h3 : k * a * j = k * a * (j - 1) + k * a := by
      have hj : j = (j - 1) + 1 := by omega
      conv => lhs; rw [hj]
      rw [Nat.mul_add, Nat.mul_one]
    have h4 : a ≤ k * a := Nat.le_mul_of_pos_left a hk
    have h5 : j ≤ k * j := Nat.le_mul_of_pos_left j hk
    omega
  rw [Nat.add_mul, Nat.mul_add]
  by_cases hjt : j + t ≤ a
  · have hsub : j + t - a = 0 := by omega
    rw [hsub, Nat.mul_zero, Nat.add_zero]
    have h1 : t * (j - 1) ≤ (a - j) * (j - 1) := Nat.mul_le_mul_right (j - 1) (by omega)
    have h2 : (a - j) * (j - 1) + j * (j - 1) = a * (j - 1) := by
      have ha : a = (a - j) + j := by omega
      conv => rhs; rw [ha]
      rw [Nat.add_mul]
    have h3 : j * (j - 1) + j = j * j := by
      calc j * (j - 1) + j = j * (j - 1) + j * 1 := by rw [Nat.mul_one]
        _ = j * ((j - 1) + 1) := (Nat.mul_add j (j - 1) 1).symm
        _ = j * j := by
          have : (j - 1) + 1 = j := by omega
          rw [this]
    have h4 : a * (j - 1) + a = a * j := by
      have hj : j = (j - 1) + 1 := by omega
      conv => rhs; rw [hj]
      rw [Nat.mul_add, Nat.mul_one]
    omega
  · have hjt' : a ≤ j + t := by omega
    have h1 : (a + 1) * (j + t - a) ≤ b * (j + t - a) := Nat.mul_le_mul_right _ hab
    have h2 : (a + 1) * (j + t - a) + (a + 1) * a = (a + 1) * (j + t) := by
      rw [← Nat.mul_add]
      have : (j + t - a) + a = j + t := by omega
      rw [this]
    have h3 : (a + 1) * (j + t) = a * j + j + (a + 1) * t := by
      rw [Nat.mul_add, Nat.add_mul a 1 j, Nat.one_mul]
    have h4 : (a + 1) * a = a * a + a := by rw [Nat.add_mul, Nat.one_mul]
    have h5 : (a + 1) * t = t * (j - 1) + (a + 2 - j) * t := by
      have : a + 1 = (j - 1) + (a + 2 - j) := by omega
      conv => lhs; rw [this]
      rw [Nat.add_mul, Nat.mul_comm (j - 1) t]
    have h6 : (a + 2 - j) * (a - j) ≤ (a + 2 - j) * t :=
      Nat.mul_le_mul_left (a + 2 - j) (by omega)
    have h7 : (a + 2 - j) * (a - j) + j * (a - j) = (a + 2) * (a - j) := by
      rw [← Nat.add_mul]
      have : (a + 2 - j) + j = a + 2 := by omega
      rw [this]
    have h8 : (a + 2) * (a - j) + (a + 2) * j = (a + 2) * a := by
      rw [← Nat.mul_add]
      have : (a - j) + j = a := by omega
      rw [this]
    have h9 : j * (a - j) + j * j = j * a := by
      rw [← Nat.mul_add]
      have : (a - j) + j = a := by omega
      rw [this]
    have h10 : (a + 2) * a = a * a + 2 * a := by rw [Nat.add_mul]
    have h11 : (a + 2) * j = a * j + 2 * j := by rw [Nat.add_mul]
    have h12 : j * a = a * j := Nat.mul_comm j a
    omega

/-! ## Theorem 4: Higher-Rank Balanced Integral-Flow Hall Condition -/

/-- Theorem 4 (Rank 4 and General Rank `h` Hall Inequality):
    For `r0 >= 1`, `r0 < r1 <= r3`, writing `r3 = k3 * r0 + t3` (`0 <= t3 < r0`),
    if `r3 - r1 < k3` and `t3 * (r3 - r1 + (r0 - t3)) < r1`, then for every `1 <= s <= r0`:
      `r0 * (k3 * (s - 1) + min (s - 1) t3) < r1 * s`. -/
theorem thm4_higher_rank_hall (r0 r1 r3 k3 t3 s : Nat)
    (hr0 : 1 ≤ r0) (hr13 : r1 ≤ r3) (hdiv : r3 = k3 * r0 + t3) (ht3 : t3 < r0)
    (hs1 : 1 ≤ s) (hs2 : s ≤ r0)
    (hgap : r3 - r1 < k3) (hcond : t3 * (r3 - r1 + (r0 - t3)) < r1) :
    r0 * (k3 * (s - 1) + min (s - 1) t3) < r1 * s := by
  by_cases hst : s - 1 ≤ t3
  · rw [Nat.min_eq_left hst]
    have h1 : k3 * (s - 1) + (s - 1) = (k3 + 1) * (s - 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [h1, ← Nat.mul_assoc]
    have h2 : r0 * (k3 + 1) = r1 + (r3 - r1 + (r0 - t3)) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm r0 k3]
      omega
    rw [h2, Nat.add_mul]
    have h3 : (r3 - r1 + (r0 - t3)) * (s - 1) ≤ (r3 - r1 + (r0 - t3)) * t3 :=
      Nat.mul_le_mul_left _ hst
    have h4 : (r3 - r1 + (r0 - t3)) * t3 = t3 * (r3 - r1 + (r0 - t3)) := Nat.mul_comm _ _
    have h5 : r1 * (s - 1) + r1 = r1 * s := by
      have : s = (s - 1) + 1 := by omega
      conv => rhs; rw [this]
      rw [Nat.mul_add, Nat.mul_one]
    omega
  · have hst' : t3 ≤ s - 1 := by omega
    rw [Nat.min_eq_right hst']
    have hs_ge : t3 + 1 ≤ s := by omega
    have hend1 : r0 * (k3 * t3 + t3) < r1 * (t3 + 1) := by
      have h1 : k3 * t3 + t3 = (k3 + 1) * t3 := by rw [Nat.add_mul, Nat.one_mul]
      rw [h1, ← Nat.mul_assoc]
      have h2 : r0 * (k3 + 1) = r1 + (r3 - r1 + (r0 - t3)) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm r0 k3]
        omega
      rw [h2, Nat.add_mul, Nat.mul_add r1 t3 1, Nat.mul_one, Nat.mul_comm (r3 - r1 + (r0 - t3)) t3]
      omega
    have hend2 : k3 * (r0 - 1) + t3 < r1 := by
      have h1 : k3 * (r0 - 1) + k3 = k3 * r0 := by
        have : r0 = (r0 - 1) + 1 := by omega
        conv => rhs; rw [this]
        rw [Nat.mul_add, Nat.mul_one]
      omega
    by_cases hsl : r0 * k3 ≤ r1
    · generalize hd : s - (t3 + 1) = d
      have hs_eq : s = (t3 + 1) + d := by omega
      have hs1_eq : s - 1 = t3 + d := by omega
      rw [hs1_eq]
      have hlhs : r0 * (k3 * (t3 + d) + t3) = r0 * (k3 * t3 + t3) + (r0 * k3) * d := by
        rw [Nat.mul_add k3 t3 d, Nat.add_right_comm, Nat.mul_add, ← Nat.mul_assoc]
      have hrhs : r1 * s = r1 * (t3 + 1) + r1 * d := by
        rw [hs_eq, Nat.mul_add]
      have hmd : (r0 * k3) * d ≤ r1 * d := Nat.mul_le_mul_right d hsl
      omega
    · generalize hd : r0 - s = d
      have hr0_eq : r0 = s + d := by omega
      have hr01_eq : r0 - 1 = (s - 1) + d := by omega
      have hlhs : r0 * (k3 * (r0 - 1) + t3) = r0 * (k3 * (s - 1) + t3) + (r0 * k3) * d := by
        rw [hr01_eq, Nat.mul_add k3 (s - 1) d, Nat.add_right_comm, Nat.mul_add, ← Nat.mul_assoc]
      have hrhs : r1 * r0 = r1 * s + r1 * d := by
        rw [hr0_eq, Nat.mul_add]
      have hmd : r1 * d ≤ (r0 * k3) * d := Nat.mul_le_mul_right d (by omega)
      have hend2' : r0 * (k3 * (r0 - 1) + t3) < r1 * r0 := by
        rw [Nat.mul_comm r1 r0]
        exact Nat.mul_lt_mul_of_pos_left hend2 (by omega)
      omega

/-! ## Theorem 5: Eulerian Balanced Orientation Half-Integer Hall Bound -/

/-- Theorem 5 (Generalized Eulerian Balanced Orientation Menger Bound):
    For `r0 < r1`, `t' = min (r1 % r0) (r0 - r1 % r0)` (so `2 * t' <= r0`), and
    `d = r2 - r1`, if `2 * t' * (r0 - 2 * t') + r0 * d < 2 * r1`, then for every `c >= 1`:
      `2 * r0 * (c - 1) + 2 * t' * (r0 - 2 * t') + r0 * d < 2 * r1 * c`.
    Dividing by `2 * r0` gives `(r1 / r0) * c - t'*(r0 - 2*t')/r0 - d/2 > c - 1`. -/
theorem thm5_general_eulerian_menger (r0 r1 tp d c : Nat)
    (hr : r0 < r1) (hc : 1 ≤ c)
    (hcond : 2 * tp * (r0 - 2 * tp) + r0 * d < 2 * r1) :
    2 * r0 * (c - 1) + 2 * tp * (r0 - 2 * tp) + r0 * d < 2 * r1 * c := by
  have h1 : 2 * r0 * (c - 1) ≤ 2 * r1 * (c - 1) :=
    Nat.mul_le_mul_right (c - 1) (by omega)
  have h2 : 2 * r1 * (c - 1) + 2 * r1 = 2 * r1 * c := by
    have : c = (c - 1) + 1 := by omega
    conv => rhs; rw [this]
    rw [Nat.mul_add, Nat.mul_one]
  omega

/-- Theorem 5 (Half-Integer Specialization):
    For `r0 = 2m`, `r1 = (2k+1)m`, and `r <= 2k` (number of excess-+1/2 odd-degree vertices of Q),
    for every `1 <= s`:
      `(2k + 1) * (s - 1) + min (s - 1) r < (2k + 1) * s`. -/
theorem thm5_eulerian_hall (k r s : Nat) (hr : r ≤ 2 * k) (hs1 : 1 ≤ s) :
    (2 * k + 1) * (s - 1) + min (s - 1) r < (2 * k + 1) * s := by
  have h1 : (2 * k + 1) * (s - 1) + (2 * k + 1) = (2 * k + 1) * s := by
    have : s = (s - 1) + 1 := by omega
    conv => rhs; rw [this]
    rw [Nat.mul_add, Nat.mul_one]
  have h2 : min (s - 1) r ≤ r := Nat.min_le_right _ _
  omega

/-! ## Stage B: Coupled F_q Flow Theorem and N_{012} Balanced Star-Partition Bounds -/

/-- Theorem 1 (Capacity Bound `D <= q`):
    For `0 < r0 < r1` and `1 <= q`, `ceil(q * r0 / r1) <= q`. -/
theorem stageB_thm1_D_le_q (r0 r1 q : Nat) (hr : r0 < r1) :
    (q * r0 + r1 - 1) / r1 ≤ q := by
  have hr1 : 0 < r1 := by omega
  rw [Nat.div_le_iff_le_mul_add_pred hr1]
  have h1 : q * r0 ≤ q * r1 := Nat.mul_le_mul_left q (by omega)
  have h2 : r1 * q = q * r1 := Nat.mul_comm r1 q
  omega

/-- Corollary 1.1 (Additive Gap Bound):
    If `0 < r0` and `r1 + r0 - 1 <= r2`, then `floor(r2 / r0) * r0 >= r1`. -/
theorem stageB_thm1_additive_gap (r0 r1 r2 : Nat) (hr0 : 0 < r0) (hgap : r1 + r0 - 1 ≤ r2) :
    r1 ≤ (r2 / r0) * r0 := by
  have hmod : r2 % r0 < r0 := Nat.mod_lt r2 hr0
  have hdiv : r0 * (r2 / r0) + r2 % r0 = r2 := Nat.div_add_mod r2 r0
  have hcomm : (r2 / r0) * r0 = r0 * (r2 / r0) := Nat.mul_comm _ _
  omega

/-- Corollary 2.1 (`k = 1`, `r2 = 2 * r0 - 1`):
    For `2 <= r0`, `1 <= b < r0`, `1 <= a <= r0`, `a + b = r0 + c`, `1 <= c`,
    `(2 * a - 1) + ceil((2 * r0 - 1) * b / r0) - (2 * r0 - 1) > 2 * (c - 1)`. -/
theorem stageB_thm2_k1_delta1 (r0 a b c : Nat) (hr0 : 2 ≤ r0)
    (hb2 : b < r0) (hc : 1 ≤ c) (hab : a + b = r0 + c) :
    2 * (c - 1) + (2 * r0 - 1) < (2 * a - 1) + ((2 * r0 - 1) * b + r0 - 1) / r0 := by
  have hceil : 2 * b ≤ ((2 * r0 - 1) * b + r0 - 1) / r0 := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have h1 : (2 * r0 - 1) * b + b = 2 * r0 * b := by
      have : (2 * r0 - 1) + 1 = 2 * r0 := by omega
      calc (2 * r0 - 1) * b + b = (2 * r0 - 1) * b + 1 * b := by rw [Nat.one_mul]
        _ = ((2 * r0 - 1) + 1) * b := (Nat.add_mul _ _ _).symm
        _ = 2 * r0 * b := by rw [this]
    have h2 : 2 * b * r0 = 2 * r0 * b := by rw [Nat.mul_assoc, Nat.mul_comm b r0, ← Nat.mul_assoc]
    omega
  omega

/-- Corollary 2.1 (`k = 1`, `r2 = 2 * r0 - 2`):
    For `3 <= r0`, `1 <= b < r0`, `1 <= a <= r0`, `a + b = r0 + c`, `1 <= c`,
    `(2 * a - 2) + ceil((2 * r0 - 2) * b / r0) - (2 * r0 - 2) > 2 * (c - 1)`. -/
theorem stageB_thm2_k1_delta2 (r0 a b c : Nat) (hr0 : 3 ≤ r0)
    (hb1 : 1 ≤ b) (hb2 : b < r0) (hc : 1 ≤ c) (hab : a + b = r0 + c) :
    2 * (c - 1) + (2 * r0 - 2) < (2 * a - 2) + ((2 * r0 - 2) * b + r0 - 1) / r0 := by
  have hceil : 2 * b - 1 ≤ ((2 * r0 - 2) * b + r0 - 1) / r0 := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have h1 : (2 * r0 - 2) * b + 2 * b = 2 * r0 * b := by
      have : (2 * r0 - 2) + 2 = 2 * r0 := by omega
      calc (2 * r0 - 2) * b + 2 * b = ((2 * r0 - 2) + 2) * b := (Nat.add_mul _ _ _).symm
        _ = 2 * r0 * b := by rw [this]
    have h2 : (2 * b - 1) * r0 + r0 = 2 * r0 * b := by
      have hb2p : (2 * b - 1) + 1 = 2 * b := by omega
      calc (2 * b - 1) * r0 + r0 = (2 * b - 1) * r0 + 1 * r0 := by rw [Nat.one_mul]
        _ = ((2 * b - 1) + 1) * r0 := (Nat.add_mul _ _ _).symm
        _ = 2 * b * r0 := by rw [hb2p]
        _ = 2 * r0 * b := by rw [Nat.mul_assoc, Nat.mul_comm b r0, ← Nat.mul_assoc]
    omega
  omega

/-- Corollary 2.1 (`k >= 2`, `1 <= delta <= k + 1`):
    For `r2 = (k + 1) * r0 - delta` with `r0 >= delta + 2`,
    `r0 * (2 * (c - 1)) + delta * (r0 - delta) < r2 * c` for all `c >= 1`. -/
theorem stageB_thm2_cor21_k_ge_2 (r0 k delta c : Nat) (hk : 2 ≤ k)
    (hd1 : 1 ≤ delta) (hd2 : delta ≤ k + 1) (hr0 : delta + 2 ≤ r0) (hc : 1 ≤ c) :
    let r2 := (k + 1) * r0 - delta
    r0 * (2 * (c - 1)) + delta * (r0 - delta) < r2 * c := by
  intro r2
  have hr2_ge : 2 * r0 ≤ r2 := by
    have h1 : 3 * r0 ≤ (k + 1) * r0 := Nat.mul_le_mul_right r0 (by omega)
    omega
  have hr2_split : r2 * c = r2 * (c - 1) + r2 := by
    have : c = (c - 1) + 1 := by omega
    conv => lhs; rw [this]
    rw [Nat.mul_add, Nat.mul_one]
  have hslope : r0 * (2 * (c - 1)) ≤ r2 * (c - 1) := by
    have : r0 * (2 * (c - 1)) = (2 * r0) * (c - 1) := by
      rw [← Nat.mul_assoc, Nat.mul_comm r0 2]
    rw [this]
    exact Nat.mul_le_mul_right (c - 1) hr2_ge
  have hbase : delta * (r0 - delta) < r2 := by
    have h1 : delta * (r0 - delta) + delta * delta = delta * r0 := by
      rw [← Nat.mul_add]
      have : r0 - delta + delta = r0 := by omega
      rw [this]
    have h2 : delta * r0 ≤ (k + 1) * r0 := Nat.mul_le_mul_right r0 hd2
    by_cases hdeq : delta = 1
    · subst hdeq
      have : 2 * r0 ≤ (k + 1) * r0 := Nat.mul_le_mul_right r0 (by omega)
      omega
    · have hdd : delta + 1 ≤ delta * delta := by
        have h2d : 2 * delta ≤ delta * delta := Nat.mul_le_mul_right delta (by omega)
        omega
      omega
  omega

/-- Corollary 2.2 (Quadratic Peak Bound):
    If `r2 >= (d + 1) * r0` and `rho * (r0 - rho) < r2`, then for all `c >= 1`,
    `r0 * ((d + 1) * (c - 1)) + rho * (r0 - rho) < r2 * c`. -/
theorem stageB_thm2_cor22_quad (r0 r2 d rho c : Nat)
    (h1 : (d + 1) * r0 ≤ r2) (h2 : rho * (r0 - rho) < r2) (hc : 1 ≤ c) :
    r0 * ((d + 1) * (c - 1)) + rho * (r0 - rho) < r2 * c := by
  have hr2_split : r2 * c = r2 * (c - 1) + r2 := by
    have : c = (c - 1) + 1 := by omega
    conv => lhs; rw [this]
    rw [Nat.mul_add, Nat.mul_one]
  have hslope : r0 * ((d + 1) * (c - 1)) ≤ r2 * (c - 1) := by
    have : r0 * ((d + 1) * (c - 1)) = ((d + 1) * r0) * (c - 1) := by
      rw [← Nat.mul_assoc, Nat.mul_comm r0 (d + 1)]
    rw [this]
    exact Nat.mul_le_mul_right (c - 1) h1
  omega

/-- Corollary 2.3. Check the Escamilla et al. test (Chang–Li preprint,
    Theorem 2.4(c)) on the eight triples listed below. The reduction to this list
    is a hand argument in the accompanying paper. -/
def ensstC (r0 r1 r2 : Nat) : Bool :=
  (List.range (r1 - r0 - 1)).all fun idx =>
    let i := idx + 1
    let lhs := (r0 * (1 + i) + (r2 - r0) - 1) / (r2 - r0)
    let rhs := (r0 * i) / (r1 - r0)
    decide (rhs ≤ lhs)

theorem stageB_cor23_r0_le_8_and_r2_le_14 :
    ensstC 7 9 11 = true ∧
    ensstC 8 10 12 = true ∧
    ensstC 8 10 13 = true ∧
    ensstC 8 11 13 = true ∧
    ensstC 9 11 13 = true ∧
    ensstC 9 11 14 = true ∧
    ensstC 9 12 14 = true ∧
    ensstC 10 12 14 = true := by
  decide

end GriggsBalancedFlow
