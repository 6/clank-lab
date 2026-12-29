import LeafPairs

/-!
# Steps 1 to 3 of (L5) with the order of the constants

`D, b₀, b₂, L, λ`; the wanted `κ` and `ζ`; then `ν₂`, `ν₁` and the number `R` of grid times; `δ`; then `m`; then `ζ'`,
`ε₀` and `q₀`.
-/

namespace ChanceTest

open Finset Chance SmallHeavy
open scoped Classical

universe u

/-- The four terms of `leaf_pairs`, divided by `q²`. `y = n / q`. -/
lemma arith5 {D B b₂ κ M ν₂ ν₁ δ ζ' n q g K : ℝ} {m R : ℕ} (hD : 0 < D) (hB : 0 < B) (hb2 : 0 < b₂) (hM : M = D * B + 1)
    (n2 : 0 < ν₂) (n1 : 0 < ν₁) (d0 : 0 < δ) (z0 : 0 < ζ') (z1 : ζ' ≤ 1) (hn : 0 < n) (hq : 1 ≤ q)
    (low : n ≤ B * q ^ 2) (high : q ^ 2 ≤ b₂ * n) (hg : g ≤ 2 * ν₁ * q ^ 3) (hK : K * (ν₂ * n) = 2 * (g * (q + 1)))
    (t1 : M * (D * B) * ν₂ ≤ κ / 8) (t2 : 8 * M * D * b₂ * ν₁ ≤ κ / 8 * ν₂)
    (t3 : (2 * M ^ 2 + 6 * (R + 1) * (D * B) ^ 2) * δ ≤ κ / 8)
    (t4 : (M * (m + 1) + 2 * (R + 1) * (D * B * (m + 1) + m)) * ζ' ≤ κ / 8) :
    2 * δ * (D / q * n + ζ' * q) ^ 2 + (D / q * n + ζ' * q) * (D / q * (ν₂ * n) + m * (ζ' * q)) +
        (D / q * n + ζ' * q) * (D / q * K + ζ' * q) +
        2 * ((R + 1) * ((D / q) ^ 2 * (2 * δ * n ^ 2 + δ * n ^ 2) + D / q * (ζ' * q) * ((m + 1) * n) +
          m * (ζ' * q) ^ 2)) ≤ κ * q ^ 2 := by
  have q0 : 0 < q := by linarith
  have M0 : 0 < M := by rw [hM]; positivity
  have dn : D / q * n ≤ D * B * q := by
    rw [div_mul_eq_mul_div, div_le_iff₀ q0]
    have := mul_le_mul_of_nonneg_left low hD.le
    linarith
  have dn0 : 0 ≤ D / q * n := by positivity
  have s1 : D / q * n + ζ' * q ≤ M * q := by
    have := mul_le_mul_of_nonneg_right z1 q0.le
    rw [hM]; linarith
  have s0 : 0 ≤ D / q * n + ζ' * q := by positivity
  have dK : D / q * K ≤ 8 * D * b₂ * ν₁ / ν₂ * q := by
    have k1 : K * (ν₂ * n) ≤ 8 * ν₁ * b₂ * q ^ 2 * n := by
      have a1 : g * (q + 1) ≤ 2 * ν₁ * q ^ 3 * (2 * q) := by
        have : g * (q + 1) ≤ 2 * ν₁ * q ^ 3 * (q + 1) := mul_le_mul_of_nonneg_right hg (by linarith)
        have : 2 * ν₁ * q ^ 3 * (q + 1) ≤ 2 * ν₁ * q ^ 3 * (2 * q) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      have a2 := mul_le_mul_of_nonneg_left high (by positivity : 0 ≤ 8 * ν₁ * q ^ 2)
      nlinarith
    have k2 : K * ν₂ ≤ 8 * ν₁ * b₂ * q ^ 2 := le_of_mul_le_mul_right (by linarith) hn
    rw [div_mul_eq_mul_div, div_le_iff₀ q0, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ n2]
    have := mul_le_mul_of_nonneg_left k2 hD.le
    linarith
  have e1 : 2 * δ * (D / q * n + ζ' * q) ^ 2 ≤ 2 * δ * (M * q) ^ 2 := by gcongr
  have e2 : (D / q * n + ζ' * q) * (D / q * (ν₂ * n) + m * (ζ' * q)) ≤ M * q * (D * B * q * ν₂ + m * (ζ' * q)) := by
    have x : D / q * (ν₂ * n) ≤ D * B * q * ν₂ := by
      have := mul_le_mul_of_nonneg_right dn n2.le; linarith
    exact mul_le_mul s1 (by linarith) (by positivity) (by positivity)
  have e3 : (D / q * n + ζ' * q) * (D / q * K + ζ' * q) ≤ M * q * (8 * D * b₂ * ν₁ / ν₂ * q + ζ' * q) :=
    (mul_le_mul_of_nonneg_left (by linarith) s0).trans (mul_le_mul_of_nonneg_right s1 (by positivity))
  have e4 : (D / q) ^ 2 * (2 * δ * n ^ 2 + δ * n ^ 2) ≤ 3 * δ * (D * B * q) ^ 2 := by
    have : (D / q * n) ^ 2 ≤ (D * B * q) ^ 2 := by gcongr
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 3 * δ)
    linarith
  have e5 : D / q * (ζ' * q) * ((m + 1) * n) ≤ D * B * q * (ζ' * q * (m + 1)) := by
    have := mul_le_mul_of_nonneg_right dn (by positivity : 0 ≤ ζ' * q * ((m : ℝ) + 1)); linarith
  have e6 := mul_le_mul_of_nonneg_left (add_le_add_right (add_le_add e4 e5) (m * (ζ' * q) ^ 2))
    (by positivity : (0 : ℝ) ≤ 2 * (R + 1))
  have e7 : m * (ζ' * q) ^ 2 ≤ m * ζ' * q ^ 2 := by
    have : ζ' ^ 2 ≤ ζ' := by nlinarith
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ (m : ℝ) * q ^ 2)
    linarith
  have e8 := mul_le_mul_of_nonneg_left e7 (by positivity : (0 : ℝ) ≤ 2 * (R + 1))
  have t2' : M * (8 * D * b₂ * ν₁ / ν₂) ≤ κ / 8 := by
    rw [← mul_div_assoc, div_le_iff₀ n2]; linarith
  have qq : 0 ≤ q ^ 2 := by positivity
  have f1 := mul_le_mul_of_nonneg_right t1 qq
  have f2 := mul_le_mul_of_nonneg_right t2' qq
  have f3 := mul_le_mul_of_nonneg_right t3 qq
  have f4 := mul_le_mul_of_nonneg_right t4 qq
  have k0 : 0 ≤ κ * q ^ 2 := by
    have : 0 ≤ M * (D * B) * ν₂ := by positivity
    have : 0 ≤ κ := by linarith
    positivity
  linarith

/-- The grid times are `ρ g`, with `g = ⌈ν₁ q³⌉` turns between two of them. -/
noncomputable def gap (ν₁ : ℝ) (q : ℕ) : ℕ := ⌈ν₁ * (q : ℝ) ^ 3⌉₊

/-- **(L5), steps 1 to 3, for a play.** For all `w ∈ W'` but `ζ |W'|`, however its leaves outside `V_0` are listed (in
the order of the joins), the sum over `j ≤ i` of `(o_{z_i}(B_j) - o_{z_j}(B_i))⁺`, each just before its own join, is
at most `κ q²`. Hypotheses: `b₀ n ≤ q² ≤ b₂ n`; at most `L q³` turns; one cut that is `δ`-regular for the free graphs
at the `R + 1` grid times; and `Sparse`. -/
theorem leaves_symmetric {D b₀ b₂ L lam κ ζ : ℝ} (hD : 0 < D) (hb : 0 < b₀) (hb2 : 0 < b₂) (hL : 0 < L)
    (hl : 0 < lam) (hκ : 0 < κ) (hζ : 0 < ζ) : ∃ (ν₁ : ℝ) (R : ℕ) (δ : ℝ), 0 < ν₁ ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ m : ℕ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ n₀ : ℕ,
      ∀ (V : Type u) [Fintype V] (P : ℕ → Pos V) (e : ℕ → V × V) (q N : ℕ) (ε : ℝ) (cut : V → Fin (m + 1))
        (W : Finset V), n₀ ≤ Fintype.card V → b₀ * Fintype.card V ≤ (q : ℝ) ^ 2 →
        (q : ℝ) ^ 2 ≤ b₂ * Fintype.card V → (N : ℝ) ≤ L * (q : ℝ) ^ 3 → 0 ≤ ε → ε ≤ ε₀ → Plays q N P e →
        (∀ ρ ≤ R, RegularCut cut (fr (P (min (ρ * gap ν₁ q) N)).free) δ δ (δ * (Fintype.card V : ℝ) ^ 2)) →
        Sparse (nbrs (hist e N)) (D / q) (2 * ε * (Fintype.card V : ℝ) ^ 2) →
        lam * Fintype.card V ≤ (W.card : ℝ) →
        ((W.filter fun w => ¬ ∀ (l : ℕ) (z : Fin l → V) (t : Fin l → ℕ), Leaves P e N cut w z t →
          ∑ j, ∑ i ∈ univ.filter (fun i => j ≤ i),
            max 0 (opn P cut (t i) (z i) (cut (z j)) - opn P cut (t j) (z j) (cut (z i))) ≤
              κ * (q : ℝ) ^ 2).card : ℝ) ≤ ζ * W.card := by
  set B := 1 / b₀ with hB
  have B0 : 0 < B := by positivity
  set M := D * B + 1 with hM
  have M0 : 0 < M := by positivity
  set ν₂ := κ / 8 / (M * (D * B)) with h2
  have n2 : 0 < ν₂ := by positivity
  set ν₁ := κ / 8 * ν₂ / (8 * M * D * b₂) with h1
  have n1 : 0 < ν₁ := by positivity
  set R := ⌈L / ν₁⌉₊ with hR
  set c₃ := 2 * M ^ 2 + 6 * ((R : ℝ) + 1) * (D * B) ^ 2 with h3
  have c30 : 0 < c₃ := by positivity
  set δ := min 1 (κ / 8 / c₃) with hδ
  have d0 : 0 < δ := lt_min one_pos (by positivity)
  refine ⟨ν₁, R, δ, n1, d0, min_le_left _ _, fun m => ?_⟩
  set c₄ := M * ((m : ℝ) + 1) + 2 * ((R : ℝ) + 1) * (D * B * (m + 1) + m) with h4
  have c40 : 0 < c₄ := by positivity
  set ζ' := min 1 (κ / 8 / c₄) with hz
  have z0 : 0 < ζ' := lt_min one_pos (by positivity)
  set c₅ := (((R + 2) * (m + 1) : ℕ) : ℝ) * (D * 2 * B) with h5
  have c50 : 0 < c₅ := by positivity
  obtain ⟨n₁, big⟩ := q_large hb (max 1 (1 / ν₁))
  refine ⟨ζ * lam * ζ' / c₅, by positivity, max 1 n₁, ?_⟩
  intro V _ P e q N ε cut W hn low high turns e0 he pl reg sp hW
  set n : ℝ := (Fintype.card V : ℝ) with hnn
  have n0 : 0 < n := by
    have : 0 < Fintype.card V := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hn)
    exact Nat.cast_pos.2 this
  have qb := big _ q ((le_max_right _ _).trans hn) low
  have q1 : (1 : ℝ) ≤ q := (le_max_left _ _).trans qb
  have q0 : (0 : ℝ) < q := by linarith
  have low' : n ≤ B * (q : ℝ) ^ 2 := by
    rw [hB, div_mul_eq_mul_div, le_div_iff₀ hb]; linarith
  have q31 : 1 ≤ ν₁ * (q : ℝ) ^ 3 := by
    have a : 1 ≤ ν₁ * q := by
      have := (div_le_iff₀ n1).1 ((le_max_right _ _).trans qb); linarith
    have b : (q : ℝ) ≤ (q : ℝ) ^ 3 := le_self_pow₀ q1 (by norm_num)
    have := mul_le_mul_of_nonneg_left b n1.le
    linarith
  have gl : ν₁ * (q : ℝ) ^ 3 ≤ gap ν₁ q := Nat.le_ceil _
  have gu : (gap ν₁ q : ℝ) ≤ 2 * ν₁ * (q : ℝ) ^ 3 := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ ν₁ * (q : ℝ) ^ 3)
    unfold gap; linarith
  have g1 : 1 ≤ gap ν₁ q := by
    have : (1 : ℝ) ≤ gap ν₁ q := q31.trans gl
    exact_mod_cast this
  have long : N ≤ R * gap ν₁ q := by
    have a : L ≤ R * ν₁ := (div_le_iff₀ n1).1 (Nat.le_ceil _)
    have b := mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ (q : ℝ) ^ 3)
    have c := mul_le_mul_of_nonneg_left gl (Nat.cast_nonneg R : (0 : ℝ) ≤ R)
    have : (N : ℝ) ≤ R * gap ν₁ q := by linarith
    exact_mod_cast this
  set r := ν₂ * n with hr
  have r0 : 0 < r := by positivity
  set K := 2 * ((gap ν₁ q : ℝ) * (q + 1)) / r with hK
  have K0 : 0 ≤ K := by positivity
  have Kr : K * (ν₂ * n) = 2 * ((gap ν₁ q : ℝ) * (q + 1)) := div_mul_cancel₀ _ r0.ne'
  have dq : 0 ≤ D / q := by positivity
  have few := crowded (c := ζ' * q) sp dq (by positivity) W (sets P e N cut δ r (gap ν₁ q) R)
  -- the crowded `w` are few
  have few' : ((W.filter fun w => ∃ X ∈ sets P e N cut δ r (gap ν₁ q) R,
      D / q * X.card + ζ' * q < ((nbrs (hist e N) w ∩ X).card : ℝ)).card : ℝ) ≤ ζ * W.card := by
    set F : ℝ := ((W.filter fun w => ∃ X ∈ sets P e N cut δ r (gap ν₁ q) R,
      D / q * X.card + ζ' * q < ((nbrs (hist e N) w ∩ X).card : ℝ)).card : ℝ)
    have sc : ((sets P e N cut δ r (gap ν₁ q) R).card : ℝ) ≤ (((R + 2) * (m + 1) : ℕ) : ℝ) :=
      Nat.cast_le.2 (sets_card _ _ _ _ _)
    have a1 := few.trans (mul_le_mul_of_nonneg_right sc (by positivity))
    have a2 : D / q * (2 * ε * n ^ 2) * q = D * 2 * ε * n * n := by field_simp
    have a3 : D * 2 * ε * n * n ≤ D * 2 * ε * n * (B * (q : ℝ) ^ 2) := mul_le_mul_of_nonneg_left low' (by positivity)
    have a4 := mul_le_mul_of_nonneg_right a1 q0.le
    have a5 : F * ζ' * (q : ℝ) ^ 2 ≤ c₅ * ε * n * (q : ℝ) ^ 2 := by
      have x := mul_le_mul_of_nonneg_left (a2.le.trans a3) (Nat.cast_nonneg ((R + 2) * (m + 1)) : (0 : ℝ) ≤ _)
      rw [h5]; linarith
    have a6 : F * ζ' ≤ c₅ * ε * n := le_of_mul_le_mul_right a5 (by positivity)
    have a7 : c₅ * ε ≤ ζ * lam * ζ' := by have := (le_div_iff₀ c50).1 he; linarith
    have a8 := mul_le_mul_of_nonneg_right a7 n0.le
    have a9 := mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ ζ * ζ')
    exact le_of_mul_le_mul_right (by linarith) z0
  refine le_trans ?_ few'
  refine Nat.cast_le.2 (card_le_card fun w hw => ?_)
  obtain ⟨wW, bad⟩ := mem_filter.1 hw
  refine mem_filter.2 ⟨wW, ?_⟩
  by_contra none
  push Not at none
  refine bad fun l z t Lv => ?_
  refine (leaf_pairs pl g1 long reg d0.le (min_le_left _ _) dq (by positivity) r0.le K0
    (fun ρ => (le_div_iff₀ r0).2 (lose_card pl _ _ _)) none Lv).trans ?_
  exact arith5 hD B0 hb2 hM n2 n1 d0 z0 (min_le_left _ _) n0 q1 low' high gu Kr
    (by rw [h2]; exact (mul_div_cancel₀ _ (by positivity)).le)
    (by rw [h1]; exact (mul_div_cancel₀ _ (by positivity)).le)
    (by rw [mul_comm]; exact (le_div_iff₀ c30).1 (min_le_right _ _))
    (by rw [mul_comm]; exact (le_div_iff₀ c40).1 (min_le_right _ _))

end ChanceTest
