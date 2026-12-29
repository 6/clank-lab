import SlowRule
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Counting lemma for large `n`: `n` rows and `exp (A n)` tests
-/

namespace SlowTests

open Finset Filter

/-- What "n large" has to give. -/
structure Large (b₁ b₂ c₀ η ε A L : ℝ) (n q : ℕ) : Prop where
  n2 : 2 ≤ n
  q1 : 1 ≤ q
  low : b₁ * n ≤ (q : ℝ) ^ 2
  high : (q : ℝ) ^ 2 ≤ b₂ * n
  rows : 40 * (5 * Real.log n) ≤ η * c₀ * ε * q
  tests : 40 * (2 * A * q) ≤ η * c₀ * ε * n
  logs : 10 * Real.log n ≤ A * n
  grow : 8 * L ≤ ε * q
  rate : 4 * L * A ≤ ε * n

/-- `Large` holds for all large `n`, whenever `b₁ n ≤ q² ≤ b₂ n`. -/
theorem large {b₁ b₂ c₀ η ε A L : ℝ} (hb : 0 < b₁) (hc : 0 < c₀) (hη : 0 < η) (hε : 0 < ε) (hA : 0 < A) :
    ∃ n₀ : ℕ, ∀ n q : ℕ, n₀ ≤ n → b₁ * n ≤ (q : ℝ) ^ 2 → (q : ℝ) ^ 2 ≤ b₂ * n →
      Large b₁ b₂ c₀ η ε A L n q := by
  set s : ℝ := η * c₀ * ε with hs
  have s0 : 0 < s := by positivity
  -- everything follows from `√n` large and `ln n / √n` small
  have t1 : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have t2 : Tendsto (fun n : ℕ => Real.log n / Real.sqrt n) atTop (nhds 0) := by
    have h := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).tendsto_div_nhds_zero
    have h' := h.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    refine h'.congr fun n => ?_
    simp [Function.comp, Real.sqrt_eq_rpow]
  have r0 : 0 < Real.sqrt b₁ := Real.sqrt_pos.2 hb
  set R : ℝ := max 2 (max (80 * A * Real.sqrt (max b₂ 0) / s)
    (max (8 * L / (ε * Real.sqrt b₁)) (max (4 * L * A / ε) (1 / Real.sqrt b₁)))) with hR
  set d : ℝ := min 1 (min (s * Real.sqrt b₁ / 200) (A / 10)) with hd
  have d0 : 0 < d := by positivity
  obtain ⟨n₀, H⟩ := eventually_atTop.1 ((t1.eventually_ge_atTop R).and (t2.eventually_le_const d0))
  refine ⟨n₀, fun n q hn lo hi => ?_⟩
  obtain ⟨h1, h2⟩ := H n hn
  set x := Real.sqrt n with hx
  have x2 : 2 ≤ x := (le_max_left _ _).trans h1
  have x0 : 0 < x := by linarith
  have xx : x * x = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hlog : Real.log n ≤ d * x := (div_le_iff₀ x0).1 h2
  have qlo : Real.sqrt b₁ * x ≤ q := by
    rw [hx, ← Real.sqrt_mul hb.le]
    exact Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg q, lo⟩
  have qhi : (q : ℝ) ≤ Real.sqrt (max b₂ 0) * x := by
    rw [hx, ← Real.sqrt_mul (le_max_right _ _)]
    refine Real.le_sqrt_of_sq_le (hi.trans ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg n)
  have R1 : 80 * A * Real.sqrt (max b₂ 0) / s ≤ x :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans h1
  have R2 : 8 * L / (ε * Real.sqrt b₁) ≤ x :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans h1
  have R3 : 4 * L * A / ε ≤ x :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans h1
  have R4 : 1 / Real.sqrt b₁ ≤ x :=
    ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans h1
  have D1 : d ≤ s * Real.sqrt b₁ / 200 := (min_le_right _ _).trans (min_le_left _ _)
  have D2 : d ≤ A / 10 := (min_le_right _ _).trans (min_le_right _ _)
  rw [div_le_iff₀ s0] at R1
  rw [div_le_iff₀ (by positivity)] at R2
  rw [div_le_iff₀ hε] at R3
  rw [div_le_iff₀ r0] at R4
  have nx : x ≤ n := by nlinarith
  refine ⟨?_, ?_, lo, hi, ?_, ?_, ?_, ?_, ?_⟩
  · have : (2 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  · have : (1 : ℝ) ≤ q := by linarith
    exact_mod_cast this
  · have a := mul_le_mul_of_nonneg_right D1 x0.le
    have b := mul_le_mul_of_nonneg_left qlo s0.le
    nlinarith
  · have a := mul_le_mul_of_nonneg_left qhi hA.le
    have b := mul_le_mul_of_nonneg_right R1 x0.le
    rw [← xx]; nlinarith
  · have a := mul_le_mul_of_nonneg_right D2 x0.le
    have b := mul_le_mul_of_nonneg_left nx hA.le
    linarith
  · have b := mul_le_mul_of_nonneg_left qlo hε.le
    linarith
  · have b := mul_le_mul_of_nonneg_left nx hε.le
    linarith

variable {n : ℕ} {S E : Type*} [Fintype S]

/-- Start weights: `1` for a row, `exp (-A n)` for a test. -/
noncomputable def w₀ (A : ℝ) (n : ℕ) : Fin n ⊕ S → ℝ := Sum.elim (fun _ => 1) fun _ => Real.exp (-(A * n))

/-- Exponents: `5 ln n / (ε q²)` for a row, `2A / (ε n)` for a test. -/
noncomputable def ex (ε A : ℝ) (n q : ℕ) : Fin n ⊕ S → ℝ :=
  Sum.elim (fun _ => 5 * Real.log n / (ε * q ^ 2)) fun _ => 2 * A / (ε * n)

/-- Rises in a turn: `0` for a row, `L / q` for a test. -/
noncomputable def sl (L : ℝ) (n q : ℕ) : Fin n ⊕ S → ℝ := Sum.elim (fun _ => 0) fun _ => L / q

/-- The errors: `ε q²` for a row, `ε n²` for a test. -/
noncomputable def er (ε : ℝ) (n q : ℕ) : Fin n ⊕ S → ℝ := Sum.elim (fun _ => ε * q ^ 2) fun _ => ε * n ^ 2

/-- **Counting lemma for large `n`.** `n` rows with fixed weights, at most `exp (A n)` tests that rise by at most
`L / q` in a turn, `c ≥ c₀ q` claims in each turn, `θ = η / 2`. Then in every interval of turns the claims weigh at
least `(1 - η) Σ c g(e)`, up to `ε q²` for a row and `ε n²` for a test. -/
theorem theorem_one [Finite E] {b₁ b₂ c₀ η ε A L : ℝ} {q N : ℕ} (hc : 0 < c₀) (hη : 0 < η) (hη1 : η ≤ 1)
    (hε : 0 < ε) (hA : 0 < A) (hL : 0 ≤ L) (big : Large b₁ b₂ c₀ η ε A L n q)
    (card : (Fintype.card S : ℝ) ≤ Real.exp (A * n)) (turns : N * q ≤ n ^ 2)
    {W : ℕ → Fin n ⊕ S → ℝ} {G : ℕ → Fin n ⊕ S → E → ℝ} {P Pa Pb : ℕ → Fin n ⊕ S → ℝ} {F : ℕ → Set E}
    {e : ℕ → E} {c : ℕ → ℕ} {D : ℕ → Finset E}
    (p : Play (ex ε A n q) (sl L n q) q η (η / 2) N W G P Pa Pb F e fun t => (c t : ℝ))
    (W0 : W 0 = w₀ A n) (g0 : ∀ t τ f, 0 ≤ G t τ f) (g1 : ∀ t τ f, G t τ f ≤ 1)
    (many : ∀ t < N, c₀ * q ≤ c t)
    (took : ∀ t < N, ∀ τ, Pa t τ - Pb t τ = ∑ f ∈ D t, G (t + 1) τ f)
    (τ : Fin n ⊕ S) {i t : ℕ} (it : i ≤ t) (tN : t ≤ N) :
    (1 - η) * ∑ j ∈ Ico i t, (c j : ℝ) * G j τ (e j) - er ε n q τ ≤
      ∑ j ∈ Ico i t, ∑ f ∈ D j, G (j + 1) τ f := by
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast big.n2
  have q1 : (1 : ℝ) ≤ q := by exact_mod_cast big.q1
  have n0 : (0 : ℝ) < n := by linarith
  have q0 : (0 : ℝ) < q := by linarith
  have ln0 : 0 < Real.log n := Real.log_pos (by linarith)
  have turns' : (N : ℝ) * q ≤ n ^ 2 := by exact_mod_cast turns
  have Nn : (N : ℝ) ≤ n ^ 2 := by nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  set K : ℝ := η * c₀ / (8 * q) with hK
  have kr : 5 * Real.log n / (ε * q ^ 2) ≤ K := by
    rw [hK, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right big.rows q0.le
    nlinarith
  have kt : 2 * A / (ε * n) ≤ K := by
    rw [hK, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [big.tests]
  have c01 : 0 < N → c₀ ≤ 1 := fun hN => by
    have a := many 0 hN
    have b := (p.turn 0 hN).cq
    exact le_of_mul_le_mul_right (by linarith) q0
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    obtain rfl : t = 0 := by omega
    obtain rfl : i = 0 := by omega
    have : 0 ≤ er ε n q τ := by rcases τ with v | s <;> simp only [er, Sum.elim_inl, Sum.elim_inr] <;> positivity
    simpa using this
  have Kq : K * q = η * c₀ / 8 := by rw [hK]; field_simp
  have fits : Fits (ex ε A n q) (sl L n q) q η (η / 2) K N (W 0) G fun t => (c t : ℝ) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, g0, g1, q1, ?_, hη.le, hη1, by linarith, fun t _ => Nat.cast_nonneg _, ?_⟩
    · rw [W0]; rintro (v | s) <;> simp only [w₀, Sum.elim_inl, Sum.elim_inr] <;> positivity
    · rintro (v | s) <;> simp only [ex, Sum.elim_inl, Sum.elim_inr] <;> positivity
    · rintro (v | s) <;> simp only [ex, Sum.elim_inl, Sum.elim_inr] <;> assumption
    · rintro (v | s) <;> simp only [sl, Sum.elim_inl, Sum.elim_inr] <;> positivity
    · rintro (v | s) <;> simp only [sl, ex, Sum.elim_inl, Sum.elim_inr]
      · norm_num
      · have e1 : (q : ℝ) * (L / q) * (2 * A / (ε * n)) = 2 * L * A / (ε * n) := by field_simp
        rw [e1, div_le_iff₀ (by positivity)]
        nlinarith [big.rate]
    · rw [Kq]; nlinarith [c01 hN]
    · intro t ht
      have e1 : 4 * K * q * q = η * c₀ / 2 * q := by rw [hK]; field_simp; ring
      rw [e1]
      have := mul_le_mul_of_nonneg_left (many t ht) hη.le
      nlinarith
  have sumW : ∑ σ, W 0 σ ≤ n + 1 := by
    rw [W0, Fintype.sum_sum_type]
    simp only [w₀, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have := mul_le_mul_of_nonneg_right card (Real.exp_pos (-(A * n))).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    linarith
  have sum0 : 0 < ∑ σ, W 0 σ := sum_pos (fun σ _ => fits.w0 σ) ⟨τ, mem_univ τ⟩
  have num : 2 * ((N : ℝ) + 1) * ∑ σ, W 0 σ ≤ (n : ℝ) ^ 5 := by
    have a : 2 * ((N : ℝ) + 1) * ∑ σ, W 0 σ ≤ 2 * (n ^ 2 + 1) * (n + 1) := by gcongr
    refine a.trans ?_
    have h2 : (4 : ℝ) ≤ n ^ 2 := by nlinarith
    have h3 : (n : ℝ) ^ 5 = n ^ 2 * (n ^ 2 * n) := by ring
    nlinarith [mul_pos n0 n0, mul_nonneg (sub_nonneg.2 h2) n0.le, mul_nonneg (sub_nonneg.2 h2) (mul_pos n0 n0).le,
      mul_nonneg (mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h2)) n0.le]
  refine p.claims fits took τ (B := er ε n q τ) ?_ it tN
  have num0 : 0 < 2 * ((N : ℝ) + 1) * ∑ σ, W 0 σ := by positivity
  rcases τ with v | s
  · have w1 : W 0 (Sum.inl v) = 1 := by rw [W0]; rfl
    simp only [w1, div_one, sl, ex, er, Sum.elim_inl, mul_zero, zero_mul, add_zero]
    have l := Real.log_le_log num0 num
    rw [Real.log_pow] at l
    have e1 : 5 * Real.log n / (ε * q ^ 2) * (ε * q ^ 2) = 5 * Real.log n := by field_simp
    rw [e1]; exact_mod_cast l
  · have w1 : W 0 (Sum.inr s) = Real.exp (-(A * n)) := by rw [W0]; rfl
    simp only [w1, sl, ex, er, Sum.elim_inr]
    have l := Real.log_le_log num0 num
    rw [Real.log_pow] at l
    rw [Real.log_div num0.ne' (Real.exp_pos _).ne', Real.log_exp]
    have e1 : 2 * A / (ε * n) * (ε * n ^ 2) = 2 * A * n := by field_simp
    have e2 : 2 * (q * (L / q) * (2 * A / (ε * n))) * N ≤ A * n / 2 := by
      have e3 : 2 * (q * (L / q) * (2 * A / (ε * n))) * N = 4 * L * A * N / (ε * n) := by field_simp; ring
      rw [e3, div_le_iff₀ (by positivity)]
      have a := mul_le_mul_of_nonneg_right big.grow (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
      have b := mul_le_mul_of_nonneg_left turns' hε.le
      have d := mul_le_mul_of_nonneg_left (a.trans (by linarith : ε * q * N ≤ ε * n ^ 2)) hA.le
      nlinarith
    rw [e1]
    have := big.logs
    push_cast at l
    linarith

end SlowTests
