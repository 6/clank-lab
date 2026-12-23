import DW.NodesPoly

/-!
# `v, v²` are independent modulo `A_T`, and the degree bounds from the deletion rule
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

open Polynomial

namespace DW

section
variable {K : Type} [Field K] [CharZero K] {a : ℕ → K}

theorem natDegree_le_of_top {p : K[X]} {n : ℕ} (h : p.natDegree ≤ n + 1) (h0 : p.coeff (n + 1) = 0) :
    p.natDegree ≤ n := by
  by_contra hc
  have he : p.natDegree = n + 1 := by omega
  have : p.leadingCoeff = 0 := by rw [leadingCoeff, he, h0]
  rw [leadingCoeff_eq_zero.1 this, natDegree_zero] at he
  omega

/-- The node values of `v` and `v²`. -/
theorem vOn_apply {T : Finset ℕ} {i : ℕ} (hi : i ∈ T) :
    vOn a T i = (-1 / a i, a i + 1 / a i - 4) := by
  simp only [vOn, hi, ↓reduceIte, act]
  ext <;> simp <;> ring

theorem v2On_apply {T : Finset ℕ} {i : ℕ} (hi : i ∈ T) (h : a i ≠ 0) :
    v2On a T i = (-(a i + 1 / a i - 4) / a i, -1 + (a i + 1 / a i - 4) ^ 2) := by
  simp only [v2On, hi, ↓reduceIte, act]
  ext <;> simp <;> field_simp <;> ring

/-- `v` and `v²` are independent modulo `A_T`. -/
theorem F2 (hne : ∀ i, a i ≠ 0) (hinj : Function.Injective a)
    {G : Finset ℕ → Submodule K (ℕ → K × K)} {T : Finset ℕ} (hG : GoodAt a G T)
    (hT : 2 ≤ T.card)
    (h2 : T.card = 2 → (4 + (PT a T).coeff 1) * (1 - (PT a T).coeff 0) ≠ 0)
    (h3 : T.card = 3 → 4 + (PT a T).coeff 0 ≠ 0)
    {α β : K} (hm : α • v2On a T + β • vOn a T ∈ AS G T) : α = 0 ∧ β = 0 := by
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hm
  obtain ⟨κ, rfl⟩ := Submodule.mem_span_singleton.1 hz
  obtain ⟨p, q, hp, hq, hg, h0⟩ := hG.deg hT y hy
  -- the values at the nodes
  have hval : ∀ i ∈ T, (a i) ^ 2 * p.eval (a i) = -α * (a i ^ 2 - 4 * a i + 1) - β * a i ∧
      (a i) ^ 2 * (q.eval (a i) + κ) =
        α * ((a i ^ 2 - 4 * a i + 1) ^ 2 - a i ^ 2) + β * a i * (a i ^ 2 - 4 * a i + 1) := by
    intro i hi
    have e := congrFun hyz i
    simp only [Pi.add_apply, Pi.smul_apply, hg i hi, oneOn, hi, ↓reduceIte, v2On_apply hi (hne i),
      vOn_apply hi, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq] at e
    have hs := hne i
    constructor
    · have : p.eval (a i) = α * (-(a i + 1 / a i - 4) / a i) + β * (-1 / a i) := by
        linear_combination e.1
      rw [this]; field_simp; ring
    · have : q.eval (a i) + κ = α * (-1 + (a i + 1 / a i - 4) ^ 2) + β * (a i + 1 / a i - 4) := by
        linear_combination e.2
      rw [this]; field_simp; ring
  set F1 : K[X] := X ^ 2 * p + C α * (X ^ 2 - C 4 * X + 1) + C β * X with hF1
  set H : K[X] := q + C (κ + α) + X ^ 2 * p - C 4 * (X * p) + p with hH
  have hF1z : ∀ i ∈ T, F1.eval (a i) = 0 := by
    intro i hi
    obtain ⟨e1, -⟩ := hval i hi
    simp only [hF1, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_sub, eval_one]
    linear_combination e1
  have hHz : ∀ i ∈ T, H.eval (a i) = 0 := by
    intro i hi
    obtain ⟨e1, e2⟩ := hval i hi
    have : (a i) ^ 2 * H.eval (a i) = 0 := by
      simp only [hH, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_sub]
      linear_combination e2 + (a i ^ 2 - 4 * a i + 1) * e1
    simpa [hne i] using this
  have hdF1 : F1.natDegree ≤ T.card := by
    simp only [hF1]
    compute_degree
    all_goals omega
  have hdH : H.natDegree ≤ T.card := by
    simp only [hH]
    compute_degree
    all_goals omega
  obtain ⟨l, hl⟩ := vanish_eq_C hinj hdF1 hF1z
  obtain ⟨ν, hν⟩ := vanish_eq_C hinj hdH hHz
  -- it suffices that `F1 = 0`
  suffices hl0 : l = 0 by
    rw [hl0, C_0, mul_zero] at hl
    have c0 := congrArg (fun f => f.coeff 0) hl
    have c1 := congrArg (fun f => f.coeff 1) hl
    simp [hF1, coeff_X, coeff_one, coeff_X_pow_mul'] at c0 c1
    refine ⟨c0, ?_⟩
    rw [c0] at c1
    simpa using c1
  have hc0 := PT_ne_zero_at_zero hne T
  have hPm := PT_coeff_card a T
  have cF := fun k => congrArg (fun f => f.coeff k) hl
  have cH := fun k => congrArg (fun f => f.coeff k) hν
  simp only [coeff_mul_C] at cF cH
  have hp0 : ∀ k, T.card - 2 < k → p.coeff k = 0 := fun k hk =>
    coeff_eq_zero_of_natDegree_lt (by omega)
  have hq0 : ∀ k, T.card - 2 < k → q.coeff k = 0 := fun k hk =>
    coeff_eq_zero_of_natDegree_lt (by omega)
  rcases (show T.card = 2 ∨ T.card = 3 ∨ 4 ≤ T.card by omega) with hc | hc | hc
  · -- two nodes
    have e2 := cF 2; have e0 := cF 0; have f2 := cH 2; have f1 := cH 1
    rw [hc] at hPm hp0 hq0
    simp [hF1, hH, coeff_X, coeff_one, coeff_C, hPm, coeff_X_pow, coeff_X_pow_mul', hp0 1 (by omega),
      hp0 2 (by omega), hq0 1 (by omega), hq0 2 (by omega)] at e2 e0 f2 f1
    have hh := h2 hc
    have hpz : p.coeff 0 = 0 := by
      have : p.coeff 0 * (4 + (PT a T).coeff 1) = 0 := by linear_combination -f1 + (PT a T).coeff 1 * f2
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd (by rw [h, zero_mul]) hh
    have : α * (1 - (PT a T).coeff 0) = 0 := by
      linear_combination e0 - (PT a T).coeff 0 * e2 + (PT a T).coeff 0 * hpz
    rcases mul_eq_zero.1 this with h | h
    · linear_combination -e2 + hpz + h
    · exact absurd (by rw [h, mul_zero]) hh
  · -- three nodes
    have e3 := cF 3; have e2 := cF 2; have e0 := cF 0; have f3 := cH 3; have f2 := cH 2
    rw [hc] at hPm hp0 hq0
    simp [hF1, hH, coeff_X, coeff_one, coeff_C, hPm, coeff_X_pow, coeff_X_pow_mul', hp0 2 (by omega),
      hp0 3 (by omega), hq0 2 (by omega), hq0 3 (by omega)] at e3 e2 e0 f3 f2
    have hh := h3 hc
    have : l * (4 + (PT a T).coeff 0) = 0 := by
      linear_combination -e0 + e2 - f2 - 4 * e3 + (PT a T).coeff 2 * f3 - (PT a T).coeff 2 * e3
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h hh
  · -- at least four nodes
    obtain ⟨k, hk⟩ : ∃ k, T.card = k + 4 := ⟨T.card - 4, by omega⟩
    have e4 := cF (k + 4); have e3 := cF (k + 3); have f4 := cH (k + 4); have f3 := cH (k + 3)
    rw [hk] at hPm hp0 hq0
    rw [← hk] at e4 f4
    simp only [hF1, hH, coeff_add, coeff_sub, coeff_X_pow_mul', coeff_C_mul, coeff_X, coeff_one,
      coeff_X_pow, coeff_C, coeff_X_mul] at e4 e3 f4 f3
    rw [hk] at e4 f4
    simp [hp0 (k + 3) (by omega), hp0 (k + 4) (by omega),
      hq0 (k + 3) (by omega), hq0 (k + 4) (by omega), hPm] at e4 e3 f4 f3
    have : 4 * l = 0 := by
      linear_combination e3 - f3 + (PT a T).coeff (k + 3) * f4 - (PT a T).coeff (k + 3) * e4 - 4 * e4
    simpa using this

end

end DW
