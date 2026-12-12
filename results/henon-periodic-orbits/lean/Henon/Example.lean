import Henon.Saddle
import Henon.Checks

/-!
# A small certificate with the three kinds of leaf (the check `inputs_can_hold_block`)

At `a = 7/5`, `b = 3/10` with the constants `m = 8`, `g = 3/2`, `σ = 10⁻⁷`, `ρ = 3/2`:
`E` is the part of the plane outside the square of half-side `10/7`, `B 1` is the negative fixed
point `(x₋, x₋)`, and `C` is the rest. The only bounded orbit through `B 1` is the constant one. On it
every step on tangent vectors is the same matrix `D0 t = [[t, 3/10], [1, 0]]` with `t = -2 a x₋`,
`3 ≤ t ≤ 16/5`, and the block condition with length 1 holds with `A = 3`, `N = 4`, `G_y = G_e = 100`.
-/

namespace Henon

open Matrix

/-- The step on tangent vectors at a fixed point `x` with `-2 a x = t`, at `b = 3/10`. -/
noncomputable def D0 (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![t, 3 / 10; 1, 0]

/-- The numbers with `D0 t ^ k *ᵥ e = (F (k + 1), F k)`. -/
noncomputable def F (t : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | k + 2 => t * F t (k + 1) + 3 / 10 * F t k

theorem D0_mulVec (t : ℝ) (w : Fin 2 → ℝ) : D0 t *ᵥ w = ![t * w 0 + 3 / 10 * w 1, w 0] := by
  ext j
  fin_cases j <;> simp [D0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem D0_pow_e (t : ℝ) (k : ℕ) : D0 t ^ k *ᵥ e = ![F t (k + 1), F t k] := by
  induction k with
  | zero => simp [e, F]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, D0_mulVec]
    simp [F]

theorem F_growth {t : ℝ} (ht : 3 ≤ t) (k : ℕ) : 0 ≤ F t k ∧ 3 * F t k ≤ F t (k + 1) := by
  induction k with
  | zero => simp [F]
  | succ k ih =>
    obtain ⟨h0, h1⟩ := ih
    have h2 : 0 ≤ F t (k + 1) := by linarith
    refine ⟨h2, ?_⟩
    show 3 * F t (k + 1) ≤ t * F t (k + 1) + 3 / 10 * F t k
    nlinarith [mul_le_mul_of_nonneg_right ht h2]

theorem F_ge {t : ℝ} (ht : 3 ≤ t) (k : ℕ) : (3 : ℝ) ^ k ≤ F t (k + 1) := by
  induction k with
  | zero => simp [F]
  | succ k ih =>
    have h := (F_growth ht (k + 1)).2
    calc (3 : ℝ) ^ (k + 1) = 3 * 3 ^ k := by ring
      _ ≤ 3 * F t (k + 1) := by linarith
      _ ≤ F t (k + 1 + 1) := h

theorem mul_nrm_le {c : ℝ} (hc : 0 ≤ c) {p q r s : ℝ}
    (h : c ^ 2 * (p ^ 2 + q ^ 2) ≤ r ^ 2 + s ^ 2) : c * nrm ![p, q] ≤ nrm ![r, s] := by
  have h1 : nrm ![p, q] = Real.sqrt (p ^ 2 + q ^ 2) := by simp [nrm]
  have h2 : nrm ![r, s] = Real.sqrt (r ^ 2 + s ^ 2) := by simp [nrm]
  rw [h1, h2]
  calc c * Real.sqrt (p ^ 2 + q ^ 2) = Real.sqrt (c ^ 2 * (p ^ 2 + q ^ 2)) := by
        rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
    _ ≤ Real.sqrt (r ^ 2 + s ^ 2) := Real.sqrt_le_sqrt h

theorem nrm_le_mul {c : ℝ} (hc : 0 ≤ c) {p q : ℝ} {w : Fin 2 → ℝ}
    (h : p ^ 2 + q ^ 2 ≤ c ^ 2 * (w 0 ^ 2 + w 1 ^ 2)) : nrm ![p, q] ≤ c * nrm w := by
  have h1 : nrm ![p, q] = Real.sqrt (p ^ 2 + q ^ 2) := by simp [nrm]
  rw [h1]
  calc Real.sqrt (p ^ 2 + q ^ 2) ≤ Real.sqrt (c ^ 2 * (w 0 ^ 2 + w 1 ^ 2)) := Real.sqrt_le_sqrt h
    _ = c * nrm w := by rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]; rfl

/-- The block condition with length 1, at the frozen constants, on an orbit all of whose steps on
tangent vectors are `D0 t` with `3 ≤ t ≤ 16/5`: with `A = 3`, `N = 4`, `G_y = G_e = 100`. -/
theorem block_const {t : ℝ} (ht3 : 3 ≤ t) (ht4 : t ≤ 16 / 5) {x : ℤ → ℝ}
    (hD : ∀ j : ℤ, D (7 / 5) (3 / 10) x j = D0 t) (i : ℤ) :
    Block (7 / 5) (3 / 10) 8 (3 / 2) (1 / 10000000) 1 x i := by
  have hPi : ∀ (j : ℤ) (k : ℕ), Pi (7 / 5) (3 / 10) x j k = D0 t ^ k := by
    intro j k
    induction k with
    | zero => simp [Pi]
    | succ k ih => rw [Pi_succ, hD, ih, pow_succ']
  have e1 : D0 t ^ 1 *ᵥ e = ![F t 2, F t 1] := D0_pow_e t 1
  have e8 : D0 t ^ 8 *ᵥ e = ![F t 9, F t 8] := D0_pow_e t 8
  have e9 : D0 t ^ 9 *ᵥ e = ![F t 10, F t 9] := D0_pow_e t 9
  have h18 : D0 t ^ 1 * D0 t ^ 8 = D0 t ^ 9 := by rw [← pow_add]
  have h81 : D0 t ^ 8 * D0 t ^ 1 = D0 t ^ 9 := by rw [← pow_add]
  have hF1 : F t 1 = 1 := rfl
  have hF2 : F t 2 = t := by simp [F]
  have g8 := F_growth ht3 8
  have g9 := F_growth ht3 9
  have hF9 : (6561 : ℝ) ≤ F t 9 := by
    have := F_ge ht3 8
    norm_num at this
    exact this
  have hF9sq : (6561 : ℝ) ^ 2 ≤ F t 9 ^ 2 := pow_le_pow_left₀ (by norm_num) hF9 2
  have ht2 : t ^ 2 ≤ 11 := by nlinarith
  have hsq : 9 / 10 ≤ Real.sqrt (1 - (1 / 10000000 : ℝ) ^ 2) := by
    rw [Real.le_sqrt' (by norm_num)]
    norm_num
  refine ⟨3, 4, 100, 100, by norm_num, ?_, ?_, by norm_num, ?_, by norm_num, ?_, ?_, ?_⟩
  · -- A |u| ≤ |P u|
    simp only [hPi]
    rw [Matrix.mulVec_mulVec, h18, e9, e8]
    apply mul_nrm_le (by norm_num)
    nlinarith [mul_self_le_mul_self (by linarith [g9.1] : (0 : ℝ) ≤ 3 * F t 9) g9.2,
      mul_self_le_mul_self (by linarith [g8.1] : (0 : ℝ) ≤ 3 * F t 8) g8.2]
  · -- |P w| ≤ N |w|
    intro w
    simp only [hPi, pow_one]
    rw [D0_mulVec]
    apply nrm_le_mul (by norm_num)
    nlinarith [sq_nonneg (t * w 1 - 3 / 10 * w 0), sq_nonneg (w 0), sq_nonneg (w 1),
      mul_nonneg (sub_nonneg.mpr ht2) (add_nonneg (sq_nonneg (w 0)) (sq_nonneg (w 1)))]
  · -- G_y |y| ≤ |M y|
    simp only [hPi]
    rw [Matrix.mulVec_mulVec, h81, e9, e1, hF1, hF2]
    apply mul_nrm_le (by norm_num)
    nlinarith [sq_nonneg (F t 10)]
  · -- G_e ≤ |M e|
    simp only [hPi]
    rw [e8]
    have h := mul_nrm_le (c := 100) (p := 1) (q := 0) (r := F t 9) (s := F t 8) (by norm_num)
      (by nlinarith [sq_nonneg (F t 8)])
    have h1 : nrm ![(1 : ℝ), 0] = 1 := by simp [nrm]
    rw [h1] at h
    linarith
  · -- A √(1 - σ²) - N σ ≥ g
    linarith
  · -- the cone condition
    have hS : (6 : ℝ) ≤
        3 * (3 * Real.sqrt (1 - (1 / 10000000 : ℝ) ^ 2) - 4 * (1 / 10000000)) := by linarith
    have h1 : (3 / 10 : ℝ) ^ 1 * (1 / 10000000) /
          (3 * (3 * Real.sqrt (1 - (1 / 10000000 : ℝ) ^ 2) - 4 * (1 / 10000000))) ≤
        (3 / 10 : ℝ) ^ 1 * (1 / 10000000) / 6 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hS
    have h2 : (3 / 10 : ℝ) ^ 1 * (1 / 10000000) / 6 + (3 / 10 : ℝ) ^ 8 / (100 * 100) ≤
        1 / 10000000 := by norm_num
    linarith

theorem sqrt609_sq : Real.sqrt 609 ^ 2 = 609 := Real.sq_sqrt (by norm_num)

theorem sqrt609_bounds : 24 ≤ Real.sqrt 609 ∧ Real.sqrt 609 ≤ 25 := by
  have h0 := Real.sqrt_nonneg (609 : ℝ)
  have h2 := sqrt609_sq
  constructor <;> nlinarith

/-- `x₋` is a fixed point of the delay form. -/
theorem xminus_fixed : 1 - 7 / 5 * xminus ^ 2 + 3 / 10 * xminus = xminus := by
  unfold xminus
  linear_combination (-(1 / 560 : ℝ)) * sqrt609_sq

theorem tminus_bounds : 3 ≤ -2 * (7 / 5) * xminus ∧ -2 * (7 / 5) * xminus ≤ 16 / 5 := by
  have h := sqrt609_bounds
  unfold xminus
  constructor <;> linarith [h.1, h.2]

/-- An orbit through the point `(x₋, x₋)` is constant. -/
theorem const_of_pt {x : ℤ → ℝ} (hx : IsOrbit (7 / 5) (3 / 10) x) {i : ℤ}
    (h : pt x i = (xminus, xminus)) : ∀ n : ℤ, x n = xminus := by
  have h1 : x (i - 1) = xminus := congrArg Prod.fst h
  have h2 : x i = xminus := congrArg Prod.snd h
  have key : ∀ n : ℤ, x (n - 1) = xminus ∧ x n = xminus := by
    intro n
    refine Int.inductionOn' (motive := fun n => x (n - 1) = xminus ∧ x n = xminus) n i
      ⟨h1, h2⟩ ?_ ?_
    · rintro k - ⟨hk1, hk2⟩
      refine ⟨by rw [add_sub_cancel_right]; exact hk2, ?_⟩
      rw [hx k, hk1, hk2]
      exact xminus_fixed
    · rintro k - ⟨hk1, hk2⟩
      refine ⟨?_, hk1⟩
      have h := hx (k - 1)
      rw [sub_add_cancel, hk2, hk1] at h
      linarith [xminus_fixed]
  exact fun n => (key n).2

theorem inputs_can_hold_block' :
    Inputs (7 / 5) (3 / 10) 8 (3 / 2) (1 / 10000000) (3 / 2) 1 exE exC exB ∧
      ((3 / 2 : ℝ), (0 : ℝ)) ∈ exE ∧
      (∃ x : ℤ → ℝ, IsOrbit (7 / 5) (3 / 10) x ∧ IsBounded x ∧ pt x 0 ∈ exB 1) ∧
      (∃ x : ℤ → ℝ, IsOrbit (7 / 5) (3 / 10) x ∧ (∀ n : ℤ, x (n + ((1 : ℕ) : ℤ)) = x n) ∧
        pt x 0 ∈ exC) := by
  refine ⟨⟨⟨by norm_num, by norm_num, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
  · -- cover
    intro z _ _
    by_cases hE : z ∈ exE
    · exact Or.inl hE
    · by_cases hB : z ∈ exB 1
      · exact Or.inr (Or.inr ⟨1, le_rfl, hB⟩)
      · refine Or.inr (Or.inl ?_)
        show z ∈ (exE ∪ exB 1)ᶜ
        exact fun h => h.elim hE hB
  · -- empty: the bound on bounded orbits with R = 10/7
    intro x hx hbd i hmem
    have hb := orbit_bound' (a := 7 / 5) (b := 3 / 10) (R := 10 / 7) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hx hbd
    have hmem' : 10 / 7 < |x (i - 1)| ∨ 10 / 7 < |x i| := hmem
    rcases hmem' with h | h
    · exact absurd (hb (i - 1)) (not_le.mpr h)
    · exact absurd (hb i) (not_le.mpr h)
  · -- block: only at the fixed point, with length 1
    intro ℓ _ x hx _ i hmem
    by_cases h1 : ℓ = 1
    · subst h1
      have hpt : pt x i = (xminus, xminus) := by simpa [exB] using hmem
      have hc := const_of_pt hx hpt
      exact block_const tminus_bounds.1 tminus_bounds.2 (fun j => by simp [D, D0, hc j]) i
    · simp [exB, h1] at hmem
  · -- the search at period 1: both fixed points have |tr| > 7/10
    intro p hp hpN x hx hper _
    obtain rfl : p = 1 := by omega
    exact inputs_can_hold'.searched 1 le_rfl le_rfl x hx hper (Set.mem_univ _)
  · -- E meets the root square
    show (10 / 7 : ℝ) < |(3 / 2 : ℝ)| ∨ (10 / 7 : ℝ) < |(0 : ℝ)|
    left
    rw [abs_of_pos (by norm_num)]
    norm_num
  · -- B 1 holds a point of a bounded orbit
    exact ⟨fun _ => xminus, fun _ => xminus_fixed.symm, ⟨|xminus|, fun _ => le_rfl⟩,
      by simp [exB, pt]⟩
  · -- C holds a point of an orbit of period 1: the positive fixed point
    have hs := sqrt609_bounds
    refine ⟨fun _ => (-7 + Real.sqrt 609) / 28, fun n => ?_, fun n => rfl, ?_⟩
    · show (-7 + Real.sqrt 609) / 28 =
        1 - 7 / 5 * ((-7 + Real.sqrt 609) / 28) ^ 2 + 3 / 10 * ((-7 + Real.sqrt 609) / 28)
      linear_combination (1 / 560 : ℝ) * sqrt609_sq
    · show ((-7 + Real.sqrt 609) / 28, (-7 + Real.sqrt 609) / 28) ∈ (exE ∪ exB 1)ᶜ
      rintro (h | h)
      · have h' : 10 / 7 < |(-7 + Real.sqrt 609) / 28| ∨ 10 / 7 < |(-7 + Real.sqrt 609) / 28| := h
        rw [abs_of_pos (by linarith [hs.1])] at h'
        rcases h' with h' | h' <;> linarith [hs.2]
      · have h' : ((-7 + Real.sqrt 609) / 28, (-7 + Real.sqrt 609) / 28) = (xminus, xminus) := by
          simpa [exB] using h
        have h'' := congrArg Prod.fst h'
        simp only [xminus] at h''
        linarith [hs.1]

end Henon
