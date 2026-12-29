import Mathlib.Topology.Algebra.Order.Group
import MIneq
import TheoremMChance
import TheoremMDefs

/-!
# Theorem M: limits 1 to 4 have no solution for any `β > 2`

The set `X` of the note is replaced by weights `χ i ∈ [0,1]` that make
`Ψ χ = γ/2·(∑ χ w)² - ∑ χ w c` largest; `γ = (1 + κ)²`, `κ = (t(1-t))²`.
-/

namespace TheoremM

open Finset

variable {ι κ : Type} [Fintype ι]

/-! ### Sums over pairs -/

lemma sum_sym {A B : ι → ι → ℝ} (h : ∀ i j, A i j + A j i ≤ B i j + B j i) :
    ∑ i, ∑ j, A i j ≤ ∑ i, ∑ j, B i j := by
  have h1 : ∑ i, ∑ j, (A i j + A j i) ≤ ∑ i, ∑ j, (B i j + B j i) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => h i j
  simp only [sum_add_distrib] at h1
  rw [sum_comm (f := fun i j => A j i), sum_comm (f := fun i j => B j i)] at h1
  linarith

lemma sum_mul_sum' (f g : ι → ℝ) : ∑ i, ∑ j, f i * g j = (∑ i, f i) * ∑ j, g j := (sum_mul_sum _ _ _ _).symm

section Pairs

variable [LinearOrder ι] {w χ : ι → ℝ} {e : ι → ι → ℝ}

/-- `∫∫_{j<i} e ≤ ½∫∫ e` -/
lemma pairs_half (hw : ∀ i, 0 ≤ w i) (es : ∀ i j, e i j = e j i) (e0 : ∀ i j, 0 ≤ e i j) :
    ∑ i, w i * ∑ j with j < i, w j * e i j ≤ ∑ i, ∑ j, w i * w j * e i j / 2 := by
  simp only [mul_sum, sum_filter]
  refine sum_sym fun i j => ?_
  have h : 0 ≤ w i * w j * e i j := mul_nonneg (mul_nonneg (hw i) (hw j)) (e0 i j)
  have h' : w j * w i * e j i = w i * w j * e i j := by rw [es j i]; ring
  rcases lt_trichotomy i j with g | rfl | g
  · rw [ite_eq_right g.asymm, ite_eq_left g]; linarith
  · rw [ite_eq_right (lt_irrefl _)]; linarith
  · rw [ite_eq_left g, ite_eq_right g.asymm]; linarith

/-- Step 2 of the note, the pairs: `∫_X x ≤ zD - z²/2 - ∫_X ω`. -/
lemma pairs_need (hw : ∀ i, 0 ≤ w i) (χ0 : ∀ i, 0 ≤ χ i) (χ1 : ∀ i, χ i ≤ 1) (es : ∀ i j, e i j = e j i)
    (e0 : ∀ i j, 0 ≤ e i j) :
    ∑ i, χ i * w i * ∑ j with j < i, w j * e i j ≤ ∑ i, ∑ j, χ i * w i * (w j * (e i j * (1 - χ j / 2))) := by
  simp only [mul_sum, sum_filter]
  refine sum_sym fun i j => ?_
  have h : 0 ≤ w i * w j * e i j := mul_nonneg (mul_nonneg (hw i) (hw j)) (e0 i j)
  have hr : χ i * w i * (w j * (e i j * (1 - χ j / 2))) + χ j * w j * (w i * (e j i * (1 - χ i / 2))) =
      w i * w j * e i j * (χ i + χ j - χ i * χ j) := by rw [es j i]; ring
  have g1 := mul_nonneg h (mul_nonneg (χ0 j) (sub_nonneg.2 (χ1 i)))
  have g2 := mul_nonneg h (mul_nonneg (χ0 i) (sub_nonneg.2 (χ1 j)))
  rw [hr]
  rcases lt_trichotomy i j with g | rfl | g
  · rw [ite_eq_right g.asymm, ite_eq_left g, es j i]; linarith
  · rw [ite_eq_right (lt_irrefl _)]
    have := mul_nonneg h (χ0 i)
    linarith
  · rw [ite_eq_left g, ite_eq_right g.asymm]; linarith

omit [LinearOrder ι] in
/-- Step 4 of the note: `∫_X ω ≤ ½∫∫(1 - e)`. -/
lemma pairs_closed (hw : ∀ i, 0 ≤ w i) (χ1 : ∀ i, χ i ≤ 1) (es : ∀ i j, e i j = e j i)
    (e1 : ∀ i j, e i j ≤ 1) :
    ∑ i, ∑ j, χ i * w i * (w j * ((1 - e i j) * (1 - χ j / 2))) ≤ ∑ i, ∑ j, w i * w j * (1 - e i j) / 2 := by
  refine sum_sym fun i j => ?_
  have h : 0 ≤ w i * w j * (1 - e i j) := mul_nonneg (mul_nonneg (hw i) (hw j)) (sub_nonneg.2 (e1 i j))
  have g := mul_nonneg h (mul_nonneg (sub_nonneg.2 (χ1 i)) (sub_nonneg.2 (χ1 j)))
  rw [es j i]
  linarith

end Pairs

/-! ### The weights `χ` -/

/-- The choice of `X`, and the two rows that follow from it (step 1 of the note). -/
lemma exists_best (w c : ι → ℝ) (γ : ℝ) : ∃ χ : ι → ℝ, (∀ i, 0 ≤ χ i) ∧ (∀ i, χ i ≤ 1) ∧
    ∀ φ : ι → ℝ, (∀ i, 0 ≤ φ i) → (∀ i, φ i ≤ 1) →
      γ / 2 * (∑ i, φ i * w i) ^ 2 - ∑ i, φ i * w i * c i ≤ γ / 2 * (∑ i, χ i * w i) ^ 2 - ∑ i, χ i * w i * c i := by
  have hc : Continuous fun φ : ι → ℝ => γ / 2 * (∑ i, φ i * w i) ^ 2 - ∑ i, φ i * w i * c i := by fun_prop
  obtain ⟨χ, hχ, hmax⟩ := (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).exists_isMaxOn
    ⟨0, ⟨le_rfl, zero_le_one⟩⟩ hc.continuousOn
  exact ⟨χ, fun i => hχ.1 i, fun i => hχ.2 i, fun φ h0 h1 => hmax ⟨fun i => h0 i, fun i => h1 i⟩⟩

/-! ### Two identities -/

lemma con_eq {t z q y : ℝ} (h : 1 - t ≠ 0) :
    z / (1 - t) * (1 - t) * (1 - t) * (y * (1 - z / (1 - t) * (1 + q) / 2)) = y * (z * (1 - t - z * (1 + q) / 2)) := by
  field_simp

lemma need_eq {t z q y : ℝ} (h : 1 - t ≠ 0) :
    z * t + (1 + kap t) ^ 2 * (z * q) ^ 2 / 2 - ((1 + kap t) ^ 2 - 1) * z ^ 2 / 2 +
      y * (z * (1 - t - z * (1 + q) / 2)) = z * NN t (z / (1 - t)) q y := by
  unfold NN
  generalize kap t = k
  field_simp
  ring

/-! ### The proof -/

variable [LinearOrder ι] [Fintype κ]

set_option maxHeartbeats 1000000 in
-- one long proof with many hypotheses in scope
/-- Theorem M in terms of `a = 1 - 2/β`. -/
theorem no_play (P : Play ι κ) {a τ : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) (τ0 : 0 ≤ τ) (hτ : 200 * τ ≤ a) :
    ¬ P.Limits a τ := by
  intro h
  obtain ⟨w, inner, S, e, x, c, s, inC, V, n, f, u, OF, OC⟩ := P
  obtain ⟨hw, hD1, S0, S1, hin, es, e0, e1, c0, hc, hx, rF, rC, s0, lF, lC, lS, V0, VC, VF, n0, f0, hd, u0, hu,
    herr, mesh⟩ := h
  simp only [Play.D, Play.N, Play.p] at *
  set D := ∑ i, w i with hD
  set t := 1 - D with ht
  -- both kinds of classes together
  set m : ι → ℝ := fun i => ∑ k, n i k with hm
  have split : ∀ i, (∑ k, if inC k then n i k else 0) + (∑ k, if inC k then 0 else n i k) = m i := fun i => by
    rw [← sum_add_distrib]; exact sum_congr rfl fun k _ => by split_ifs <;> simp
  have hM : ∑ k, V k ≤ 1 / 2 := by
    have : (∑ k, if inC k then V k else 0) + (∑ k, if inC k then 0 else V k) = ∑ k, V k := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun k _ => by split_ifs <;> simp
    linarith
  have m0 : ∀ i, 0 ≤ m i := fun i => sum_nonneg fun k _ => n0 i k
  -- limit 2, both lines
  have row : ∑ i, w i * c i + ∑ i, w i * m i ≤ (1 - a) / 2 + 2 * τ := by
    have : ∑ i, w i * c i + ∑ i, w i * m i =
        ∑ i, w i * ((if inner i then c i else 0) + ∑ k, if inC k then 0 else n i k) +
        ∑ i, w i * ((if inner i then 0 else c i) + ∑ k, if inC k then n i k else 0) := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← split i]; split_ifs <;> ring
    linarith
  -- limit 1
  have claim : ∀ i, 1 - m i - c i - 2 * τ ≤ ∑ j with j < i, w j * e i j := fun i => by
    linarith [hc i, hx i, split i]
  -- limit 3
  have leafrow : ∀ j, ∑ i, w i * (e i j * c i) ≤ (s j ^ 2 - a) / 2 + 3 * τ := fun j => by
    have : ∑ i, w i * (e i j * c i) = ∑ i, w i * (if inner i then e i j * c i else 0) +
        ∑ i, w i * (if inner i then 0 else e i j * c i) := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by split_ifs <;> simp
    linarith [lF j, lC j, lS j]
  have D0 : 0 ≤ D := sum_nonneg fun i _ => hw i
  -- `∫∫(1 - e) ≤ t²`
  have closed : ∑ i, ∑ j, w i * w j * (1 - e i j) / 2 ≤ t ^ 2 / 2 := by
    have h1 : ∑ i, w i * (1 - m i - c i - 2 * τ) ≤ ∑ i, ∑ j, w i * w j * e i j / 2 :=
      (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (claim i) (hw i)).trans (pairs_half hw es e0)
    have h2 : ∑ i, w i * (1 - m i - c i - 2 * τ) = D - ∑ i, w i * m i - ∑ i, w i * c i - 2 * τ * D := by
      rw [hD, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    have h3 : ∑ i, ∑ j, w i * w j * (1 - e i j) / 2 = D * D / 2 - ∑ i, ∑ j, w i * w j * e i j / 2 := by
      rw [hD, ← sum_mul_sum', sum_div, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_div, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    have h4 : τ * D ≤ τ * 1 := by gcongr
    rw [h3, ht]
    linarith
  -- the weights `χ`
  have t0 : 0 ≤ t := by linarith
  set K := 1 + kap t with hK
  have k0 : 0 ≤ kap t := sq_nonneg _
  have K1 : 1 ≤ K := by linarith
  have KK : 1 ≤ K ^ 2 := one_le_pow₀ K1
  obtain ⟨χ, χ0, χ1, best⟩ := exists_best w c (K ^ 2)
  have cw0 : ∀ i, 0 ≤ χ i * w i := fun i => mul_nonneg (χ0 i) (hw i)
  set z := ∑ i, χ i * w i with hz
  set Y := ∑ i, χ i * w i * c i with hY
  have z0 : 0 ≤ z := sum_nonneg fun i _ => cw0 i
  have Y0 : 0 ≤ Y := sum_nonneg fun i _ => mul_nonneg (cw0 i) (c0 i)
  have zD : z ≤ D := sum_le_sum fun i _ => by
    have := mul_le_mul_of_nonneg_right (χ1 i) (hw i); linarith
  set al := K ^ 2 / 2 * z ^ 2 - Y with hal
  -- `al ≥ a/2 - small`, from the inner leaves
  have al1 : a / 4 ≤ al := by
    have h1 := best (fun i => if inner i then 1 else 0) (fun i => by split_ifs <;> norm_num)
      (fun i => by split_ifs <;> norm_num)
    have e1 : ∑ i, (if inner i then (1 : ℝ) else 0) * w i = ∑ i, if inner i then w i else 0 :=
      sum_congr rfl fun i _ => by split_ifs <;> simp
    have h2 : ∑ i, (if inner i then (1 : ℝ) else 0) * w i * c i ≤ (S ^ 2 - a) / 2 + τ := by
      refine le_trans (sum_le_sum fun i _ => ?_) rF
      have p0 : 0 ≤ ∑ k, if inC k then 0 else n i k := sum_nonneg fun k _ => by
        split_ifs
        · exact le_rfl
        · exact n0 i k
      have := mul_nonneg (hw i) p0
      split_ifs <;> linarith
    rw [e1] at h1
    set I := ∑ i, if inner i then w i else 0 with hI
    have I0 : 0 ≤ I := sum_nonneg fun i _ => by
      split_ifs
      · exact hw i
      · exact le_rfl
    have h3 : S ^ 2 - 2 * τ ≤ I ^ 2 := by
      have : S * τ ≤ 1 * τ := by gcongr
      rcases le_total S τ with g | g
      · have : S * S ≤ S * τ := by gcongr
        linarith [sq_nonneg I]
      · have := pow_le_pow_left₀ (sub_nonneg.2 g) hin 2
        linarith [sq_nonneg τ]
    have h4 : I ^ 2 ≤ K ^ 2 * I ^ 2 := le_mul_of_one_le_left (sq_nonneg _) KK
    linarith
  have zpos : 0 < z := by
    rcases z0.eq_or_lt with g | g
    · rw [← g] at hal; linarith
    · exact g
  have t1 : t < 1 := by linarith
  have zt : z ≤ 1 - t := by linarith
  -- `q`
  set Q := √(2 * al) / K with hQ
  have Kpos : 0 < K := by linarith
  have Q0 : 0 ≤ Q := by positivity
  have Q2 : K ^ 2 * Q ^ 2 = 2 * al := by
    rw [hQ, div_pow, Real.sq_sqrt (by linarith)]; field_simp
  have Q1 : Q ≤ z := by
    refine le_of_sq_le_sq ?_ z0
    refine le_of_mul_le_mul_left ?_ (show 0 < K ^ 2 by positivity)
    linarith
  -- rows
  set ex : ι → ℝ := fun j => ∑ i, e i j * χ i * w i with hex
  set eo : ι → ℝ := fun j => ∑ i, e i j * (1 - χ i) * w i with heo
  set ω : ι → ℝ := fun j => D - z / 2 - eo j - ex j / 2 with hω
  have ex1 : ∀ j, ex j ≤ z := fun j => sum_le_sum fun i _ => by
    have := mul_le_mul_of_nonneg_right (e1 i j) (cw0 i); linarith
  have eo0 : ∀ j, 0 ≤ eo j := fun j => sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (e0 i j) (sub_nonneg.2 (χ1 i))) (hw i)
  have eo1 : ∀ j, eo j ≤ D - z := fun j => by
    rw [hD, hz, ← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    have := mul_le_mul_of_nonneg_right (e1 i j) (mul_nonneg (sub_nonneg.2 (χ1 i)) (hw i))
    linarith
  have srow : ∀ j, K ^ 2 * (eo j ^ 2 + 2 * z * eo j + max (ex j ^ 2 - Q ^ 2) 0) + (a - 6 * τ) ≤ s j ^ 2 := by
    intro j
    set A := ∑ i, e i j * χ i * w i * c i with hA
    set B := ∑ i, e i j * (1 - χ i) * w i * c i with hB
    have r1 : K ^ 2 / 2 * ex j ^ 2 - A ≤ al :=
      best (fun i => e i j * χ i) (fun i => mul_nonneg (e0 i j) (χ0 i))
        (fun i => (mul_le_mul (e1 i j) (χ1 i) (χ0 i) zero_le_one).trans_eq (one_mul 1))
    have r2 : K ^ 2 / 2 * (z + eo j) ^ 2 - (Y + B) ≤ al := by
      have := best (fun i => χ i + e i j * (1 - χ i))
        (fun i => add_nonneg (χ0 i) (mul_nonneg (e0 i j) (sub_nonneg.2 (χ1 i))))
        (fun i => by have := mul_le_mul_of_nonneg_right (e1 i j) (sub_nonneg.2 (χ1 i)); linarith)
      have g1 : ∑ i, (χ i + e i j * (1 - χ i)) * w i = z + eo j := by
        rw [hz, heo, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
      have g2 : ∑ i, (χ i + e i j * (1 - χ i)) * w i * c i = Y + B := by
        rw [hY, hB, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
      rwa [g1, g2] at this
    have A0 : 0 ≤ A := sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (e0 i j) (χ0 i)) (hw i)) (c0 i)
    have r3 : A + B = ∑ i, w i * (e i j * c i) := by
      rw [hA, hB, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
    have r4 : K ^ 2 * max (ex j ^ 2 - Q ^ 2) 0 ≤ 2 * A := by
      rcases max_cases (ex j ^ 2 - Q ^ 2) 0 with ⟨g, -⟩ | ⟨g, -⟩ <;> rw [g] <;> linarith
    linarith [leafrow j]
  -- the need of one leaf
  set Ω := D - z / 2 - Q / 2 with hΩ
  have Ω0 : 0 ≤ Ω := by linarith
  set ρ := K * √(D ^ 2 - Q ^ 2) with hρ
  have ρ0 : 0 ≤ ρ := by positivity
  have s1 : ∀ j, s j ≤ 1 := fun j => by linarith [hd j, sum_nonneg fun k (_ : k ∈ univ) => f0 j k]
  have need : ∀ j, ρ * (Ω - ω j) + (a - 6 * τ) / 2 * Ω ≤ s j * Ω := by
    intro j
    set A := eo j ^ 2 + 2 * z * eo j + max (ex j ^ 2 - Q ^ 2) 0 with hA
    have A0 : 0 ≤ A := by
      have := eo0 j
      have := le_max_right (ex j ^ 2 - Q ^ 2) 0
      positivity
    have b0 : 0 ≤ a - 6 * τ := by linarith
    have h1 : √(D ^ 2 - Q ^ 2) * (eo j + ex j / 2 - Q / 2) ≤ √A * Ω := leaf_bound zpos (eo0 j) (eo1 j) (ex1 j) Q0 Q1
    have h2 : Ω - ω j = eo j + ex j / 2 - Q / 2 := by rw [hΩ, hω]; ring
    set σ := K * √A with hσ
    have σ0 : 0 ≤ σ := by positivity
    have h3 : σ ^ 2 + (a - 6 * τ) ≤ s j ^ 2 := by
      rw [hσ, mul_pow, Real.sq_sqrt A0]; exact srow j
    have h4 : σ ≤ s j := le_of_sq_le_sq (by linarith) (s0 j)
    have h5 : σ + (a - 6 * τ) / 2 ≤ s j := by
      have := mul_le_mul_of_nonneg_left (show s j + σ ≤ 2 by linarith [s1 j]) (sub_nonneg.2 h4)
      linarith
    have h6 := mul_le_mul_of_nonneg_right h5 Ω0
    have h7 := mul_le_mul_of_nonneg_left h1 Kpos.le
    rw [h2]
    linarith
  -- the sum of `ω` over `X`
  set W := ∑ j, χ j * w j * ω j with hW
  have ωe : ∀ j, ω j = ∑ i, w i * ((1 - e j i) * (1 - χ i / 2)) := fun j => by
    rw [hω, hD, hz, hex, heo]
    simp only [sum_div]
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [es i j]; ring
  have W1 : W ≤ t ^ 2 / 2 := by
    refine le_trans (le_of_eq ?_) ((pairs_closed (χ := χ) hw χ1 es e1).trans closed)
    exact sum_congr rfl fun j _ => by rw [ωe j, mul_sum]
  have W0 : 0 ≤ W := sum_nonneg fun j _ => mul_nonneg (cw0 j) (by
    rw [ωe j]
    exact sum_nonneg fun i _ => mul_nonneg (hw i)
      (mul_nonneg (sub_nonneg.2 (e1 j i)) (by linarith [χ1 i])))
  -- `y`
  obtain ⟨y, y0, y1, yW, ys⟩ : ∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 ∧ y * (z * Ω) ≤ W ∧
      z * (ρ * (1 - y)) + z * ((a - 6 * τ) / 2) ≤ ∑ j, χ j * w j * s j := by
    have T : ρ * (z * Ω - W) + (a - 6 * τ) / 2 * (z * Ω) ≤ (∑ j, χ j * w j * s j) * Ω := by
      have h1 := sum_le_sum fun j (_ : j ∈ univ) => mul_le_mul_of_nonneg_left (need j) (cw0 j)
      have e1 : ∑ j, χ j * w j * (ρ * (Ω - ω j) + (a - 6 * τ) / 2 * Ω) =
          ρ * (z * Ω - W) + (a - 6 * τ) / 2 * (z * Ω) := by
        rw [hz, hW, sum_mul, ← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun j _ => by ring
      have e2 : ∑ j, χ j * w j * (s j * Ω) = (∑ j, χ j * w j * s j) * Ω := by
        rw [sum_mul]; exact sum_congr rfl fun j _ => by ring
      rwa [e1, e2] at h1
    have sb : z * ((a - 6 * τ) / 2) ≤ ∑ j, χ j * w j * s j := by
      rw [hz, sum_mul]
      refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (cw0 j)
      have h1 := srow j
      have h2 : 0 ≤ K ^ 2 * (eo j ^ 2 + 2 * z * eo j + max (ex j ^ 2 - Q ^ 2) 0) := by
        have := eo0 j
        have := le_max_right (ex j ^ 2 - Q ^ 2) 0
        positivity
      have h3 := mul_le_mul_of_nonneg_left (s1 j) (s0 j)
      linarith
    rcases le_or_gt (z * Ω) W with g | g
    · exact ⟨1, zero_le_one, le_rfl, by linarith, by linarith⟩
    · have p : 0 < z * Ω := W0.trans_lt g
      have pΩ : 0 < Ω := pos_of_mul_pos_right p z0
      refine ⟨W / (z * Ω), by positivity, (div_le_one p).2 g.le, by rw [div_mul_cancel₀ _ p.ne'], ?_⟩
      refine le_of_mul_le_mul_right ?_ pΩ
      refine le_trans (le_of_eq ?_) T
      field_simp
  -- the need for new vertices (step 2)
  set ν := ∑ i, χ i * w i * m i with hν
  set nn := z * t + al - (K ^ 2 - 1) * z ^ 2 / 2 + W with hnn
  have need2 : nn ≤ ν + 2 * τ * z := by
    have h1 := (sum_le_sum fun i (_ : i ∈ univ) => mul_le_mul_of_nonneg_left (claim i) (cw0 i)).trans
      (pairs_need hw χ0 χ1 es e0)
    have h2 : ∑ i, χ i * w i * (1 - m i - c i - 2 * τ) = z - ν - Y - 2 * τ * z := by
      rw [hν, hY, hz, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    have h3 : ∑ i, ∑ j, χ i * w i * (w j * (e i j * (1 - χ j / 2))) = z * (D - z / 2) - W := by
      have g1 : ∀ i, ∑ j, χ i * w i * (w j * (e i j * (1 - χ j / 2))) = χ i * w i * (D - z / 2) - χ i * w i * ω i := by
        intro i
        rw [ωe i, ← mul_sum, ← mul_sub]
        congr 1
        rw [hD, hz, sum_div, ← sum_sub_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun j _ => by ring
      rw [sum_congr rfl fun i _ => g1 i, sum_sub_distrib, ← sum_mul]
    rw [h2, h3] at h1
    rw [hnn, hal, ht]
    linarith
  -- chance (step 3)
  have ch : L6 ν ≤ z - ∑ j, χ j * w j * s j + 46 * τ * z := by
    have m2 : ∀ i, m i ≤ 2 := fun i => by
      have h1 : m i ≤ ∑ k, (f i k + max (n i k - f i k * u i k) 0) := by
        refine sum_le_sum fun k _ => ?_
        have uk : u i k ≤ 1 := by
          have g1 := hu i k
          have g2 : 0 ≤ ∑ j with j < i, w j * n j k := sum_nonneg fun j _ => mul_nonneg (hw j) (n0 j k)
          exact le_of_mul_le_mul_left (by linarith) (V0 k)
        have := mul_le_mul_of_nonneg_left uk (f0 i k)
        linarith [le_max_left (n i k - f i k * u i k) 0]
      rw [sum_add_distrib] at h1
      linarith [hd i, herr i, s0 i]
    have := chance_all (d := fun i => 1 - s i) hw χ0 χ1 n0 f0 V0 hM u0 hu τ0 (by linarith) mesh hd herr m2
    have g : ∑ i, χ i * w i * (1 - s i) = z - ∑ j, χ j * w j * s j := by
      rw [hz, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
    rwa [g] at this
  -- the last inequality
  set q := Q / z with hq
  have qz : z * q = Q := by rw [hq]; field_simp
  have q0 : 0 ≤ q := by positivity
  have q1 : q ≤ 1 := (div_le_one zpos).2 Q1
  have eΩ : 1 - t - z * (1 + q) / 2 = Ω := by rw [mul_add, mul_one, qz, hΩ, ht]; ring
  have hDt : 0 < 1 - t := by linarith
  have hcon : 2 * (z / (1 - t) * (1 - t) * (1 - t) * (y * (1 - z / (1 - t) * (1 + q) / 2))) ≤ t * t := by
    have : z / (1 - t) * (1 - t) * (1 - t) * (y * (1 - z / (1 - t) * (1 + q) / 2)) = y * (z * Ω) := by
      rw [← eΩ]; exact con_eq hDt.ne'
    rw [this]; linarith
  have c1 : z / (1 - t) ≤ 1 := (div_le_one hDt).2 zt
  have hG := G_nonneg t0 t1.le (div_pos zpos hDt) c1 q0 q1 y0 y1 hcon
  have fin := core hG t1 zpos zt q0 q1 y1
  rw [eΩ, qz, ← hK, show 1 - t = D by rw [ht]; ring] at fin
  set n1 := z * t + K ^ 2 * Q ^ 2 / 2 - (K ^ 2 - 1) * z ^ 2 / 2 + y * (z * Ω) with hn1
  have n10 : 0 ≤ n1 := by
    have g := NN_nonneg t0 t1.le (div_pos zpos hDt).le c1 q1 y0
    have : n1 = z * NN t (z / (1 - t)) q y := by
      rw [hn1, ← eΩ, ← qz, hK]; exact need_eq hDt.ne'
    rw [this]; exact mul_nonneg z0 g
  have n1ν : n1 ≤ ν + 2 * τ * z := by linarith
  have ν1 : ν ≤ 1 / 2 := by
    have h1 : ν ≤ ∑ i, w i * m i := sum_le_sum fun i _ => by
      have := mul_le_mul_of_nonneg_right (χ1 i) (mul_nonneg (hw i) (m0 i)); linarith
    have h2 : 0 ≤ ∑ i, w i * c i := sum_nonneg fun i _ => mul_nonneg (hw i) (c0 i)
    linarith
  have ν0 : 0 ≤ ν := sum_nonneg fun i _ => mul_nonneg (cw0 i) (m0 i)
  have lip : L6 n1 ≤ L6 ν + 20 * τ * z := by
    have z1 : z ≤ 1 := by linarith
    have h0 : 0 ≤ τ * z := by positivity
    have h1 : τ * z ≤ τ * 1 := by gcongr
    have := L6_lip ν0 ν1 (show 0 ≤ 2 * τ * z by linarith) (show 2 * τ * z ≤ 1 / 100 by linarith)
    have := L6_mono n10 n1ν
    linarith
  have last : z * (1 - ρ * (1 - y)) ≤ z - z * (ρ * (1 - y)) - z * ((a - 6 * τ) / 2) + 66 * τ * z := by linarith
  have : 0 < z * (a - 138 * τ) := mul_pos zpos (by linarith)
  linarith

/-- **Theorem M.** For every `β > 2`, limits 1 to 4, each up to an error `τ ≤ (1 - 2/β)/200`, have no solution:
for all `S`, all `t`, any number of inner and outer leaves and any number of classes. -/
theorem theorem_M {β τ : ℝ} (hβ : 2 < β) (τ0 : 0 ≤ τ) (hτ : τ ≤ (1 - 2 / β) / 200) (P : Play ι κ) :
    ¬ P.Limits (1 - 2 / β) τ := by
  have h1 : 2 / β < 1 := (div_lt_one (by linarith)).2 hβ
  have h2 : 0 < 2 / β := by positivity
  exact no_play P (by linarith) (by linarith) τ0 (by linarith)

end TheoremM
