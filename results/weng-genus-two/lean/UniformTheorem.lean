module

public import CompositionBounds
public import MasterRecurrence
public import OrdinaryWeights
public import RatioBounds
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform bounds for the actual genus-two rank coefficients

The composition sums give the marked-mass recurrence, signed mass errors, and
weighted bounds. The exact ordinary Artin numerator supplies the zeta factor
in the ratio of successive Weyl volumes.
-/

@[expose] public section

namespace WengGenusTwo.UniformTheorem

open scoped BigOperators
open CompositionBounds

noncomputable section

private theorem sum_reflected_splits (m : ℕ) (f : ℕ → ℚ) :
    (∑ i ∈ Finset.Ico 1 m, f i) = ∑ j ∈ Finset.Ico 1 m, f (m - j) := by
  simpa only [show m + 1 - m = 1 by omega, Nat.add_sub_cancel] using
    (Finset.sum_Ico_reflect f 1 (m := m) (n := m) (by omega)).symm

private def actualRecurrence {q u w : ℚ} (hv : ∀ j > 0, 0 < v q u w j) :
    MasterRecurrence.Recurrence (kernel edgeFactor (v q u w)) where
  mass := C edgeFactor (v q u w)
  marked := H edgeFactor (v q u w)
  mass_eq m hm := by
    rw [C_recurrence _ _ (fun j hj => (hv j hj).ne') hm]
    congr 1
    rw [sum_reflected_splits m (fun i => kernel edgeFactor (v q u w) i (m - i) *
      C edgeFactor (v q u w) (m - i))]
    apply Finset.sum_congr rfl
    intro j hj
    have hjm := (Finset.mem_Ico.mp hj).2
    simp only [show m - (m - j) = j by omega]
  marked_eq m hm := by
    rw [H_recurrence _ _ (fun j hj => (hv j hj).ne') hm]
    rw [sum_reflected_splits m (fun i => kernel edgeFactor (v q u w) i (m - i) *
      (C edgeFactor (v q u w) (m - i) + H edgeFactor (v q u w) (m - i)))]
    apply Finset.sum_congr rfl
    intro j hj
    have hjm := (Finset.mem_Ico.mp hj).2
    simp only [show m - (m - j) = j by omega]

private theorem actual_kernel_nonneg {q u w : ℚ} (hv : ∀ j > 0, 0 < v q u w j)
    (i j : ℕ) : 0 ≤ kernel edgeFactor (v q u w) i j := by
  have hv₀ (k : ℕ) : 0 ≤ v q u w k := by
    by_cases hk : k = 0
    · simp [hk, v]
    · exact (hv k (Nat.pos_of_ne_zero hk)).le
  have hκ : 0 ≤ edgeFactor := by norm_num [edgeFactor]
  exact div_nonneg (mul_nonneg (mul_nonneg hκ (hv₀ i)) (hv₀ j)) (hv₀ (i + j))

/-- The two caps on marked mass at adjacent ranks in the uniform region. -/
theorem marked_caps {q u w : ℚ} (hq : 2 ≤ q) (hv : ∀ j > 0, 0 < v q u w j)
    (hdyadic : ∀ i j, 1 ≤ i → 1 ≤ j →
      kernel edgeFactor (v q u w) i j ≤ (2 / q) * MasterRecurrence.weight i j)
    (hlarge : 64 ≤ q → ∀ i j, 1 ≤ i → 1 ≤ j →
      kernel edgeFactor (v q u w) i j ≤ (8 / 3) / q ^ (i + j - 1))
    {n : ℕ} (hrange : 13 ≤ n ∨ 64 ≤ q ∧ 4 ≤ n) :
    q * H edgeFactor (v q u w) (n - 1) ≤ 1 / 6 ∧
      H edgeFactor (v q u w) n ≤ 1 / 32 := by
  let R := actualRecurrence hv
  have hmarked (m : ℕ) : R.marked m = H edgeFactor (v q u w) m := rfl
  have hnonneg := actual_kernel_nonneg hv
  have hqpos : 0 < q := by linarith
  rcases hrange with hn | ⟨hqlarge, hn⟩
  · obtain ⟨h12, htail⟩ := R.marked_bounds_small hq hnonneg hdyadic
    have hnow := htail n hn
    rw [hmarked] at h12 hnow
    refine ⟨?_, ?_⟩
    · by_cases hprev : n - 1 = 12
      · simpa only [hprev] using h12
      · have h := htail (n - 1) (by omega)
        rw [hmarked] at h
        exact h.trans (by norm_num)
    · rw [mul_comm] at hnow
      exact ((le_div_iff₀ hqpos).2 hnow).trans (by
        apply (div_le_iff₀ hqpos).2
        linarith)
  · have hsplit (m j : ℕ) (hj : j ∈ MasterRecurrence.parts m) :
        kernel edgeFactor (v q u w) (m - j) j ≤ (8 / 3) / q ^ (m - 1) := by
      obtain ⟨hj1, hjm⟩ := Finset.mem_Ico.mp hj
      simpa only [Nat.sub_add_cancel hjm.le] using hlarge hqlarge (m - j) j (by omega) hj1
    have hprev := R.marked_bound_large hqlarge hnonneg hsplit (n - 1) (by omega)
    have hnow := R.marked_bound_large hqlarge hnonneg hsplit n (by omega)
    rw [hmarked] at hprev hnow
    refine ⟨hprev.trans (by norm_num), ?_⟩
    rw [mul_comm] at hnow
    exact ((le_div_iff₀ hqpos).2 hnow).trans (by
      apply (div_le_iff₀ hqpos).2
      linarith)

private theorem volume_succ (q u w : ℚ) {m : ℕ} (hm : 0 < m) :
    v q u w (m + 1) = completedArtin q u w (q ^ (m + 1))⁻¹ * v q u w m := by
  simp only [v, ite_eq_right hm.ne', ite_eq_right (Nat.succ_ne_zero m),
    Finset.prod_Icc_succ_top (a := 2) (b := m) (by omega)]
  ring

private theorem completedArtin_cast (q u w Q : ℚ) :
    (completedArtin q u w Q⁻¹ : ℝ) = (Q : ℝ) *
      RatioBounds.artinZeta (q : ℝ) (u : ℝ) (w : ℝ) (1 / (Q : ℝ)) := by
  simp only [completedArtin, RatioBounds.artinZeta, numerator, Rat.cast_mul,
    Rat.cast_sub, Rat.cast_pow, Rat.cast_inv, Rat.cast_add, Rat.cast_one,
    div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- The exact signed masses and marked caps imply the strict bounds for
`rankCoefficients` and positivity of its normalizing mass. -/
theorem rank_coefficients_of_kernels {q u w : ℚ} (hq : 2 ≤ q)
    (hN₀ : 0 ≤ q + 1 + u) (hN : q + 1 + u ≤ 2 * (q + 1))
    (hw₀ : -2 * q ≤ w) (hw₁ : w ≤ 6 * q)
    (hv : ∀ j > 0, 0 < v q u w j)
    (hdyadic : ∀ i j, 1 ≤ i → 1 ≤ j →
      kernel edgeFactor (v q u w) i j ≤ (2 / q) * MasterRecurrence.weight i j)
    (hlarge : 64 ≤ q → ∀ i j, 1 ≤ i → 1 ≤ j →
      kernel edgeFactor (v q u w) i j ≤ (8 / 3) / q ^ (i + j - 1))
    {n : ℕ} (hrange : 13 ≤ n ∨ 64 ≤ q ∧ 4 ≤ n) :
    let c := rankCoefficients q u w n
    0 < mass q u w (n - 1) ∧
      |(c.1 : ℝ)| < Real.sqrt ((q : ℝ) ^ n) / 2 ∧
      |(c.2 : ℝ)| < (q : ℝ) ^ n / 2 := by
  have hn4 : 4 ≤ n := by rcases hrange with hn | ⟨_, hn⟩ <;> omega
  have hn : 0 < n := by omega
  let m := n - 1
  have hm : 0 < m := by omega
  have hsucc : m + 1 = n := by omega
  let Q := q ^ n
  let Hm := H edgeFactor (v q u w) m
  let Hn := H edgeFactor (v q u w) n
  let d := q / Q * Hm
  let convolution := ∑ k ∈ Finset.Ico 1 m, lastWeighted q u w k * mass q u w (m - k)
  let A := q + 1 + u + (firstWeighted q u w m - lastWeighted q u w m - convolution) / mass q u w m
  let B := mass q u w n / mass q u w m
  have hqpos : 0 < q := by linarith
  have hinv : (q ^ m)⁻¹ = q / Q := by
    simp only [Q, ← hsucc, pow_succ, div_eq_mul_inv, mul_inv_rev]
    field_simp
  have hHm : 0 ≤ Hm := H_nonneg hv hm
  have ⟨hcap, hHn⟩ : q * Hm ≤ 1 / 6 ∧ Hn ≤ 1 / 32 := marked_caps hq hv hdyadic hlarge hrange
  have hem : |massError q u w m| ≤ d := by
    simpa only [hinv] using abs_massError_le hq hv hm
  have hen : |massError q u w n| ≤ Hn / Q := by
    simpa only [Hn, Q, div_eq_mul_inv, mul_comm] using abs_massError_le hq hv hn
  have hMm := mass_eq_of_error (hv m hm).ne'
  have hMn := mass_eq_of_error (hv n hn).ne'
  have hF : |firstWeighted q u w m - Q * mass q u w m| ≤ Q * v q u w m * d := by
    simpa only [hsucc, hinv] using abs_firstWeighted_sub_le hq hv hm
  have hD : |lastWeighted q u w m| ≤ v q u w m * (q / Q + d / q) := by
    simpa only [hinv] using abs_lastWeighted_le_sharp hq hv hm
  have hC : |convolution| ≤ v q u w m * (Hm / q) := abs_mixed_sum_le hq hv hm
  have hVr : v q u w n = completedArtin q u w Q⁻¹ * v q u w m := by
    simpa only [hsucc] using volume_succ q u w hm
  have hV : (v q u w n : ℝ) = (Q : ℝ) * RatioBounds.artinZeta (q : ℝ) (u : ℝ)
      (w : ℝ) (1 / (Q : ℝ)) * (v q u w m : ℝ) := by
    rw [hVr, Rat.cast_mul, completedArtin_cast]
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hcastQ : (Q : ℝ) = (q : ℝ) ^ n := by simp [Q]
  have hscale : (2048 : ℝ) * (q : ℝ) ^ 2 ≤ (Q : ℝ) := by
    rw [hcastQ]
    apply RatioBounds.scale_of_ranges hqR
    rcases hrange with hn | ⟨hqlarge, hn⟩
    · exact Or.inl hn
    · exact Or.inr ⟨by exact_mod_cast hqlarge, hn⟩
  have hd : (d : ℝ) = (q : ℝ) / (Q : ℝ) * (Hm : ℝ) := by simp [d]
  obtain ⟨hQR, hρ, _⟩ := RatioBounds.field_ratios hqR hscale
  have hvR : 0 < (v q u w m : ℝ) := by exact_mod_cast hv m hm
  have hHmR : 0 ≤ (Hm : ℝ) := by exact_mod_cast hHm
  have hcapR : (q : ℝ) * (Hm : ℝ) ≤ 1 / 6 := by
    have h : ((q * Hm : ℚ) : ℝ) ≤ ((1 / 6 : ℚ) : ℝ) := Rat.cast_le.mpr hcap
    simpa using h
  have hHnR : (Hn : ℝ) ≤ 1 / 32 := by
    have h : (Hn : ℝ) ≤ ((1 / 32 : ℚ) : ℝ) := Rat.cast_le.mpr hHn
    simpa using h
  have hδ := (RatioBounds.small_mass_factors hqR hQR hHmR hcapR hρ hd).2.2.2
  have hδq : 0 < 1 - d := by exact_mod_cast hδ
  have hMpos : 0 < mass q u w m := by
    rw [hMm]
    exact mul_pos (hv m hm) (by have := (abs_le.mp hem).1; linarith)
  have hc : rankCoefficients q u w n = (A - Q - 1, (Q - 1) * B + 2 * Q - (Q + 1) * A) := by
    simp only [rankCoefficients, ite_eq_right (show n ≠ 1 by omega), A, B, Q, m, convolution]
  dsimp only
  rw [hc]
  refine ⟨hMpos, ?_⟩
  rw [← hcastQ]
  exact RatioBounds.uniform_coefficient_bounds_from_artin (Q := (Q : ℝ)) (A := (A : ℝ)) (B := (B : ℝ))
    (F := (firstWeighted q u w m : ℝ)) (D := (lastWeighted q u w m : ℝ))
    (C := (convolution : ℝ)) (Vn := (v q u w n : ℝ))
    (Mm := (mass q u w m : ℝ)) (Mn := (mass q u w n : ℝ))
    (em := (massError q u w m : ℝ)) (en := (massError q u w n : ℝ)) (Hn := (Hn : ℝ))
    hqR hscale (by exact_mod_cast hN₀) (by exact_mod_cast hN)
    (by exact_mod_cast hw₀) (by exact_mod_cast hw₁) hvR hHmR hcapR
    hHnR hd (by exact_mod_cast hem) (by exact_mod_cast hen)
    (by simp [A]) (by simp [B]) hV
    (by exact_mod_cast hMm) (by exact_mod_cast hMn) (by exact_mod_cast hF)
    (by exact_mod_cast hD) (by exact_mod_cast hC) (by push_cast; rfl) (by push_cast; rfl)

/-- Uniform coefficient and mass bounds from ordinary genus-two point-count
and Artin data. This statement allows rational parameters, hence in particular
every integral field order and all integral Artin coefficients. -/
theorem rank_coefficients_of_ordinary {q u w : ℚ} (h : OrdinaryWeights.Inputs q u w)
    {n : ℕ} (hrange : 13 ≤ n ∨ 64 ≤ q ∧ 4 ≤ n) :
    let c := rankCoefficients q u w n
    0 < mass q u w (n - 1) ∧
      |(c.1 : ℝ)| < Real.sqrt ((q : ℝ) ^ n) / 2 ∧
      |(c.2 : ℝ)| < (q : ℝ) ^ n / 2 := by
  have hN₀ : 0 ≤ q + 1 + u := by rw [← h.n1_eq]; positivity
  have hN : q + 1 + u ≤ 2 * (q + 1) := by rw [← h.n1_eq]; exact h.n1_le
  have hw₀ : -2 * q ≤ w := by linarith [h.weil.2.2.1]
  exact rank_coefficients_of_kernels h.q_ge hN₀ hN hw₀ h.b_le
    (fun j _ => h.v_pos j) h.kernel_le_dyadic h.kernel_le_large hrange

/-- Construct the ordinary inputs from the integral Artin identification
and the two point-count inequalities over the quadratic extension. -/
def ordinaryInputsForCurve {F : FieldOrder} (X : Curve F) {a b : ℤ}
    (ha : X.artinA = (a : ℚ)) (hb : X.artinB = (b : ℚ)) (hweil : WeilEnvelope F.q a b)
    (hN₂ : (X.N₂ : ℚ) ≤ 2 * ((F.q : ℚ) ^ 2 + 1)) (hN₁N₂ : X.N₁ ≤ X.N₂) :
    OrdinaryWeights.Inputs (F.q : ℚ) X.artinA X.artinB where
  q_ge := by
    have hq : 2 ≤ F.q := F.prime.two_le.trans (Nat.le_self_pow F.exponent_pos.ne' F.p)
    exact_mod_cast hq
  N₁ := X.N₁
  N₂ := X.N₂
  n1_eq := by unfold Curve.artinA; ring
  n2_eq := by unfold Curve.artinB; ring
  n1_le := by
    have hA : (X.artinA : ℚ) ≤ (F.q : ℚ) + 1 := by
      rw [ha]
      exact_mod_cast (abs_le.mp hweil.1).2
    unfold Curve.artinA at hA
    linarith
  n2_le := hN₂
  n1_le_n2 := hN₁N₂
  weil := by rw [ha, hb]; exact hweil.2.2.2.2
  b_le := by rw [hb]; exact_mod_cast hweil.2.2.1
  jac_pos := by
    rw [ha, hb]
    have hJ : (0 : ℚ) < ((numerator (F.q : ℤ) a b 1 : ℤ) : ℚ) := by
      exact_mod_cast hweil.2.2.2.1
    simpa only [numerator, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_one,
      Int.cast_natCast] using hJ

/-- Uniform coefficient and mass bounds for the actual coefficients computed
from a curve's first two point counts. -/
theorem rank_coefficients_for_curve {F : FieldOrder} (X : Curve F) {a b : ℤ}
    (ha : X.artinA = (a : ℚ)) (hb : X.artinB = (b : ℚ)) (hweil : WeilEnvelope F.q a b)
    (hN₂ : (X.N₂ : ℚ) ≤ 2 * ((F.q : ℚ) ^ 2 + 1)) (hN₁N₂ : X.N₁ ≤ X.N₂)
    {n : ℕ} (hrange : 13 ≤ n ∨ 64 ≤ F.q ∧ 4 ≤ n) :
    let c := rankCoefficients (F.q : ℚ) X.artinA X.artinB n
    0 < mass (F.q : ℚ) X.artinA X.artinB (n - 1) ∧
      |(c.1 : ℝ)| < Real.sqrt ((F.q : ℝ) ^ n) / 2 ∧
      |(c.2 : ℝ)| < (F.q : ℝ) ^ n / 2 := by
  have hrange' : 13 ≤ n ∨ 64 ≤ (F.q : ℚ) ∧ 4 ≤ n := by
    rcases hrange with hn | ⟨hq, hn⟩
    · exact Or.inl hn
    · exact Or.inr ⟨by exact_mod_cast hq, hn⟩
  simpa using rank_coefficients_of_ordinary (ordinaryInputsForCurve X ha hb hweil hN₂ hN₁N₂) hrange'

/-- The coefficient conclusion in the form of `Inputs.uniformEstimate`. -/
theorem uniform_estimate_for_curve {F : FieldOrder} (X : Curve F) {a b : ℤ}
    (ha : X.artinA = (a : ℚ)) (hb : X.artinB = (b : ℚ)) (hweil : WeilEnvelope F.q a b)
    (hN₂ : (X.N₂ : ℚ) ≤ 2 * ((F.q : ℚ) ^ 2 + 1)) (hN₁N₂ : X.N₁ ≤ X.N₂)
    {n : ℕ} (hrange : 13 ≤ n ∨ 64 ≤ F.q ∧ 4 ≤ n) :
    let c := rankCoefficients (F.q : ℚ) X.artinA X.artinB n
    |(c.1 : ℝ)| < Real.sqrt ((F.q : ℝ) ^ n) / 2 ∧
      |(c.2 : ℝ)| < (F.q : ℝ) ^ n / 2 :=
  (rank_coefficients_for_curve X ha hb hweil hN₂ hN₁N₂ hrange).2

end

end WengGenusTwo.UniformTheorem
