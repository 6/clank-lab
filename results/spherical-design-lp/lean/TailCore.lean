import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace NikovaTail

def tailFactor (e : ℕ) : ℝ := 2 ^ (2 * e - 1)

/-- The integrand estimate holds for every degree in the high tail. The variable
    `z` is the modulus of the Laplace integrand before exponentiation. -/
theorem laplace_power_bound {e l : ℕ} (hl : 4 * e ≤ l) {t u z : ℝ}
    (ht : t ^ 2 ≤ 1) (hu : u ^ 2 ≤ 1) (hz : 0 ≤ z)
    (hmod : z ^ 2 = t ^ 2 + (1 - t ^ 2) * u ^ 2) :
    z ^ l ≤ tailFactor e * (t ^ (4 * e) + u ^ (4 * e)) := by
  have hmod_le_one : z ^ 2 ≤ 1 := by
    rw [hmod]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hu)]
  have hz_one : z ≤ 1 := by
    nlinarith [sq_nonneg (z - 1)]
  have hmod_le_sum : z ^ 2 ≤ t ^ 2 + u ^ 2 := by
    rw [hmod]
    nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg u)]
  have hExp : 4 * e = 2 * (2 * e) := by omega
  calc
    z ^ l ≤ z ^ (4 * e) := pow_le_pow_of_le_one hz hz_one hl
    _ = (z ^ 2) ^ (2 * e) := by rw [hExp, pow_mul]
    _ ≤ (t ^ 2 + u ^ 2) ^ (2 * e) := pow_le_pow_left₀ (sq_nonneg z) hmod_le_sum _
    _ ≤ tailFactor e * ((t ^ 2) ^ (2 * e) + (u ^ 2) ^ (2 * e)) :=
      add_pow_le (sq_nonneg t) (sq_nonneg u) (2 * e)
    _ = tailFactor e * (t ^ (4 * e) + u ^ (4 * e)) := by simp only [← pow_mul, hExp]

/-- Passing the Laplace moment estimate through the interior quadrature.
    `hQuad` is endpoint-inclusive exactness at degree `2 * e`. -/
theorem interior_abs_le {ι : Type*} (s : Finset ι) (ρ t P : ι → ℝ)
    {e : ℕ} {w r T₂ U₄ : ℝ}
    (hw : 0 ≤ w) (hr : 0 ≤ r) (hU : 0 ≤ U₄)
    (hρ : ∀ i ∈ s, 0 ≤ ρ i) (ht : ∀ i ∈ s, |t i| ≤ r)
    (hMass : w + ∑ i ∈ s, ρ i = 1)
    (hQuad : w + ∑ i ∈ s, ρ i * t i ^ (2 * e) = T₂)
    (hLaplaceBound : ∀ i ∈ s, |P i| ≤ tailFactor e * (t i ^ (4 * e) + U₄)) :
    (∑ i ∈ s, ρ i * |P i|) ≤ tailFactor e * (r ^ (2 * e) * T₂ + U₄) := by
  have hρSum : ∑ i ∈ s, ρ i ≤ 1 := by linarith
  have hMoment : ∑ i ∈ s, ρ i * t i ^ (2 * e) ≤ T₂ := by linarith
  have hEven (i : ι) : t i ^ (2 * e) = |t i| ^ (2 * e) := by
    rw [pow_mul, pow_mul, sq_abs]
  have htPow (i : ι) (hi : i ∈ s) : t i ^ (4 * e) ≤ r ^ (2 * e) * t i ^ (2 * e) := by
    have hDegree : 4 * e = 2 * e + 2 * e := by omega
    have hAbsPow : t i ^ (2 * e) ≤ r ^ (2 * e) := by
      rw [hEven i]
      exact pow_le_pow_left₀ (abs_nonneg _) (ht i hi) _
    rw [hDegree, pow_add]
    exact mul_le_mul_of_nonneg_right hAbsPow (by rw [hEven]; exact pow_nonneg (abs_nonneg _) _)
  have hFactor : 0 ≤ tailFactor e := pow_nonneg (by norm_num) _
  calc
    (∑ i ∈ s, ρ i * |P i|) ≤ ∑ i ∈ s, ρ i * (tailFactor e * (t i ^ (4 * e) + U₄)) := by
      exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hLaplaceBound i hi) (hρ i hi)
    _ ≤ ∑ i ∈ s, ρ i * (tailFactor e * (r ^ (2 * e) * t i ^ (2 * e) + U₄)) := by
      exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add_left (htPow i hi) _) hFactor) (hρ i hi)
    _ = tailFactor e * (r ^ (2 * e) * (∑ i ∈ s, ρ i * t i ^ (2 * e)) + (∑ i ∈ s, ρ i) * U₄) := by
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ tailFactor e * (r ^ (2 * e) * T₂ + U₄) := by
      apply mul_le_mul_of_nonneg_left _ hFactor
      exact add_le_add (mul_le_mul_of_nonneg_left hMoment (pow_nonneg hr _))
        (by simpa using mul_le_mul_of_nonneg_right hρSum hU)

/-- Strict positivity when the two normalized contributions each fit the
    common envelope at degree parameter `e ≥ 2`. Here `M` is the inverse
    of the endpoint weight. -/
theorem pole_plus_interior_pos {ι : Type*} (s : Finset ι) (ρ P : ι → ℝ)
    {e : ℕ} {M r T₂ U₄ : ℝ} (he : 2 ≤ e) (hM : 0 < M)
    (hρ : ∀ i ∈ s, 0 ≤ ρ i)
    (hTail : (∑ i ∈ s, ρ i * |P i|) ≤ tailFactor e * (r ^ (2 * e) * T₂ + U₄))
    (hTEnvelope : M * tailFactor e * (r ^ (2 * e) * T₂) ≤ (33 / 64 : ℝ) ^ e)
    (hUEnvelope : M * tailFactor e * U₄ ≤ (33 / 64 : ℝ) ^ e) :
    0 < M⁻¹ + ∑ i ∈ s, ρ i * P i := by
  have hNeg : -(∑ i ∈ s, ρ i * |P i|) ≤ ∑ i ∈ s, ρ i * P i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i hi => by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_abs_le _) (hρ i hi)
  have hEnvelope : (33 / 64 : ℝ) ^ e ≤ (33 / 64 : ℝ) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) he
  have hNormalized : M * (∑ i ∈ s, ρ i * |P i|) < 1 := by
    calc
      M * (∑ i ∈ s, ρ i * |P i|) ≤ M * (tailFactor e * (r ^ (2 * e) * T₂ + U₄)) :=
        mul_le_mul_of_nonneg_left hTail hM.le
      _ = M * tailFactor e * (r ^ (2 * e) * T₂) + M * tailFactor e * U₄ := by ring
      _ ≤ (33 / 64 : ℝ) ^ e + (33 / 64 : ℝ) ^ e := add_le_add hTEnvelope hUEnvelope
      _ ≤ (33 / 64 : ℝ) ^ 2 + (33 / 64 : ℝ) ^ 2 := add_le_add hEnvelope hEnvelope
      _ < 1 := by norm_num
  have hAbs : (∑ i ∈ s, ρ i * |P i|) < M⁻¹ := by
    apply lt_of_mul_lt_mul_left _ hM.le
    rwa [mul_inv_cancel₀ hM.ne']
  linarith

#print axioms laplace_power_bound
#print axioms interior_abs_le
#print axioms pole_plus_interior_pos

end NikovaTail
