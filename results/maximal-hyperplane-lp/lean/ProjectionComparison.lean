import CenteringQuartic
import Mathlib.LinearAlgebra.Pi

namespace SkrzypekMaximalHyperplanes

noncomputable section

open scoped BigOperators
open CenteringQuartic (centeredFourthPowerSum fourthPowerSum mean ratio)

set_option autoImplicit false

abbrev Vector14 := Fin 14 → ℝ

def sumAll : Vector14 →ₗ[ℝ] ℝ where
  toFun x := ∑ i, x i
  map_add' x y := Finset.sum_add_distrib
  map_smul' a x := by
    change (∑ i, a * x i) = a * ∑ i, x i
    exact (Finset.mul_sum _ _ _).symm

def sumFirst : Vector14 →ₗ[ℝ] ℝ where
  toFun x := ∑ i : Fin 13, x i.castSucc
  map_add' x y := Finset.sum_add_distrib
  map_smul' a x := by
    change (∑ i : Fin 13, a * x i.castSucc) = a * ∑ i : Fin 13, x i.castSucc
    exact (Finset.mul_sum _ _ _).symm

/-- A linear projection whose range is the kernel of the given functional. -/
def IsProjectionOnto (f : Vector14 →ₗ[ℝ] ℝ) (P : Vector14 →ₗ[ℝ] Vector14) : Prop :=
  (∀ x, f (P x) = 0) ∧ (∀ x, f x = 0 → P x = x)

theorem isProjectionOnto_iff_range_idempotent
    (f : Vector14 →ₗ[ℝ] ℝ) (P : Vector14 →ₗ[ℝ] Vector14) :
    IsProjectionOnto f P ↔ LinearMap.range P = LinearMap.ker f ∧ P.comp P = P := by
  constructor
  · rintro ⟨hout, hfix⟩
    constructor
    · ext x
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      exact ⟨by rintro ⟨y, rfl⟩; exact hout y, fun hx => ⟨x, hfix x hx⟩⟩
    · apply LinearMap.ext
      intro x
      exact hfix (P x) (hout x)
  · rintro ⟨hrange, hidem⟩
    constructor
    · intro x
      exact LinearMap.mem_ker.mp (hrange ▸ LinearMap.mem_range.mpr ⟨x, rfl⟩)
    · intro x hx
      have hker : x ∈ LinearMap.ker f := LinearMap.mem_ker.mpr hx
      obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp (hrange.symm ▸ hker)
      exact LinearMap.congr_fun hidem y

private theorem projection_complement
    (f : Vector14 →ₗ[ℝ] ℝ) (P : Vector14 →ₗ[ℝ] Vector14)
    (hP : IsProjectionOnto f P) (z : Vector14) (hz : f z = 1) :
    ∃ v : Vector14, f v = 1 ∧ ∀ x, P x = x - f x • v := by
  refine ⟨z - P z, ?_, ?_⟩
  · rw [map_sub, hz, hP.1, sub_zero]
  · intro x
    have hzker : f (x - f x • z) = 0 := by
      rw [map_sub, map_smul, hz, smul_eq_mul, mul_one, sub_self]
    have h := hP.2 _ hzker
    rw [map_sub, map_smul] at h
    ext i
    have hi := congrFun h i
    change P x i - f x * P z i = x i - f x * z i at hi
    change P x i = x i - f x * (z i - P z i)
    linarith

def center : Vector14 →ₗ[ℝ] Vector14 where
  toFun x i := x i - sumAll x / 14
  map_add' x y := by
    ext i
    rw [map_add]
    change x i + y i - (sumAll x + sumAll y) / 14 =
      (x i - sumAll x / 14) + (y i - sumAll y / 14)
    ring
  map_smul' a x := by
    ext i
    rw [map_smul]
    change a * x i - (a * sumAll x) / 14 = a * (x i - sumAll x / 14)
    ring

theorem center_isProjection : IsProjectionOnto sumAll center := by
  constructor
  · intro x
    change (∑ i : Fin 14, (x i - sumAll x / 14)) = 0
    rw [Finset.sum_sub_distrib]
    change sumAll x - (∑ _i : Fin 14, sumAll x / 14) = 0
    norm_num
    ring
  · intro x hx
    ext i
    change x i - sumAll x / 14 = x i
    simp [hx]

private theorem sum_single_value (k : Fin 13) (a b : ℝ) :
    (∑ i : Fin 13, if i = k then a else b) = a + 12 * b := by
  calc
    (∑ i : Fin 13, if i = k then a else b) =
        ∑ i : Fin 13, ((if i = k then a - b else 0) + b) := by
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> ring
    _ = a + 12 * b := by
      rw [Finset.sum_add_distrib]
      simp
      ring

/-- Append a zero coordinate to the vector with value 16 at k and -7 elsewhere. -/
def testVector (k : Fin 13) : Vector14 :=
  Fin.lastCases 0 (fun i => if i = k then 16 else -7)

theorem testVector_sumFirst (k : Fin 13) : sumFirst (testVector k) = -68 := by
  change (∑ i : Fin 13, testVector k i.castSucc) = _
  simp only [testVector, Fin.lastCases_castSucc]
  rw [sum_single_value]
  norm_num

theorem testVector_fourthPowerSum (k : Fin 13) : fourthPowerSum (testVector k) = 94348 := by
  rw [fourthPowerSum, Fin.sum_univ_castSucc]
  simp only [testVector, Fin.lastCases_castSucc, Fin.lastCases_last,
    show (0 : ℝ)^4 = 0 by norm_num, add_zero, apply_ite (fun t : ℝ => t ^ 4)]
  rw [sum_single_value]
  norm_num

private theorem fourth_power_tangent (t s : ℝ) :
    s ^ 4 + 4 * s ^ 3 * (t - s) ≤ t ^ 4 := by
  have h : 0 ≤ (t - s) ^ 2 * ((t + s) ^ 2 + 2 * s ^ 2) :=
    mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _)))
  linarith only [show t ^ 4 - s ^ 4 - 4 * s ^ 3 * (t - s) =
    (t - s) ^ 2 * ((t + s) ^ 2 + 2 * s ^ 2) by ring, h]

private theorem shifted_fourth_power_sum (v : Vector14) (hv : sumFirst v = 1) (a : ℝ) :
    13 * (a + 68 / 13) ^ 4 ≤ ∑ j : Fin 13, (a + 68 * v j.castSucc) ^ 4 := by
  let s : ℝ := a + 68 / 13
  have hsum : (∑ j : Fin 13, (a + 68 * v j.castSucc - s)) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    change 13 * a + 68 * sumFirst v - 13 * s = 0
    rw [hv]
    dsimp [s]
    ring
  calc
    13 * (a + 68 / 13) ^ 4 = ∑ j : Fin 13, (s ^ 4 + (4 * s ^ 3) * (a + 68 * v j.castSucc - s)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_zero, add_zero]
      simp [s]
    _ ≤ ∑ j : Fin 13, (a + 68 * v j.castSucc) ^ 4 := by
      exact Finset.sum_le_sum fun j _ => fourth_power_tangent _ _

def lowerRatio : ℝ := 111656559 / 51820639

theorem ratio_lt_lowerRatio : ratio < lowerRatio := by
  norm_num [ratio, lowerRatio]

/-- The bound holds for all linear projections onto the hyperplane with one zero coefficient. -/
theorem first_projection_lower (P : Vector14 →ₗ[ℝ] Vector14)
    (hP : IsProjectionOnto sumFirst P) :
    ∃ k : Fin 13, lowerRatio * fourthPowerSum (testVector k) ≤ fourthPowerSum (P (testVector k)) := by
  let z : Vector14 := fun _ => 1 / 13
  have hz : sumFirst z = 1 := by
    change (∑ _i : Fin 13, (1 / 13 : ℝ)) = 1
    norm_num
  obtain ⟨v, hv, hvform⟩ := projection_complement sumFirst P hP z hz
  let terms : Fin 13 → Fin 13 → ℝ := fun k j => (P (testVector k) j.castSucc) ^ 4
  have ht (j : Fin 13) : (∑ k : Fin 13, terms k j) =
      (16 + 68 * v j.castSucc) ^ 4 + 12 * (-7 + 68 * v j.castSucc) ^ 4 := by
    have heq (k : Fin 13) : terms k j =
        if k = j then (16 + 68 * v j.castSucc) ^ 4 else (-7 + 68 * v j.castSucc) ^ 4 := by
      unfold terms
      rw [hvform (testVector k), testVector_sumFirst]
      change (testVector k j.castSucc - (-68) * v j.castSucc) ^ 4 = _
      simp only [testVector, Fin.lastCases_castSucc]
      by_cases h : k = j
      · simp [h]
      · simp [h, Ne.symm h]
    simp only [heq, sum_single_value]
  have hpassive (k : Fin 13) : (∑ j : Fin 13, terms k j) ≤ fourthPowerSum (P (testVector k)) := by
    rw [fourthPowerSum, Fin.sum_univ_castSucc (fun i : Fin 14 => (P (testVector k) i) ^ 4)]
    change (∑ j : Fin 13, terms k j) ≤
      (∑ j : Fin 13, terms k j) + (P (testVector k) (Fin.last 13)) ^ 4
    exact le_add_of_nonneg_right (by positivity)
  have hsum : 13 * (lowerRatio * 94348) ≤ ∑ k : Fin 13, fourthPowerSum (P (testVector k)) := by
    calc
      13 * (lowerRatio * 94348) =
          13 * (16 + 68 / 13) ^ 4 + 12 * (13 * (-7 + 68 / 13) ^ 4) := by norm_num [lowerRatio]
      _ ≤ ∑ j : Fin 13, ((16 + 68 * v j.castSucc) ^ 4 + 12 * (-7 + 68 * v j.castSucc) ^ 4) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        exact add_le_add (shifted_fourth_power_sum v hv 16)
          (mul_le_mul_of_nonneg_left (shifted_fourth_power_sum v hv (-7)) (by norm_num))
      _ = ∑ k : Fin 13, ∑ j : Fin 13, terms k j := by
        simp_rw [← ht]
        exact Finset.sum_comm
      _ ≤ ∑ k : Fin 13, fourthPowerSum (P (testVector k)) :=
        Finset.sum_le_sum fun k _ => hpassive k
  by_contra! h
  have hlt : (∑ k : Fin 13, fourthPowerSum (P (testVector k))) < 13 * (lowerRatio * 94348) := by
    have hlt' := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin 13))
      (fun k _ => by simpa only [testVector_fourthPowerSum] using h k)
    simpa using hlt'
  exact (not_lt_of_ge hsum) hlt

/-- There is a projection onto the all-coordinates hyperplane with fourth-power norm at most
1077/500, and every projection onto the first-thirteen hyperplane has fourth-power norm at
least 111656559/51820639. -/
theorem projection_comparison :
    (∃ P : Vector14 →ₗ[ℝ] Vector14, IsProjectionOnto sumAll P ∧
      ∀ x, fourthPowerSum (P x) ≤ ratio * fourthPowerSum x) ∧
    (∀ Q : Vector14 →ₗ[ℝ] Vector14, IsProjectionOnto sumFirst Q →
      ∃ x, 0 < fourthPowerSum x ∧ lowerRatio * fourthPowerSum x ≤ fourthPowerSum (Q x)) ∧
    ratio < lowerRatio := by
  refine ⟨⟨center, center_isProjection, ?_⟩, ?_, ratio_lt_lowerRatio⟩
  · intro x
    exact CenteringQuartic.upperQuarticBound14 x
  · intro Q hQ
    obtain ⟨k, hk⟩ := first_projection_lower Q hQ
    exact ⟨testVector k, by rw [testVector_fourthPowerSum]; norm_num, hk⟩

#print axioms isProjectionOnto_iff_range_idempotent
#print axioms first_projection_lower
#print axioms projection_comparison

end

end SkrzypekMaximalHyperplanes
