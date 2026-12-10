import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace CenteringQuartic

noncomputable section

set_option autoImplicit false

open scoped BigOperators
open MvPolynomial

def fourthPowerSum {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i, x i ^ 4

def mean {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i, x i) / n

def centeredFourthPowerSum {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i, (x i - mean x) ^ 4

def ratio : ℝ := 1077 / 500

def coordinateValues {n : ℕ} (x : Fin n → ℝ) : Finset ℝ := by
  classical
  exact Finset.univ.image x

def HalfDegreePrinciple : Prop :=
  ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℝ),
    (∀ (e : Equiv.Perm (Fin n)) (x : Fin n → ℝ), eval (x ∘ e) P = eval x P) →
    ((∀ x : Fin n → ℝ, (coordinateValues x).card ≤ max 2 (P.totalDegree / 2) →
        0 ≤ eval x P) ↔ (∀ x : Fin n → ℝ, 0 ≤ eval x P))

structure Inputs : Prop where
  half_degree : HalfDegreePrinciple

def Claim : Prop :=
  (∀ x : Fin 14 → ℝ, centeredFourthPowerSum x ≤ ratio * fourthPowerSum x) ∧
  (∃ x : Fin 13 → ℝ, ratio * fourthPowerSum x < centeredFourthPowerSum x)

/-- Riener, *On the degree and half-degree principle for symmetric polynomials*,
Theorem 1.3, real-space part (DOI: 10.1016/j.jpaa.2011.08.012). -/
axiom rienerHalfDegreePrinciple : HalfDegreePrinciple

private def centeredCoefficient (j : ℝ) : ℝ :=
  (j * (14 - j) ^ 4 + (14 - j) * j ^ 4) / 14 ^ 4

private def gramK (j : ℝ) : ℝ := centeredCoefficient j / ratio

private def gramT (j : ℕ) : ℝ :=
  match j with
  | 1 => -2 / 3
  | 3 => -1
  | 6 | 7 => 1
  | _ => 0

-- The Gram matrix in the basis (b², bg, g²) has rows
-- (14, 2j, t), (2j, 6j − 2t, 2j), and (t, 2j, j − K).
-- The residual below is 14 times its determinant.
private def gramMinor (j t : ℝ) : ℝ :=
  14 * (6 * j - 2 * t) - (2 * j) ^ 2

private def gramMix (j t : ℝ) : ℝ :=
  14 * (2 * j) - (2 * j) * t

private def gramResid (j t K : ℝ) : ℝ :=
  gramMinor j t * (14 * (j - K) - t ^ 2) - (gramMix j t) ^ 2

private theorem gramNonneg (j t K b g : ℝ) (hminor : 0 < gramMinor j t)
    (hresid : 0 ≤ gramResid j t K) :
    0 ≤ j * (b + g) ^ 4 + (14 - j) * b ^ 4 - K * g ^ 4 := by
  have h := mul_pos (show (0 : ℝ) < 14 by norm_num) hminor
  apply nonneg_of_mul_nonneg_left _ h
  -- Clear the positive pivot denominators in the sum of squares.
  have identity :
      (14 * gramMinor j t) * (j * (b + g) ^ 4 + (14 - j) * b ^ 4 - K * g ^ 4) =
        gramMinor j t * (14 * b ^ 2 + 2 * j * b * g + t * g ^ 2) ^ 2 +
        (gramMinor j t * b * g + gramMix j t * g ^ 2) ^ 2 +
        gramResid j t K * g ^ 4 := by
    unfold gramResid gramMinor gramMix
    ring
  rw [mul_comm, identity]
  exact add_nonneg
    (add_nonneg (mul_nonneg hminor.le (sq_nonneg _)) (sq_nonneg _))
    (mul_nonneg hresid (by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]; exact sq_nonneg _))

private theorem gramCertificates (j : ℕ) (hj0 : 0 < j) (hj : j ≤ 7) :
    0 < gramMinor j (gramT j) ∧ 0 ≤ gramResid j (gramT j) (gramK j) := by
  interval_cases j <;>
    norm_num [gramT, gramMinor, gramResid, gramMix, gramK, centeredCoefficient, ratio]

private theorem twoBlockSmall (j : ℕ) (hj : j ≤ 7) (a b : ℝ) :
    let m := ((j : ℝ) * a + (14 - (j : ℝ)) * b) / 14
    (j : ℝ) * (a - m) ^ 4 + (14 - (j : ℝ)) * (b - m) ^ 4 ≤
      ratio * ((j : ℝ) * a ^ 4 + (14 - (j : ℝ)) * b ^ 4) := by
  dsimp only
  by_cases hj0 : j = 0
  · subst j
    norm_num
    exact mul_nonneg (by norm_num [ratio])
      (mul_nonneg (by norm_num) (by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]; exact sq_nonneg _))
  have hrs := gramCertificates j (Nat.pos_of_ne_zero hj0) hj
  have h := gramNonneg j (gramT j) (gramK j) b (a - b) hrs.1 hrs.2
  rw [show b + (a - b) = a by ring] at h
  calc
    _ = ratio * (gramK j * (a - b) ^ 4) := by
      unfold gramK centeredCoefficient ratio
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_nonneg.mp h) (by norm_num [ratio])

private theorem twoBlock (j k : ℕ) (hjk : j + k = 14) (a b : ℝ) :
    let m := ((j : ℝ) * a + (k : ℝ) * b) / 14
    (j : ℝ) * (a - m) ^ 4 + (k : ℝ) * (b - m) ^ 4 ≤
      ratio * ((j : ℝ) * a ^ 4 + (k : ℝ) * b ^ 4) := by
  dsimp only
  have hsum : (j : ℝ) + (k : ℝ) = 14 := by exact_mod_cast hjk
  by_cases hj : j ≤ 7
  · have hk : (14 : ℝ) - (j : ℝ) = (k : ℝ) := by linarith
    simpa only [hk] using twoBlockSmall j hj a b
  · have hk : k ≤ 7 := by omega
    have hj' : (14 : ℝ) - (k : ℝ) = (j : ℝ) := by linarith
    simpa only [hj', add_comm] using twoBlockSmall k hk b a

private theorem twoBlockRepresentation (x : Fin 14 → ℝ) (a b : ℝ)
    (hx : ∀ i, x i = a ∨ x i = b) :
    ∃ j k : ℕ, j + k = 14 ∧ ∀ f : ℝ → ℝ,
      (∑ i, f (x i)) = (j : ℝ) * f a + (k : ℝ) * f b := by
  classical
  let s := Finset.univ.filter (fun i : Fin 14 => x i = a)
  let t := Finset.univ.filter (fun i : Fin 14 => ¬ x i = a)
  refine ⟨s.card, t.card, ?_, ?_⟩
  · simpa [s, t] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 14)))
        (fun i => x i = a)
  intro f
  have hpoint (i : Fin 14) : f (x i) = if x i = a then f a else f b := by
    split_ifs with h
    · rw [h]
    · rcases hx i with h' | h'
      · exact (h h').elim
      · rw [h']
  simp only [hpoint, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, s, t]

theorem twoValuedQuarticBound14 (x : Fin 14 → ℝ) (a b : ℝ)
    (hx : ∀ i, x i = a ∨ x i = b) :
    centeredFourthPowerSum x ≤ ratio * fourthPowerSum x := by
  obtain ⟨j, k, hjk, hs⟩ := twoBlockRepresentation x a b hx
  have hm : mean x = ((j : ℝ) * a + (k : ℝ) * b) / 14 := by
    unfold mean
    rw [show (∑ i, x i) = (j : ℝ) * a + (k : ℝ) * b from hs id]
    norm_num
  rw [centeredFourthPowerSum, fourthPowerSum, hs (fun z => (z - mean x) ^ 4),
    hs (fun z => z ^ 4), hm]
  exact twoBlock j k hjk a b

private theorem twoValues_of_card_le (x : Fin 14 → ℝ) (hx : (coordinateValues x).card ≤ 2) :
    ∃ a b, ∀ i, x i = a ∨ x i = b := by
  classical
  have hm (i : Fin 14) : x i ∈ coordinateValues x := by
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hpos : 0 < (coordinateValues x).card := Finset.card_pos.mpr ⟨x 0, hm 0⟩
  have hcases : (coordinateValues x).card = 1 ∨ (coordinateValues x).card = 2 := by omega
  rcases hcases with h | h
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
    exact ⟨a, a, fun i => Or.inl (by simpa [ha] using hm i)⟩
  · obtain ⟨a, b, _, hab⟩ := Finset.card_eq_two.mp h
    exact ⟨a, b, fun i => by simpa [hab] using hm i⟩

private def negMeanPolynomial : MvPolynomial (Fin 14) ℝ :=
  C (-(1 : ℝ) / 14) * ∑ i, X i

private def quarticPolynomial : MvPolynomial (Fin 14) ℝ :=
  C ratio * (∑ i : Fin 14, X i ^ 4) +
    C (-1) * ∑ i : Fin 14, (X i + negMeanPolynomial) ^ 4

private theorem quarticPolynomial_eval (x : Fin 14 → ℝ) :
    eval x quarticPolynomial = ratio * fourthPowerSum x - centeredFourthPowerSum x := by
  have hm : eval x negMeanPolynomial = -mean x := by
    simp [negMeanPolynomial, mean, div_eq_mul_inv, mul_comm]
  simp [quarticPolynomial, fourthPowerSum, centeredFourthPowerSum, hm, sub_eq_add_neg]

private theorem quarticPolynomial_symm (e : Equiv.Perm (Fin 14)) (x : Fin 14 → ℝ) :
    eval (x ∘ e) quarticPolynomial = eval x quarticPolynomial := by
  have hmean : mean (x ∘ e) = mean x := by
    unfold mean
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp e x]
  simp only [quarticPolynomial_eval, centeredFourthPowerSum, fourthPowerSum, hmean,
    Function.comp_apply]
  rw [Equiv.sum_comp e (fun i => x i ^ 4), Equiv.sum_comp e (fun i => (x i - mean x) ^ 4)]

private theorem quarticPolynomial_degree : quarticPolynomial.totalDegree ≤ 4 := by
  have hm : negMeanPolynomial.totalDegree ≤ 1 := by
    unfold negMeanPolynomial
    apply (totalDegree_mul _ _).trans
    simp only [totalDegree_C, zero_add]
    exact totalDegree_finsetSum_le fun i _ => by simp [totalDegree_X]
  have h1 : (∑ i : Fin 14, (X i : MvPolynomial (Fin 14) ℝ) ^ 4).totalDegree ≤ 4 := by
    exact totalDegree_finsetSum_le fun i _ => by simp [totalDegree_X_pow]
  have h2 (i : Fin 14) : ((X i : MvPolynomial (Fin 14) ℝ) + negMeanPolynomial).totalDegree ≤ 1 := by
    apply (totalDegree_add _ _).trans
    exact max_le (by simp [totalDegree_X]) (by simpa using hm)
  unfold quarticPolynomial
  apply (totalDegree_add _ _).trans
  apply max_le
  · apply (totalDegree_mul _ _).trans
    simpa only [totalDegree_C, zero_add] using h1
  · apply (totalDegree_mul _ _).trans
    simp only [totalDegree_C, zero_add]
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_right 4 (h2 i))

theorem upperQuarticBound14_of_inputs (inputs : Inputs) (x : Fin 14 → ℝ) :
    centeredFourthPowerSum x ≤ ratio * fourthPowerSum x := by
  have hd : max 2 (quarticPolynomial.totalDegree / 2) = 2 := by
    have h := quarticPolynomial_degree
    omega
  have hall := (inputs.half_degree 14 quarticPolynomial quarticPolynomial_symm).mp
    (fun y hy => by
      rw [hd] at hy
      obtain ⟨a, b, hab⟩ := twoValues_of_card_le y hy
      rw [quarticPolynomial_eval]
      exact sub_nonneg.mpr (twoValuedQuarticBound14 y a b hab))
  exact sub_nonneg.mp (by simpa only [quarticPolynomial_eval] using hall x)

def lowerVector : Fin 13 → ℝ := fun i => if i = 0 then 16 else -7

theorem lowerWitness13 :
    ratio * fourthPowerSum lowerVector < centeredFourthPowerSum lowerVector := by
  norm_num [ratio, fourthPowerSum, centeredFourthPowerSum, mean, lowerVector, Fin.sum_univ_succ]

theorem main_of_inputs (inputs : Inputs) : Claim :=
  ⟨upperQuarticBound14_of_inputs inputs, ⟨lowerVector, lowerWitness13⟩⟩

theorem upperQuarticBound14 (x : Fin 14 → ℝ) :
    centeredFourthPowerSum x ≤ ratio * fourthPowerSum x :=
  upperQuarticBound14_of_inputs ⟨rienerHalfDegreePrinciple⟩ x

theorem main : Claim := main_of_inputs ⟨rienerHalfDegreePrinciple⟩

#print axioms twoValuedQuarticBound14
#print axioms lowerWitness13
#print axioms main_of_inputs
#print axioms upperQuarticBound14
#print axioms main

end

end CenteringQuartic
