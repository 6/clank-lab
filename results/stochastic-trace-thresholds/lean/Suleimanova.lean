import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The order is m + 1, so Fin m indexes the eigenvalues other than the Perron value. -/

open scoped BigOperators

namespace Suleimanova

variable {ι κ : Type*}

def weightedGram [Fintype ι] (b : ι → ℝ) (U : ι → κ → ℝ) : Matrix κ κ ℝ :=
  fun i j => ∑ k, b k * U k i * U k j

structure CenteredFrame (m : ℕ) (U : Fin m → Fin (m + 1) → ℝ) : Prop where
  centered : ∀ k, ∑ i, U k i = 0
  orthonormal : ∀ k l, ∑ i, U k i * U l i = if k = l then 1 else 0

/-- A complete spectral resolution, with the constant Perron vector implicit. -/
def Realizes {m : ℕ} (b : Fin m → ℝ) (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : Prop :=
  (∀ i j, A i j = A j i) ∧ (∀ i j, 0 ≤ A i j) ∧
  (∀ i, ∑ j, A i j = 1) ∧ (∀ j, ∑ i, A i j = 1) ∧
  ∃ U, CenteredFrame m U ∧
    ∀ i j, A i j = 1 / ((m : ℝ) + 1) - weightedGram b U i j

noncomputable def weightLimit (m : ℕ) : ℝ :=
  if Even (m + 1) then 1 else (m : ℝ) / ((m : ℝ) + 1)

def spike (m : ℕ) (δ : ℝ) : Fin (m + 1) → ℝ :=
  fun k => if k = 0 then 1 - δ else 0

/-- Dimension one is included in sufficiency. The obstructing lists have odd order at least three. -/
def Claim : Prop :=
  (∀ (m : ℕ) (b : Fin m → ℝ), (∀ k, 0 ≤ b k) →
    ∑ k, b k ≤ weightLimit m → ∃ A, Realizes b A) ∧
  (∀ (m : ℕ), Odd (m + 2) → ∀ δ : ℝ, 0 ≤ δ → δ < 1 / ((m : ℝ) + 2) →
    ¬ ∃ A, Realizes (spike m δ) A)

/-- Real orthogonal realization of a prescribed last diagonal and equal other entries.
No Perron vector is fixed in this input. -/
def PrescribedLastDiagonal : Prop :=
  ∀ (m : ℕ) (f : Fin (m + 1) → ℝ) (y : ℝ),
    (∃ i, f i ≤ y) → (∃ i, y ≤ f i) →
    ∃ Q : Fin (m + 1) → Fin (m + 1) → ℝ,
      (∀ k l, ∑ i, Q k i * Q l i = if k = l then 1 else 0) ∧
      weightedGram f Q (Fin.last m) (Fin.last m) = y ∧
      ∀ i j : Fin m,
        weightedGram f Q i.castSucc i.castSucc = weightedGram f Q j.castSucc j.castSucc

/-- Arbitrarily signed weights, with a specified constant null vector in even order. -/
def EvenCenteredDiagonal : Prop :=
  ∀ (m : ℕ), Even (m + 1) → ∀ b : Fin m → ℝ,
    ∃ U, CenteredFrame m U ∧
      ∀ i, weightedGram b U i i = (∑ k, b k) / ((m : ℝ) + 1)

/-- Zero-extension of a centered frame and addition of its last, separating direction. -/
def OneCoordinateExtension : Prop :=
  ∀ (m : ℕ) (b : Fin (m + 1) → ℝ) (p : Fin (m + 1))
    (U : Fin m → Fin (m + 1) → ℝ),
    CenteredFrame m U →
    ∃ V, CenteredFrame (m + 1) V ∧
      (∀ i : Fin (m + 1),
        weightedGram b V i.castSucc i.castSucc =
          weightedGram (fun k => b (p.succAbove k)) U i i +
            b p / (((m : ℝ) + 1) * ((m : ℝ) + 2))) ∧
      weightedGram b V (Fin.last (m + 1)) (Fin.last (m + 1)) =
        b p * ((m : ℝ) + 1) / ((m : ℝ) + 2)

/-- Supremum norm of a unit vector of coordinate sum zero in odd order. -/
def OddCenteredUnitPeak : Prop :=
  ∀ (m : ℕ), Odd (m + 2) → ∀ v : Fin (m + 2) → ℝ,
    (∑ i, v i) = 0 → (∑ i, v i * v i) = 1 →
    ∃ i, 1 / ((m : ℝ) + 1) ≤ v i * v i

structure Inputs : Prop where
  prescribedLastDiagonal : PrescribedLastDiagonal
  evenCenteredInduction : PrescribedLastDiagonal → EvenCenteredDiagonal
  oneCoordinateExtension : OneCoordinateExtension
  oddCenteredUnitPeak : OddCenteredUnitPeak

theorem gram_symmetric [Fintype ι] (b : ι → ℝ) (U : ι → κ → ℝ) (i j : κ) :
    weightedGram b U i j = weightedGram b U j i := by
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem gram_psd [Fintype ι] [Fintype κ] (b : ι → ℝ) (U : ι → κ → ℝ)
    (hb : ∀ k, 0 ≤ b k) (x : κ → ℝ) :
    0 ≤ ∑ i, ∑ j, x i * weightedGram b U i j * x j := by
  have h : ∑ i, ∑ j, x i * weightedGram b U i j * x j =
      ∑ k, b k * (∑ i, x i * U k i) ^ 2 := by
    have hswap (i : κ) :
        ∑ j, ∑ k, x i * (b k * U k i * U k j) * x j =
          ∑ k, ∑ j, x i * (b k * U k i * U k j) * x j := Finset.sum_comm
    simp only [weightedGram, Finset.mul_sum, Finset.sum_mul, pow_two, hswap]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h]
  exact Finset.sum_nonneg (fun k _ => mul_nonneg (hb k) (sq_nonneg _))

theorem gram_offdiag_le [Fintype ι] (b : ι → ℝ) (U : ι → κ → ℝ)
    (hb : ∀ k, 0 ≤ b k) (i j : κ) :
    weightedGram b U i j ≤ (weightedGram b U i i + weightedGram b U j j) / 2 := by
  simp only [weightedGram, div_eq_mul_inv, ← Finset.sum_add_distrib, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k _
  nlinarith only [mul_nonneg (hb k) (sq_nonneg (U k i - U k j))]


theorem stochastic_bridge {m : ℕ} (b : Fin m → ℝ) (hb : ∀ k, 0 ≤ b k)
    {U : Fin m → Fin (m + 1) → ℝ} (hU : CenteredFrame m U)
    (hdiag : ∀ i, weightedGram b U i i ≤ 1 / ((m : ℝ) + 1)) :
    Realizes b (fun i j => 1 / ((m : ℝ) + 1) - weightedGram b U i j) := by
  have hsym (i j : Fin (m + 1)) : 1 / ((m : ℝ) + 1) - weightedGram b U i j =
      1 / ((m : ℝ) + 1) - weightedGram b U j i := by
    rw [gram_symmetric b U i j]
  have hrow (i : Fin (m + 1)) :
      ∑ j, (1 / ((m : ℝ) + 1) - weightedGram b U i j) = 1 := by
    have hzero : ∑ j, weightedGram b U i j = 0 := by
      simp only [weightedGram]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hU.centered, mul_zero, Finset.sum_const_zero]
    rw [Finset.sum_sub_distrib, hzero, sub_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    simpa [div_eq_mul_inv] using mul_inv_cancel₀ (by positivity : (m : ℝ) + 1 ≠ 0)
  refine ⟨hsym, ?_, hrow, ?_, U, hU, fun _ _ => rfl⟩
  · intro i j
    exact sub_nonneg.mpr ((gram_offdiag_le b U hb i j).trans (by linarith [hdiag i, hdiag j]))
  · intro j
    simpa only [hsym] using hrow j

theorem realized_eigenvectors {m : ℕ} {b : Fin m → ℝ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : Realizes b A) :
    ∃ U, CenteredFrame m U ∧
      (∀ i, A.mulVec (fun _ => 1) i = 1) ∧
      (∀ l i, A.mulVec (U l) i = -b l * U l i) := by
  rcases hA with ⟨_, _, hrow, _, U, hU, hentry⟩
  refine ⟨U, hU, ?_, ?_⟩
  · simpa [Matrix.mulVec, dotProduct] using hrow
  · intro l i
    classical
    simp only [Matrix.mulVec, dotProduct, hentry, sub_mul, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, hU.centered, mul_zero, zero_sub, neg_mul]
    congr 1
    simp only [weightedGram, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_eq_single l]
    · simp only [mul_assoc, ← Finset.mul_sum, hU.orthonormal, ite_eq_left, mul_one]
    · intro k _ hkl
      simp only [mul_assoc, ← Finset.mul_sum, hU.orthonormal, ite_eq_right hkl, mul_zero]
    · simp

theorem odd_diagonal_bounds {m : ℕ} {S c : ℝ}
    (hc : 0 ≤ c) (hmin : (m : ℝ) * c ≤ S)
    (htotal : S + c ≤ ((m : ℝ) + 1) / ((m : ℝ) + 2)) :
    S / ((m : ℝ) + 1) + c / (((m : ℝ) + 1) * ((m : ℝ) + 2)) ≤
      1 / ((m : ℝ) + 2) ∧
    c * ((m : ℝ) + 1) / ((m : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) := by
  have hp : 0 < (m : ℝ) + 1 := by positivity
  have hq : 0 < (m : ℝ) + 2 := by positivity
  have hden : 1 ≤ (m : ℝ) + 2 := by
    have hn : 0 ≤ (m : ℝ) := by positivity
    linarith
  constructor
  · calc
      S / ((m : ℝ) + 1) + c / (((m : ℝ) + 1) * ((m : ℝ) + 2))
          ≤ S / ((m : ℝ) + 1) + c / ((m : ℝ) + 1) := by
            gcongr
            calc
              (m : ℝ) + 1 = ((m : ℝ) + 1) * 1 := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left hden hp.le
      _ = (S + c) / ((m : ℝ) + 1) := (add_div _ _ _).symm
      _ ≤ 1 / ((m : ℝ) + 2) := by
        apply (div_le_iff₀ hp).mpr
        convert htotal using 1
        ring
  · apply (div_le_div_iff_of_pos_right hq).mpr
    have htotal_le_one : S + c ≤ 1 :=
      htotal.trans (div_le_one_of_le₀ (by linarith) hq.le)
    nlinarith only [hmin, hc, htotal_le_one]

theorem spike_gram {m : ℕ} (δ : ℝ) (U : Fin (m + 1) → Fin (m + 2) → ℝ) (i j) :
    weightedGram (spike m δ) U i j = (1 - δ) * U 0 i * U 0 j := by
  unfold weightedGram
  rw [Finset.sum_eq_single 0]
  · simp [spike]
  · intro k _ hk
    simp [spike, hk]
  · simp

theorem sufficiency_of_inputs (inputs : Inputs) (m : ℕ) (b : Fin m → ℝ)
    (hb : ∀ k, 0 ≤ b k) (ht : ∑ k, b k ≤ weightLimit m) : ∃ A, Realizes b A := by
  have heven : EvenCenteredDiagonal := inputs.evenCenteredInduction inputs.prescribedLastDiagonal
  by_cases hparity : Even (m + 1)
  · obtain ⟨U, hU, hdiag⟩ := heven m hparity b
    refine ⟨_, stochastic_bridge b hb hU (fun i => ?_)⟩
    rw [hdiag]
    exact div_le_div_of_nonneg_right (by simpa [weightLimit, hparity] using ht) (by positivity)
  · cases m with
    | zero =>
      let U : Fin 0 → Fin 1 → ℝ := fun k => k.elim0
      have hU : CenteredFrame 0 U := ⟨fun k => k.elim0, fun k => k.elim0⟩
      exact ⟨_, stochastic_bridge b hb hU (by intro i; simp [weightedGram])⟩
    | succ m =>
      have hsmallEven : Even (m + 1) := by
        simp only [Nat.even_iff] at *
        omega
      classical
      obtain ⟨p, -, hp⟩ := Finset.exists_min_image Finset.univ b (by simp)
      let b' : Fin m → ℝ := fun k => b (p.succAbove k)
      obtain ⟨U, hU, hdiag⟩ := heven m hsmallEven b'
      obtain ⟨V, hV, hfirst, hlast⟩ := inputs.oneCoordinateExtension m b p U hU
      have hmin : (m : ℝ) * b p ≤ ∑ k, b' k := by
        simpa [Finset.sum_const, nsmul_eq_mul] using
          (Finset.sum_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin m))) =>
            hp (p.succAbove k) (Finset.mem_univ _)))
      have hr : (∑ k, b' k) + b p = ∑ k, b k := by
        rw [Fin.sum_univ_succAbove _ p]
        exact add_comm _ _
      have htotal : (∑ k, b' k) + b p ≤ ((m : ℝ) + 1) / ((m : ℝ) + 2) := by
        rw [hr]
        simp only [weightLimit, hparity, ite_false, Nat.cast_succ] at ht
        convert ht using 1
        ring
      have hbounds := odd_diagonal_bounds (m := m) (hb p) hmin htotal
      refine ⟨_, stochastic_bridge b hb hV (fun i => ?_)⟩
      have hcast : (↑(m + 1) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [hlast]
        exact hbounds.2
      · rw [hfirst, hdiag]
        exact hbounds.1

theorem obstruction_of_peak (peak : OddCenteredUnitPeak) (m : ℕ) (hodd : Odd (m + 2))
    (δ : ℝ) (_hδ₀ : 0 ≤ δ) (hδ : δ < 1 / ((m : ℝ) + 2)) :
    ¬ ∃ A, Realizes (spike m δ) A := by
  rintro ⟨A, _, hnonneg, _, _, U, hU, hentry⟩
  obtain ⟨i, hi⟩ := peak m hodd (U 0) (hU.centered 0) (by simpa using hU.orthonormal 0 0)
  have hp : 0 < (m : ℝ) + 1 := by positivity
  have hq : 0 < (m : ℝ) + 2 := by positivity
  have ha : ((m : ℝ) + 1) / ((m : ℝ) + 2) < 1 - δ := by
    have heq : ((m : ℝ) + 1) / ((m : ℝ) + 2) = 1 - 1 / ((m : ℝ) + 2) := by
      field_simp
      ring
    linarith
  have hpos : 0 < 1 - δ := (by positivity : 0 < ((m : ℝ) + 1) / ((m : ℝ) + 2)).trans ha
  have hprod : 1 / ((m : ℝ) + 2) < (1 - δ) * U 0 i * U 0 i := by
    calc
      1 / ((m : ℝ) + 2) = (((m : ℝ) + 1) / ((m : ℝ) + 2)) / ((m : ℝ) + 1) := by
        field_simp
      _ < (1 - δ) / ((m : ℝ) + 1) := div_lt_div_of_pos_right ha hp
      _ ≤ (1 - δ) * U 0 i * U 0 i := by
        simpa [div_eq_mul_inv, mul_assoc] using mul_le_mul_of_nonneg_left hi hpos.le
  have hentryi := hnonneg i i
  rw [hentry, spike_gram] at hentryi
  have hcast : (↑(m + 1) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
  rw [hcast] at hentryi
  exact (not_le_of_gt hprod) (sub_nonneg.mp hentryi)

theorem main_of_inputs (inputs : Inputs) : Claim :=
  ⟨sufficiency_of_inputs inputs, obstruction_of_peak inputs.oddCenteredUnitPeak⟩

#print axioms main_of_inputs
#print axioms realized_eigenvectors
#print axioms gram_psd

end Suleimanova
