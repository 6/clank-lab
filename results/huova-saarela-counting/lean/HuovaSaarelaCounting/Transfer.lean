import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.PowerSeries.Basic

namespace HuovaSaarela

open scoped BigOperators Matrix Polynomial PowerSeries

/-- A rational generating series, with a denominator invertible at the origin. -/
def HasRationalSeries (a : ℕ → ℚ) : Prop :=
  ∃ numerator denominator : ℚ[X], denominator.coeff 0 ≠ 0 ∧
    denominator.toPowerSeries * PowerSeries.mk a = numerator.toPowerSeries

/-- The transfer series of a finite matrix has a common denominator
`det (I - X M)` at every starting state. -/
theorem rational_matrix_series {σ : Type} [Fintype σ] [DecidableEq σ]
    (M : Matrix σ σ ℚ) (v : σ → ℚ) (s : σ) :
    HasRationalSeries (fun n => (M ^ n *ᵥ v) s) := by
  let f : σ → ℚ⟦X⟧ := fun i => PowerSeries.mk fun n => (M ^ n *ᵥ v) i
  let A : Matrix σ σ ℚ[X] := 1 - (Polynomial.X : ℚ[X]) • M.map (Polynomial.C : ℚ → ℚ[X])
  let c : σ → ℚ[X] := fun i => Polynomial.C (v i)
  let ι : ℚ[X] →+* ℚ⟦X⟧ := Polynomial.coeToPowerSeries.ringHom
  have hmap : A.map ι = 1 - (PowerSeries.X : ℚ⟦X⟧) • M.map PowerSeries.C := by
    apply Matrix.ext
    intro i j
    by_cases h : i = j <;>
      simp [A, ι, Matrix.smul_apply, h] <;> exact mul_comm _ _
  have hA : A.map ι *ᵥ f = fun i => ι (c i) := by
    rw [hmap, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    funext i
    ext n
    change PowerSeries.coeff n
      (f i - PowerSeries.X * ((M.map PowerSeries.C) *ᵥ f) i) =
        PowerSeries.coeff n (ι (c i))
    cases n with
    | zero => simp [f, c, ι, Matrix.one_mulVec]
    | succ n =>
      simp only [map_sub, PowerSeries.coeff_succ_X_mul, Matrix.mulVec, dotProduct,
        map_sum, Matrix.map_apply, PowerSeries.coeff_C_mul, f, PowerSeries.coeff_mk]
      simp only [ι, c, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C,
        PowerSeries.coeff_C, Nat.succ_ne_zero, ite_false]
      change (M ^ (n + 1) *ᵥ v) i - (M *ᵥ (M ^ n *ᵥ v)) i = 0
      rw [pow_succ', ← Matrix.mulVec_mulVec, sub_self]
  refine ⟨(A.adjugate *ᵥ c) s, A.det, ?_, ?_⟩
  · have hzero : A.map (Polynomial.constantCoeff : ℚ[X] →+* ℚ) = 1 := by
      ext i j
      by_cases h : i = j <;> simp [A, Matrix.one_apply, Matrix.smul_apply, h]
    change Polynomial.constantCoeff A.det ≠ 0
    have hdet := RingHom.map_det (Polynomial.constantCoeff : ℚ[X] →+* ℚ) A
    change Polynomial.constantCoeff A.det = (A.map (Polynomial.constantCoeff : ℚ[X] →+* ℚ)).det at hdet
    rw [hdet, hzero, Matrix.det_one]
    exact one_ne_zero
  · have hprod : A.adjugate.map ι *ᵥ (A.map ι *ᵥ f) =
        fun i => ι ((A.adjugate *ᵥ c) i) := by
      rw [hA]
      funext i
      simp [Matrix.mulVec, dotProduct]
    have hdiag : (A.det • (1 : Matrix σ σ ℚ[X])).map ι =
        ι A.det • (1 : Matrix σ σ ℚ⟦X⟧) := by
      apply Matrix.ext
      intro i j
      by_cases h : i = j <;> simp [Matrix.smul_apply, h]
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, Matrix.adjugate_mul, hdiag,
      Matrix.smul_mulVec, Matrix.one_mulVec] at hprod
    exact congrFun hprod s

section Words

variable {α σ : Type}

/-- Evaluate a deterministic letter transition on a word from left to right. -/
def run (step : σ → α → σ) (s : σ) (w : List α) : σ := w.foldl step s

/-- The rational-valued count of accepted words of a given length. -/
noncomputable def acceptanceCount [Fintype α] (step : σ → α → σ)
    (accept : σ → Prop) (s : σ) (n : ℕ) : ℚ :=
  open Classical in
  ∑ w : Fin n → α, if accept (run step s (List.ofFn w)) then 1 else 0

/-- Entries count letters, including parallel transitions. -/
noncomputable def transitionMatrix [Fintype α] (step : σ → α → σ) :
    Matrix σ σ ℚ :=
  open Classical in
  fun i j => ∑ a : α, if step i a = j then 1 else 0

open Classical in
/-- The exact deterministic word count is a finite transfer coefficient. -/
theorem acceptanceCount_eq_matrix [Fintype α] [Fintype σ] [DecidableEq σ]
    (step : σ → α → σ) (accept : σ → Prop) (s : σ) (n : ℕ) :
    acceptanceCount step accept s n =
      (transitionMatrix step ^ n *ᵥ (fun j => if accept j then 1 else 0)) s := by
  classical
  induction n generalizing s with
  | zero => simp [acceptanceCount, run, pow_zero, Matrix.one_mulVec]
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    unfold acceptanceCount
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => α)).sum_comp]
    simp only [Fintype.sum_prod_type, Fin.consEquiv_apply, List.ofFn_succ,
      Fin.cons_zero, Fin.cons_succ]
    change (∑ a : α, acceptanceCount step accept (step s a) n) = _
    simp_rw [ih]
    have hsum (u : σ → ℚ) :
        (transitionMatrix step *ᵥ u) s = ∑ a : α, u (step s a) := by
      simp only [Matrix.mulVec, dotProduct, transitionMatrix, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_eq_single (step s a)]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    rw [hsum]

/-- Finite deterministic recognition implies rationality of the length series. -/
theorem rational_acceptance_series [Fintype α] [Fintype σ]
    (step : σ → α → σ) (accept : σ → Prop) (s : σ) :
    HasRationalSeries (acceptanceCount step accept s) := by
  classical
  have h : acceptanceCount step accept s =
      fun n => (transitionMatrix step ^ n *ᵥ (fun j => if accept j then 1 else 0)) s :=
    funext (acceptanceCount_eq_matrix step accept s)
  rw [h]
  exact rational_matrix_series (transitionMatrix step) (fun j => if accept j then 1 else 0) s

end Words

end HuovaSaarela
