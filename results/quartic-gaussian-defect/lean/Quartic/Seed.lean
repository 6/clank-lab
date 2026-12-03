import Quartic.Minor
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.Ring

/-! The coefficient Jacobian of the homogenized fourth Gaussian moment. -/

namespace QuarticSeed

open MvPolynomial
open scoped BigOperators

noncomputable section

private def differentiate {τ σ : Type*} (j : σ)
    (f : MvPolynomial τ (MvPolynomial σ ℤ)) : MvPolynomial τ (MvPolynomial σ ℤ) :=
  let e := sumAlgEquiv ℤ τ σ
  e (pderiv (Sum.inr j) (e.symm f))

private theorem differentiate_add {τ σ : Type*} (j : σ)
    (f g : MvPolynomial τ (MvPolynomial σ ℤ)) :
    differentiate j (f + g) = differentiate j f + differentiate j g := by
  simp [differentiate]

private theorem differentiate_mul {τ σ : Type*} (j : σ)
    (f g : MvPolynomial τ (MvPolynomial σ ℤ)) :
    differentiate j (f * g) = differentiate j f * g + f * differentiate j g := by
  simp [differentiate, mul_comm, add_comm]

private theorem differentiate_pow {τ σ : Type*} (j : σ)
    (f : MvPolynomial τ (MvPolynomial σ ℤ)) (d : ℕ) :
    differentiate j (f ^ d) = d * f ^ (d - 1) * differentiate j f := by
  simp [differentiate, mul_assoc]

private theorem differentiate_C {τ σ : Type*} (j : σ) (f : MvPolynomial σ ℤ) :
    differentiate (τ := τ) j (C f) = C (pderiv j f) := by
  have h (g : MvPolynomial σ ℤ) : sumAlgEquiv ℤ τ σ (rename Sum.inr g) = C g := by
    have hg := DFunLike.congr_fun (sumAlgEquiv_comp_rename_inr (R := ℤ) (S₁ := τ) (S₂ := σ)) g
    exact hg
  rw [differentiate, ← h f, AlgEquiv.symm_apply_apply, pderiv_rename Sum.inr_injective, h]

private theorem differentiate_X {τ σ : Type*} (j : σ) (i : τ) :
    differentiate j (X i : MvPolynomial τ (MvPolynomial σ ℤ)) = 0 := by
  simp [differentiate]

private theorem differentiate_natCast {τ σ : Type*} (j : σ) (d : ℕ) :
    differentiate (τ := τ) j (d : MvPolynomial τ (MvPolynomial σ ℤ)) = 0 := by
  simp [differentiate]

private theorem differentiate_ofNat {τ σ : Type*} (j : σ) (d : ℕ) [d.AtLeastTwo] :
    differentiate (τ := τ) j (ofNat(d) : MvPolynomial τ (MvPolynomial σ ℤ)) = 0 :=
  differentiate_natCast j d

private theorem differentiate_sum {τ σ ι : Type*} (j : σ) (s : Finset ι)
    (f : ι → MvPolynomial τ (MvPolynomial σ ℤ)) :
    differentiate j (∑ i ∈ s, f i) = ∑ i ∈ s, differentiate j (f i) := by
  simp [differentiate, map_sum]

private theorem coeff_differentiate {τ σ : Type*} [DecidableEq τ] (j : σ)
    (f : MvPolynomial τ (MvPolynomial σ ℤ)) (α : τ →₀ ℕ) :
    (differentiate j f).coeff α = pderiv j (f.coeff α) := by
  induction f using MvPolynomial.induction_on generalizing α with
  | C r => by_cases h : (0 : τ →₀ ℕ) = α <;> simp [differentiate_C, coeff_C, h]
  | add f g hf hg => simp [differentiate_add, hf, hg]
  | mul_X f i hf =>
    by_cases h : α i = 0 <;> simp [differentiate_mul, differentiate_X, coeff_mul_X', hf, h]

/-- A single coordinate of the symmetric covariance, indexed in upper-triangular order. -/
abbrev Covariance (n : ℕ) := {ij : Fin n × Fin n // ij.1 ≤ ij.2}

inductive Slot (n : ℕ) where
  | weight
  | mean (j : Fin n)
  | covariance (ij : Covariance n)
  deriving DecidableEq

abbrev Parameter (n k : ℕ) := Fin k × Slot n
abbrev ParameterPolynomial (n k : ℕ) := MvPolynomial (Parameter n k) ℤ
abbrev PhasePolynomial (n : ℕ) (R : Type*) [CommSemiring R] := MvPolynomial (Fin (n + 1)) R

def covarianceMultiplicity {n : ℕ} (ij : Covariance n) : ℕ :=
  if ij.1.1 = ij.1.2 then 1 else 2

def phase {n : ℕ} {R : Type*} [CommSemiring R] (j : Fin n) : PhasePolynomial n R :=
  X j.succ

def meanForm {n : ℕ} {R : Type*} [CommSemiring R]
    (μ : Fin n → R) : PhasePolynomial n R :=
  X 0 + ∑ i, C (μ i) * phase i

def covarianceForm {n : ℕ} {R : Type*} [CommSemiring R]
    (entries : Covariance n → R) : PhasePolynomial n R :=
  ∑ ij, (covarianceMultiplicity ij : PhasePolynomial n R) * C (entries ij) *
    (phase ij.1.1 * phase ij.1.2)

def moment {R : Type*} [CommSemiring R] (a q : R) : R :=
  a ^ 4 + 6 * a ^ 2 * q + 3 * q ^ 2

private def a {n k : ℕ} (c : Fin k) : PhasePolynomial n (ParameterPolynomial n k) :=
  meanForm fun j => X (c, .mean j)

private def q {n k : ℕ} (c : Fin k) : PhasePolynomial n (ParameterPolynomial n k) :=
  covarianceForm fun ij => X (c, .covariance ij)

private def w {n k : ℕ} (c : Fin k) : PhasePolynomial n (ParameterPolynomial n k) :=
  C (X (c, .weight))

/-- The unrestricted-weight homogenized fourth-moment coefficient map. -/
def mixture {n k : ℕ} : PhasePolynomial n (ParameterPolynomial n k) :=
  ∑ c, w c * moment (a c) (q c)

/-- The ordinary monomial coefficient Jacobian, with all symmetric entries free. -/
def jacobianEntry {n k : ℕ} (α : Fin (n + 1) →₀ ℕ) (j : Parameter n k) :
    ParameterPolynomial n k :=
  pderiv j (mixture.coeff α)

private theorem differentiate_coord {n k : ℕ} (j s : Parameter n k) :
    differentiate (τ := Fin (n + 1)) j (C (X s)) = if j = s then 1 else 0 := by
  by_cases h : j = s
  · subst s
    simp [differentiate_C]
  · simp [differentiate_C, pderiv_X_of_ne (Ne.symm h), h]

private theorem differentiate_w {n k : ℕ} (c : Fin k) (s : Parameter n k) :
    differentiate s (w c) = if s = (c, .weight) then 1 else 0 :=
  differentiate_coord _ _

private theorem differentiate_a {n k : ℕ} (c d : Fin k) (s : Slot n) :
    differentiate (d, s) (a c) =
      if d = c then
        match s with
        | .mean j => phase j
        | _ => 0
      else 0 := by
  by_cases h : d = c <;> cases s <;>
    simp [a, meanForm, phase, differentiate_add, differentiate_sum, differentiate_mul,
      differentiate_X, differentiate_coord, Prod.mk.injEq, ite_mul, h]

private theorem differentiate_q {n k : ℕ} (c d : Fin k) (s : Slot n) :
    differentiate (d, s) (q c) =
      if d = c then
        match s with
        | .covariance ij =>
          (covarianceMultiplicity ij : PhasePolynomial n (ParameterPolynomial n k)) *
            (phase ij.1.1 * phase ij.1.2)
        | _ => 0
      else 0 := by
  by_cases h : d = c <;> cases s <;>
    simp [q, covarianceForm, phase, differentiate_sum, differentiate_mul, differentiate_X,
      differentiate_natCast, differentiate_coord, Prod.mk.injEq, mul_ite, h]

/-- The three symbolic column formulas. In the covariance case a single
coordinate contributes once on the diagonal and twice off the diagonal. -/
theorem symbolic_column {n k : ℕ} (c : Fin k) (s : Slot n)
    (α : Fin (n + 1) →₀ ℕ) :
    jacobianEntry α (c, s) =
      (match s with
        | .weight => moment (a c) (q c)
        | .mean j => 4 * w c * phase j * ((a c) ^ 3 + 3 * a c * q c)
        | .covariance ij =>
          6 * w c * (covarianceMultiplicity ij : PhasePolynomial n (ParameterPolynomial n k)) *
            phase ij.1.1 * phase ij.1.2 * ((a c) ^ 2 + q c)).coeff α := by
  rw [jacobianEntry, ← coeff_differentiate, mixture, differentiate_sum]
  congr 1
  rw [Finset.sum_eq_single c]
  · cases s <;>
      simp [moment, differentiate_add, differentiate_mul, differentiate_pow, differentiate_w,
        differentiate_a, differentiate_q, differentiate_ofNat] <;> ring
  · intro d _ h
    simp [moment, differentiate_add, differentiate_mul, differentiate_pow, differentiate_w,
      differentiate_a, differentiate_q, differentiate_ofNat, Ne.symm h]
  · simp

def residueColumn {n k : ℕ} (p : ℕ) (point : Parameter n k → ℤ) (c : Fin k) :
    Slot n → PhasePolynomial n (ZMod p)
  | s =>
    let A := meanForm fun j => (point (c, .mean j) : ZMod p)
    let Q := covarianceForm fun ij => (point (c, .covariance ij) : ZMod p)
    let W : PhasePolynomial n (ZMod p) := C (point (c, .weight) : ZMod p)
    match s with
    | .weight => moment A Q
    | .mean j => 4 * W * phase j * (A ^ 3 + 3 * A * Q)
    | .covariance ij =>
      6 * W * (covarianceMultiplicity ij : PhasePolynomial n (ZMod p)) *
        phase ij.1.1 * phase ij.1.2 * (A ^ 2 + Q)

/-- Entrywise specialization gives exactly the coefficients of the explicit
residue columns. This allows use with any integer point, including a covariance
constructed from a matrix factor. -/
theorem specialize_jacobianEntry {n k : ℕ} (p : ℕ) (point : Parameter n k → ℤ)
    (c : Fin k) (s : Slot n) (α : Fin (n + 1) →₀ ℕ) :
    QuarticMinor.specialize p point (jacobianEntry α (c, s)) =
      (residueColumn p point c s).coeff α := by
  rw [symbolic_column, ← coeff_map]
  cases s <;> simp [residueColumn, moment, a, q, w, meanForm, covarianceForm, phase,
    QuarticMinor.specialize, map_sum]

end

end QuarticSeed
