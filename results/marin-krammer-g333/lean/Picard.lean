import Sparse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/- Left multiplication, formal h, no summability in h. -/
namespace Marin.Paths
open Explicit (Ix Mat)
open Set
noncomputable section

local notation "A₀" => PowerSeries ℂ

def RegularRate (A : ℝ → Mat ℂ) : Prop := ∀ i j, Continuous fun t => A t i j

def term (A : ℝ → Mat ℂ) : ℕ → ℝ → Mat ℂ
  | 0, _ => 1
  | n+1, t => Matrix.of fun i j => ∫ s in (0:ℝ)..t, (A s * term A n s) i j

def flow (A : ℝ → Mat ℂ) (t : ℝ) : Mat A₀ :=
  Matrix.of fun i j => PowerSeries.mk fun n => term A n t i j

variable {A : ℝ → Mat ℂ}

lemma step_cont (ha : RegularRate A) {B : ℝ → Mat ℂ} (hb : RegularRate B) :
    RegularRate fun t => A t * B t := by
  intro i j
  simp only [Matrix.mul_apply]
  exact continuous_finset_sum _ fun k _ => (ha i k).mul (hb k j)

lemma term_cont (ha : RegularRate A) (n) : RegularRate (term A n) := by
  induction n with
  | zero => exact fun _ _ => continuous_const
  | succ n ih =>
    intro i j
    exact continuous_iff_continuousAt.mpr fun t =>
      ((step_cont ha ih i j).integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt

theorem term_deriv (ha : RegularRate A) (n t i j) :
    HasDerivAt (fun s => term A (n+1) s i j) ((A t * term A n t) i j) t :=
  ((step_cont ha (term_cont ha n) i j).integral_hasStrictDerivAt 0 t).hasDerivAt

lemma coeff_flow (A n t i j) : PowerSeries.coeff ℂ n (flow A t i j) = term A n t i j :=
  by simp [flow]

lemma initial (A : ℝ → Mat ℂ) : flow A 0 = 1 := by
  ext i j n
  rw [coeff_flow]
  cases n <;> simp [term, Matrix.one_apply, apply_ite (PowerSeries.coeff ℂ _)]

lemma reduction_flow (A t) : (PowerSeries.constantCoeff ℂ).mapMatrix (flow A t) = 1 := by
  ext i j
  change PowerSeries.constantCoeff ℂ (flow A t i j) = _
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,coeff_flow]
  rfl

/-- Any two coefficient families with the same initial data and prescribed
successive derivatives on the interval agree. The rates need only agree there. -/
theorem successive_unique {D E : ℕ → ℝ → Mat ℂ}
    (start : ∀ n, D n 0 = E n 0)
    (base : ∀ t ∈ Icc (0:ℝ) 1, D 0 t = E 0 t)
    (d : ∀ n t, t ∈ Icc (0:ℝ) 1 → ∀ i j,
      HasDerivAt (fun s => D (n+1) s i j) ((A t * D n t) i j) t)
    (e : ∀ n t, t ∈ Icc (0:ℝ) 1 → ∀ i j,
      HasDerivAt (fun s => E (n+1) s i j) ((A t * E n t) i j) t) :
    ∀ n t, t ∈ Icc (0:ℝ) 1 → D n t = E n t := by
  intro n
  induction n with
  | zero => exact base
  | succ n ih =>
    intro t ht
    ext i j
    let g := fun s => D (n+1) s i j - E (n+1) s i j
    have h (s) (hs : s ∈ Icc (0:ℝ) 1) : HasDerivAt g 0 s := by
      have k := (d n s hs i j).sub (e n s hs i j)
      rw [ih s hs,sub_self] at k
      exact k
    have c := constant_of_has_deriv_right_zero (f := g)
      (fun x hx => (h x hx).continuousAt.continuousWithinAt)
      (fun x hx => (h x (mem_Icc_of_Ico hx)).hasDerivWithinAt) t ht
    exact sub_eq_zero.mp (c.trans (by simp [g,start]))

lemma term_start (A : ℝ → Mat ℂ) (n : ℕ) : term A (n+1) 0 = 0 := by
  ext; simp [term]

theorem intertwine_flow {B : ℝ → Mat ℂ} (ha : RegularRate A) (hb : RegularRate B)
    (P : Mat ℂ) (hp : ∀ t ∈ Icc (0:ℝ) 1, A t * P = P * B t) :
    let Q := (PowerSeries.C ℂ).mapMatrix P
    flow A 1 * Q = Q * flow B 1 := by
  have same := successive_unique (A := A)
    (D := fun n t => term A n t * P) (E := fun n t => P * term B n t)
    (by
      intro n
      cases n
      · simp [term]
      · simp only [term_start,zero_mul,mul_zero])
    (by intros; simp [term])
    (by
      intro n t _ i j
      rw [← mul_assoc]
      simp only [Matrix.mul_apply]
      exact HasDerivAt.sum fun k _ => (term_deriv ha n t i k).mul_const (P k j))
    (by
      intro n t ht i j
      rw [← mul_assoc,hp t ht,mul_assoc]
      simp only [Matrix.mul_apply]
      exact HasDerivAt.sum fun k _ => (term_deriv hb n t k j).const_mul (P i k))
  dsimp only
  ext i j n
  simp only [Matrix.mul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, map_sum,
    PowerSeries.coeff_mul_C,PowerSeries.coeff_C_mul,coeff_flow]
  exact congrArg (fun M => M i j) (same n 1 (right_mem_Icc.mpr zero_le_one))

#print axioms term_deriv
#print axioms successive_unique
#print axioms intertwine_flow
end
end Marin.Paths
