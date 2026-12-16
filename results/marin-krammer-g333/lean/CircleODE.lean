import Winding
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
namespace Marin.Paths
open Rigidity Complex Set
open Explicit (Ix Mat)
noncomputable section
variable (r : Root)
set_option maxHeartbeats 1500000

lemma log_deriv (p t) : HasDerivAt (logS r p) (deriv (formS r p) t / formS r p t) t := by
  have cr : DifferentiableAt ℝ (fun s : ℝ => ((2*s*Real.pi : ℝ) : ℂ)) t :=
    ofRealCLM.differentiableAt.comp t (show DifferentiableAt ℝ (fun s => 2*s*Real.pi) t by fun_prop)
  have d : DifferentiableAt ℝ angle t := by unfold angle; fun_prop
  by_cases hp : p = gen 0
  · subst p
    rw [form_zero,show logS r (gen 0) = angle by funext; simp [logS]]
    rw [(d.hasDerivAt.cexp.const_mul 2).deriv,← mul_assoc,
      mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) (exp_ne_zero _))]
    exact d.hasDerivAt
  · have df : DifferentiableAt ℝ (formS r p) t := by
      unfold formS form
      split_ifs <;> simp only [turn,disc,Fin.cases_zero] <;> fun_prop
    have h := (df.hasDerivAt.div_const (center r p)).clog_real (safe r hp t).2
    rw [div_div_div_cancel_right₀ (safe r hp t).1] at h
    rw [show logS r p = fun s => log (formS r p s / center r p) by funext; simp [logS,hp]]; exact h

def primitive (H : Mirror → Mat ℂ) (i j : Ix) (t : ℝ) :=
  ∑ p, (logS r p t / unitH) * H p i j

def connection (H : Mirror → Mat ℂ) (t : ℝ) : Mat ℂ :=
  Matrix.of fun i j => ∑ p, ((deriv (formS r p) t / formS r p t) / unitH) * H p i j

lemma primitive_deriv (H i j t) :
    HasDerivAt (primitive r H i j) (connection r H t i j) t := by
  exact HasDerivAt.sum fun p _ => ((log_deriv r p t).div_const unitH).mul_const (H p i j)

lemma increment (H i j) :
    primitive r H i j 1 - primitive r H i j 0 = 2 * H (gen 0) i j := by
  unfold primitive
  rw [← Finset.sum_sub_distrib]
  simp_rw [← sub_mul,← sub_div,wind]
  rw [Finset.sum_eq_single (gen 0)]
  · have nz : unitH ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
    rw [if_pos rfl,mul_div_cancel_right₀ _ nz]
  · intro p _ hp
    rw [if_neg hp,zero_div,zero_mul]
  · simp

local notation "A₀" => PowerSeries ℂ
local notation "cc" => PowerSeries.constantCoeff ℂ

/-- The two lowest degrees of D' = h Ω D on the explicit circle. -/
def OnCircle (T : Flat r ℂ) (H : Mirror → Mat ℂ) : Prop :=
  ∃ D : ℝ → Mat A₀, D 0 = 1 ∧ D 1 = T.τ (full r 0) ∧
    ∀ t ∈ Icc (0:ℝ) 1, ∀ i j,
      HasDerivAt (fun s => cc (D s i j)) 0 t ∧
      HasDerivAt (fun s => jetOne (D s) i j)
        ((connection r H t * (cc).mapMatrix (D t)) i j) t

theorem first {T : Flat r ℂ} {H} (h : OnCircle r T H) :
    jetOne (T.τ (full r 0)) = (2:ℂ) • H (gen 0) := by
  obtain ⟨D,start,finish,ode⟩ := h
  have zero (t) (ht : t ∈ Icc (0:ℝ) 1) : (cc).mapMatrix (D t) = 1 := by
    have a : (cc).mapMatrix (D t) = (cc).mapMatrix (D 0) := by
      ext i j
      exact constant_of_has_deriv_right_zero (f := fun s => cc (D s i j))
        (fun x hx => (ode x hx i j).1.continuousAt.continuousWithinAt)
        (fun x hx => (ode x (mem_Icc_of_Ico hx) i j).1.hasDerivWithinAt) t ht
    rw [a,start,map_one]
  rw [← finish]
  ext i j
  let g := fun s => jetOne (D s) i j - primitive r H i j s
  have der (t) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt g 0 t := by
    have d := (ode t ht i j).2.sub (primitive_deriv r H i j t)
    rw [zero t ht,mul_one,sub_self] at d
    exact d
  have eq := constant_of_has_deriv_right_zero (f := g)
    (fun x hx => (der x hx).continuousAt.continuousWithinAt)
    (fun x hx => (der x (mem_Icc_of_Ico hx)).hasDerivWithinAt)
    1 (right_mem_Icc.mpr zero_le_one)
  have init : jetOne (1 : Mat A₀) i j = 0 := by
    change PowerSeries.coeff ℂ 1 ((1 : Mat A₀) i j) = _
    simp [Matrix.one_apply,apply_ite (PowerSeries.coeff ℂ 1)]
  dsimp only [g] at eq
  rw [start,init] at eq
  rw [Matrix.smul_apply,smul_eq_mul,← increment r]
  linear_combination eq

#print axioms first
end
end Marin.Paths
