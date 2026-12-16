import FlatRate
import Mathlib.Analysis.Calculus.Deriv.Inv

/- Exterior derivative of each successive
right-hand side of the local frame recursion, entry by entry. -/
namespace Marin.Paths
open Rigidity
open Explicit (Ix Mat)
noncomputable section
set_option maxHeartbeats 1200000

variable (r : Root) (m : ℂ)

def dOmega (x v w : V) : Mat ℂ :=
  weighted (residues m) fun p =>
    -(hyperplane r p v * hyperplane r p w) / hyperplane r p x ^ 2 / unitH

lemma dOmega_symm (x v w : V) : dOmega r m x v w = dOmega r m x w v := by
  unfold dOmega
  congr 1
  funext p
  rw [mul_comm]

lemma hyperplane_line (p : Mirror) (x v : V) (s : ℝ) :
    hyperplane r p (x + s • v) = hyperplane r p x + (s:ℂ) * hyperplane r p v := by
  simp only [hyperplane,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    Complex.real_smul]
  split_ifs <;> ring

theorem omega_deriv {x : V} (hx : Regular x) (v w : V) (i j : Ix) :
    HasDerivAt (fun s : ℝ => omega r m (x + s • v) w i j)
      (dOmega r m x v w i j) 0 := by
  simp only [omega,dOmega,weighted,logWeight,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    hyperplane_line]
  apply HasDerivAt.sum
  intro p _
  have n := (complement r x).mp hx p
  have d := ((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const (hyperplane r p v)).const_add
    (hyperplane r p x)
  have q := (hasDerivAt_const (0 : ℝ) (hyperplane r p w)).div d (by simpa using n)
  simpa [mul_comm (hyperplane r p w) (hyperplane r p v)] using
    (q.div_const unitH).mul_const (residues m p i j)

/-- If dF = Ω G at x then the derivative of Ω F is symmetric there.
The first step F = I uses G = 0. -/
theorem closed_step {x : V} (hx : Regular x) {F : V → Mat ℂ} {G : Mat ℂ}
    (h : ∀ (v : V) i j, HasDerivAt (fun s : ℝ => F (x + s • v) i j)
      ((omega r m x v * G) i j) 0) (v w : V) (i j : Ix) :
    ∃ D : ℂ, HasDerivAt (fun s : ℝ => (omega r m (x + s • v) w * F (x + s • v)) i j) D 0 ∧
      HasDerivAt (fun s : ℝ => (omega r m (x + s • w) v * F (x + s • w)) i j) D 0 := by
  have formula (a b : V) :
      HasDerivAt (fun s : ℝ => (omega r m (x + s • a) b * F (x + s • a)) i j)
      ((dOmega r m x a b * F x + omega r m x b * (omega r m x a * G)) i j) 0 := by
    simp only [Matrix.mul_apply,Matrix.add_apply,← Finset.sum_add_distrib]
    apply HasDerivAt.sum
    intro k _
    simpa only [zero_smul,add_zero,Matrix.mul_apply] using
      (omega_deriv r m hx a b i k).mul (h a k j)
  refine ⟨_,formula v w,?_⟩
  rw [dOmega_symm r m x v w,← mul_assoc,
    ← (omega_commute r m hx v w).eq,mul_assoc]
  exact formula w v

#print axioms omega_deriv
#print axioms closed_step
end
end Marin.Paths
