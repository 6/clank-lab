import Radial
import Mathlib.Data.Matrix.Mul

/- Work with the logarithmic equation. The
   numerator includes the regular terms as well as the commutator. -/
namespace Marin.Paths
noncomputable section
set_option maxHeartbeats 700000

variable {ι : Type} [Fintype ι]
local notation "M" => Matrix ι ι ℂ

def Hol (A : ℂ → M) : Prop := ∀ i j, DifferentiableOn ℂ (fun z => A z i j) region

def numerator (B U : ℂ → M) (z : ℂ) := B z * U z - U z * B 0

def removed (B U : ℂ → M) (z : ℂ) : M :=
  Matrix.of fun i j => dslope (fun w => numerator B U w i j) 0 z

theorem removable {B U : ℂ → M} (b : Hol B) (u : Hol U) :
    Hol (removed B U) := by
  intro i j
  apply (Complex.differentiableOn_dslope (region_open.mem_nhds region_zero)).mpr
  simp only [numerator,Matrix.sub_apply,Matrix.mul_apply]
  exact (DifferentiableOn.sum fun k _ => (b i k).mul (u k j)).sub
    (DifferentiableOn.sum fun k _ => (u i k).mul (differentiableOn_const _))

lemma removed_mul {B U : ℂ → M} (hz : B 0 * U 0 = U 0 * B 0) (z : ℂ) :
    z • removed B U z = numerator B U z := by
  have h : numerator B U 0 = 0 := sub_eq_zero.mpr hz
  ext i j
  simpa only [sub_zero,h,Matrix.zero_apply] using
    sub_smul_dslope (fun w => numerator B U w i j) 0 z

lemma removed_center (B U : ℂ → M) (i j) :
    removed B U 0 i j = deriv (fun w => numerator B U w i j) 0 :=
  dslope_same _ _

variable [DecidableEq ι]

/-- The factor c is iπ for the S disc. -/
def frameCoeff (c : ℂ) (B : ℂ → M) : ℕ → ℂ → M
  | 0, _ => 1
  | n+1, z => Matrix.of fun i j =>
      radialPrim (fun w => removed B (frameCoeff c B n) w i j / c) z

variable {B : ℂ → Matrix ι ι ℂ} (c : ℂ)

lemma frame_center (B : ℂ → M) (n : ℕ) : frameCoeff c B (n+1) 0 = 0 := by
  ext i j
  simp only [frameCoeff,Matrix.of_apply,radial_zero,Matrix.zero_apply]

lemma frame_hol (b : Hol B) (n : ℕ) : Hol (frameCoeff c B n) := by
  induction n with
  | zero =>
    intro i j
    exact differentiableOn_const ((1 : M) i j)
  | succ n ih =>
    intro i j z hz
    exact (radial_deriv (((removable b ih) i j).div_const c) hz).differentiableAt.differentiableWithinAt

theorem frame_step (b : Hol B) (n) {z} (hz : z ∈ region) (i j) :
    HasDerivAt (fun w => frameCoeff c B (n+1) w i j)
      (removed B (frameCoeff c B n) z i j / c) z :=
  radial_deriv (((removable b (frame_hol c b n)) i j).div_const c) hz

theorem frame_curve (hc : c ≠ 0) (b : Hol B) (n) {γ : ℝ → ℂ} {t : ℝ}
    (hz : γ t ∈ region) (d : HasDerivAt γ (γ t * c) t) (i j) :
    HasDerivAt (fun s => frameCoeff c B (n+1) (γ s) i j)
      (numerator B (frameCoeff c B n) (γ t) i j) t := by
  have h : B 0 * frameCoeff c B n 0 = frameCoeff c B n 0 * B 0 := by
    cases n with
    | zero => simp [frameCoeff]
    | succ k => rw [frame_center,mul_zero,zero_mul]
  rw [← removed_mul h,Matrix.smul_apply,smul_eq_mul]
  convert (frame_step c b n hz i j).comp t d using 1
  field_simp
  ring

#print axioms removable
#print axioms frame_step
#print axioms frame_curve
end
end Marin.Paths
