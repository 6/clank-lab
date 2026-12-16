import ClosedPrimitive
import ClosedRate

/- Real continuous linear form representing one
   entry of the connection applied to a matrix-valued function. -/
namespace Marin.Paths
open Rigidity
open Explicit (Ix Mat)
noncomputable section
set_option maxHeartbeats 1500000

variable (r : Root) (m : ℂ)

def mirrorL (p : Mirror) : V →L[ℝ] ℂ where
  toFun := hyperplane r p
  map_add' := by
    intro x y
    simpa using hyperplane_line r p x y 1
  map_smul' := by
    intro s x
    have hz : hyperplane r p 0 = 0 := by simp [hyperplane]
    simpa [hz, Complex.real_smul] using hyperplane_line r p 0 x s
  cont := by unfold hyperplane; split_ifs <;> fun_prop

lemma mirrorL_apply (p : Mirror) (v : V) : mirrorL r p v = hyperplane r p v := rfl

def frameForm (F : V → Mat ℂ) (i j : Ix) (x : V) : V →L[ℝ] ℂ :=
  ∑ k : Ix, ∑ p : Mirror,
    ((hyperplane r p x)⁻¹ * unitH⁻¹ * residues m p i k * F x k j) • mirrorL r p

lemma frameForm_apply (F : V → Mat ℂ) (i j : Ix) (x v : V) :
    frameForm r m F i j x v = (omega r m x v * F x) i j := by
  simp only [frameForm,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,mirrorL_apply,omega,weighted,logWeight,Matrix.mul_apply,Matrix.sum_apply,
    Matrix.smul_apply,Finset.sum_mul,div_eq_mul_inv]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro p _
  ring

lemma frameForm_smooth {B : Set V} (reg : ∀ x ∈ B, Regular x)
    {F : V → Mat ℂ} (hF : ∀ i j, ContDiffOn ℝ 1 (fun x => F x i j) B) (i j : Ix) :
    ContDiffOn ℝ 1 (frameForm r m F i j) B := by
  unfold frameForm
  apply ContDiffOn.sum
  intro k _
  apply ContDiffOn.sum
  intro p _
  let L : ℂ →L[ℝ] (V →L[ℝ] ℂ) :=
    (ContinuousLinearMap.toSpanSingleton ℂ (mirrorL r p)).restrictScalars ℝ
  have hp : ContDiffOn ℝ 1 (hyperplane r p) B := (mirrorL r p).contDiff.contDiffOn
  have hc := hp.inv (fun x hx => (complement r x).mp (reg x hx) p)
  exact L.contDiff.comp_contDiffOn (((hc.mul (contDiffOn_const (c := unitH⁻¹))).mul
    (contDiffOn_const (c := residues m p i k))).mul (hF k j))

#print axioms frameForm_apply
#print axioms frameForm_smooth
end
end Marin.Paths
