import Flight.Slope

/-! # Two F edges incident to a common target

Subtract the two residuals after a separate radial shear on each column.
The common target velocity cancels. The difference is the momentum
conjugate to the short column after one fixed change of coordinates. -/

noncomputable section
namespace SixSeven.Flight.Twin
open NBody Set MeasureTheory Relative
open scoped ENNReal
set_option synthInstance.maxSize 3072
variable [Setting] {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {m : ι → ℝ} {i j s : ι} {B W U V Q : ℝ}

def slopes (k : ℕ) (x y : ℝ) (l : Fin (k+2)) :=
  if l = b k then x else if l = a k then y else 0

omit [Setting] in
lemma ab : a k ≠ b k := Fin.castSucc_ne_last _

omit [DecidableEq ι] in
lemma at_zero (e : Fin (k+2) ≃ {l // l ≠ i}) (z : FullPhase ι) :
    cols e 0 m z = (linear e m z).2 := by
  simp only [cols,Relative.shear,LinearMap.coe_mk,AddHom.coe_mk,zero_smul,sub_zero,add_zero,
    ite_self]

variable (e : Fin (k+2) ≃ {l // l ≠ i}) (hj : (e (b k)).val = j) (hs : (e (a k)).val = s)
include hj hs

lemma subtract (hm : ∀ l, 0 < m l) (z : FullPhase ι) (x y : ℝ) (u : Space)
    (h₁ : ‖z.2 j - u - x • (z.1 j - z.1 i)‖ ≤ 3*Q)
    (h₂ : ‖z.2 s - u - y • (z.1 s - z.1 i)‖ ≤ 3*Q) :
    let t := slopes k (m j*x) (m s*y)
    ‖(mix (a k) (b k) (m j/m s) (tilt t (cols e 0 m z))).2 (b k)‖ ≤ 6*m j*Q := by
  let p := z.2 j - u - x • (z.1 j - z.1 i)
  let q := z.2 s - u - y • (z.1 s - z.1 i)
  have he : m j / m s * m s = m j := div_mul_cancel₀ _ (hm _).ne'
  dsimp only
  rw [at_zero]
  simp only [mix,LinearMap.coe_mk,AddHom.coe_mk,tilt,linear,slopes,ite_true,ab,ite_false,hj,hs]
  rw [smul_sub (m j/m s),smul_smul (m j/m s),smul_smul (m j/m s),←mul_assoc,he]
  convert show ‖m j • (p-q)‖ ≤ 6*m j*Q from ?_ using 2
  · unfold p q
    module
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hm j)]
  apply (mul_le_mul_of_nonneg_left ((norm_sub_le p q).trans (add_le_add h₁ h₂)) (hm j).le).trans_eq
  ring

lemma ff_columns (hm : ∀ l, 0 < m l) (z : FullPhase ι) (x y : ℝ)
    (hw : 0 < W) (hUV : U ≤ V)
    (hx : ‖z.1 j - z.1 i‖ ≤ U) (hy : ‖z.1 s - z.1 i‖ ≤ V)
    (hp : ‖x • (z.1 j - z.1 i)‖ ≤ 4*W) (hq : ‖y • (z.1 s - z.1 i)‖ ≤ 4*W) :
    let t := slopes k (m j*x) (m s*y)
    let w := cols e 0 m z
    let r := mix (a k) (b k) (m j/m s) (tilt t w)
    (∀ l, ‖t l • w.1 l‖ ≤ (4*(m j + m s))*W) ∧
      ‖r.1 (a k)‖ ≤ (1+m j/m s)*V ∧ ‖r.1 (b k)‖ ≤ U := by
  have hj' := hm j
  have hs' := hm s
  dsimp only
  rw [at_zero]
  constructor
  · intro l
    simp only [slopes,linear,LinearMap.coe_mk,AddHom.coe_mk]
    split_ifs with h h'
    · rw [h,hj,mul_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hj']
      nlinarith only [mul_le_mul_of_nonneg_left hp hj'.le,mul_pos hs' hw]
    · rw [h',hs,mul_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hs']
      nlinarith only [mul_le_mul_of_nonneg_left hq hs'.le,mul_pos hj' hw]
    · rw [zero_smul,norm_zero]; positivity
  simp only [mix,LinearMap.coe_mk,AddHom.coe_mk,tilt,linear,ite_true,ab.symm,ite_false,hj,hs]
  refine ⟨(norm_add_le _ _).trans ?_,hx⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hj' hs'),add_mul,one_mul]
  exact add_le_add hy (mul_le_mul_of_nonneg_left (hx.trans hUV) (by positivity))

end SixSeven.Flight.Twin
