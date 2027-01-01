import NBody.Kernel

/-!
# Two masses: tidal correction, relative energy and the center of mass

Adapted from Tanaka, `TruthMines/FiveBody` (MIT licence, see `LICENSE-truth-mines`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace NBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable [Setting]

structure PairMass where
  a : ℝ
  b : ℝ
  ha : 0 < a
  hb : 0 < b

namespace PairMass
variable (m : PairMass)

def total := m.a + m.b
def μ := m.a*m.b/m.total
def l := m.b/m.total
def r := -(m.a/m.total)

lemma total_pos : 0 < m.total := add_pos m.ha m.hb
lemma μ_pos : 0 < m.μ := div_pos (mul_pos m.ha m.hb) m.total_pos
lemma l_mul : m.a*m.l = m.μ := by unfold l μ; ring
lemma r_mul : m.b*m.r = -m.μ := by unfold r μ; ring
lemma reduced : m.μ*m.total = m.a*m.b := div_mul_cancel₀ _ m.total_pos.ne'
lemma diff : m.l-m.r = 1 := by
  rw [l,r,sub_neg_eq_add,← add_div,add_comm]
  exact div_self m.total_pos.ne'

lemma left_norm (x : Space) : ‖m.l • x‖ ≤ ‖x‖ := by
  rw [norm_smul, Real.norm_eq_abs, l, abs_of_pos (div_pos m.hb m.total_pos)]
  exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one m.total_pos).mpr
    (le_add_of_nonneg_left m.ha.le))

lemma right_norm (x : Space) : ‖m.r • x‖ ≤ ‖x‖ := by
  rw [norm_smul, Real.norm_eq_abs, r, abs_neg, abs_of_pos (div_pos m.ha m.total_pos)]
  exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one m.total_pos).mpr
    (le_add_of_nonneg_right m.hb.le))

def correction (x y : Space) : ℝ :=
  m.a*(newton (y+m.l • x) - newton y) + m.b*(newton (y+m.r • x) - newton y)

def residual (x y : Space) : Space :=
  m.a • (grav (y+m.l • x) - grav y) + m.b • (grav (y+m.r • x) - grav y)

def perturbation (x y : Space) : Space :=
  grav (y+m.r • x) - grav (y+m.l • x)

lemma correction_bound {x y : Space} (hy : y ≠ 0) (h : ‖x‖ ≤ ‖y‖/2) :
    |m.correction x y| ≤ m.total * (320 * ‖y‖ ^ (-(α+2)) * ‖x‖^2) := by
  have h₁ := newton_error hy ((m.left_norm x).trans h)
  have h₂ := newton_error hy ((m.right_norm x).trans h)
  have he : m.correction x y =
      m.a*(newton (y+m.l • x) - newton y - ⟪grav y,m.l • x⟫) +
      m.b*(newton (y+m.r • x) - newton y - ⟪grav y,m.r • x⟫) := by
    rw [correction,real_inner_smul_right,real_inner_smul_right, mul_sub m.a (_-_) _,
      mul_sub m.b (_-_) _, ← mul_assoc, ← mul_assoc m.b, m.l_mul, m.r_mul]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos m.ha, abs_of_pos m.hb, total, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (h₁.trans (by gcongr; exact m.left_norm x)) m.ha.le)
    (mul_le_mul_of_nonneg_left (h₂.trans (by gcongr; exact m.right_norm x)) m.hb.le)

lemma residual_bound {x y : Space} (hy : y ≠ 0) (h : ‖x‖ ≤ ‖y‖/2) :
    ‖m.residual x y‖ ≤ m.total * (2304 * ‖y‖ ^ (-(α+3)) * ‖x‖^2) := by
  have h₁ := grav_error hy ((m.left_norm x).trans h)
  have h₂ := grav_error hy ((m.right_norm x).trans h)
  have he : m.residual x y =
      m.a • (grav (y+m.l • x) - grav y - tidal y (m.l • x)) +
      m.b • (grav (y+m.r • x) - grav y - tidal y (m.r • x)) := by
    rw [residual,tidal_smul,tidal_smul,smul_sub m.a (_-_) _,smul_sub m.b (_-_) _,
      smul_smul, smul_smul, m.l_mul, m.r_mul,neg_smul]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos m.ha, abs_of_pos m.hb, total, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (h₁.trans (by gcongr; exact m.left_norm x)) m.ha.le)
    (mul_le_mul_of_nonneg_left (h₂.trans (by gcongr; exact m.right_norm x)) m.hb.le)

lemma perturbation_bound {x y : Space} (hy : y ≠ 0) (h : ‖x‖ ≤ ‖y‖/2) :
    ‖m.perturbation x y‖ ≤ 640 * ‖y‖ ^ (-(α+2)) * ‖x‖ := by
  have h₁ := grav_variation hy ((m.left_norm x).trans h)
  have h₂ := grav_variation hy ((m.right_norm x).trans h)
  rw [perturbation, ← sub_sub_sub_cancel_right _ _ (grav y)]
  refine (norm_sub_le _ _).trans ?_
  calc
    _ ≤ 320 * ‖y‖ ^ (-(α+2)) * ‖x‖ + 320 * ‖y‖ ^ (-(α+2)) * ‖x‖ :=
      add_le_add (h₂.trans (by gcongr; exact m.right_norm x))
        (h₁.trans (by gcongr; exact m.left_norm x))
    _ = _ := by ring

end PairMass
namespace PairMass
variable (m : PairMass)

def energy (x v : Space) : ℝ := (m.μ/2) * ‖v‖^2 + (m.a*m.b)*newton x

def acceleration (x f : Space) : Space := -(m.total • grav x) + f

lemma energy_deriv {x v : ℝ → Space} {f : Space} {t : ℝ} (hx : HasDerivAt x (v t) t)
    (hv : HasDerivAt v (m.acceleration (x t) f) t) (hn : x t ≠ 0) :
    HasDerivAt (fun s => m.energy (x s) (v s)) (m.μ * ⟪f,v t⟫) t := by
  have h := (hv.norm_sq.const_mul (m.μ/2)).add ((newton_deriv hx hn).const_mul (m.a*m.b))
  unfold energy
  convert h using 1
  rw [acceleration, inner_add_right, inner_neg_right,real_inner_smul_right,
    real_inner_comm (grav (x t)) (v t), real_inner_comm f (v t), ← m.reduced]
  ring

lemma correction_deriv {x y : ℝ → Space} {v u : Space} {t : ℝ}
    (hx : HasDerivAt x v t) (hy : HasDerivAt y u t)
    (hn : y t ≠ 0) (hxy : ‖x t‖ ≤ ‖y t‖/2) :
    HasDerivAt (fun s => m.correction (x s) (y s))
      (⟪m.residual (x t) (y t),u⟫ - m.μ * ⟪m.perturbation (x t) (y t),v⟫) t := by
  have h₀ := newton_deriv hy hn
  have h₁ := newton_deriv (hy.add (hx.const_smul m.l))
    (perturb_nonzero hn ((m.left_norm _).trans hxy))
  have h₂ := newton_deriv (hy.add (hx.const_smul m.r))
    (perturb_nonzero hn ((m.right_norm _).trans hxy))
  have h := ((h₁.sub h₀).const_mul m.a).add ((h₂.sub h₀).const_mul m.b)
  unfold correction
  convert h using 1
  simp only [residual,perturbation,Pi.add_apply,Pi.smul_apply,inner_add_left,inner_sub_left,
    inner_add_right,real_inner_smul_left,real_inner_smul_right]
  linear_combination -⟪grav (y t + m.l • x t),v⟫ * m.l_mul -
    ⟪grav (y t + m.r • x t),v⟫ * m.r_mul

end PairMass
namespace PairMass
variable (m : PairMass)

def center (q₁ q₂ : Space) := q₁ + m.l • (q₂-q₁)

lemma right_center (q₁ q₂ : Space) : m.center q₁ q₂ = q₂ + m.r • (q₂-q₁) := by
  unfold center
  rw [show m.l = 1+m.r by linarith [m.diff],add_smul,one_smul]
  abel

lemma momentum (q₁ q₂ : Space) :
    m.total • m.center q₁ q₂ = m.a • q₁ + m.b • q₂ := by
  rw [center,smul_add,smul_smul,l,mul_div_cancel₀ _ m.total_pos.ne',total]
  module

lemma center_sub (q₁ q₂ u₁ u₂ : Space) :
    m.center q₁ q₂ - m.center u₁ u₂ = m.center (q₁-u₁) (q₂-u₂) := by
  unfold center
  module

lemma center_deriv {q₁ q₂ : ℝ → Space} {u₁ u₂ : Space} {t : ℝ}
    (h₁ : HasDerivAt q₁ u₁ t) (h₂ : HasDerivAt q₂ u₂ t) :
    HasDerivAt (fun s => m.center (q₁ s) (q₂ s)) (m.center u₁ u₂) t :=
  h₁.add ((h₂.sub h₁).const_smul m.l)

lemma jacobi_inner (q₁ q₂ u₁ u₂ : Space) :
    m.a*⟪q₁,u₁⟫ + m.b*⟪q₂,u₂⟫ =
      m.total*⟪m.center q₁ q₂,m.center u₁ u₂⟫ + ⟪q₂-q₁,m.μ • (u₂-u₁)⟫ := by
  rw [← real_inner_smul_left (m.center q₁ q₂), m.momentum, inner_add_left,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,inner_sub_left]
  nth_rw 1 [center]
  rw [m.right_center u₁ u₂]
  simp only [inner_add_right,real_inner_smul_right]
  linear_combination -⟪q₁,u₂-u₁⟫ * m.l_mul - ⟪q₂,u₂-u₁⟫ * m.r_mul

lemma jacobi_norm (q₁ q₂ : Space) :
    m.a*‖q₁‖^2 + m.b*‖q₂‖^2 =
      m.total*‖m.center q₁ q₂‖^2 + m.μ*‖q₂-q₁‖^2 := by
  simpa only [real_inner_smul_right,real_inner_self_eq_norm_sq] using
    m.jacobi_inner q₁ q₂ q₁ q₂

end PairMass

end NBody
