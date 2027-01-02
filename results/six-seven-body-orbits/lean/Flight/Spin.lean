import Flight.Cone
import Common.Relabel

/-! # Triple angular momentum

Convert the Jacobi expression into the sum of the three centered orbital
momenta. This gives relabeling invariance and permits subtraction of a
common acceleration before estimating torque. -/

noncomputable section
namespace SixSeven.Flight
open NBody Set

variable [Setting] (i j : Fin Setting.d)

lemma minor_smul (x y : Space) (a : ℝ) : minor (a • x) y i j = a * minor x y i j := by
  simp only [minor,PiLp.smul_apply,smul_eq_mul]
  ring

lemma minor_add (x y z : Space) :
    minor (x+y) z i j = minor x z i j + minor y z i j := by
  simp only [minor,PiLp.add_apply]
  ring

lemma minor_wedge (x y : Space) :
    minor x y i j = wedge x y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  simp [minor,wedge,EuclideanSpace.inner_single_right,mul_comm]

lemma jacobi_minor (b : PairMass) (x y u w : Space) :
    b.a*minor x u i j + b.b*minor y w i j =
      b.total*minor (b.center x y) (b.center u w) i j +
        minor (y-x) (b.μ • (w-u)) i j := by
  rw [← minor_smul i j _ _ b.total,b.momentum,minor_add,minor_smul,minor_smul]
  nth_rw 1 [PairMass.center]
  rw [b.right_center u w]
  simp only [minor,PiLp.smul_apply,PiLp.sub_apply,PiLp.add_apply,smul_eq_mul]
  linear_combination -(x i*(w j-u j)-(w i-u i)*x j)*b.l_mul -
    (y i*(w j-u j)-(w i-u i)*y j)*b.r_mul

variable {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ k, 0 < m k)

lemma spin_centered (x u : Config (Fin n)) :
    d.spin hm x u i j =
      m d.i * minor (x d.i-d.cm hm x) (u d.i) i j +
      m d.j * minor (x d.j-d.cm hm x) (u d.j) i j +
      m d.k * minor (x d.k-d.cm hm x) (u d.k) i j := by
  have he : m d.i*minor (x d.i) (u d.i) i j + m d.j*minor (x d.j) (u d.j) i j +
      m d.k*minor (x d.k) (u d.k) i j =
      (m d.i+m d.j+m d.k)*minor (d.cm hm x) (d.cm hm u) i j + d.spin hm x u i j := by
    have hx := jacobi_minor i j (d.mx hm) (x d.i) (x d.j) (u d.i) (u d.j)
    have hy := jacobi_minor i j (d.my hm) (d.g hm x) (x d.k) (d.g hm u) (u d.k)
    change _ = _ + (minor (d.x x) (d.px hm u) i j + minor (d.y hm x) (d.p hm u) i j)
    simp only [Triple.cm,Triple.g,Triple.y,Triple.px,Triple.x,Triple.p,Triple.mx,Triple.my,
      massesAt,PairMass.total] at hx hy ⊢
    linear_combination hx + hy
  have hs : (m d.i+m d.j+m d.k)*minor (d.cm hm x) (d.cm hm u) i j =
      m d.i*minor (d.cm hm x) (u d.i) i j + m d.j*minor (d.cm hm x) (u d.j) i j +
      m d.k*minor (d.cm hm x) (u d.k) i j := by
    have h := congrArg (fun z => minor (d.cm hm x) z i j) (d.center_eq hm u)
    simp only [minor,PiLp.smul_apply,PiLp.add_apply,smul_eq_mul] at h ⊢
    linear_combination h
  rw [hs] at he
  simp only [minor,PiLp.sub_apply] at he ⊢
  linear_combination -he

lemma same_spin {w : Triple n} (hw : d.Same w) (x u : Config (Fin n)) :
    d.spin hm x u i j = w.spin hm x u i j := by
  rw [spin_centered,spin_centered,hw.cm_eq hm]
  exact hw.sum (fun k => m k * minor (x k-w.cm hm x) (u k) i j)

lemma spin_shift (x u : Config (Fin n)) (a : Space) :
    d.spin hm x (fun k => u k - a) i j = d.spin hm x u i j := by
  have hg : d.g hm (fun k => u k - a) = d.g hm u - a := by
    unfold Triple.g PairMass.center
    module
  simp only [Triple.spin,Triple.p,Triple.px,Triple.x,Triple.y,hg,sub_sub_sub_cancel_right]

lemma minor_deriv {x y : ℝ → Space} {t : ℝ} {z : Space} (hx : HasDerivAt x (y t) t)
    (hy : HasDerivAt y z t) (a : ℝ) :
    HasDerivAt (fun r => minor (x r) (a • y r) i j) (minor (x t) (a • z) i j) t := by
  have h₁ (k : Fin Setting.d) : HasDerivAt (fun r => x r k) (y t k) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t hx
  have h₂ (k : Fin Setting.d) : HasDerivAt (fun r => (a • y r) k) ((a • z) k) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t (hy.const_smul a)
  refine (((h₁ i).mul (h₂ j)).sub ((h₂ i).mul (h₁ j))).congr_deriv ?_
  simp only [minor,PiLp.smul_apply,smul_eq_mul]
  ring

lemma spin_deriv {q u : ℝ → Config (Fin n)} {t : ℝ} {I : Set ℝ}
    (hr : Regular m q u I) (ht : t ∈ I) :
    HasDerivAt (fun r => d.spin hm (q r) (u r) i j)
      (d.spin hm (q t) (force m (q t)) i j) t := by
  have hp := hasDerivAt_pi.mp (hr.position t ht)
  have hu := hasDerivAt_pi.mp (hr.velocity t ht)
  exact (minor_deriv i j (y := fun r => d.x (u r)) ((hp d.j).sub (hp d.i))
    ((hu d.j).sub (hu d.i)) (d.mx hm).μ).add
    (minor_deriv i j (y := fun r => d.y hm (u r))
      ((hp d.k).sub ((d.mx hm).center_deriv (hp d.i) (hp d.j)))
      ((hu d.k).sub ((d.mx hm).center_deriv (hu d.i) (hu d.j))) (d.my hm).μ)

end SixSeven.Flight
