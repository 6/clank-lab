import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.NormNum

/- Sum the Arnold identity over ordered pairs.
No choice of orientation or enumeration of lines is needed. -/
namespace Marin.Paths
noncomputable section
open Finset
variable {ι A : Type} [Fintype ι] [Ring A] [Algebra ℂ A]

def weighted (H : ι → A) (f : ι → ℂ) := ∑ i, f i • H i

def skew (f g : ι → ℂ) (i j : ι) := f i * g j - f j * g i

private lemma expand (H : ι → A) (f g : ι → ℂ) :
    weighted H f * weighted H g - weighted H g * weighted H f =
    ∑ i, ∑ j, (f i * g j) • (H i * H j - H j * H i) := by
  unfold weighted
  rw [sum_mul, mul_sum _ _ (∑ j, g j • H j), ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul,smul_sub,mul_comm (g j) (f i)]

omit [Algebra ℂ A] in
private lemma rotate_sum (c : ι → ι → ι) (hc : ∀ i j, c (c i j) j = i)
    (F : ι → ι → A) :
    ∑ i, ∑ j, F j (c i j) = ∑ i, ∑ j, F i j := by
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  exact Equiv.sum_comp (Function.Involutive.toPerm (fun i => c i j) (fun i => hc i j)) (F j)

private lemma unscale {a : ℂ} {x : A} (ha : a ≠ 0) (h : a • x = 0) : x = 0 := by
  rw [← one_smul ℂ x,← inv_mul_cancel₀ ha,mul_smul,h,smul_zero]

private lemma cyclic_zero (c : ι → ι → ι) (hc : ∀ i j, c (c i j) j = i)
    (hn : ∀ i j, c j (c i j) = i) (F : ι → ι → A)
    (hz : ∀ i j, F i j + F j (c i j) + F (c i j) i = 0) :
    ∑ i, ∑ j, F i j = 0 := by
  have twice := rotate_sum c hc (fun i j => F j (c i j))
  simp only [hn] at twice
  have e : (∑ i, ∑ j, (F i j + F j (c i j) + F (c i j) i)) = 0 := by simp [hz]
  simp only [sum_add_distrib] at e
  rw [twice,rotate_sum c hc F] at e
  have h : (3 : ℂ) • (∑ i, ∑ j, F i j) = 0 := by
    rw [show (3:ℂ) = 1+1+1 by norm_num,add_smul,add_smul,one_smul]
    exact e
  exact unscale (by norm_num) h

/-- Cyclic commutators and the three-term relation imply that the
two evaluated logarithmic sums commute. Includes repeated indices. -/
theorem commute_of_cyclic (c : ι → ι → ι) (hc : ∀ i j, c (c i j) j = i)
    (hn : ∀ i j, c j (c i j) = i) (H : ι → A) (f g : ι → ℂ)
    (br : ∀ i j, H i * H j - H j * H i = H j * H (c i j) - H (c i j) * H j)
    (arn : ∀ i j, skew f g i j + skew f g j (c i j) + skew f g (c i j) i = 0) :
    Commute (weighted H f) (weighted H g) := by
  have vanish : ∑ i, ∑ j, skew f g i j • (H i * H j - H j * H i) = 0 := by
    apply cyclic_zero c hc hn
    intro i j
    have b := br j (c i j)
    rw [hn] at b
    rw [← b,← br i j,← add_smul,← add_smul,arn,zero_smul]
  simp only [skew,sub_smul,sum_sub_distrib,mul_comm (f _) (g _)] at vanish
  have e : weighted H f * weighted H g - weighted H g * weighted H f -
      (weighted H g * weighted H f - weighted H f * weighted H g) = 0 := by
    rw [expand,expand]
    simpa only [mul_comm (f _) (g _)] using vanish
  rw [← neg_sub (weighted H f * weighted H g),sub_neg_eq_add] at e
  have h : (2 : ℂ) • (weighted H f * weighted H g - weighted H g * weighted H f) = 0 := by
    rw [show (2:ℂ) = 1+1 by norm_num,add_smul,one_smul]
    exact e
  exact sub_eq_zero.mp (unscale (by norm_num) h)

#print axioms commute_of_cyclic
end
end Marin.Paths
