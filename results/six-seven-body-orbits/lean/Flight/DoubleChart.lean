import Flight.Gap

/-! # Jacobi columns for two edges with a common endpoint -/

noncomputable section
namespace SixSeven.Flight.Twin
open NBody Set MeasureTheory Relative
open scoped ENNReal RealInnerProductSpace
set_option synthInstance.maxSize 4096
variable [Setting] {k : ℕ}
local notation "d" => Setting.d

def outerChange (k : ℕ) (c : ℝ) : Model (k+1) →ₗ[ℝ] Model (k+1) where
  toFun z := (z.1,fun l => if l = b k ∨ l = a k then z.2.1 l else z.2.1 l - c • z.2.1 (a k),
    fun l => if l = a k then z.2.2 l + c • (∑ i : Fin k, z.2.2 i.castSucc.castSucc) else z.2.2 l)
  map_add' z w := by
    refine Prod.ext rfl (Prod.ext (funext fun l => ?_) (funext fun l => ?_)) <;>
      simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,Finset.sum_add_distrib] <;>
      split <;> module
  map_smul' r z := by
    refine Prod.ext rfl (Prod.ext (funext fun l => ?_) (funext fun l => ?_)) <;>
      simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,RingHom.id_apply,← Finset.smul_sum] <;>
      split <;> module

lemma outerInverse (c : ℝ) (z : Model (k+1)) :
    outerChange k (-c) (outerChange k c z) = z := by
  refine Prod.ext rfl (Prod.ext (funext fun l => ?_) (funext fun l => ?_)) <;>
    simp only [outerChange,LinearMap.coe_mk,AddHom.coe_mk,a,Fin.castSucc_inj,Fin.castSucc_ne_last,
      ite_false,or_true,ite_true] <;> split <;> module

def changeEquiv (k : ℕ) (c : ℝ) : Model (k+1) ≃ₗ[ℝ] Model (k+1) where
  toLinearMap := outerChange k c
  invFun := outerChange k (-c)
  left_inv := outerInverse c
  right_inv z := by simpa using outerInverse (-c) z

lemma outerSpin (c : ℝ) (z : Model (k+1)) {H : ℝ} (h : angular z.2 H) :
    angular (outerChange k c z).2 H := by
  intro u w hu hw
  convert h u w hu hw using 2
  simp only [Fin.sum_univ_castSucc,outerChange,LinearMap.coe_mk,AddHom.coe_mk,a,b,
    Fin.castSucc_ne_last,Fin.castSucc_inj,(Fin.castSucc_ne_last _).symm,
    ite_true,ite_false,or_true,true_or,or_self,wedge,inner_add_left,inner_sub_left,
    real_inner_smul_left,sum_inner,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℝ} {i j l : ι}
    (e : Fin (k+2) ≃ {u // u ≠ i})

def red (m : ι → ℝ) (i j l : ι) := (m i+m j)*m l/(m i+m j+m l)
def ratio (m : ι → ℝ) (i j l : ι) := m l/(m i+m j+m l)

def jac (m : ι → ℝ) (j l : ι) (z : FullPhase ι) :=
  outerChange k (ratio m i j l) (Relative.shear (frac m i j) (linear e m z))

lemma secondary (hj : (e (b k)).val = j) (hl : (e (a k)).val = l)
    (hm : ∀ u, 0 < m u) (z : FullPhase ι) :
    (jac e m j l z).2.2 (a k) = red m i j l •
      ((z.2 l-z.2 i) - frac m i j • (z.2 j-z.2 i)) := by
  have : Nonempty ι := ⟨i⟩
  have hM : 0 < ∑ t, m t := Finset.sum_pos (fun t _ => hm t) Finset.univ_nonempty
  let c := (∑ t, m t)⁻¹ • moment m z.2
  let p (u : ι) := m u • (z.2 u - c)
  have hp : (∑ u, p u) = 0 := by
    simp only [p,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul]
    rw [show (∑ u, m u) • c = moment m z.2 by simp [c,smul_smul,hM.ne']]
    exact sub_self _
  have ht : (∑ u : Fin k, p (e u.castSucc.castSucc)) + p l + p j + p i = 0 := by
    unfold a at hl
    unfold b at hj
    simpa only [Fin.sum_univ_castSucc,hj,hl,hp] using extract e p
  have he : (∑ u : Fin k, p (e u.castSucc.castSucc)) = - p l - p j - p i := by
    rw [← sub_eq_zero]; convert ht using 1; abel
  simp only [jac,outerChange,LinearMap.coe_mk,AddHom.coe_mk,ite_true,Relative.shear,
    show a k ≠ Fin.last (k+1) from ab,Fin.castSucc_ne_last,ite_false]
  change p (e (a k)) + ratio m i j l • (∑ u : Fin k, p (e u.castSucc.castSucc)) = _
  rw [hl,he]
  have h := add_pos (hm i) (hm j)
  have h' := add_pos h (hm l)
  apply smul_right_injective Space h'.ne'
  unfold ratio red frac p
  dsimp only
  rw [smul_add,smul_smul,smul_smul,smul_smul,mul_div_cancel₀ _ h'.ne',mul_div_cancel₀ _ h'.ne']
  rw [smul_sub ((m i + m j) * m l),smul_smul,
    show (m i+m j)*m l*(m j/(m i+m j)) = m j*m l by field_simp]
  module

end SixSeven.Flight.Twin
