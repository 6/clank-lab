import Common.Single

/-! Change base point from the first label to the mass center of the marked pair.
Subtracting a multiple of the marked position in the other columns adds
the dual sum to its conjugate momentum. -/
noncomputable section
namespace SixSeven.Relative
open NBody Set MeasureTheory Metric Module
open scoped ENNReal RealInnerProductSpace
set_option synthInstance.maxSize 3072

variable [Setting] {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}
  {m : ι → ℝ} {i j : ι}
local notation "d" => Setting.d
local notation "b" => Fin.last k

def shear (c : ℝ) : Model k →ₗ[ℝ] Model k where
  toFun z := (z.1, fun l => if l = b then z.2.1 l else z.2.1 l - c • z.2.1 b,
    fun l => if l = b then z.2.2 l + c • (∑ r : Fin k, z.2.2 r.castSucc) else z.2.2 l)
  map_add' z w := by
    refine Prod.ext rfl (Prod.ext (funext fun l => ?_) (funext fun l => ?_)) <;>
      simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,Finset.sum_add_distrib] <;>
      split <;> simp only [smul_add] <;> abel
  map_smul' a z := by
    simp only [RingHom.id_apply]
    refine Prod.ext rfl (Prod.ext (funext fun l => ?_) (funext fun l => ?_)) <;>
      simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,← Finset.smul_sum] <;>
      split <;> module

lemma inverse (c : ℝ) (z : Model k) : shear (-c) (shear c z) = z := by
  refine Prod.ext rfl (Prod.ext (funext fun l => ?_) (funext fun l => ?_)) <;>
    simp only [shear, LinearMap.coe_mk, AddHom.coe_mk,ite_true,Fin.castSucc_ne_last,ite_false] <;>
    split <;> simp_all

def marked (c : ℝ) : Model k ≃ₗ[ℝ] Model k where
  toLinearMap := shear c
  invFun := shear (-c)
  left_inv := inverse c
  right_inv z := by simpa using inverse (-c) z

lemma shear_spin (c : ℝ) (z : Model k) (u v : Space) :
    (∑ l, wedge ((shear c z).2.1 l) ((shear c z).2.2 l) u v) =
    ∑ l, wedge (z.2.1 l) (z.2.2 l) u v := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (f := fun l => wedge (z.2.1 l) (z.2.2 l) u v)]
  simp only [shear,LinearMap.coe_mk,AddHom.coe_mk,ite_true,Fin.castSucc_ne_last,ite_false,
    wedge,inner_add_left,inner_sub_left,real_inner_smul_left,sum_inner,
    sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

variable (e : Fin (k+1) ≃ {l // l ≠ i})

def frac (m : ι → ℝ) (i j : ι) := m j / (m i + m j)
def reduced (m : ι → ℝ) (i j : ι) := m i * m j / (m i + m j)


lemma edge_momentum (he : (e (Fin.last k)).val = j) (hm : ∀ a, 0 < m a) (z : FullPhase ι) :
    (shear (frac m i j) (linear e m z)).2.2 b = reduced m i j • (z.2 j - z.2 i) := by
  have : Nonempty ι := ⟨i⟩
  have hM : 0 < ∑ a, m a := Finset.sum_pos (fun a _ => hm a) Finset.univ_nonempty
  let c := (∑ a, m a)⁻¹ • moment m z.2
  let p (l : ι) := m l • (z.2 l - c)
  have hp : (∑ l, p l) = 0 := by
    simp only [p,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul]
    rw [show (∑ l, m l) • c = moment m z.2 by simp [c,smul_smul,hM.ne']]
    exact sub_self _
  have ht := extract e p
  have ht' : (∑ r : Fin k, p (e r.castSucc)) + p j + p i = 0 := by
    simpa only [Fin.sum_univ_castSucc, he,hp] using ht
  have hw : (∑ r : Fin k, p (e r.castSucc)) = -(p j) - p i := by
    rw [← sub_eq_zero]; convert ht' using 1; abel
  change (if b = b then p (e b) + frac m i j • (∑ r : Fin k, p (e r.castSucc)) else p (e b)) = _
  simp only [ite_true,he,hw]
  have h : 0 < m i + m j := add_pos (hm i) (hm j)
  unfold frac reduced p
  have hL : (m i + m j) * (m j / (m i + m j)) = m j := by field_simp
  have hR : (m i + m j) * (m i * m j / (m i + m j)) = m i * m j := by field_simp
  apply (smul_right_injective Space h.ne')
  dsimp only
  rw [smul_add, smul_smul, smul_smul, smul_smul, hL, hR]

  module

end SixSeven.Relative
