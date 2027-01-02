import Flight.Twin

/-! # Fixed changes of columns and arbitrary radial momentum shears -/

noncomputable section
namespace SixSeven.Flight.Twin
open NBody Set MeasureTheory
open scoped ENNReal RealInnerProductSpace
set_option synthInstance.maxSize 3072
variable [Setting] {k : ℕ} {H : ℝ}

def tilt (t : Fin (k+2) → ℝ) (z : Phase k) : Phase k :=
  (z.1,fun l => z.2 l - t l • z.1 l)

lemma tilt_mp (t : Fin (k+2) → ℝ) : MeasurePreserving (tilt t) := by
  have he : tilt t = (fun z : Phase k => (z.1,(fun l => -(t l • z.1 l)) + z.2)) := by
    funext z
    refine Prod.ext rfl (funext fun i => ?_)
    simp [tilt,sub_eq_add_neg,add_comm]
  rw [he]
  exact Splitting.shear (g := fun x : Config (Fin (k+2)) => fun l => -(t l • x l)) (by fun_prop)

lemma tilt_spin (t : Fin (k+2) → ℝ) (z : Phase k) (h : angular z H) :
    angular (tilt t z) H := by
  intro u w hu hw
  convert h u w hu hw using 2
  apply Finset.sum_congr rfl
  intro i _
  simp only [tilt,wedge,inner_sub_left,real_inner_smul_left]
  ring

variable (i j : Fin (k+2)) (c : ℝ)

def mix : Phase k →ₗ[ℝ] Phase k where
  toFun z := ((fun l => if l=i then z.1 l + c • z.1 j else z.1 l),
    fun l => if l=j then z.2 l - c • z.2 i else z.2 l)
  map_add' z w := by
    refine Prod.ext (funext fun l => ?_) (funext fun l => ?_) <;>
      simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply] <;> split <;> module
  map_smul' r z := by
    refine Prod.ext (funext fun l => ?_) (funext fun l => ?_) <;>
      simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,RingHom.id_apply] <;> split <;> module

variable {i j} (hij : i ≠ j)
include hij

lemma mix_inverse (z : Phase k) : mix i j (-c) (mix i j c z) = z := by
  refine Prod.ext (funext fun l => ?_) (funext fun l => ?_) <;>
    simp only [mix,LinearMap.coe_mk,AddHom.coe_mk,hij,hij.symm,ite_false] <;>
    split <;> module

def change (hij : i ≠ j) : Phase k ≃ₗ[ℝ] Phase k where
  toLinearMap := mix i j c
  invFun := mix i j (-c)
  left_inv := mix_inverse c hij
  right_inv z := by simpa using mix_inverse (-c) hij z

lemma mix_spin (z : Phase k) (h : angular z H) : angular (mix i j c z) H := by
  intro u w hu hw
  convert h u w hu hw using 2
  let F (z : Phase k) (l) := wedge (z.1 l) (z.2 l) u w
  have he (l) : F (mix i j c z) l = F z l +
      (if l=i then c * wedge (z.1 j) (z.2 i) u w else 0) -
      (if l=j then c * wedge (z.1 j) (z.2 i) u w else 0) := by
    simp only [F,mix,LinearMap.coe_mk,AddHom.coe_mk]
    split_ifs with h₁ h₂ <;> first | exact (hij (h₁.symm.trans h₂)).elim |
       (subst_vars; simp only [wedge,inner_add_left,inner_sub_left,real_inner_smul_left]; ring)
  change (∑ l, F (mix i j c z) l) = ∑ l, F z l
  simp [he,Finset.sum_sub_distrib,Finset.sum_add_distrib]

lemma mix_volume : ∃ D : ℝ, 0 ≤ D ∧ ∀ S : Set (Phase k),
    volume (mix i j c ⁻¹' S) = ENNReal.ofReal D * volume S := by
  let L := change c hij
  have : Measure.IsAddHaarMeasure (volume.map L) :=
    L.toContinuousLinearEquiv.isAddHaarMeasure_map volume
  obtain ⟨D,hD⟩ : ∃ D : NNReal, volume.map L = D • (volume : Measure (Phase k)) :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  refine ⟨D,D.property,fun S => ?_⟩
  have he : MeasurableEmbedding L :=
    L.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  change volume (L ⁻¹' S) = _
  rw [← he.map_apply,hD,Measure.smul_apply,ENNReal.smul_def]
  simp

end SixSeven.Flight.Twin
