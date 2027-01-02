import Flight.Gate
import Flight.Binary

/-! # The velocity phase chart for the flight integral -/

noncomputable section
namespace SixSeven.Flight.Twin
open NBody Set MeasureTheory
open scoped ENNReal
set_option synthInstance.maxSize 4096

variable [Setting] {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {H c C v : ℝ}

abbrev Ordered := Packet d.Merged × Space × Space

def permute : Fiber d ≃ₗ[ℝ] Ordered d where
  toFun z := (((z.2.2.1,z.2.2.2.1),z.2.1),z.1,z.2.2.2.2)
  invFun z := (z.2.1,z.1.2,z.1.1.1,z.1.1.2,z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def port := (fiberChart d hm).trans (permute d)

theorem port_volume : ∃ c : ℝ, 0 ≤ c ∧
    ∀ S : Set (FullPhase (Fin n)), MeasurableSet S →
      volume S = ENNReal.ofReal c * volume ((port d hm).symm ⁻¹' S) := by
  let L := port d hm
  have hL : Measurable L := L.toContinuousLinearEquiv.continuous.measurable
  have : Measure.IsAddHaarMeasure (volume.map L) :=
    L.toContinuousLinearEquiv.isAddHaarMeasure_map volume
  obtain ⟨c,hc⟩ : ∃ c : NNReal, volume.map L = c • (volume : Measure (Ordered d)) :=
    ⟨_,Measure.isAddLeftInvariant_eq_smul _ _⟩
  refine ⟨c,c.property,fun S hs => ?_⟩
  have hm' : MeasurableSet (L.symm ⁻¹' S) := L.symm.toContinuousLinearEquiv.continuous.measurable hs
  have h := Measure.map_apply (μ := volume) hL hm'
  rw [hc,Measure.smul_apply,ENNReal.smul_def,preimage_preimage,
    show (fun x => L.symm (L x)) = id from funext L.symm_apply_apply,preimage_id] at h
  rw [ENNReal.ofReal_coe_nnreal]
  exact h.symm

def entry (H c C v : ℝ) (A : Set (Packet d.Merged)) :=
  {w | Zone d hm H C v w} ∩ {w | outgoing hm c C v d w} ∩
    ((Prod.fst ∘ port d hm) ⁻¹' A)

lemma measurable_entry {A : Set (Packet d.Merged)} (ha : MeasurableSet A) :
    MeasurableSet (entry d hm H c C v A) :=
  ((measurable_zone d hm _ _ _).inter (measurable_outgoing hm _ _ _ d)).inter
    ((measurable_fst.comp (port d hm).toContinuousLinearEquiv.continuous.measurable) ha)

def binaryCap := Real.sqrt (m d.i*m d.j*(2*(d.mx hm).μ))

lemma bound_k (hα : α = 1) (hc : 0 < c) {q u : Config (Fin n)}
    (ho : outgoing hm c C v d (q,u)) :
    ‖d.px hm u‖ ≤ binaryCap d hm * ‖d.x q‖ ^ (-(1/2:ℝ)) := by
  have hd := mul_pos (hm d.i) (hm d.j)
  have hμ := (d.mx hm).μ_pos
  have he := ho.2.2.2.2.2.2.2.1
  rw [binding_eq d hm hα] at he
  apply square_to_radius (by positivity : 0 ≤ m d.i*m d.j*(2*(d.mx hm).μ))
  rw [mul_div_right_comm]
  exact (div_le_iff₀ (by positivity)).mp (by linarith [mul_nonneg hc.le (sq_nonneg v)])

theorem entry_volume (hα : α = 1) (hH : 0 ≤ H) (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v : ℝ, 0 < v → ∀ A : Set (Packet d.Merged), MeasurableSet A →
      volume (entry d hm H c C v A) ≤
        ENNReal.ofReal (K * v^(-((Setting.d:ℝ)+2))) * volume A := by
  obtain ⟨J,hJ,hj⟩ := port_volume d hm
  let W := 4*H*(d.mx hm).μ
  have hw : 0 ≤ W := mul_nonneg (by positivity) (d.mx hm).μ_pos.le
  have hb : 0 ≤ binaryCap d hm := Real.sqrt_nonneg _
  let R := m d.i*m d.j / c
  have hr : 0 < R := div_pos (mul_pos (hm _) (hm _)) hc
  have hk := binaryCoeff_nn hb hw
  refine ⟨J*binaryCoeff (binaryCap d hm) W*R^power,by positivity,fun v hv A ha => ?_⟩
  let L := port d hm
  have hs : MeasurableSet (entry d hm H c C v A) := measurable_entry d hm ha
  have hu := L.symm.toContinuousLinearEquiv.continuous.measurable hs
  rw [hj _ hs]
  let r := m d.i*m d.j / (c*v^2)
  have hr' : 0 ≤ r := (div_pos (mul_pos (hm _) (hm _)) (by positivity)).le
  refine (mul_le_mul_right (product_cap hu ha ?_
    (B := ENNReal.ofReal (binaryCoeff (binaryCap d hm) W * r^power)) ?_) _).trans_eq ?_
  · intro a x he
    have hm' : (L (L.symm (a,x))).1 ∈ A := he.2
    rwa [L.apply_symm_apply] at hm'
  · rintro ⟨⟨y,p⟩,z⟩ _
    refine binary_slice hr' hb hw (measurable_prodMk_left hu) ?_ ?_
    · intro x k he
      let w := unpackFiber d hm x z y p k
      have hf : Function.Injective w.1 := he.1.1.2.1
      have ho : outgoing hm c C v d (w.1,w.2) := he.1.2
      obtain ⟨hx,_,_,_,hk⟩ := fiber_spec d hm x z y p k
      have hp : 0 < ‖d.x w.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hf.ne d.hij.symm))
      have ht := (hard_pair d hm hα hf hv hc ho.2.2.2.2.2.2.2.1).1
      exact by simpa only [w,hx,hk] using And.intro hp (And.intro ht (bound_k d hm hα hc ho))
    · intro x k j he he'
      exact fiber_width d hm x z y p k j he.1.1.1.energy he'.1.1.1.energy
  · have eq : r^power = R^power * v^(-((Setting.d:ℝ)+2)) := by
      have he : r = R*v^(-2:ℝ) := by
        rw [Real.rpow_neg hv.le,Real.rpow_two,←div_eq_mul_inv,div_div]
      rw [he,Real.mul_rpow hr.le (by positivity),←Real.rpow_mul hv.le]
      congr 2
      unfold power
      ring
    rw [← mul_assoc,← ENNReal.ofReal_mul hJ,eq]
    congr 2
    ring

end SixSeven.Flight.Twin
