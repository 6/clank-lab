import NBody.Region
import Flight.InternalShell
import Flight.Jacobi

/-! # A fixed Jacobi chart for the full velocity phase space

Keep the exterior particles and the triple center in position and
velocity units. Use unscaled relative positions and reduced momenta
internally. Haar uniqueness supplies a mass-dependent, scale-independent
factor. There is no unit-Jacobian assumption. -/

noncomputable section
namespace SixSeven.Flight
open NBody MeasureTheory
open scoped ENNReal Classical
set_option synthInstance.maxSize 4096

variable [Setting] {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)

abbrev Exterior := (Space × Space) × ({i // d.Outside i} → Space × Space)
abbrev PhaseChart := Exterior d × Internal

def unpack (g x y : Space) (f : {i // d.Outside i} → Space) (i : Fin n) : Space :=
  let a := g - (d.my hm).l • y
  if hi : i = d.i then a - (d.mx hm).l • x else
    if hj : i = d.j then x + (a - (d.mx hm).l • x) else
      if hk : i = d.k then y+a else f ⟨i,hi,hj,hk⟩

lemma unpack_spec (g x y : Space) (f : {i // d.Outside i} → Space) :
    let q := unpack d hm g x y f
    d.cm hm q = g ∧ d.x q = x ∧ d.y hm q = y ∧ ∀ i : {i // d.Outside i}, q i = f i := by
  let q := unpack d hm g x y f
  have hi : q d.i = g - (d.my hm).l • y - (d.mx hm).l • x := by simp [q,unpack]
  have hj : q d.j = x + q d.i := by simp [q,unpack,d.hij.symm]
  have hk : q d.k = y + (g - (d.my hm).l • y) := by simp [q,unpack,d.hik.symm,d.hjk.symm]
  have hx : d.x q = x := by rw [Triple.x,hj,add_sub_cancel_right]
  have hg : d.g hm q = g - (d.my hm).l • y := by
    change q d.i + (d.mx hm).l • d.x q = _
    rw [hx,hi,sub_add_cancel]
  have hy : d.y hm q = y := by rw [Triple.y,hk,hg,add_sub_cancel_right]
  refine ⟨?_,hx,hy,?_⟩
  · change d.g hm q + (d.my hm).l • d.y hm q = g
    rw [hy,hg,sub_add_cancel]
  intro i
  simp [unpack,i.property.1,i.property.2.1,i.property.2.2]

lemma unpack_self (q : Config (Fin n)) :
    unpack d hm (d.cm hm q) (d.x q) (d.y hm q) (fun i => q i) = q := by
  have hg : d.cm hm q - (d.my hm).l • d.y hm q = d.g hm q := add_sub_cancel_right _ _
  have hi : d.g hm q - (d.mx hm).l • d.x q = q d.i := add_sub_cancel_right _ _
  funext i
  simp only [unpack,hg,hi]
  split_ifs with h h h
  · rw [h]
  · rw [h,Triple.x,sub_add_cancel]
  · rw [h,Triple.y,sub_add_cancel]
  rfl

def coordinates (z : FullPhase (Fin n)) : PhaseChart d :=
  (((d.cm hm z.1,d.cm hm z.2),fun i => (z.1 i,z.2 i)),d.x z.1,d.y hm z.1,d.p hm z.2,d.px hm z.2)

def reconstruct (w : PhaseChart d) : FullPhase (Fin n) :=
  (unpack d hm w.1.1.1 w.2.1 w.2.2.1 (fun i => (w.1.2 i).1),
   unpack d hm w.1.1.2 ((d.mx hm).μ⁻¹ • w.2.2.2.2) ((d.my hm).μ⁻¹ • w.2.2.2.1)
    (fun i => (w.1.2 i).2))

lemma reconstruct_self (z : FullPhase (Fin n)) :
    reconstruct d hm (coordinates d hm z) = z := by
  simp only [reconstruct,coordinates,Triple.p,Triple.px,
    inv_smul_smul₀ (d.mx hm).μ_pos.ne',inv_smul_smul₀ (d.my hm).μ_pos.ne',unpack_self]

lemma coordinates_self (w : PhaseChart d) :
    coordinates d hm (reconstruct d hm w) = w := by
  obtain ⟨⟨⟨g,h⟩,f⟩,x,y,p,k⟩ := w
  obtain ⟨hg,hx,hy,hf⟩ := unpack_spec d hm g x y (fun i => (f i).1)
  obtain ⟨hh,hk,hp,hf'⟩ := unpack_spec d hm h ((d.mx hm).μ⁻¹ • k)
    ((d.my hm).μ⁻¹ • p) (fun i => (f i).2)
  simp only [coordinates,reconstruct,hg,hx,hy,hf,hh,Triple.p,Triple.px,hk,hp,hf',
    smul_inv_smul₀ (d.mx hm).μ_pos.ne',smul_inv_smul₀ (d.my hm).μ_pos.ne']

def jacobiChart : FullPhase (Fin n) ≃ₗ[ℝ] PhaseChart d where
  toFun := coordinates d hm
  invFun := reconstruct d hm
  left_inv := reconstruct_self d hm
  right_inv := coordinates_self d hm
  map_add' x y := by
    simp only [coordinates,Prod.fst_add,Prod.snd_add,Pi.add_apply,Triple.cm,Triple.x,Triple.p,
      Triple.px,Triple.g,Triple.y,PairMass.center,add_sub_add_comm,smul_add,Prod.mk_add_mk]
    ext <;> simp <;> ring
  map_smul' a x := by
    simp only [coordinates,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,Triple.cm,Triple.x,Triple.p,
      Triple.px,Triple.g,Triple.y,PairMass.center,← smul_sub,smul_comm _ a,← smul_add,
      RingHom.id_apply]
    rfl

theorem jacobi_integral : ∃ c : ℝ≥0∞, c ≠ ⊤ ∧
    ∀ g : PhaseChart d → ℝ≥0∞, Measurable g →
      ∫⁻ z, g (coordinates d hm z) = c * ∫⁻ w, g w := by
  let L := jacobiChart d hm
  have hL : Measurable L := L.toContinuousLinearEquiv.continuous.measurable
  have : Measure.IsAddHaarMeasure (volume.map L) :=
    L.toContinuousLinearEquiv.isAddHaarMeasure_map volume
  obtain ⟨c,hc⟩ : ∃ c : NNReal, volume.map L = c • (volume : Measure (PhaseChart d)) :=
    ⟨_,Measure.isAddLeftInvariant_eq_smul _ _⟩
  refine ⟨c,ENNReal.coe_ne_top,fun g hg => ?_⟩
  change ∫⁻ z, g (L z) = _
  rw [← lintegral_map hg hL,hc,ENNReal.smul_def,lintegral_smul_measure]
  simp

end SixSeven.Flight
