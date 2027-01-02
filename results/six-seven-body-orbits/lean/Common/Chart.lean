import Common.Jacobi
import NBody.NewtonOccupation
import NBody.Region

/-! Removing the two Jacobi pairs leaves one body for the triple center
and one for each exterior label. The remaining coordinates are still
positions and velocities. Only the two internal momenta are canonical. -/
noncomputable section
namespace SixSeven.Triple
open NBody MeasureTheory
open scoped ENNReal
set_option synthInstance.maxSize 2048

variable {n : ℕ} (t : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)

instance outsideDec : DecidablePred t.Outside := fun _ => by unfold Outside; infer_instance

abbrev Exterior := {l // t.Outside l}
abbrev Merged := Option t.Exterior

variable [Setting]

def merged (q : Config (Fin n)) : Config t.Merged
  | none => t.cm hm q
  | some l => q l

def mass : t.Merged → ℝ
  | none => (t.my hm).total
  | some l => m l

lemma mass_pos (l : t.Merged) : 0 < t.mass hm l := by
  cases l with
  | none => exact (t.my hm).total_pos
  | some l => exact hm l

def restore (a b : Space) (Q : Config t.Merged) (l : Fin n) : Space :=
  if h : t.Outside l then Q (some ⟨l,h⟩)
  else if l = t.k then Q none - (t.my hm).r • b
  else Q none - (t.my hm).l • b -
    (if l = t.i then (t.mx hm).l else (t.mx hm).r) • a

lemma restore_merged (q : Config (Fin n)) :
    t.restore hm (t.x q) (t.y hm q) (t.merged hm q) = q := by
  have h₁ : t.cm hm q - (t.my hm).l • t.y hm q = t.g hm q := by
    simp [cm,y,PairMass.center]
  have h₂ : t.cm hm q - (t.my hm).r • t.y hm q = q t.k := by
    rw [cm,PairMass.right_center,y,add_sub_cancel_right]
  have h₃ : t.g hm q - (t.mx hm).l • t.x q = q t.i := by
    simp [g,x,PairMass.center]
  have h₄ : t.g hm q - (t.mx hm).r • t.x q = q t.j := by
    rw [g,PairMass.right_center,x,add_sub_cancel_right]
  funext l
  by_cases h : t.Outside l
  · simp [restore,h,merged]
  · simp only [Outside,not_and_or,not_not] at h
    rcases h with rfl|rfl|rfl <;>
      simp [restore,Outside,merged,t.hik,t.hjk,t.hij.symm,h₁,h₂,h₃,h₄]

lemma merged_restore (a b : Space) (Q : Config t.Merged) :
    let q := t.restore hm a b Q
    t.x q = a ∧ t.y hm q = b ∧ t.merged hm q = Q := by
  let q := t.restore hm a b Q
  let c := Q none - (t.my hm).l • b
  have hi : q t.i = c - (t.mx hm).l • a := by simp [q,c,restore,Outside,t.hik]
  have hj : q t.j = c - (t.mx hm).r • a := by simp [q,c,restore,Outside,t.hjk,t.hij.symm]
  have hk : q t.k = Q none - (t.my hm).r • b := by simp [q,restore,Outside]
  have hx : t.x q = a := by
    rw [x,hj,hi,sub_sub_sub_cancel_left,← sub_smul,PairMass.diff,one_smul]
  have hg : t.g hm q = c := by
    change q t.i + (t.mx hm).l • t.x q = c
    rw [hi,hx,sub_add_cancel]
  have hy : t.y hm q = b := by
    rw [y,hk,hg,show c = _ from rfl,sub_sub_sub_cancel_left,← sub_smul,PairMass.diff,one_smul]
  refine ⟨hx,hy,?_⟩
  funext l
  cases l with
  | none =>
    change t.g hm q + (t.my hm).l • t.y hm q = _
    rw [hg,hy,sub_add_cancel]
  | some l => simp [merged,restore,l.2]

abbrev Model := (Space × Space) × (Space × Space) × FullPhase t.Merged

def splitState (z : FullPhase (Fin n)) : t.Model :=
  ((t.x z.1,t.px hm z.2),(t.y hm z.1,t.p hm z.2),t.merged hm z.1,t.merged hm z.2)

def joinState (z : t.Model) : FullPhase (Fin n) :=
  (t.restore hm z.1.1 z.2.1.1 z.2.2.1,
   t.restore hm ((t.mx hm).μ⁻¹ • z.1.2) ((t.my hm).μ⁻¹ • z.2.1.2) z.2.2.2)

lemma join_split (z : FullPhase (Fin n)) : t.joinState hm (t.splitState hm z) = z := by
  simp only [joinState,splitState,px,p,inv_smul_smul₀ (t.mx hm).μ_pos.ne',
    inv_smul_smul₀ (t.my hm).μ_pos.ne',restore_merged]

lemma split_join (z : t.Model) : t.splitState hm (t.joinState hm z) = z := by
  obtain ⟨hx,hy,hq⟩ := t.merged_restore hm z.1.1 z.2.1.1 z.2.2.1
  obtain ⟨ha,hb,hu⟩ := t.merged_restore hm ((t.mx hm).μ⁻¹ • z.1.2)
    ((t.my hm).μ⁻¹ • z.2.1.2) z.2.2.2
  simp only [splitState,joinState,px,p,hx,hy,hq,ha,hb,hu,
    smul_inv_smul₀ (t.mx hm).μ_pos.ne',smul_inv_smul₀ (t.my hm).μ_pos.ne']

lemma merged_add (q r : Config (Fin n)) :
    t.merged hm (q+r) = t.merged hm q + t.merged hm r := by
  funext l
  cases l with
  | none => simp only [merged,Pi.add_apply,cm,g,PairMass.center]; module
  | some l => rfl

lemma merged_smul (c : ℝ) (q : Config (Fin n)) :
    t.merged hm (c • q) = c • t.merged hm q := by
  funext l
  cases l with
  | none => simp only [merged,Pi.smul_apply,cm,g,PairMass.center]; module
  | some l => rfl

def chart : FullPhase (Fin n) ≃ₗ[ℝ] t.Model where
  toFun := t.splitState hm
  invFun := t.joinState hm
  left_inv := t.join_split hm
  right_inv := t.split_join hm
  map_add' := by
    intro z w
    simp only [splitState,Prod.fst_add,Prod.snd_add,Prod.mk_add_mk,merged_add,
      Prod.mk.injEq,px,p,x,y,g,PairMass.center,Pi.add_apply]
    repeat' first | constructor | module
  map_smul' := by
    intro c z
    simp only [splitState,Prod.smul_fst,Prod.smul_snd,RingHom.id_apply,Prod.smul_mk,
      merged_smul,Prod.mk.injEq,px,p,x,y,g,PairMass.center,Pi.smul_apply]
    repeat' first | constructor | module

lemma chart_integral : ∃ c : ℝ≥0∞, c ≠ ⊤ ∧
    ∀ f : t.Model → ℝ≥0∞, Measurable f → ∫⁻ z, f (t.chart hm z) = c * ∫⁻ w, f w := by
  let L := t.chart hm
  have hL : Measurable L := L.toContinuousLinearEquiv.continuous.measurable
  have : Measure.IsAddHaarMeasure (volume.map L) :=
    L.toContinuousLinearEquiv.isAddHaarMeasure_map volume
  obtain ⟨c,hc⟩ : ∃ c : NNReal, volume.map L = c • (volume : Measure t.Model) :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  refine ⟨c, ENNReal.coe_ne_top, fun f hf => ?_⟩
  rw [← lintegral_map hf hL,hc,ENNReal.smul_def,lintegral_smul_measure]
  simp

end SixSeven.Triple
