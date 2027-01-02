import Flight.PhaseChart
import Flight.Binding

/-! # Internal shell bounds in position-velocity measure

For fixed exterior data, relative positions and third momentum, the
total energy condition gives the exact allowed squared-momentum width. -/

noncomputable section
namespace SixSeven.Flight
open NBody MeasureTheory Set Metric
open scoped ENNReal Classical
set_option synthInstance.maxSize 4096

variable [Setting] {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)

lemma reconstruct_collapse (w : Exterior d) (x y p k k' : Space) :
    d.collapse hm (reconstruct d hm (w,x,y,p,k)).2 =
      d.collapse hm (reconstruct d hm (w,x,y,p,k')).2 := by
  have h (k : Space) := unpack_spec d hm w.1.2 ((d.mx hm).μ⁻¹ • k)
    ((d.my hm).μ⁻¹ • p) (fun i => (w.2 i).2)
  funext i
  unfold Triple.collapse
  split
  · exact (h k).1.trans (h k').1.symm
  next hi =>
    have ho : d.Outside i := by unfold Triple.Outside; tauto
    exact ((h k).2.2.2 ⟨i,ho⟩).trans ((h k').2.2.2 ⟨i,ho⟩).symm

lemma width {H : ℝ} (w : Exterior d) (x y p k k' : Space)
    (he : ∀ j ∈ ({k,k'} : Set Space), let z := reconstruct d hm (w,x,y,p,j)
      |totalEnergy m z.1 z.2| ≤ H) : ‖k‖^2 - ‖k'‖^2 ≤ 4*H*(d.mx hm).μ := by
  let z := fun j => reconstruct d hm (w,x,y,p,j)
  have hk (j : Space) : totalEnergy m (z j).1 (z j).2 =
      kinetic m (d.collapse hm (z k').2) + ‖j‖^2 / (2*(d.mx hm).μ) +
      ‖p‖^2 / (2*(d.my hm).μ) + potential m (z k').1 := by
    have h := d.kinetic_canonical hm (z j).2
    have hc : coordinates d hm (z j) = (w,x,y,p,j) := coordinates_self d hm _
    have hj : d.px hm (z j).2 = j := congrArg (fun e => e.2.2.2.2) hc
    have hp : d.p hm (z j).2 = p := congrArg (fun e => e.2.2.2.1) hc
    have hu : d.collapse hm (z j).2 = d.collapse hm (z k').2 :=
      reconstruct_collapse d hm w x y p j k'
    rw [hu,hj,hp] at h
    rw [totalEnergy,show (z j).1 = (z k').1 from rfl]
    linarith only [h]
  have hu : |totalEnergy m (z k).1 (z k).2| ≤ H := he k (by simp)
  have hl : |totalEnergy m (z k').1 (z k').2| ≤ H := he k' (by simp)
  rw [hk,abs_le] at hu hl
  have h : (‖k‖^2 - ‖k'‖^2)/(2*(d.mx hm).μ) ≤ 2*H := by
    rw [sub_div]; linarith only [hu.2,hl.1]
  linarith only [(div_le_iff₀ (mul_pos two_pos (d.mx hm).μ_pos)).mp h]

structure ShellState (R H B r : ℝ) (z : FullPhase (Fin n)) : Prop where
  position : d.OuterBound hm z.1 R
  speed : d.OuterBound hm z.2 R
  energy : |totalEnergy m z.1 z.2| ≤ H
  positive : 0 < ‖d.x z.1‖
  binary : ‖d.x z.1‖ ≤ r
  third : ‖d.y hm z.1‖ ≤ r
  p : ‖d.p hm z.2‖ ≤ B * ‖d.x z.1‖ ^ (-(1/2:ℝ))
  px : ‖d.px hm z.2‖ ≤ B * ‖d.x z.1‖ ^ (-(1/2:ℝ))

lemma exterior_norm {R H B r : ℝ} (hR : 0 ≤ R) {z : FullPhase (Fin n)}
    (h : ShellState d hm R H B r z) : ‖(coordinates d hm z).1‖ ≤ R := by
  rw [Prod.norm_def,max_le_iff,Prod.norm_def,max_le_iff,pi_norm_le_iff_of_nonneg hR]
  exact ⟨⟨h.position.1,h.speed.1⟩,fun i => max_le (h.position.2 i i.property) (h.speed.2 i i.property)⟩

theorem phase_shell {R H B f : ℝ} (hR : 0 ≤ R) (hH : 0 ≤ H) (hB : 0 ≤ B) (hf : f < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ r : ℝ, 0 ≤ r → ∀ S : Set (FullPhase (Fin n)), MeasurableSet S →
      (∀ z ∈ S, ShellState d hm R H B r z) →
      (∫⁻ z in S, ENNReal.ofReal (‖d.x z.1‖ ^ (-f))) ≤
        C * ENNReal.ofReal (r^Setting.d * r^(1-f)) := by
  obtain ⟨c,hc,hchart⟩ := jacobi_integral d hm
  let W := 4*H*(d.mx hm).μ
  have hw : 0 ≤ W := mul_nonneg (by positivity) (d.mx hm).μ_pos.le
  let A := closedBall (0 : Exterior d) R
  have ha : volume A ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  let K := internalCoeff W B f
  have hK : 0 ≤ K := internalCoeff_nonneg hw hB hf
  refine ⟨c * (ENNReal.ofReal K * volume A),ENNReal.mul_ne_top hc
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha),fun r hr S hs h => ?_⟩
  let U := reconstruct d hm ⁻¹' S
  have hu : MeasurableSet U :=
    (jacobiChart d hm).symm.toContinuousLinearEquiv.continuous.measurable hs
  let g := U.indicator (fun z => ENNReal.ofReal (‖z.2.1‖ ^ (-f)))
  have hg : Measurable g := Measurable.indicator (by fun_prop) hu
  have he : (∫⁻ z in S, ENNReal.ofReal (‖d.x z.1‖ ^ (-f))) = c * ∫⁻ w, g w := by
    rw [← lintegral_indicator hs,← hchart g hg]
    apply lintegral_congr
    intro z
    simp only [g,U,indicator,mem_preimage,reconstruct_self]
    rfl
  rw [he,Measure.volume_eq_prod,lintegral_prod _ hg.aemeasurable]
  let F := ENNReal.ofReal (K * r^Setting.d * r^(1-f))
  have hslice (w : Exterior d) :
      (∫⁻ y, g (w,y)) ≤ A.indicator (fun _ => F) w := by
    let E := Prod.mk w ⁻¹' U
    have hE : MeasurableSet E := measurable_prodMk_left hu
    have h' (y) (hy : y ∈ E) : ShellState d hm R H B r (reconstruct d hm (w,y)) := h _ hy
    change (∫⁻ y, E.indicator (fun z => ENNReal.ofReal (‖z.1‖ ^ (-f))) y) ≤ _
    rw [lintegral_indicator hE]
    by_cases ha' : w ∈ A
    · rw [indicator_of_mem ha']
      refine internal_shell hr hB hw hf hE ?_ ?_
      · intro x y p k hy
        have hh := h' _ hy
        have ht := And.intro hh.positive (And.intro hh.binary
          (And.intro hh.third (And.intro hh.p hh.px)))
        generalize hz : reconstruct d hm (w,x,y,p,k) = z at ht
        have hd : coordinates d hm z = (w,x,y,p,k) := hz ▸ coordinates_self d hm _
        change 0 < ‖(coordinates d hm z).2.1‖ ∧ ‖(coordinates d hm z).2.1‖ ≤ r ∧
          ‖(coordinates d hm z).2.2.1‖ ≤ r ∧
          ‖(coordinates d hm z).2.2.2.1‖ ≤ B * ‖(coordinates d hm z).2.1‖ ^ (-(1/2:ℝ)) ∧
          ‖(coordinates d hm z).2.2.2.2‖ ≤ B * ‖(coordinates d hm z).2.1‖ ^ (-(1/2:ℝ)) at ht
        rwa [hd] at ht
      intro x y p k k' h₁ h₂
      apply width d hm w x y p
      rintro j (rfl|hj)
      · exact (h' _ h₁).energy
      rw [Set.mem_singleton_iff] at hj
      subst j
      exact (h' _ h₂).energy
    have hem : E = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      have hv := exterior_norm d hm hR (h' y hy)
      rw [coordinates_self] at hv
      exact ha' (by simpa [A] using hv)
    simp [hem]
  refine (mul_le_mul_right (lintegral_mono hslice) c).trans_eq ?_
  rw [lintegral_indicator measurableSet_closedBall,setLIntegral_const]
  unfold F
  rw [mul_assoc K,ENNReal.ofReal_mul hK]
  ring

end SixSeven.Flight
