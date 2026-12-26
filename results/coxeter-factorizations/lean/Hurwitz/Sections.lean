import Hurwitz.Weyl

/-! Smooth sections of a flat unitary bundle on the plane minus finitely many real points,
written as functions on the plane with a constant jump across the real axis, and the
Poincaré inequality on an annulus around the points. -/

open MeasureTheory Metric Set Filter Complex Topology
open scoped ContDiff ENNReal

set_option linter.unusedSectionVars false

namespace CaseFree

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- Jump data: `J x` is the transition from the upper to the lower side of the real axis at a
real point `x` outside the finite set `P`. It is `1` far to the left and `c` far to the right. -/
structure JumpData (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  P : Finset ℝ
  J : ℝ → V ≃ₗᵢ[ℂ] V
  c : V ≃ₗᵢ[ℂ] V
  M : ℝ
  hM : 0 < M
  hP : ∀ p ∈ P, |p| < M
  loc : ∀ x, x ∉ P → ∀ᶠ y in 𝓝 x, J y = J x
  left : ∀ x, x ≤ -M → J x = 1
  right : ∀ x, M ≤ x → J x = c
  K : ℝ
  hK : 0 ≤ K
  gap : ∀ x, ‖x‖ ≤ K * ‖c x - x‖

variable (D : JumpData V)

/-- The function `φ` seen from the upper side near `q`. -/
noncomputable def tw (q : ℂ) (φ : ℂ → V) : ℂ → V := fun z =>
  if q.im = 0 ∧ z.im < 0 then (D.J q.re).symm (φ z) else φ z

lemma tw_nonreal {q : ℂ} (hq : q.im ≠ 0) (φ : ℂ → V) : tw D q φ = φ := by
  funext z; simp [tw, hq]

lemma tw_up {q z : ℂ} (hz : 0 ≤ z.im) (φ : ℂ → V) : tw D q φ z = φ z := by
  simp [tw, not_lt.2 hz]

lemma tw_down {q z : ℂ} (hq : q.im = 0) (hz : z.im < 0) (φ : ℂ → V) :
    tw D q φ z = (D.J q.re).symm (φ z) := by simp [tw, hq, hz]

lemma norm_tw (q z : ℂ) (φ : ℂ → V) : ‖tw D q φ z‖ = ‖φ z‖ := by
  unfold tw; split_ifs <;> simp

lemma tw_add (q : ℂ) (φ ψ : ℂ → V) : tw D q (φ + ψ) = tw D q φ + tw D q ψ := by
  funext z; simp only [tw, Pi.add_apply]; split_ifs <;> simp

lemma tw_smul (q : ℂ) (a : ℂ) (φ : ℂ → V) : tw D q (a • φ) = a • tw D q φ := by
  funext z; simp only [tw, Pi.smul_apply]; split_ifs <;> simp

/-- Compactly supported `C²` sections. -/
def Sec : Submodule ℂ (ℂ → V) where
  carrier := {φ | HasCompactSupport φ ∧ (∀ p ∈ D.P, ∀ᶠ z in 𝓝 (p : ℂ), φ z = 0) ∧
    ∀ q, ContDiffAt ℝ 2 (tw D q φ) q}
  add_mem' := by
    rintro φ ψ ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩
    refine ⟨h1.add k1, fun p hp => ?_, fun q => ?_⟩
    · filter_upwards [h2 p hp, k2 p hp] with z hz kz; simp [hz, kz]
    · rw [tw_add]; exact (h3 q).add (k3 q)
  zero_mem' := by
    refine ⟨HasCompactSupport.zero, fun p _ => by simp, fun q => ?_⟩
    have : tw D q (0 : ℂ → V) = 0 := by funext z; simp [tw]
    rw [this]; exact contDiffAt_const
  smul_mem' := by
    rintro a φ ⟨h1, h2, h3⟩
    refine ⟨h1.mono (Function.support_const_smul_subset a φ), fun p hp => ?_, fun q => ?_⟩
    · filter_upwards [h2 p hp] with z hz; simp [hz]
    · rw [tw_smul]; exact (h3 q).const_smul a

variable {D}

lemma Sec.contDiffAt {φ : ℂ → V} (h : φ ∈ Sec D) {q : ℂ} (hq : q.im ≠ 0) :
    ContDiffAt ℝ 2 φ q := by
  have := h.2.2 q; rwa [tw_nonreal D hq] at this

lemma im_pos_nhds {z : ℂ} (hz : 0 < z.im) : ∀ᶠ w in 𝓝 z, 0 < w.im :=
  (isOpen_lt continuous_const continuous_im).mem_nhds hz

lemma im_neg_nhds {z : ℂ} (hz : z.im < 0) : ∀ᶠ w in 𝓝 z, w.im < 0 :=
  (isOpen_lt continuous_im continuous_const).mem_nhds hz

/-- Off the axis the derivative of the twisted function has the same norm. -/
lemma norm_fderiv_tw (q : ℂ) {z : ℂ} (hz : z.im ≠ 0) (φ : ℂ → V) :
    ‖fderiv ℝ (tw D q φ) z‖ = ‖fderiv ℝ φ z‖ := by
  rcases lt_or_gt_of_ne hz with h | h
  · by_cases hq : q.im = 0
    · let e : V ≃L[ℝ] V := (D.J q.re).symm.toContinuousLinearEquiv.restrictScalars ℝ
      have he : ∀ x, ‖e x‖ = ‖x‖ := fun x => (D.J q.re).symm.norm_map x
      have h1 : tw D q φ =ᶠ[𝓝 z] e ∘ φ := by
        filter_upwards [im_neg_nhds h] with w hw; exact tw_down D hq hw φ
      rw [h1.fderiv_eq, e.comp_fderiv]
      exact ContinuousLinearMap.opNorm_ext _ _ fun x => he _
    · rw [tw_nonreal D hq]
  · have h1 : tw D q φ =ᶠ[𝓝 z] φ := by
      filter_upwards [im_pos_nhds h] with w hw; exact tw_up D hw.le φ
    rw [h1.fderiv_eq]

lemma Sec.exists_bound {φ : ℂ → V} (h : φ ∈ Sec D) :
    ∃ B, 0 ≤ B ∧ (∀ z, ‖φ z‖ ≤ B) ∧ ∀ z, z.im ≠ 0 → ‖fderiv ℝ φ z‖ ≤ B := by
  have key : ∃ B, ∀ z ∈ tsupport φ, ‖φ z‖ ≤ B ∧ (z.im ≠ 0 → ‖fderiv ℝ φ z‖ ≤ B) := by
    refine IsCompact.induction_on (p := fun s => ∃ B, ∀ z ∈ s, ‖φ z‖ ≤ B ∧
      (z.im ≠ 0 → ‖fderiv ℝ φ z‖ ≤ B)) h.1 ⟨0, by simp⟩ ?_ ?_ ?_
    · rintro s t hst ⟨B, hB⟩; exact ⟨B, fun z hz => hB z (hst hz)⟩
    · rintro s t ⟨B, hB⟩ ⟨C, hC⟩
      refine ⟨max B C, fun z hz => ?_⟩
      rcases hz with hz | hz
      · exact ⟨(hB z hz).1.trans (le_max_left _ _),
          fun h => ((hB z hz).2 h).trans (le_max_left _ _)⟩
      · exact ⟨(hC z hz).1.trans (le_max_right _ _),
          fun h => ((hC z hz).2 h).trans (le_max_right _ _)⟩
    · intro q _
      have hq := h.2.2 q
      have c1 : ContinuousAt (fun z => ‖tw D q φ z‖) q := hq.continuousAt.norm
      have c2 : ContinuousAt (fun z => ‖fderiv ℝ (tw D q φ) z‖) q :=
        (hq.fderiv_right (m := 1) (by norm_num)).continuousAt.norm
      have e1 := c1.eventually_lt_const (lt_add_one _)
      have e2 := c2.eventually_lt_const (lt_add_one _)
      refine ⟨_, mem_nhdsWithin_of_mem_nhds (e1.and e2),
        max (‖tw D q φ q‖ + 1) (‖fderiv ℝ (tw D q φ) q‖ + 1), fun z hz => ⟨?_, fun hzi => ?_⟩⟩
      · rw [← norm_tw D q z φ]; exact hz.1.le.trans (le_max_left _ _)
      · rw [← norm_fderiv_tw (D := D) q hzi φ]; exact hz.2.le.trans (le_max_right _ _)
  obtain ⟨B, hB⟩ := key
  refine ⟨max B 0, le_max_right _ _, fun z => ?_, fun z hz => ?_⟩
  · by_cases hz : z ∈ tsupport φ
    · exact (hB z hz).1.trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]; exact le_max_right _ _
  · by_cases hz' : z ∈ tsupport φ
    · exact ((hB z hz').2 hz).trans (le_max_left _ _)
    · have : fderiv ℝ φ z = 0 := by
        by_contra hne
        exact hz' (support_fderiv_subset ℝ hne)
      rw [this, norm_zero]; exact le_max_right _ _

lemma Sec.continuousOn_up {φ : ℂ → V} (h : φ ∈ Sec D) : ContinuousOn φ {z | 0 ≤ z.im} := by
  intro z hz
  refine ((h.2.2 z).continuousAt.continuousWithinAt).congr (fun w hw => ?_) ?_
  · exact (tw_up D hw φ).symm
  · exact (tw_up D hz φ).symm

lemma Sec.continuousOn_down {φ : ℂ → V} (h : φ ∈ Sec D) : ContinuousOn φ {z | z.im < 0} :=
  fun _ hz => (Sec.contDiffAt h (ne_of_lt hz)).continuousAt.continuousWithinAt

lemma Sec.stronglyMeasurable {φ : ℂ → V} (h : φ ∈ Sec D) : StronglyMeasurable φ := by
  borelize V
  have : Measurable φ := by
    have hs : MeasurableSet {z : ℂ | 0 ≤ z.im} := measurableSet_le measurable_const measurable_im
    have hc : {z : ℂ | 0 ≤ z.im}ᶜ = {z | z.im < 0} := by ext z; simp
    refine measurable_of_restrict_of_restrict_compl hs
      (continuousOn_iff_continuous_domRestrict.1 (Sec.continuousOn_up h)).measurable ?_
    rw [hc]
    exact (continuousOn_iff_continuous_domRestrict.1 (Sec.continuousOn_down h)).measurable
  exact this.stronglyMeasurable

lemma stronglyMeasurable_fderiv_apply (φ : ℂ → V) (v : ℂ) :
    StronglyMeasurable fun z => fderiv ℝ φ z v := by
  borelize V
  exact (measurable_fderiv_apply_const ℝ φ v).stronglyMeasurable

lemma ae_im_ne : ∀ᵐ z : ℂ, z.im ≠ 0 := by
  have h : volume {z : ℂ | z.im = 0} = 0 := by
    have := (Complex.volume_preserving_equiv_real_prod).measure_preimage
      (s := (univ : Set ℝ) ×ˢ ({0} : Set ℝ)) (MeasurableSet.univ.prod
        (measurableSet_singleton 0)).nullMeasurableSet
    rw [Measure.volume_eq_prod, Measure.prod_prod] at this
    simp only [measure_singleton, mul_zero] at this
    rw [← this]; congr 1; ext z; simp
  exact measure_eq_zero_iff_ae_notMem.1 h

end CaseFree
