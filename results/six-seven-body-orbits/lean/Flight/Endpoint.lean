import Flight.ShrinkRate
import Flight.Payments

/-! # Isolated tails with arbitrarily small triple radius are null

Only the exterior variables and total energy are bounded. A closest
label is chosen separately at each point of a compact crossing. -/

noncomputable section
namespace SixSeven.Flight
open NBody Set MeasureTheory Filter
open scoped ENNReal Topology

variable [Setting] {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q u : ℝ → Config (Fin n)} {a b L T R H Q σ ξ : ℝ}

structure TailBounds (R H Q : ℝ) (q u : ℝ → Config (Fin n)) (I : Set ℝ) : Prop where
  position : ∀ t ∈ I, d.OuterBound hm (q t) R
  speed : ∀ t ∈ I, d.OuterBound hm (u t) R
  energy : ∀ t ∈ I, |totalEnergy m (q t) (u t)| ≤ H
  sep : ∀ t ∈ I, ∃ D, Q ≤ D ∧ d.Qge hm (q t) D ∧
    ∀ i, ¬d.Outside i → ‖q t i-d.cm hm (q t)‖ ≤ D/2

lemma shrink_domination (hα : α = 1) (hH : 0 ≤ H) (hξ : 0 < ξ)
    (hsize : ∀ w : Triple n, w.upper hm * (2*ξ) ≤ min 1 (Q/2))
    {I : Set ℝ} (hr : Regular m q u I) (hc : TailBounds d hm R H Q q u I)
    {t : ℝ} (ht : t ∈ I) (hs : d.S hm (q t) ≤ 2*ξ) :
    ENNReal.ofReal (|radial d hm (q t) (u t) / d.S hm (q t)| / ξ) ≤
      shrinkRate hm R H ξ (q t,u t) := by
  obtain ⟨w,hw,hw'⟩ := d.closest_exists (q t)
  have he : (fun x => d.S hm (q x)) = fun x => w.S hm (q x) := funext fun x => hw.S_eq hm _
  have hd := S_deriv d hm hr ht
  rw [he] at hd
  rw [hd.unique (S_deriv w hm hr ht)]
  apply shrinkRate_ge w hm hξ (Real.sqrt_pos.mpr (sq_pos w hm (hr.free t ht)))
  rw [hw.S_eq hm] at hs
  obtain ⟨D,hD,hsep,hsmall⟩ := hc.sep t ht
  exact shell_of_closest w hm hα hH (hr.free t ht) hw' (hw.separated hm hsep)
    (fun i hi => by rw [← hw.cm_eq hm]; exact hsmall i (fun e => hi ((hw i).mp e)))
    (same_outer hm hw (hc.position t ht)) (same_outer hm hw (hc.speed t ht)) (hc.energy t ht)
    (mul_le_mul_of_nonneg_left hs (upper_positive w hm).le)
    ((hsize w).trans (min_le_left _ _)) (((hsize w).trans (min_le_right _ _)).trans (by gcongr))

lemma shrink_payment (hα : α = 1) (hH : 0 ≤ H) (hξ : 0 < ξ)
    (hsize : ∀ w : Triple n, w.upper hm * (2*ξ) ≤ min 1 (Q/2))
    (hab : a ≤ b) (hr : Regular m q u (Icc a b)) (hc : TailBounds d hm R H Q q u (Icc a b))
    (ha : 2*ξ ≤ d.S hm (q a)) (hb : d.S hm (q b) ≤ ξ) :
    1 ≤ ∫⁻ t in Ioc a b, shrinkRate hm R H ξ (q t,u t) := by
  have hS : ContinuousOn (fun t => d.S hm (q t)) (Icc a b) :=
    fun t ht => (S_deriv d hm hr ht).continuousAt.continuousWithinAt
  obtain ⟨s,t,hs,hst,ht,hd,hband⟩ :=
    band_crossing hab hS (show ξ < 2*ξ by linarith) (.inr ⟨hb,ha⟩)
  have hsub := Icc_subset_Icc hs ht
  refine le_trans ?_ (lintegral_mono_set (Ioc_subset_Ioc hs ht))
  refine unit_charge (f := fun t => d.S hm (q t))
    (g := fun t => |radial d hm (q t) (u t) / d.S hm (q t)|) hst.le hξ ?_ ?_ ?_ ?_
  · have hq : ContinuousOn q (Icc a b) :=
      fun t ht => (hr.position t ht).continuousAt.continuousWithinAt
    have hu : ContinuousOn u (Icc a b) :=
      fun t ht => (hr.velocity t ht).continuousAt.continuousWithinAt
    apply ContinuousOn.mono _ hsub
    refine ContinuousOn.abs (ContinuousOn.div ?_ hS fun t ht =>
      (Real.sqrt_pos.mpr (sq_pos d hm (hr.free t ht))).ne')
    unfold radial Triple.px Triple.p Triple.y Triple.x Triple.g PairMass.center
    fun_prop
  · exact fun x hx => ⟨_,S_deriv d hm hr (hsub hx),le_of_eq (Real.norm_eq_abs _)⟩
  · rw [Real.norm_eq_abs,hd]; linarith
  exact fun x hx => shrink_domination d hm hα hH hξ hsize hr hc
    (hsub (Ioc_subset_Icc_self hx)) (hband x (Ioc_subset_Icc_self hx)).2

def shrinkingTails (T R H Q σ : ℝ) : Set (FullPhase (Fin n)) :=
  {z | ∃ (w : Triple n) (q u : ℝ → Config (Fin n)) (a L : ℝ), a ∈ Ico 0 L ∧ L ≤ T ∧
    (q 0,u 0) = z ∧ Regular m q u (Ico 0 L) ∧ TailBounds w hm R H Q q u (Ico a L) ∧
    σ ≤ w.S hm (q a) ∧ ∀ ξ : ℝ, 0 < ξ → ∃ t ∈ Ico a L, w.S hm (q t) < ξ}

theorem shrinkingTails_null (hα : α = 1) (T : ℝ) (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hQ : 0 < Q) (hσ : 0 < σ) : volume (shrinkingTails hm T R H Q σ) = 0 := by
  have hs : ∀ᶠ ξ : ℝ in 𝓝[>] (0:ℝ), ∀ w : Triple n, w.upper hm * (2*ξ) ≤ min 1 (Q/2) := by
    refine eventually_all.mpr fun w => eventually_nhdsWithin_of_eventually_nhds ?_
    have hc : Continuous (fun ξ : ℝ => w.upper hm * (2*ξ)) := by fun_prop
    exact Filter.Eventually.mono (hc.continuousAt (gt_mem_nhds (by simpa using
      (lt_min zero_lt_one (half_pos hQ) : (0:ℝ) < min 1 (Q/2)) :
        w.upper hm * (2*(0:ℝ)) < min 1 (Q/2)))) fun _ e => e.le
  have hl := ENNReal.Tendsto.mul_const (shrinkRate_vanishes hm hR hH)
    (Or.inr (ENNReal.ofReal_ne_top (r := T)))
  rw [zero_mul] at hl
  apply nonpos_iff_eq_zero.mp
  apply ge_of_tendsto hl
  filter_upwards [hs,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (half_pos hσ))] with ξ hξ hx he
  change 0 < ξ at hx
  change ξ < σ/2 at he
  rw [← one_mul (volume _)]
  apply newton_occupation hm (shrinkRate_measurable hm R H ξ)
  rintro z ⟨w,q,u,a,L,ha,hL,hz,hr,hc,h₀,hh⟩
  obtain ⟨b,hb,hb'⟩ := hh ξ hx
  have hi : Icc a b ⊆ Ico a L := Icc_subset_Ico_right hb.2
  have hh' : Regular m q u (Icc 0 b) := hr.mono (Icc_subset_Ico_right hb.2)
  refine ⟨b,q,u,⟨ha.1.trans hb.1,hb.2.le.trans hL⟩,hz,hh',?_⟩
  refine le_trans ?_ (lintegral_mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ha.1)))
  exact shrink_payment w hm hα hH hx hξ hb.1 (hh'.mono (Icc_subset_Icc_left ha.1))
    ⟨fun x h => hc.position x (hi h),fun x h => hc.speed x (hi h),fun x h => hc.energy x (hi h),
      fun x h => hc.sep x (hi h)⟩ (by linarith) hb'.le

end SixSeven.Flight
