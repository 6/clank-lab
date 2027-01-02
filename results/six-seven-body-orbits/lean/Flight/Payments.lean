import Flight.Band

/-! # Three payments on an individual visit or a truncated visit

For the spin payment the dominating function may include a term charged
only to this visit. It is needed solely on a crossing of the spin band.
No measurability of crossing times is used. -/

noncomputable section
namespace SixSeven.Flight
open NBody Set MeasureTheory
open scoped ENNReal

variable {a b R L : ℝ} {G : ℝ → ℝ≥0∞}

lemma unit_charge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {g : ℝ → ℝ} (hab : a ≤ b) (hL : 0 < L)
    (hg : ContinuousOn g (Icc a b))
    (hf : ∀ t ∈ Icc a b, ∃ D, HasDerivAt f D t ∧ ‖D‖ ≤ g t)
    (he : L ≤ ‖f b-f a‖)
    (hG : ∀ t ∈ Ioc a b, ENNReal.ofReal (g t/L) ≤ G t) :
    1 ≤ ∫⁻ t in Ioc a b, G t := by
  have hp (t) (ht : t ∈ Icc a b) : 0 ≤ g t := by
    obtain ⟨_,_,hd⟩ := hf t ht
    exact (norm_nonneg _).trans hd
  have hc := hg.div_const L
  refine le_trans ?_ (setLIntegral_mono' measurableSet_Ioc hG)
  rw [← ofReal_integral_eq_lintegral_ofReal
    (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self),←intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_div,← ENNReal.ofReal_one]
  · apply ENNReal.ofReal_le_ofReal
    rw [le_div_iff₀ hL,one_mul]
    exact he.trans (change_le_integral hab hg hf)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact div_nonneg (hp t (Ioc_subset_Icc_self ht)) hL.le

variable [Setting] {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q u : ℝ → Config (Fin n)}

theorem separation_charge (hab : a ≤ b) (hr : Regular m q u (Icc a b))
    (hR : 0 ≤ R) (hu : ∀ t ∈ Icc a b, d.OuterBound hm (u t) R)
    (hL : 0 < L)
    (he : (separation d hm (q a) ≤ L ∧ 2*L ≤ separation d hm (q b)) ∨
          (separation d hm (q b) ≤ L ∧ 2*L ≤ separation d hm (q a)))
    (hG : ∀ t ∈ Ioc a b, separation d hm (q t) ∈ Icc L (2*L) →
      ENNReal.ofReal (2*R/L) ≤ G t) :
    1 ≤ ∫⁻ t in Ioc a b, G t := by
  have hc : ContinuousOn (fun t => separation d hm (q t)) (Icc a b) :=
    (continuous_separation d hm).comp_continuousOn
      (fun t ht => (hr.position t ht).continuousAt.continuousWithinAt)
  obtain ⟨s,t,hs,hst,ht,hd,hh⟩ := band_crossing hab hc (show L < 2*L by linarith) he
  have hsub := Icc_subset_Icc hs ht
  have h := separation_drop d hm hst.le (hr.mono hsub) (fun x hx => hu x (hsub hx)) hR
  rw [hd] at h
  have ho := Ioc_subset_Ioc hs ht
  refine le_trans ?_ (lintegral_mono_set ho)
  refine le_trans ?_ (setLIntegral_mono' measurableSet_Ioc (fun x hx =>
    hG x (ho hx) (hh x (Ioc_subset_Icc_self hx))))
  rw [setLIntegral_const,Real.volume_Ioc,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  rw [div_mul_eq_mul_div,le_div_iff₀ hL]
  linarith

def accelerationRate (m : Fin n → ℝ) (Q : ℝ) := 4*(∑ j, m j)/Q^2
def spinRate (m : Fin n → ℝ) (S Q : ℝ) := 5120*(∑ j, m j)*S^2/Q^3

structure Isolated (q : ℝ → Config (Fin n)) (I : Set ℝ) : Prop where
  sep : ∀ t ∈ I, 0 < separation d hm (q t)
  small : ∀ t ∈ I, ∀ i, ¬d.Outside i → ‖q t i-d.cm hm (q t)‖ ≤ separation d hm (q t)/2

lemma isolated_on {v : ℝ} (hv : 1 ≤ v)
    (he : ∀ i, 2*s n v ≤ Real.sqrt (m i) * (qScale n v/2))
    (hs : ∀ t ∈ Icc a b, d.S hm (q t) ≤ 2*s n v)
    (hQ : ∀ t ∈ Icc a b, d.Qge hm (q t) (qScale n v)) : Isolated d hm q (Icc a b) := by
  have h (t) (ht : t ∈ Icc a b) :=
    (le_separation d hm).mpr ⟨qScale_le_one n hv,hQ t ht⟩
  exact ⟨fun t ht => (Real.rpow_pos_of_pos (zero_lt_one.trans_le hv) _).trans_le (h t ht),
    fun t ht => half_separated d hm he (hs t ht) (h t ht)⟩

lemma acceleration_charge (hα : α = 1) (hab : a ≤ b) (hr : Regular m q u (Icc a b))
    (hi : Isolated d hm q (Icc a b)) (hL : 0 < L) (i : Fin n)
    (he : L ≤ ‖d.collapse hm (u b) i - d.collapse hm (u a) i‖)
    (hG : ∀ t ∈ Ioc a b, ENNReal.ofReal (accelerationRate m (separation d hm (q t))/L) ≤ G t) :
    1 ≤ ∫⁻ t in Ioc a b, G t := by
  refine unit_charge (f := fun t => d.collapse hm (u t) i) hab hL ?_ ?_ he hG
  · exact continuousOn_const.div (((continuous_separation d hm).comp_continuousOn
      (show ContinuousOn q (Icc a b) from fun t ht =>
        (hr.position t ht).continuousAt.continuousWithinAt)).pow 2)
      fun t ht => pow_ne_zero _ (hi.sep t ht).ne'
  intro t ht
  exact ⟨_,collapse_deriv d hm (u := fun t => force m (q t)) (hr.velocity t ht) i,
    collapsed_accel d hm hα (hi.sep t ht) (separation_spec d hm _).2 (hi.small t ht) i⟩

theorem spin_charge (hα : α = 1) (hab : a ≤ b) (hr : Regular m q u (Icc a b))
    (hi : Isolated d hm q (Icc a b)) (hL : 0 < L) (i j : Fin Setting.d)
    (he : (|d.spin hm (q a) (u a) i j| ≤ L ∧ 2*L ≤ |d.spin hm (q b) (u b) i j|) ∨
          (|d.spin hm (q b) (u b) i j| ≤ L ∧ 2*L ≤ |d.spin hm (q a) (u a) i j|))
    (hG : ∀ t ∈ Ioc a b, |d.spin hm (q t) (u t) i j| ∈ Icc L (2*L) →
      ENNReal.ofReal (spinRate m (d.S hm (q t)) (separation d hm (q t))/L) ≤ G t) :
    1 ≤ ∫⁻ t in Ioc a b, G t := by
  let f := fun t => d.spin hm (q t) (u t) i j
  have hc : ContinuousOn f (Icc a b) := fun t ht =>
    (spin_deriv i j d hm hr ht).continuousAt.continuousWithinAt
  obtain ⟨s,t,hs,hst,ht,hd,hh⟩ := band_crossing hab hc.abs (show L < 2*L by linarith) he
  have hsub := Icc_subset_Icc hs ht
  have ho := Ioc_subset_Ioc hs ht
  have h := hr.mono hsub
  refine le_trans ?_ (lintegral_mono_set ho)
  refine unit_charge (f := f) hst.le hL ?_ ?_ ?_
    (fun x hx => hG x (ho hx) (hh x (Ioc_subset_Icc_self hx)))
  · exact (continuousOn_const.mul ((S_continuous hm h d).pow 2)).div
      (((continuous_separation d hm).comp_continuousOn
        (show ContinuousOn q (Icc s t) from fun x hx =>
          (h.position x hx).continuousAt.continuousWithinAt)).pow 3)
      fun x hx => pow_ne_zero _ (hi.sep x (hsub hx)).ne'
  · intro x hx
    refine ⟨_,spin_deriv i j d hm h hx,?_⟩
    rw [Real.norm_eq_abs]
    exact torque_bound d hm hα (hi.sep x (hsub hx)) (separation_spec d hm _).2
      (hi.small x (hsub hx)) i j
  · rw [Real.norm_eq_abs]
    exact (show L ≤ abs (|f t| - |f s|) by rw [hd]; linarith).trans (abs_abs_sub_abs_le_abs_sub _ _)

end SixSeven.Flight
