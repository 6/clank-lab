import Flight.FastPoint

/-! # Uniform impulse for a fast third body, in momentum coordinates -/

noncomputable section
namespace SixSeven.Flight
open NBody Set

variable [Setting] {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q u : ℝ → Config (Fin n)} {H R Q V B a b : ℝ} {I : Set ℝ}

structure FastRegion (B V Q R H : ℝ) (q u : ℝ → Config (Fin n)) (I : Set ℝ) : Prop where
  threshold : FastThreshold d hm B
  positive : 0 < V
  high : H ≤ hardCoeff d hm * V^2
  gap : B/V^2 ≤ Q/2
  regular : Regular m q u I
  sep : ∀ t ∈ I, d.Qge hm (q t) Q
  members : ∀ t ∈ I, ∀ i, ¬d.Outside i → ‖q t i-d.cm hm (q t)‖ ≤ Q/2
  exterior : ∀ t ∈ I, d.OuterBound hm (u t) R
  energy : ∀ t ∈ I, |totalEnergy m (q t) (u t)| ≤ H

structure FastBand (V : ℝ) (q u : Config (Fin n)) : Prop where
  closest : d.Closest q
  low : V/2 ≤ ‖d.p hm u‖
  high : ‖d.p hm u‖ ≤ 3*V

variable {d hm}

lemma FastRegion.mono (h : FastRegion d hm B V Q R H q u I) {J : Set ℝ} (hj : J ⊆ I) :
    FastRegion d hm B V Q R H q u J :=
  ⟨h.threshold,h.positive,h.high,h.gap,h.regular.mono hj,fun _ ht => h.sep _ (hj ht),
    fun _ ht => h.members _ (hj ht),fun _ ht => h.exterior _ (hj ht),fun _ ht => h.energy _ (hj ht)⟩

lemma FastRegion.hard (h : FastRegion d hm B V Q R H q u I) (hα : α = 1)
    {t : ℝ} (ht : t ∈ I) (hr : d.lower hm * (B/V^2) ≤ d.S hm (q t))
    (hb : FastBand d hm V (q t) (u t)) :
    d.e hm (q t) (u t) ≤ -(hardCoeff d hm * V^2) :=
  fast_binding d hm hα h.positive h.threshold h.high h.gap hb.closest (h.sep t ht)
    (h.members t ht) (h.exterior t ht) (h.energy t ht) hr hb.low

lemma FastRegion.unique (h : FastRegion d hm B V Q R H q u I) (hα : α = 1)
    {t : ℝ} (ht : t ∈ I) (hr : d.lower hm * (B/V^2) ≤ d.S hm (q t))
    (hb : FastBand d hm V (q t) (u t)) :
    StrictPair d (q t) ∧ B/V^2 ≤ ‖d.y hm (q t)‖ :=
  fast_unique d hm hα h.positive h.threshold (h.regular.free t ht) hb.closest hr (h.hard hα ht hr hb)

lemma FastRegion.arc (h : FastRegion d hm B V Q R H q u I) (hα : α = 1)
    (hr : ∀ t ∈ I, d.lower hm * (B/V^2) ≤ d.S hm (q t))
    (hb : ∀ t ∈ I, FastBand d hm V (q t) (u t)) :
    FastArc (fun t => d.y hm (q t)) (fun t => d.y hm (u t))
      (fun t => d.y hm (force m (q t))) (accelCoeff m) (V/(2*(d.my hm).μ)) I := by
  have hV := h.positive
  have hμ := (d.my hm).μ_pos
  apply fast_arc d hm hα h.regular (by positivity) (fun t ht => (hb t ht).closest) h.sep h.members
  · intro t ht
    have hl := (hb t ht).low
    rw [Triple.p,norm_smul,Real.norm_eq_abs,abs_of_pos hμ] at hl
    rw [div_le_iff₀ (by positivity)]
    linarith
  intro t ht
  have hy := (h.unique hα ht (hr t ht) (hb t ht)).2
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hy (sq_nonneg _))
  rw [div_pow,← mul_div_assoc,div_mul_cancel₀ _ (by positivity),le_div_iff₀ (by positivity)]
  have hc := h.threshold.convex
  unfold accelCoeff at hc
  linarith

theorem FastRegion.impulse (h : FastRegion d hm B V Q R H q u (Icc a b))
    (hα : α = 1) (hab : a ≤ b)
    (hr : ∀ t ∈ Icc a b, d.lower hm * (B/V^2) ≤ d.S hm (q t))
    (hb : ∀ t ∈ Icc a b, FastBand d hm V (q t) (u t)) :
    ‖d.p hm (u b) - d.p hm (u a)‖ < V/2 := by
  have hV := h.positive
  have hB := h.threshold.pos
  have hμ := (d.my hm).μ_pos
  have ha := h.arc hα hr hb
  have hu (t) (ht : t ∈ Icc a b) : ‖d.y hm (u t)‖ ≤ 6*(V/(2*(d.my hm).μ)) := by
    have hl := (hb t ht).high
    rw [Triple.p,norm_smul,Real.norm_eq_abs,abs_of_pos hμ] at hl
    rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith
  have hy (t) (ht : t ∈ Icc a b) := (h.unique hα ht (hr t ht) (hb t ht)).2
  have hh := ha.impulse hab (by positivity) hy hu
  rw [Triple.p,Triple.p,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hμ]
  refine (mul_le_mul_of_nonneg_left hh hμ.le).trans_lt ?_
  have hi := h.threshold.impulse
  field_simp
  linarith

end SixSeven.Flight
