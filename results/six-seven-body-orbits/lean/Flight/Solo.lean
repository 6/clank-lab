import Flight.WideCost

/-! # Isolation cost when the selected pair accounts for every tight pair -/

noncomputable section
namespace SixSeven.Flight
open NBody Set MeasureTheory Filter
open scoped ENNReal
set_option synthInstance.maxSize 4096
local notation "δ" => Setting.d

variable [Setting] {n : ℕ} (d : Triple n) {m : Fin n → ℝ}
    (hm : ∀ i, 0 < m i) {K E L H v : ℝ}

omit [Setting] in
lemma solo_power {b : ℕ} (hl : Low n b) (hv : 1 ≤ v) :
    v^3 * (v^eps n)^(b-2) * (v^eps n)^b * (h n v)^(b+1) *
      v^rows n * qScale n v^(n-3) ≤ v^(-0.02:ℝ) := by
  have hv₀ := zero_lt_one.trans_le hv
  rw [← Real.rpow_natCast v 3,← Real.rpow_natCast v (rows n)]
  simp only [h,qScale,← Real.rpow_mul_natCast hv₀.le,← Real.rpow_add hv₀]
  apply Real.rpow_le_rpow_of_exponent_le hv
  rcases hl with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩ <;> norm_num [eps,gamma,rows]

def soloSet (K E H v : ℝ) :=
  {z | ShellState d hm (K*v) H (K*v^eps n) (E*h n v) z} ∩
    (fun z => (d.merged hm z.1,d.merged hm z.2)) ⁻¹'
      toMeasurable volume {z | windowBox d hm K (K*v) (5*qScale n v) z}

lemma measurable_solo (K E H v : ℝ) : MeasurableSet (soloSet d hm K E H v) := by
  have h : Measurable fun z : FullPhase (Fin n) => (d.merged hm z.1,d.merged hm z.2) := by
    have h' : Measurable (d.merged hm) := by
      apply Measurable.of_eval
      rintro (_|l)
      · change Measurable (d.cm hm)
        unfold Triple.cm Triple.g PairMass.center
        fun_prop
      exact measurable_pi_apply l.val
    exact (h'.comp measurable_fst).prodMk (h'.comp measurable_snd)
  exact (measurable_shell d hm _ _ _ _).inter (h (measurableSet_toMeasurable _ _))

def solo (K E H L v : ℝ) := tagged (soloSet d hm K E H v) (L*v^3)

theorem small_solo (hl : Low n δ) (hK : 0 < K) (he : 0 < E) (hH : 0 ≤ H) (hl' : 0 ≤ L) :
    SmallRate (solo d hm K E H L) := by
  obtain ⟨c,hc,hi⟩ := inner_volume_uniform d hm hH
  obtain ⟨A,ha,hw⟩ := window_law d hm hl K hK
  refine ⟨L*c*K^(δ-2)*K^δ*E^(δ+1)*A*K^rows n*5^(n-3),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1] with v hv
  have hv₀ := zero_lt_one.trans_le hv
  have hh := h_pos n hv₀
  have hq : 0 < qScale n v := Real.rpow_pos_of_pos hv₀ _
  have hs := measurable_solo d hm K E H v
  have hbox := hw (K*v) (5*qScale n v) (by positivity) (by positivity)
  have hu := hi (B := K*v^eps n) (R := K*v) (r := E*h n v)
    (by positivity) (by positivity) _ hs (fun _ h => h.1)
    ((measure_mono (image_subset_iff.mpr inter_subset_right)).trans
      ((measure_toMeasurable _).trans_le hbox))
  refine ⟨measurable_const.indicator hs,(tagged_cost hs (by positivity : 0 ≤ L*v^3) hu).trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (solo_power hl hv) (by positivity))
  simp only [mul_pow]
  exact le_of_eq (by ring)

end SixSeven.Flight
