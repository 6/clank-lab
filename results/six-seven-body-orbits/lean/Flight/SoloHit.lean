import Flight.SoloBounds

/-! # A single-pair chart paying the isolation test -/

noncomputable section
namespace SixSeven.Flight
open NBody Set MeasureTheory Filter
open scoped ENNReal

variable [Setting] {n : ℕ} (d : Triple n) {m : Fin n → ℝ}
    (hm : ∀ i, 0 < m i) {K E L H v : ℝ}

theorem solo_hit (hk : 1 ≤ K) (he : 0 < E) (hl : Low n Setting.d) (hH : 0 ≤ H) (hl' : 0 ≤ L) :
    ∃ F, SmallRate (X := FullPhase (Fin n)) F ∧
      ∀ v : ℝ, 1 ≤ v → ∀ q u, Function.Injective q → ConservedBounds m H q u →
        ‖q‖ ≤ K*v → Singles v K q u → Pairs hm v K q u → Alone d v q →
        ‖d.x q‖ ≤ E*h n v → ‖d.y hm q‖ ≤ E*h n v →
        (∃ i j : d.Merged, i ≠ j ∧ ‖d.merged hm q j - d.merged hm q i‖ ≤ 5*qScale n v) →
        ENNReal.ofReal (L*v^3) ≤ F v (q,u) := by
  obtain ⟨W,hW,hx,hy⟩ := ((eventually_ge_atTop K).and
    ((eventually_ge_atTop (2*(d.mx hm).μ*K)).and (eventually_ge_atTop (2*(d.my hm).μ*K)))).exists
  have hw := (zero_lt_one.trans_le hk).trans_le hW
  let B := W*(E+1)
  have hb : 0 ≤ B := by unfold B; positivity
  obtain ⟨R,hR,hr,hb'⟩ := ((eventually_ge_atTop K).and
    ((eventually_ge_atTop B).and (eventually_ge_atTop (H+4*B)))).exists
  refine ⟨solo d hm R E H L,small_solo d hm hl ((zero_lt_one.trans_le hk).trans_le hR)
    he hH hl',fun v hv q u hf hc hq hs hp ha hx' hy' hj => ?_⟩
  have hv₀ := zero_lt_one.trans_le hv
  have hx₀ : 0 < ‖d.x q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hf.ne d.hij.symm))
  obtain ⟨ho,hp',hk'⟩ := solo_speeds d hm hv hk hs hp ha
  have h₁ := hp'.trans (mul_le_mul_of_nonneg_right hy hv₀.le)
  have h₂ := ordinary_product hv he hw.le hx₀ hx' (norm_nonneg (d.px hm u))
    (hk'.imp (fun h => h.trans (mul_le_mul_of_nonneg_right hx hv₀.le))
      (fun h => h.trans (pow_le_pow_left₀ (zero_le_one.trans hk) hW 2)))
  have h₃ := ordinary_product hv he hw.le hx₀ hx' (norm_nonneg _) (Or.inl h₁)
  have h₄ : ‖d.y hm q‖ * ‖d.p hm u‖ ≤ B := by
    rcases (norm_nonneg (d.y hm q)).eq_or_lt with h|h
    · rwa [← h,zero_mul]
    exact (ordinary_product hv he hw.le h hy' (norm_nonneg _) (Or.inl h₁)).2
  have h₅ := mul_le_mul_of_nonneg_right hR hv₀.le
  have h₆ := outer_of_norm hm d (hq.trans h₅)
  have h₇ : d.OuterBound hm u (R*v) := ⟨ho.1.trans h₅,fun i hi => (ho.2 i hi).trans h₅⟩
  have h₈ : H ≤ R := by linarith
  have hmem : (q,u) ∈ soloSet d hm R E H v := by
    refine ⟨⟨h₆,h₇,hc.energy,hx₀,hx',hy',h₃.1.trans ?_,h₂.1.trans ?_⟩,?_⟩
    · change B * _ * _ ≤ _
      gcongr
    · change B * _ * _ ≤ _
      gcongr
    apply subset_toMeasurable
    change windowBox d hm R (R*v) (5*qScale n v) (d.merged hm q,d.merged hm u)
    refine ⟨by rw [merged_moment];exact hc.center.trans h₈,
      by rw [merged_moment];exact hc.momentum.trans h₈,?_,
      max_le (merged_norm d hm h₆) (merged_norm d hm h₇),hj⟩
    intro a b ha hb
    have h := hc.spin a b ha hb
    rw [d.spin_merged hm] at h
    have h₉ := (wedge_bound _ _ a b ha hb).trans (mul_le_mul_of_nonneg_left h₂.2 zero_le_two)
    have h₁₀ := (wedge_bound _ _ a b ha hb).trans (mul_le_mul_of_nonneg_left h₄ zero_le_two)
    change |totalSpin _ (d.merged hm q) (d.merged hm u) a b| ≤ R
    rw [abs_le] at h h₉ h₁₀ ⊢
    constructor <;> linarith only [h,h₉,h₁₀,hb']
  rw [solo,tagged,indicator_of_mem hmem]

end SixSeven.Flight
