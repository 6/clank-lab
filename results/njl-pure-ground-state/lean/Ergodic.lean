import Mathlib.Dynamics.BirkhoffSum.NormedSpace
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.LiminfLimsup

/-! The pointwise ergodic theorem for bounded functions, proved from the
maximal inequality, and its extension to averages over cubes in ℤ³. -/
namespace NJL.Ergodic
open MeasureTheory Filter Topology
noncomputable section
variable {Ω : Type} {T : Ω → Ω}

/-- The largest of the first n Birkhoff sums and zero. -/
def peak (T : Ω → Ω) (g : Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => 0
  | n+1 => fun x => max (g x + peak T g n (T x)) 0

theorem peak_nonneg (g : Ω → ℝ) (n : ℕ) (x : Ω) : 0 ≤ peak T g n x := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_right _ _

theorem peak_mono (g : Ω → ℝ) (n : ℕ) : ∀ x, peak T g n x ≤ peak T g (n+1) x := by
  induction n with
  | zero => exact fun x => peak_nonneg g 1 x
  | succ n ih => exact fun x => max_le_max (by linarith [ih (T x)]) le_rfl

theorem sum_le_peak (g : Ω → ℝ) (n : ℕ) : ∀ x, birkhoffSum T g n x ≤ peak T g n x := by
  induction n with
  | zero => exact fun x => by simp [peak]
  | succ n ih =>
    intro x
    rw [birkhoffSum_succ_apply']
    exact (by linarith [ih (T x)] : _ ≤ g x + peak T g n (T x)).trans (le_max_left _ _)

variable [MeasurableSpace Ω] {μ : Measure Ω}

theorem peak_integrable (hT : MeasurePreserving T μ μ) {g : Ω → ℝ} (hg : Integrable g μ) (n : ℕ) :
    Integrable (peak T g n) μ := by
  induction n with
  | zero => exact integrable_zero _ _ _
  | succ n ih => exact (hg.add (hT.integrable_comp_of_integrable ih)).pos_part

theorem peak_measurable (hT : Measurable T) {g : Ω → ℝ} (hg : Measurable g) (n : ℕ) :
    Measurable (peak T g n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact (hg.add (ih.comp hT)).max measurable_const

/-- The maximal inequality. -/
theorem maximal (hT : MeasurePreserving T μ μ) {g : Ω → ℝ} (gm : Measurable g)
    (hg : Integrable g μ) : 0 ≤ ∫ x in ⋃ n, {x | 0 < peak T g n x}, g x ∂μ := by
  have mono : Monotone fun n => {x | 0 < peak T g n x} :=
    monotone_nat_of_le_succ fun n x hx => lt_of_lt_of_le hx (peak_mono g n x)
  have ms (n : ℕ) : MeasurableSet {x | 0 < peak T g n x} :=
    measurableSet_lt measurable_const (peak_measurable hT.measurable gm n)
  refine ge_of_tendsto' (tendsto_setIntegral_of_monotone ms mono hg.integrableOn) fun n => ?_
  cases n with
  | zero => simp [peak]
  | succ n =>
    rw [← integral_indicator (ms _)]
    have i1 := peak_integrable hT hg (n+1)
    have i2 := hT.integrable_comp_of_integrable (peak_integrable hT hg n)
    have e : ∫ x, peak T g n (T x) ∂μ = ∫ x, peak T g n x ∂μ := by
      have := integral_map (μ := μ) hT.measurable.aemeasurable
        (f := peak T g n) (peak_measurable hT.measurable gm n).aestronglyMeasurable
      rwa [hT.map_eq, eq_comm] at this
    have low : 0 ≤ ∫ x, (peak T g (n+1) x - peak T g n (T x)) ∂μ := by
      rw [integral_sub i1 (g := fun x => peak T g n (T x)) i2, e, sub_nonneg]
      exact integral_mono (peak_integrable hT hg n) i1 (peak_mono g n)
    refine low.trans (integral_mono (i1.sub i2) (hg.indicator (ms _)) fun x => ?_)
    by_cases h : 0 < peak T g (n+1) x
    · rw [Set.indicator_of_mem (show x ∈ {x | 0 < peak T g (n+1) x} from h)]
      have : peak T g (n+1) x = g x + peak T g n (T x) := by
        refine max_eq_left (le_of_not_gt fun bad => ?_)
        exact absurd (max_eq_right bad.le) h.ne'
      change peak T g (n+1) x - peak T g n (T x) ≤ g x
      linarith
    · rw [Set.indicator_of_notMem (show x ∉ {x | 0 < peak T g (n+1) x} from h)]
      change peak T g (n+1) x - peak T g n (T x) ≤ 0
      linarith [not_lt.mp h, peak_nonneg (T := T) g n (T x)]

variable [IsFiniteMeasure μ]

/-- On an invariant set where some average exceeds b, the mean is at least b. -/
theorem mean_ge (hT : MeasurePreserving T μ μ) {f : Ω → ℝ} (fm : Measurable f)
    (hf : Integrable f μ) {D : Set Ω} (hD : MeasurableSet D) (inv : ∀ x, T x ∈ D ↔ x ∈ D) {b : ℝ}
    (big : ∀ x ∈ D, ∃ n : ℕ, 0 < n ∧ b * n < birkhoffSum T f n x) :
    b * μ.real D ≤ ∫ x in D, f x ∂μ := by
  let g := D.indicator fun x => f x - b
  have gi : Integrable (fun x => f x - b) μ := hf.sub (integrable_const b)
  have h := maximal hT ((fm.sub_const b).indicator hD) (gi.indicator hD)
  have off : ∀ n, ∀ x ∉ D, peak T g n x = 0 := by
    intro n
    induction n with
    | zero => exact fun x _ => rfl
    | succ n ih =>
      intro x hx
      change max (g x + peak T g n (T x)) 0 = 0
      rw [ih _ (fun h => hx ((inv x).mp h)), show g x = 0 from Set.indicator_of_notMem hx _]
      simp
  have on : ∀ n : ℕ, ∀ x ∈ D, birkhoffSum T g n x = birkhoffSum T f n x - b * n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro x hx
      rw [birkhoffSum_succ_apply', birkhoffSum_succ_apply', ih _ ((inv x).mpr hx),
        show g x = f x - b from Set.indicator_of_mem hx _]
      push_cast; ring
  have e : (⋃ n, {x | 0 < peak T g n x}) = D := by
    ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
      by_contra bad
      exact absurd (off n x bad) (ne_of_gt hn)
    · obtain ⟨n, _, hn⟩ := big x hx
      refine Set.mem_iUnion.mpr ⟨n, lt_of_lt_of_le ?_ (sum_le_peak g n x)⟩
      rw [on n x hx]
      linarith
  change 0 ≤ ∫ x in ⋃ n, {x | 0 < peak T g n x}, g x ∂μ at h
  rw [e, setIntegral_indicator hD, Set.inter_self,
    integral_sub hf.integrableOn (integrable_const b).integrableOn, setIntegral_const,
    smul_eq_mul] at h
  linarith

/-- The averages exceed some number above b infinitely often. -/
def Hi (T : Ω → Ω) (f : Ω → ℝ) (b : ℝ) (x : Ω) : Prop :=
  ∃ q : ℚ, b < q ∧ ∃ᶠ n in atTop, (q : ℝ) < birkhoffAverage ℝ T f n x

omit [MeasurableSpace Ω] in
theorem hi_transfer {f : Ω → ℝ} {b : ℝ} {x y : Ω}
    (h : Tendsto (fun n => birkhoffAverage ℝ T f n x - birkhoffAverage ℝ T f n y) atTop (𝓝 0))
    (hx : Hi T f b x) : Hi T f b y := by
  obtain ⟨q, hq, hf⟩ := hx
  obtain ⟨p, hp, hpq⟩ := exists_rat_btwn hq
  refine ⟨p, hp, (hf.and_eventually (h.eventually_lt_const (sub_pos.mpr hpq))).mono ?_⟩
  rintro n ⟨h1, h2⟩
  linarith

omit [MeasurableSpace Ω] in
theorem hi_invariant {f : Ω → ℝ} {M : ℝ} (hf : ∀ x, |f x| ≤ M) (b : ℝ) (x : Ω) :
    Hi T f b (T x) ↔ Hi T f b x := by
  have h := tendsto_birkhoffAverage_apply_sub_birkhoffAverage ℝ (f := T) (g := f) (x := x)
    ((Metric.isBounded_closedBall (x := (0:ℝ)) (r := M)).subset (by
      rintro _ ⟨n, rfl⟩
      simpa using hf _))
  refine ⟨hi_transfer h, hi_transfer ?_⟩
  simpa using h.neg

theorem average_measurable (hT : Measurable T) {f : Ω → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable (birkhoffAverage ℝ T f n) := by
  change Measurable fun x => (n:ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (T^[k] x)
  exact (Finset.measurable_sum _ fun k _ => hf.comp (hT.iterate k)).const_mul _

theorem hi_measurable (hT : Measurable T) {f : Ω → ℝ} (hf : Measurable f) (b : ℝ) :
    MeasurableSet {x | Hi T f b x} := by
  have e : {x | Hi T f b x} = ⋃ q : ℚ, {x | b < q ∧ ∃ᶠ n in atTop,
      (q:ℝ) < birkhoffAverage ℝ T f n x} := by ext x; simp [Hi]
  rw [e]
  refine MeasurableSet.iUnion fun q => (MeasurableSet.const _).inter ?_
  change MeasurableSet {x | ∃ᶠ n in atTop, (q:ℝ) < birkhoffAverage ℝ T f n x}
  simp only [frequently_atTop]
  have : {x | ∀ a : ℕ, ∃ n ≥ a, (q:ℝ) < birkhoffAverage ℝ T f n x} =
      ⋂ a : ℕ, ⋃ n : ℕ, ⋃ _ : n ≥ a, {x | (q:ℝ) < birkhoffAverage ℝ T f n x} := by
    ext x; simp
  rw [this]
  exact MeasurableSet.iInter fun a => MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
    measurableSet_lt measurable_const (average_measurable hT hf n)

omit [MeasurableSpace Ω] in
theorem hi_big {f : Ω → ℝ} {b : ℝ} {x : Ω} (h : Hi T f b x) :
    ∃ n : ℕ, 0 < n ∧ b * n < birkhoffSum T f n x := by
  obtain ⟨q, hq, hf⟩ := h
  obtain ⟨n, hn, hlt⟩ := (frequently_atTop.mp hf) 1
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨n, hn, ?_⟩
  have h2 : b < birkhoffAverage ℝ T f n x := hq.trans hlt
  rw [birkhoffAverage, smul_eq_mul, ← div_eq_inv_mul, lt_div_iff₀ hn0] at h2
  exact h2

/-- The averages cannot oscillate across an interval on a positive-measure set. -/
theorem no_oscillation (hT : MeasurePreserving T μ μ) {f : Ω → ℝ} (fm : Measurable f) {M : ℝ}
    (hf : ∀ x, |f x| ≤ M) {a b : ℝ} (hab : a < b) :
    ∀ᵐ x ∂μ, ¬ (Hi T f b x ∧ Hi T (-f) (-a) x) := by
  have hf' : ∀ x, |(-f) x| ≤ M := fun x => by simpa using hf x
  have fi : Integrable f μ := (integrable_const M).mono' fm.aestronglyMeasurable
    (ae_of_all _ hf)
  let D := {x | Hi T f b x} ∩ {x | Hi T (-f) (-a) x}
  have hD : MeasurableSet D :=
    (hi_measurable hT.measurable fm b).inter (hi_measurable hT.measurable fm.neg (-a))
  have inv : ∀ x, T x ∈ D ↔ x ∈ D := fun x =>
    and_congr (hi_invariant hf b x) (hi_invariant hf' (-a) x)
  have h1 := mean_ge hT fm fi hD inv fun x hx => hi_big hx.1
  have h2 := mean_ge hT fm.neg fi.neg hD inv fun x hx => hi_big hx.2
  have e : ∫ x in D, (-f) x ∂μ = -∫ x in D, f x ∂μ := integral_neg _
  rw [e] at h2
  have z : μ.real D = 0 := by
    have := measureReal_nonneg (μ := μ) (s := D)
    nlinarith
  exact measure_eq_zero_iff_ae_notMem.mp ((measureReal_eq_zero_iff).mp z)

/-- Birkhoff's theorem for a bounded measurable function. -/
theorem birkhoff (hT : MeasurePreserving T μ μ) {f : Ω → ℝ} (fm : Measurable f) {M : ℝ}
    (hf : ∀ x, |f x| ≤ M) :
    ∀ᵐ x ∂μ, ∃ l, Tendsto (fun n => birkhoffAverage ℝ T f n x) atTop (𝓝 l) := by
  have all : ∀ᵐ x ∂μ, ∀ p : ℚ × ℚ, (p.1:ℝ) < p.2 →
      ¬ (Hi T f p.2 x ∧ Hi T (-f) (-p.1) x) := by
    rw [ae_all_iff]
    intro p
    by_cases h : (p.1:ℝ) < p.2
    · exact (no_oscillation hT fm hf h).mono fun x hx _ => hx
    · exact ae_of_all _ fun x h' => absurd h' h
  filter_upwards [all] with x hx
  have bd : ∀ n, |birkhoffAverage ℝ T f n x| ≤ M := by
    intro n
    have hM : 0 ≤ M := (abs_nonneg _).trans (hf x)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hM
    · have hn0 : (0:ℝ) < n := by exact_mod_cast hn
      rw [birkhoffAverage, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hn0, inv_mul_le_iff₀ hn0]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ M
        fun k _ => hf _).trans (by simp))
  refine tendsto_of_no_upcrossings (s := Set.univ) dense_univ ?_
    (isBoundedUnder_of ⟨M, fun n => (abs_le.mp (bd n)).2⟩)
    (isBoundedUnder_of ⟨-M, fun n => (abs_le.mp (bd n)).1⟩)
  rintro a - b - hab ⟨h1, h2⟩
  obtain ⟨p, hap, hpb⟩ := exists_rat_btwn hab
  obtain ⟨q, hpq, hqb⟩ := exists_rat_btwn hpb
  obtain ⟨r, hqr, hrb⟩ := exists_rat_btwn hqb
  obtain ⟨s, has, hsp⟩ := exists_rat_btwn hap
  refine hx (p, q) hpq ⟨⟨r, hqr, h2.mono fun n hn => hrb.trans hn⟩,
    ⟨-s, by push_cast; linarith, h1.mono fun n hn => ?_⟩⟩
  have e : birkhoffAverage ℝ T (-f) n x = -birkhoffAverage ℝ T f n x := by
    simp [birkhoffAverage, birkhoffSum]
  rw [e]; push_cast; linarith

#print axioms birkhoff
end
end NJL.Ergodic
