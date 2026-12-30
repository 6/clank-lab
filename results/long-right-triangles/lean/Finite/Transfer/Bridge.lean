import RealPlane
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.Basic

/-! Measure and stereographic bridges between Mathlib's Borel/Lebesgue API and
`Graham.regular`, `Graham.Null`, and `Graham.mono` in `Graham.lean`. -/
noncomputable section
open MeasureTheory Complex Topology
open scoped ENNReal

namespace Graham.Transfer

/-- The stereographic parametrization of the unit circle omitting `(-1, 0)`. -/
def stereo (t : ℝ) : ℂ :=
  ⟨(1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)⟩

lemma stereo_denom_pos (t : ℝ) : 0 < 1 + t ^ 2 := by positivity

lemma stereo_norm_sq (t : ℝ) :
    (stereo t).re * (stereo t).re + (stereo t).im * (stereo t).im = 1 := by
  have hd : (1 + t ^ 2 : ℝ) ≠ 0 := (stereo_denom_pos t).ne'
  simp only [stereo]
  field_simp [hd]
  ring

lemma stereo_norm (t : ℝ) : ‖stereo t‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply, stereo_norm_sq, Real.sqrt_one]

lemma stereo_re_ne_neg_one (t : ℝ) : (stereo t).re ≠ -1 := by
  have hd : (1 + t ^ 2 : ℝ) ≠ 0 := (stereo_denom_pos t).ne'
  simp only [stereo]
  intro h
  rw [div_eq_iff hd] at h
  nlinarith

lemma stereo_slope (t : ℝ) : (stereo t).im = t * (1 + (stereo t).re) := by
  have hd : (1 + t ^ 2 : ℝ) ≠ 0 := (stereo_denom_pos t).ne'
  simp only [stereo]
  field_simp [hd]
  ring

lemma stereo_unique {t u v : ℝ} (huv : u * u + v * v = 1) (hu : u ≠ -1)
    (hv : v = t * (1 + u)) : u = (stereo t).re ∧ v = (stereo t).im := by
  have h1u : 1 + u ≠ 0 := by intro h; apply hu; linarith
  have hd : (1 + t ^ 2 : ℝ) ≠ 0 := (stereo_denom_pos t).ne'
  have hu_eq : u = (1 - t ^ 2) / (1 + t ^ 2) := by
    rw [eq_div_iff hd]
    have hsq : (1 - u) * (1 + u) = t ^ 2 * (1 + u) * (1 + u) := by
      calc
        (1 - u) * (1 + u) = 1 - u * u := by ring
        _ = v * v := by linarith
        _ = t ^ 2 * (1 + u) * (1 + u) := by rw [hv]; ring
    have hlin : 1 - u = t ^ 2 * (1 + u) := mul_right_cancel₀ h1u hsq
    linarith
  refine ⟨hu_eq, ?_⟩
  rw [hv, hu_eq]
  simp only [stereo]
  field_simp [hd]
  ring

lemma continuous_stereo : Continuous stereo := by
  have hd : ∀ t : ℝ, 1 + t ^ 2 ≠ 0 := fun t => (stereo_denom_pos t).ne'
  have hre : Continuous (fun t : ℝ => (1 - t ^ 2) / (1 + t ^ 2)) :=
    (continuous_const.sub (continuous_pow 2)).div
      (continuous_const.add (continuous_pow 2)) hd
  have him : Continuous (fun t : ℝ => 2 * t / (1 + t ^ 2)) :=
    (continuous_const.mul continuous_id).div
      (continuous_const.add (continuous_pow 2)) hd
  have hmk : stereo = fun t => Complex.ofReal ((1 - t ^ 2) / (1 + t ^ 2)) +
      Complex.ofReal (2 * t / (1 + t ^ 2)) * Complex.I := by
    funext t
    apply Complex.ext <;>
      simp only [stereo, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring
  rw [hmk]
  exact (Complex.continuous_ofReal.comp hre).add
    ((Complex.continuous_ofReal.comp him).mul continuous_const)

lemma mono_iff_stereo (h : ℝ) (c : Colouring ℝ) (p : Plane ℝ) (t : ℝ) :
    mono h c p t ↔
      c p = c (p.1 + (stereo t).re, p.2 + (stereo t).im) ∧
      c p = c (p.1 - h * (stereo t).im, p.2 + h * (stereo t).re) := by
  constructor
  · rintro ⟨u, v, huv, hu, hv, h1, h2⟩
    obtain ⟨rfl, rfl⟩ := stereo_unique huv hu hv
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(stereo t).re, (stereo t).im, stereo_norm_sq t, stereo_re_ne_neg_one t,
      stereo_slope t, h1, h2⟩

lemma mono_comp_point_iff (h : ℝ) (c : ℂ → Fin 3) (p : Plane ℝ) (t : ℝ) :
    mono h (c ∘ point) p t ↔
      c (point p) = c (point p + stereo t) ∧
      c (point p) = c (point p + Complex.I * (h : ℂ) * stereo t) := by
  rw [mono_iff_stereo]
  have h1 : point (p.1 + (stereo t).re, p.2 + (stereo t).im) = point p + stereo t := by
    apply Complex.ext <;> simp [point]
  have h2 : point (p.1 - h * (stereo t).im, p.2 + h * (stereo t).re) =
      point p + Complex.I * (h : ℂ) * stereo t := by
    apply Complex.ext
    · simp [point]; ring
    · simp [point]
  simp only [Function.comp_apply, h1, h2]

/-! ### Borel bridge -/

private def ratBox (q : ℚ × ℚ × ℚ × ℚ) : Set (Plane ℝ) :=
  {p | (q.1 : ℝ) < p.1 ∧ p.1 < (q.2.1 : ℝ) ∧ (q.2.2.1 : ℝ) < p.2 ∧ p.2 < (q.2.2.2 : ℝ)}

private lemma borel_ratBox (q : ℚ × ℚ × ℚ × ℚ) : Graham.Borel (fun p => p ∈ ratBox q) :=
  Graham.Borel.box (q.1 : ℝ) (q.2.1 : ℝ) (q.2.2.1 : ℝ) (q.2.2.2 : ℝ)

private lemma borel_empty : Graham.Borel (fun p : Plane ℝ => p ∈ (∅ : Set (Plane ℝ))) := by
  have h : (fun p : Plane ℝ => p ∈ (∅ : Set (Plane ℝ))) =
      (fun p : Plane ℝ => (0 : ℝ) < p.1 ∧ p.1 < 0 ∧ (0 : ℝ) < p.2 ∧ p.2 < 0) := by
    funext p
    apply propext
    constructor
    · intro hp; exact hp.elim
    · rintro ⟨h1, h2, _, _⟩; linarith
  rw [h]
  exact Graham.Borel.box 0 0 0 0

private lemma borel_of_isOpen {U : Set (Plane ℝ)} (hU : IsOpen U) :
    Graham.Borel (fun p => p ∈ U) := by
  let S : Set (ℚ × ℚ × ℚ × ℚ) := {q | ratBox q ⊆ U}
  have hcov : U = ⋃ q ∈ S, ratBox q := by
    ext p
    constructor
    · intro hp
      rw [Metric.isOpen_iff] at hU
      obtain ⟨r, hr, hball⟩ := hU p hp
      obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (sub_lt_self p.1 hr)
      obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (lt_add_of_pos_right p.1 hr)
      obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (sub_lt_self p.2 hr)
      obtain ⟨d, hd1, hd2⟩ := exists_rat_btwn (lt_add_of_pos_right p.2 hr)
      refine Set.mem_iUnion₂.mpr ⟨(a, b, c, d), ?_, ha2, hb1, hc2, hd1⟩
      intro x ⟨hx1, hx2, hx3, hx4⟩
      apply hball
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      constructor <;> rw [Real.dist_eq, abs_lt] <;> constructor <;> linarith
    · intro hp
      obtain ⟨q, hq, hpx⟩ := Set.mem_iUnion₂.mp hp
      exact hq hpx
  by_cases hne : S.Nonempty
  · obtain ⟨g, hg⟩ := (Set.to_countable S).exists_eq_range hne
    have heq : (fun p => p ∈ U) = (fun p => ∃ n : ℕ, p ∈ ratBox (g n)) := by
      funext p
      apply propext
      rw [hcov, hg]
      simp only [Set.mem_iUnion, Set.mem_range]
      constructor
      · rintro ⟨q, ⟨n, rfl⟩, hq⟩; exact ⟨n, hq⟩
      · rintro ⟨n, hn⟩; exact ⟨g n, ⟨n, rfl⟩, hn⟩
    rw [heq]
    exact Graham.Borel.union (fun n p => p ∈ ratBox (g n)) (fun n => borel_ratBox (g n))
  · have hUe : U = ∅ := by
      rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hcov, hne]
      simp
    rw [hUe]
    exact borel_empty

@[instance_reducible]
private def grahamSigma : MeasurableSpace (Plane ℝ) where
  MeasurableSet' s := Graham.Borel (fun p => p ∈ s)
  measurableSet_empty := borel_empty
  measurableSet_compl s hs := Graham.Borel.compl hs
  measurableSet_iUnion f hf := by
    have heq : (fun p => p ∈ ⋃ n, f n) = (fun p => ∃ n, p ∈ f n) := by
      funext p; simp [Set.mem_iUnion]
    rw [heq]
    exact Graham.Borel.union (fun n p => p ∈ f n) hf

lemma borel_of_measurableSet {s : Set (Plane ℝ)} (hs : MeasurableSet s) :
    Graham.Borel (fun p => p ∈ s) := by
  have hle : (inferInstance : MeasurableSpace (Plane ℝ)) ≤ grahamSigma := by
    rw [BorelSpace.measurable_eq (α := Plane ℝ)]
    exact MeasurableSpace.generateFrom_le (fun U hU => borel_of_isOpen hU)
  exact hle s hs

/-- Any Borel-measurable colouring of `Plane ℝ` satisfies `Graham.regular`. -/
theorem regular_of_measurable {b : Colouring ℝ} (hb : Measurable b) : regular b := by
  intro k
  have hs : MeasurableSet {p : Plane ℝ | b p = k} :=
    hb (measurableSet_singleton k)
  exact borel_of_measurableSet hs

/-! ### Lebesgue null bridge -/

private abbrev DyadicIdx := ℕ × ℤ × ℤ × ℤ

private def dScale (m : ℕ) : ℝ := (1 / 2 : ℝ) ^ m

private lemma dScale_pos (m : ℕ) : 0 < dScale m := by unfold dScale; positivity

private def dyadicCube (idx : DyadicIdx) : Set (Plane ℝ × ℝ) :=
  let m := idx.1
  let i := idx.2.1
  let j := idx.2.2.1
  let k := idx.2.2.2
  let r := dScale m
  (Set.Ico ((i : ℝ) * r) (((i : ℝ) + 1) * r) ×ˢ
    Set.Ico ((j : ℝ) * r) (((j : ℝ) + 1) * r)) ×ˢ
    Set.Ico ((k : ℝ) * r) (((k : ℝ) + 1) * r)

private lemma dyadicCube_measurable (idx : DyadicIdx) :
    MeasurableSet (dyadicCube idx) :=
  (measurableSet_Ico.prod measurableSet_Ico).prod measurableSet_Ico

private lemma dyadicCube_volume (idx : DyadicIdx) :
    MeasureTheory.volume (dyadicCube idx) = ENNReal.ofReal ((dScale idx.1) ^ 3) := by
  unfold dyadicCube
  have hr : 0 ≤ dScale idx.1 := (dScale_pos idx.1).le
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ico, Real.volume_Ico, Real.volume_Ico]
  have hsub (z : ℤ) : ((z : ℝ) + 1) * dScale idx.1 - (z : ℝ) * dScale idx.1 = dScale idx.1 := by
    ring
  rw [hsub, hsub, hsub, ← ENNReal.ofReal_mul hr, ← ENNReal.ofReal_mul (mul_nonneg hr hr)]
  congr 1
  ring

private lemma dyadic_interval_subset {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {i₁ i₂ : ℤ} {x : ℝ}
    (h1 : x ∈ Set.Ico ((i₁ : ℝ) * dScale m₁) (((i₁ : ℝ) + 1) * dScale m₁))
    (h2 : x ∈ Set.Ico ((i₂ : ℝ) * dScale m₂) (((i₂ : ℝ) + 1) * dScale m₂)) :
    Set.Ico ((i₂ : ℝ) * dScale m₂) (((i₂ : ℝ) + 1) * dScale m₂) ⊆
      Set.Ico ((i₁ : ℝ) * dScale m₁) (((i₁ : ℝ) + 1) * dScale m₁) := by
  let k : ℕ := 2 ^ (m₂ - m₁)
  have hk_pos : (0 : ℝ) < k := by positivity
  have hscale : dScale m₁ = (k : ℝ) * dScale m₂ := by
    unfold dScale k
    rw [one_div, inv_pow, inv_pow, Nat.cast_pow, Nat.cast_ofNat]
    have hpow : (2 : ℝ) ^ m₂ = (2 : ℝ) ^ (m₂ - m₁) * (2 : ℝ) ^ m₁ := by
      rw [← pow_add, Nat.sub_add_cancel hm]
    rw [hpow]
    field_simp
  have hr2 : 0 < dScale m₂ := dScale_pos m₂
  have hlo_real : (i₁ : ℝ) * (k : ℝ) < (i₂ : ℝ) + 1 := by
    have : (i₁ : ℝ) * ((k : ℝ) * dScale m₂) < ((i₂ : ℝ) + 1) * dScale m₂ := by
      rw [← hscale]; exact h1.1.trans_lt h2.2
    nlinarith
  have hhi_real : (i₂ : ℝ) < ((i₁ : ℝ) + 1) * (k : ℝ) := by
    have : (i₂ : ℝ) * dScale m₂ < ((i₁ : ℝ) + 1) * ((k : ℝ) * dScale m₂) := by
      rw [← hscale]; exact h2.1.trans_lt h1.2
    nlinarith
  have hlo_int : i₁ * (k : ℤ) ≤ i₂ := by
    have : (i₁ * (k : ℤ) : ℤ) < i₂ + 1 := by exact_mod_cast hlo_real
    omega
  have hhi_int : i₂ + 1 ≤ (i₁ + 1) * (k : ℤ) := by
    have : i₂ < (i₁ + 1) * (k : ℤ) := by exact_mod_cast hhi_real
    omega
  have hlo_r : (i₁ : ℝ) * dScale m₁ ≤ (i₂ : ℝ) * dScale m₂ := by
    rw [hscale, ← mul_assoc]
    have : (i₁ : ℝ) * (k : ℝ) ≤ (i₂ : ℝ) := by exact_mod_cast hlo_int
    exact mul_le_mul_of_nonneg_right this hr2.le
  have hhi_r : ((i₂ : ℝ) + 1) * dScale m₂ ≤ ((i₁ : ℝ) + 1) * dScale m₁ := by
    rw [hscale, ← mul_assoc]
    have : (i₂ : ℝ) + 1 ≤ ((i₁ : ℝ) + 1) * (k : ℝ) := by exact_mod_cast hhi_int
    exact mul_le_mul_of_nonneg_right this hr2.le
  intro y hy
  exact ⟨hlo_r.trans hy.1, hy.2.trans_le hhi_r⟩

private lemma dyadic_interval_eq_of_mem {m : ℕ} {i₁ i₂ : ℤ} {x : ℝ}
    (h1 : x ∈ Set.Ico ((i₁ : ℝ) * dScale m) (((i₁ : ℝ) + 1) * dScale m))
    (h2 : x ∈ Set.Ico ((i₂ : ℝ) * dScale m) (((i₂ : ℝ) + 1) * dScale m)) :
    i₁ = i₂ := by
  have hr : 0 < dScale m := dScale_pos m
  have h12 : (i₁ : ℝ) < (i₂ : ℝ) + 1 := by nlinarith [h1.1, h2.2]
  have h21 : (i₂ : ℝ) < (i₁ : ℝ) + 1 := by nlinarith [h2.1, h1.2]
  have h12' : i₁ < i₂ + 1 := by exact_mod_cast h12
  have h21' : i₂ < i₁ + 1 := by exact_mod_cast h21
  omega

private lemma dyadicCube_subset_of_le_inter {a b : DyadicIdx} (hm : a.1 ≤ b.1)
    {q : Plane ℝ × ℝ} (ha : q ∈ dyadicCube a) (hb : q ∈ dyadicCube b) :
    dyadicCube b ⊆ dyadicCube a := by
  intro x hx
  exact ⟨⟨dyadic_interval_subset hm ha.1.1 hb.1.1 hx.1.1,
          dyadic_interval_subset hm ha.1.2 hb.1.2 hx.1.2⟩,
         dyadic_interval_subset hm ha.2 hb.2 hx.2⟩

private lemma dyadicCube_eq_of_eq_inter {a b : DyadicIdx} (hm : a.1 = b.1)
    {q : Plane ℝ × ℝ} (ha : q ∈ dyadicCube a) (hb : q ∈ dyadicCube b) :
    a = b := by
  rcases a with ⟨m₁, i₁, j₁, k₁⟩
  rcases b with ⟨m₂, i₂, j₂, k₂⟩
  dsimp only at hm
  subst hm
  have hi := dyadic_interval_eq_of_mem ha.1.1 hb.1.1
  have hj := dyadic_interval_eq_of_mem ha.1.2 hb.1.2
  have hk := dyadic_interval_eq_of_mem ha.2 hb.2
  subst hi hj hk
  rfl

private def goodCube (U : Set (Plane ℝ × ℝ)) (idx : DyadicIdx) : Prop :=
  dyadicCube idx ⊆ U ∧
    ∀ idx' : DyadicIdx, idx'.1 < idx.1 → dyadicCube idx ⊆ dyadicCube idx' →
      ¬ dyadicCube idx' ⊆ U

private lemma goodCube_disjoint {U : Set (Plane ℝ × ℝ)} {a b : DyadicIdx}
    (ha : goodCube U a) (hb : goodCube U b) (hne : a ≠ b) :
    Disjoint (dyadicCube a) (dyadicCube b) := by
  rw [Set.disjoint_left]
  intro q hqa hqb
  rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
  · exact hb.2 a hlt (dyadicCube_subset_of_le_inter hlt.le hqa hqb) ha.1
  · exact hne (dyadicCube_eq_of_eq_inter heq hqa hqb)
  · exact ha.2 b hgt (dyadicCube_subset_of_le_inter hgt.le hqb hqa) hb.1

private lemma mem_dyadicCube_floor (m : ℕ) (q : Plane ℝ × ℝ) :
    q ∈ dyadicCube (m, ⌊q.1.1 * (2 : ℝ) ^ m⌋, ⌊q.1.2 * (2 : ℝ) ^ m⌋, ⌊q.2 * (2 : ℝ) ^ m⌋) := by
  have aux : ∀ x : ℝ, x ∈ Set.Ico ((⌊x * (2 : ℝ) ^ m⌋ : ℝ) * dScale m)
      (((⌊x * (2 : ℝ) ^ m⌋ : ℝ) + 1) * dScale m) := by
    intro x
    have h2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hinv : dScale m = ((2 : ℝ) ^ m)⁻¹ := by unfold dScale; rw [one_div, inv_pow]
    rw [Set.mem_Ico, hinv]
    constructor
    · rw [mul_inv_le_iff₀ h2]; exact Int.floor_le (x * (2 : ℝ) ^ m)
    · rw [lt_mul_inv_iff₀ h2]; exact Int.lt_floor_add_one (x * (2 : ℝ) ^ m)
  exact ⟨⟨aux q.1.1, aux q.1.2⟩, aux q.2⟩

private lemma exists_goodCube_of_mem_open {U : Set (Plane ℝ × ℝ)} (hU : IsOpen U)
    {q : Plane ℝ × ℝ} (hq : q ∈ U) :
    ∃ idx : DyadicIdx, goodCube U idx ∧ q ∈ dyadicCube idx := by
  classical
  have hex : ∃ m : ℕ, dyadicCube (m, ⌊q.1.1 * (2 : ℝ) ^ m⌋, ⌊q.1.2 * (2 : ℝ) ^ m⌋,
      ⌊q.2 * (2 : ℝ) ^ m⌋) ⊆ U := by
    rw [Metric.isOpen_iff] at hU
    obtain ⟨r, hr, hball⟩ := hU q hq
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨m, fun x hx => hball ?_⟩
    have hqm := mem_dyadicCube_floor m q
    have hdist : ∀ {a b : ℝ} {i : ℤ},
        a ∈ Set.Ico ((i : ℝ) * dScale m) (((i : ℝ) + 1) * dScale m) →
        b ∈ Set.Ico ((i : ℝ) * dScale m) (((i : ℝ) + 1) * dScale m) →
        dist a b < r := by
      intro a b i ha hb
      rw [Real.dist_eq, abs_lt]
      have hsc : dScale m < r := hm
      constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
    exact ⟨⟨hdist hx.1.1 hqm.1.1, hdist hx.1.2 hqm.1.2⟩, hdist hx.2 hqm.2⟩
  let m₀ := Nat.find hex
  let idx₀ : DyadicIdx :=
    (m₀, ⌊q.1.1 * (2 : ℝ) ^ m₀⌋, ⌊q.1.2 * (2 : ℝ) ^ m₀⌋, ⌊q.2 * (2 : ℝ) ^ m₀⌋)
  have hsub : dyadicCube idx₀ ⊆ U := Nat.find_spec hex
  have hmem : q ∈ dyadicCube idx₀ := mem_dyadicCube_floor m₀ q
  refine ⟨idx₀, ⟨hsub, ?_⟩, hmem⟩
  intro idx' hlt hsub' hU'
  have hq' : q ∈ dyadicCube idx' := hsub' hmem
  have hqfloor := mem_dyadicCube_floor idx'.1 q
  have heq : idx' = (idx'.1, ⌊q.1.1 * (2 : ℝ) ^ idx'.1⌋, ⌊q.1.2 * (2 : ℝ) ^ idx'.1⌋,
      ⌊q.2 * (2 : ℝ) ^ idx'.1⌋) := dyadicCube_eq_of_eq_inter rfl hq' hqfloor
  rw [heq] at hU'
  exact Nat.find_min hex hlt hU'

private lemma volume_eq_sum (s : ℕ → ℝ) (n : ℕ) :
    Graham.volume s n = ∑ k ∈ Finset.range n, s k * s k * s k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

/-- Zero Lebesgue measure on `Plane ℝ × ℝ` implies `Graham.Null`. -/
theorem null_of_volume_zero {A : Plane ℝ → ℝ → Prop}
    (hA : MeasureTheory.volume {q : Plane ℝ × ℝ | A q.1 q.2} = 0) : Null A := by
  classical
  intro ε hε
  let S : Set (Plane ℝ × ℝ) := {q | A q.1 q.2}
  have hlt : MeasureTheory.volume S < ENNReal.ofReal (ε / 16) := by
    rw [hA]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  obtain ⟨U, hSU, hUopen, hUvol⟩ := S.exists_isOpen_lt_of_lt _ hlt
  have hU_fin : MeasureTheory.volume U ≠ ⊤ := ne_top_of_lt hUvol
  have hU_toReal : (MeasureTheory.volume U).toReal ≤ ε / 16 := by
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hUvol.le
    rwa [ENNReal.toReal_ofReal (by linarith)] at hle
  obtain ⟨e, he_inj, he_surj⟩ : ∃ e : ℕ → DyadicIdx, Function.Injective e ∧ Function.Surjective e := by
    let eqv : ℕ ≃ DyadicIdx := (Denumerable.eqv DyadicIdx).symm
    exact ⟨eqv, eqv.injective, eqv.surjective⟩
  let δ : ℝ := min 1 (ε / 16)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by linarith)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_leε : δ ≤ ε / 16 := min_le_right _ _
  let a : ℕ → ℝ := fun n =>
    if goodCube U (e n) then ((e n).2.1 : ℝ) * dScale (e n).1 - dScale (e n).1 / 2 else 0
  let b : ℕ → ℝ := fun n =>
    if goodCube U (e n) then ((e n).2.2.1 : ℝ) * dScale (e n).1 - dScale (e n).1 / 2 else 0
  let d : ℕ → ℝ := fun n =>
    if goodCube U (e n) then ((e n).2.2.2 : ℝ) * dScale (e n).1 - dScale (e n).1 / 2 else 0
  let s : ℕ → ℝ := fun n =>
    if goodCube U (e n) then 2 * dScale (e n).1 else δ * (1 / 2 : ℝ) ^ (n + 1)
  refine ⟨a, b, d, s, ?_, ?_, ?_⟩
  · intro n
    dsimp only [s]
    split_ifs
    · have := dScale_pos (e n).1; linarith
    · positivity
  · intro N
    rw [volume_eq_sum]
    let G := (Finset.range N).filter (fun n => goodCube U (e n))
    let B := (Finset.range N).filter (fun n => ¬ goodCube U (e n))
    have hsplit : ∑ n ∈ Finset.range N, s n * s n * s n =
        (∑ n ∈ G, s n * s n * s n) + (∑ n ∈ B, s n * s n * s n) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun n => goodCube U (e n))]
    rw [hsplit]
    have hG_bound : ∑ n ∈ G, s n * s n * s n ≤ 8 * (ε / 16) := by
      have hG_eq : ∑ n ∈ G, s n * s n * s n = 8 * ∑ n ∈ G, (dScale (e n).1) ^ 3 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hg : goodCube U (e n) := (Finset.mem_filter.mp hn).2
        simp only [s, hg, ↓reduceIte]
        ring
      rw [hG_eq]
      have hsum_le : ∑ n ∈ G, (dScale (e n).1) ^ 3 ≤ (MeasureTheory.volume U).toReal := by
        have hdisj : Set.Pairwise (G : Set ℕ) (fun n m => Disjoint (dyadicCube (e n)) (dyadicCube (e m))) := by
          intro n hn m hm hnm
          exact goodCube_disjoint (Finset.mem_filter.mp hn).2 (Finset.mem_filter.mp hm).2
            (fun h => hnm (he_inj h))
        have hunion_sub : (⋃ n ∈ G, dyadicCube (e n)) ⊆ U := by
          refine Set.iUnion₂_subset fun n hn => (Finset.mem_filter.mp hn).2.1
        have hvol_le : ∑ n ∈ G, MeasureTheory.volume (dyadicCube (e n)) ≤ MeasureTheory.volume U := by
          rw [← measure_biUnion_finset hdisj (fun n _ => dyadicCube_measurable (e n))]
          exact measure_mono hunion_sub
        have hofReal : ENNReal.ofReal (∑ n ∈ G, (dScale (e n).1) ^ 3) ≤ MeasureTheory.volume U := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun n _ => pow_nonneg (dScale_pos _).le 3)]
          simpa only [dyadicCube_volume] using hvol_le
        have htr := ENNReal.toReal_mono hU_fin hofReal
        rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun n _ => pow_nonneg (dScale_pos _).le 3)] at htr
      linarith
    have hB_bound : ∑ n ∈ B, s n * s n * s n ≤ ε / 16 := by
      have hB_le : ∑ n ∈ B, s n * s n * s n ≤
          ∑ n ∈ Finset.range N, δ ^ 3 * ((1 / 8 : ℝ) ^ (n + 1)) := by
        calc
          ∑ n ∈ B, s n * s n * s n
              = ∑ n ∈ B, δ ^ 3 * ((1 / 8 : ℝ) ^ (n + 1)) := by
                refine Finset.sum_congr rfl fun n hn => ?_
                have hb : ¬ goodCube U (e n) := (Finset.mem_filter.mp hn).2
                simp only [s, hb, ↓reduceIte]
                have hpow : ((1 / 2 : ℝ) ^ (n + 1)) ^ 3 = (1 / 8 : ℝ) ^ (n + 1) := by
                  rw [← pow_mul, mul_comm, pow_mul]
                  norm_num
                calc
                  δ * (1 / 2 : ℝ) ^ (n + 1) * (δ * (1 / 2 : ℝ) ^ (n + 1)) * (δ * (1 / 2 : ℝ) ^ (n + 1))
                      = δ ^ 3 * ((1 / 2 : ℝ) ^ (n + 1)) ^ 3 := by ring
                  _ = δ ^ 3 * (1 / 8 : ℝ) ^ (n + 1) := by rw [hpow]
          _ ≤ ∑ n ∈ Finset.range N, δ ^ 3 * ((1 / 8 : ℝ) ^ (n + 1)) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      have hgeom : ∑ n ∈ Finset.range N, ((1 / 8 : ℝ) ^ (n + 1)) ≤ 1 := by
        have h1 : ∑ n ∈ Finset.range N, ((1 / 8 : ℝ) ^ (n + 1)) =
            (1 / 8 : ℝ) * ∑ n ∈ Finset.range N, (1 / 8 : ℝ) ^ n := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => by rw [pow_succ']
        rw [h1, geom_sum_eq (by norm_num : (1 / 8 : ℝ) ≠ 1)]
        have hnn : (0 : ℝ) ≤ (1 / 8 : ℝ) ^ N := by positivity
        have hden : ((1 / 8 : ℝ) ^ N - 1) / (1 / 8 - 1) = (1 - (1 / 8 : ℝ) ^ N) * (8 / 7) := by ring
        rw [hden]
        linarith
      have hδ3 : δ ^ 3 ≤ ε / 16 := by nlinarith [sq_nonneg δ]
      calc
        ∑ n ∈ B, s n * s n * s n ≤ δ ^ 3 * ∑ n ∈ Finset.range N, (1 / 8 : ℝ) ^ (n + 1) := by
          rw [Finset.mul_sum]; exact hB_le
        _ ≤ δ ^ 3 * 1 := mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ ≤ ε / 16 := by linarith
    linarith
  · intro p t hpt
    have hqU : (p, t) ∈ U := hSU hpt
    obtain ⟨idx, hgood, hmem⟩ := exists_goodCube_of_mem_open hUopen hqU
    obtain ⟨n, rfl⟩ := he_surj idx
    refine ⟨n, ?_⟩
    simp only [a, b, d, s, hgood, ↓reduceIte]
    have hr := dScale_pos (e n).1
    rcases hmem with ⟨⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩, ⟨h3l, h3u⟩⟩
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

#print axioms regular_of_measurable
#print axioms null_of_volume_zero
#print axioms mono_comp_point_iff

end Graham.Transfer
