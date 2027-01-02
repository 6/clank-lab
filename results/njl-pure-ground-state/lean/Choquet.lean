import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Compact

/-! Choquet's theorem for a compact space with a separating sequence of
affine functions. The affine functions are an arbitrary linear space A of
continuous functions containing the constants, and a point is extreme when
no proper convex combination of two different points agrees with it on A. -/
namespace NJL.Choquet
open MeasureTheory Filter Topology
noncomputable section
variable {K : Type} [TopologicalSpace K]

/-- y is not a proper mixture of two different points, as seen by A. -/
def Extreme (A : Submodule ℝ C(K, ℝ)) (y : K) : Prop :=
  ∀ u v : K, ∀ s t : ℝ, 0 < s → 0 < t → s + t = 1 →
    (∀ h ∈ A, h y = s * h u + t * h v) → u = v

theorem square_le {p q s t : ℝ} (hs : 0 < s) (ht : 0 < t) (st : s + t = 1) :
    (s * p + t * q) * (s * p + t * q) ≤ s * (p * p) + t * (q * q) := by
  obtain rfl : t = 1 - s := by linarith
  nlinarith [mul_nonneg (mul_pos hs ht).le (sq_nonneg (p - q))]

theorem square_lt {p q s t : ℝ} (hs : 0 < s) (ht : 0 < t) (st : s + t = 1) (h : p ≠ q) :
    (s * p + t * q) * (s * p + t * q) < s * (p * p) + t * (q * q) := by
  obtain rfl : t = 1 - s := by linarith
  nlinarith [mul_pos (mul_pos hs ht) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))]

variable [CompactSpace K]

/-- A strictly convex continuous function. -/
theorem strict (a : ℕ → C(K, ℝ)) (sep : ∀ u v, (∀ n, a n u = a n v) → u = v) :
    ∃ φ : C(K, ℝ), (∀ y, 1 ≤ φ y) ∧ ∀ y u v : K, ∀ s t : ℝ, 0 < s → 0 < t → s + t = 1 →
      (∀ n, a n y = s * a n u + t * a n v) → u ≠ v → φ y < s * φ u + t * φ v := by
  let c : ℕ → ℝ := fun n => (1/2) ^ n / (1 + ‖a n‖ * ‖a n‖)
  have cp (n : ℕ) : 0 < c n := by positivity
  let F : ℕ → C(K, ℝ) := fun n => c n • (a n * a n)
  have Fb (n : ℕ) : ‖F n‖ ≤ (1/2) ^ n := by
    have p : (0:ℝ) < 1 + ‖a n‖ * ‖a n‖ := by positivity
    calc ‖F n‖ = c n * ‖a n * a n‖ := by rw [norm_smul, Real.norm_of_nonneg (cp n).le]
      _ ≤ c n * (1 + ‖a n‖ * ‖a n‖) :=
        mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (by linarith)) (cp n).le
      _ = (1/2) ^ n := div_mul_cancel₀ _ p.ne'
  have Fs : Summable F := Summable.of_norm_bounded summable_geometric_two Fb
  have at_ (y : K) : HasSum (fun n => c n * (a n y * a n y)) ((∑' n, F n) y) :=
    Fs.hasSum.map (ContinuousMap.evalCLM ℝ y : C(K, ℝ) →L[ℝ] ℝ)
      (ContinuousMap.evalCLM ℝ y).continuous
  refine ⟨1 + ∑' n, F n, fun y => ?_, fun y u v s t hs ht st e ne => ?_⟩
  · have := (at_ y).nonneg fun n => mul_nonneg (cp n).le (mul_self_nonneg _)
    simpa using this
  · obtain ⟨n, hn⟩ : ∃ n, a n u ≠ a n v := by
      by_contra bad
      push Not at bad
      exact ne (sep u v bad)
    have h := hasSum_lt (i := n) (f := fun n => c n * (a n y * a n y))
      (g := fun n => s * (c n * (a n u * a n u)) + t * (c n * (a n v * a n v)))
      (fun k => by
        have := mul_le_mul_of_nonneg_left (square_le (p := a k u) (q := a k v) hs ht st) (cp k).le
        simp only [e k]; linarith)
      (by
        have := mul_lt_mul_of_pos_left (square_lt hs ht st hn) (cp n)
        simp only [e n]; linarith)
      (at_ y) (((at_ u).mul_left s).add ((at_ v).mul_left t))
    change 1 + (∑' n, F n) y < s * (1 + (∑' n, F n) u) + t * (1 + (∑' n, F n) v)
    linarith

/-- The smallest value at x of an element of A above f. -/
def upper (A : Submodule ℝ C(K, ℝ)) (x : K) (f : C(K, ℝ)) : ℝ :=
  sInf {r | ∃ h ∈ A, (∀ y, f y ≤ h y) ∧ h x = r}

section
variable {A : Submodule ℝ C(K, ℝ)} {x : K}

omit [CompactSpace K] in
theorem upper_bdd (f : C(K, ℝ)) : BddBelow {r | ∃ h ∈ A, (∀ y, f y ≤ h y) ∧ h x = r} :=
  ⟨f x, by rintro _ ⟨h, _, hf, rfl⟩; exact hf x⟩

omit [CompactSpace K] in
theorem upper_le {f h : C(K, ℝ)} (hA : h ∈ A) (hf : ∀ y, f y ≤ h y) : upper A x f ≤ h x :=
  csInf_le (upper_bdd f) ⟨h, hA, hf, rfl⟩

theorem upper_nonempty (one : (1 : C(K, ℝ)) ∈ A) (f : C(K, ℝ)) :
    {r | ∃ h ∈ A, (∀ y, f y ≤ h y) ∧ h x = r}.Nonempty :=
  ⟨_, ‖f‖ • 1, A.smul_mem _ one, fun y => by
    simpa using (le_abs_self _).trans (f.norm_coe_le_norm y), rfl⟩

theorem upper_approx (one : (1 : C(K, ℝ)) ∈ A) (f : C(K, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ h ∈ A, (∀ y, f y ≤ h y) ∧ h x < upper A x f + ε := by
  obtain ⟨_, ⟨h, hA, hf, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt (upper_nonempty (x := x) one f) (lt_add_of_pos_right (upper A x f) hε)
  exact ⟨h, hA, hf, hlt⟩

theorem upper_add (one : (1 : C(K, ℝ)) ∈ A) (f g : C(K, ℝ)) :
    upper A x (f + g) ≤ upper A x f + upper A x g := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨h, hA, hf, h1⟩ := upper_approx (x := x) one f (half_pos hε)
  obtain ⟨k, kA, kg, k1⟩ := upper_approx (x := x) one g (half_pos hε)
  have := upper_le (x := x) (f := f + g) (A.add_mem hA kA) fun y => add_le_add (hf y) (kg y)
  rw [ContinuousMap.add_apply] at this
  linarith

theorem upper_smul_le (one : (1 : C(K, ℝ)) ∈ A) {c : ℝ} (hc : 0 < c) (f : C(K, ℝ)) :
    upper A x (c • f) ≤ c * upper A x f := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨h, hA, hf, h1⟩ := upper_approx (x := x) one f (div_pos hε hc)
  have := upper_le (x := x) (f := c • f) (A.smul_mem c hA) fun y =>
    mul_le_mul_of_nonneg_left (hf y) hc.le
  have h2 := mul_lt_mul_of_pos_left h1 hc
  rw [mul_add, mul_div_cancel₀ _ hc.ne'] at h2
  exact this.trans h2.le

theorem upper_smul (one : (1 : C(K, ℝ)) ∈ A) (c : ℝ) (hc : 0 < c) (f : C(K, ℝ)) :
    upper A x (c • f) = c * upper A x f := by
  refine le_antisymm (upper_smul_le one hc f) ?_
  have := upper_smul_le (x := x) one (inv_pos.mpr hc) (c • f)
  rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at this
  have h2 := mul_le_mul_of_nonneg_left this hc.le
  rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at h2

/-- A positive functional with the value of x on A and the largest value at φ. -/
theorem functional (one : (1 : C(K, ℝ)) ∈ A) (φ : C(K, ℝ)) (ne : φ ≠ 0) :
    ∃ l : C(K, ℝ) →ₗ[ℝ] ℝ, (∀ f, (∀ y, 0 ≤ f y) → 0 ≤ l f) ∧ (∀ h ∈ A, l h = h x) ∧
      l φ = upper A x φ := by
  have zero : 0 ≤ upper A x (0 : C(K, ℝ)) :=
    le_csInf (upper_nonempty one 0) (by rintro _ ⟨h, _, hf, rfl⟩; exact hf x)
  obtain ⟨l, l1, l2⟩ := exists_extension_of_le_sublinear
    (LinearPMap.mkSpanSingleton φ (upper A x φ) ne) (upper A x) (upper_smul one) (upper_add one) (by
      rintro ⟨_, hz⟩
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
      rw [LinearPMap.mkSpanSingleton'_apply]
      change r * upper A x φ ≤ upper A x (r • φ)
      rcases lt_trichotomy r 0 with hr | rfl | hr
      · have h1 := upper_add (x := x) one (r • φ) ((-r) • φ)
        rw [← add_smul, add_neg_cancel, zero_smul, upper_smul one (-r) (neg_pos.mpr hr)] at h1
        linarith
      · simpa using zero
      · exact (upper_smul one r hr φ).ge)
  have on (h) (hA : h ∈ A) : l h ≤ h x := (l2 h).trans (upper_le hA fun _ => le_rfl)
  refine ⟨l, fun f hf => ?_, fun h hA => le_antisymm (on h hA) ?_, ?_⟩
  · have := (l2 (-f)).trans (upper_le (h := 0) A.zero_mem fun y => neg_nonpos.mpr (hf y))
    rw [map_neg, ContinuousMap.zero_apply] at this
    linarith
  · have := on (-h) (A.neg_mem hA)
    rw [map_neg, ContinuousMap.neg_apply] at this
    linarith
  · have := l1 ⟨φ, Submodule.mem_span_singleton_self φ⟩
    rwa [LinearPMap.mkSpanSingleton_apply] at this
end

variable [T2Space K] [MeasurableSpace K] [BorelSpace K]

/-- Riesz representation on a compact space. -/
theorem represent (l : C(K, ℝ) →ₗ[ℝ] ℝ) (pos : ∀ f, (∀ y, 0 ≤ f y) → 0 ≤ l f) (l1 : l 1 = 1) :
    ∃ μ : Measure K, IsProbabilityMeasure μ ∧ ∀ f : C(K, ℝ), ∫ y, f y ∂μ = l f := by
  let e : CompactlySupportedContinuousMap K ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun f => l (f : C(K, ℝ))
      map_add' := fun f g => l.map_add (f : C(K, ℝ)) (g : C(K, ℝ))
      map_smul' := fun c f => l.map_smul c (f : C(K, ℝ)) }
  let L := PositiveLinearMap.mk₀ e fun f hf => pos _ hf
  have h (f : C(K, ℝ)) : ∫ y, f y ∂(RealRMK.rieszMeasure L) = l f :=
    RealRMK.integral_rieszMeasure L (CompactlySupportedContinuousMap.continuousMapEquiv f)
  refine ⟨RealRMK.rieszMeasure L, ⟨?_⟩, h⟩
  have h1 := h 1
  simp only [ContinuousMap.one_apply, integral_const, smul_eq_mul, mul_one, l1] at h1
  exact (ENNReal.toReal_eq_one_iff _).mp h1

/-- Choquet's theorem. -/
theorem choquet (A : Submodule ℝ C(K, ℝ)) (one : (1 : C(K, ℝ)) ∈ A) (a : ℕ → C(K, ℝ))
    (ha : ∀ n, a n ∈ A) (sep : ∀ u v, (∀ n, a n u = a n v) → u = v) (x : K) :
    ∃ μ : Measure K, IsProbabilityMeasure μ ∧ (∀ h ∈ A, ∫ y, h y ∂μ = h x) ∧
      ∀ᵐ y ∂μ, Extreme A y := by
  obtain ⟨φ, φ1, conv⟩ := strict a sep
  have ne : φ ≠ 0 := fun h => by
    have := φ1 x
    rw [h, ContinuousMap.zero_apply] at this
    linarith
  obtain ⟨l, pos, lA, lφ⟩ := functional (x := x) one φ ne
  obtain ⟨μ, hμ, int⟩ := represent l pos (by rw [lA 1 one, ContinuousMap.one_apply])
  refine ⟨μ, hμ, fun h hA => (int h).trans (lA h hA), ?_⟩
  have ex : ∀ n : ℕ, ∃ h ∈ A, (∀ y, φ y ≤ h y) ∧ h x < upper A x φ + 1 / ((n:ℝ) + 1) :=
    fun n => upper_approx one φ (by positivity)
  choose h hA above near using ex
  have ci (f : C(K, ℝ)) : Integrable (fun y => f y) μ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  let g : K → ℝ := fun y => ⨅ n, (h n y - φ y)
  have bdd (y : K) : BddBelow (Set.range fun n => h n y - φ y) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact sub_nonneg.mpr (above n y)⟩
  have g0 (y : K) : 0 ≤ g y := le_ciInf fun n => sub_nonneg.mpr (above n y)
  have gle (n : ℕ) (y : K) : g y ≤ h n y - φ y := ciInf_le (bdd y) n
  have gm : Measurable g := Measurable.iInf fun n =>
    (h n).continuous.measurable.sub φ.continuous.measurable
  have gi : Integrable g μ := ((ci (h 0)).sub (ci φ)).mono' gm.aestronglyMeasurable
    (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (g0 y)]; exact gle 0 y)
  have gz : ∫ y, g y ∂μ = 0 := by
    refine le_antisymm (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun n => ?_)
      (integral_nonneg g0)
    have := integral_mono gi ((ci (h n)).sub (ci φ)) (gle n)
    rw [integral_sub' (ci (h n)) (ci φ), int, int, lA _ (hA n), lφ] at this
    linarith [near n]
  filter_upwards [(integral_eq_zero_iff_of_nonneg g0 gi).mp gz] with y hy
  intro u v s t hs ht st e
  by_contra uv
  have lt := conv y u v s t hs ht st (fun n => e _ (ha n)) uv
  have : s * φ u + t * φ v - φ y ≤ g y := le_ciInf fun n => by
    rw [e _ (hA n)]
    linarith [mul_le_mul_of_nonneg_left (above n u) hs.le,
      mul_le_mul_of_nonneg_left (above n v) ht.le]
  rw [hy, Pi.zero_apply] at this
  linarith

#print axioms choquet
end
end NJL.Choquet
