import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Bases
import Mathlib.Topology.Sequences
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Spectral Gap Selection and Three-Region Frequency Splits

This module formalizes the diagonal gap-selection convention and spectral frequency
splitting arguments from Appendix A:

1. **Diagonal subsequence extraction (`exists_diagonal_subseq`)**: every countable family
   of uniformly bounded real sequences admits a common strictly increasing subsequence along
   which every coordinate converges.
2. **Simultaneous continuity-point selection (`exists_continuity_exponent`)**: for any
   countable family of monotone functions `G_k : ℝ → ℝ`, any countable shift set `J ⊆ ℝ`,
   and any nonempty open interval `(α₀, α₁)`, there exists `β ∈ (α₀, α₁)` such that every
   `-(β + j)` (`j ∈ J`) is a continuity point of every `G_k`.
3. **Annulus-energy gap selection (`exists_gap_exponent`, `exists_gap_annulus_tendsto_zero`)**:
   combining diagonal convergence at all rational thresholds `q ∈ ℚ` with continuity-point
   selection yields a subsequence `φ` and exponent `β ∈ (α₀, α₁)` such that for every input `k`,
   every shift `j ∈ J`, and every fixed annulus parameter `A > 1`, the energy in the
   log-base-`H` annulus `[-(β+j) - log_H A, -(β+j) + log_H A]` tends to `0`.
4. **Three-region spectral gap split (`spectral_multiplier_tendsto_zero_of_gap`)**:
   if a sequence of finite nonnegative measures `μ_n` on `[0, ∞)` (total mass `≤ M`) has
   vanishing annulus mass `μ_n (Ioo (A⁻¹ / r_n) (A / r_n)) → 0` for every fixed `A > 1`,
   then any family of spectral weights `K_n(ρ) ∈ [0, B]` bounded by `C_lo (r_n ρ)` at low
   frequencies and `C_hi / (r_n ρ)` at high frequencies satisfies `∫ K_n dμ_n → 0`.
   This simultaneously yields:
   - disk-vs-Gaussian `L²` equivalence at a spectral gap,
   - rational-exponent approximation of disk averages at a gap, and
   - `L²` shift invariance of disk/Gaussian averages at a gap.
-/

namespace Graham.GapSelection

open Set Filter Topology MeasureTheory

/-! ### 1. Diagonal subsequence extraction -/

/-- Diagonal subsequence extraction for any countable family of bounded real sequences. -/
theorem exists_diagonal_subseq {ι : Type*} [Countable ι] {M : ι → ℝ}
    (F : ι → ℕ → ℝ) (hF : ∀ k n, F k n ∈ Icc (-M k) (M k)) :
    ∃ (φ : ℕ → ℕ) (L : ι → ℝ),
      StrictMono φ ∧ ∀ k, Tendsto (fun n => F k (φ n)) atTop (𝓝 (L k)) := by
  let X := ∀ k : ι, Icc (-M k) (M k)
  let seq : ℕ → X := fun n k => ⟨F k n, hF k n⟩
  have hseq_mem : ∀ n, seq n ∈ (Set.univ : Set X) := fun _ => Set.mem_univ _
  obtain ⟨L, _, φ, hφ_mono, hφ_lim⟩ := isCompact_univ.tendsto_subseq hseq_mem
  refine ⟨φ, fun k => (L k).1, hφ_mono, fun k => ?_⟩
  have hcoord : Tendsto (fun n => seq (φ n) k) atTop (𝓝 (L k)) :=
    (continuous_apply k).continuousAt.tendsto.comp hφ_lim
  exact continuous_subtype_val.continuousAt.tendsto.comp hcoord

/-! ### 2. Simultaneous continuity-point selection -/

/-- given a countable family of monotone functions `G : ℕ → ℝ → ℝ`,
a countable shift set `J ⊆ ℝ`, and a nonempty open interval `(α₀, α₁)`, there exists
`β ∈ (α₀, α₁)` such that `-(β + j)` is a continuity point of `G k` for every `k` and `j ∈ J`. -/
theorem exists_continuity_exponent (G : ℕ → ℝ → ℝ) (hG : ∀ k, Monotone (G k))
    {J : Set ℝ} (hJ : J.Countable) {α₀ α₁ : ℝ} (hα : α₀ < α₁) :
    ∃ β ∈ Ioo α₀ α₁, ∀ k : ℕ, ∀ j ∈ J, ContinuousAt (G k) (-(β + j)) := by
  -- For each `k` and `j`, the set of bad `β` is a shifted reflection of `{x | ¬ ContinuousAt (G k) x}`.
  let bad (k : ℕ) (j : ℝ) : Set ℝ := {β : ℝ | ¬ ContinuousAt (G k) (-(β + j))}
  have hbad_cnt : ∀ k j, (bad k j).Countable := fun k j => by
    have hD : {x : ℝ | ¬ ContinuousAt (G k) x}.Countable := (hG k).countable_not_continuousAt
    have hEq : bad k j = (fun x => -x - j) '' {x : ℝ | ¬ ContinuousAt (G k) x} := by
      ext β
      simp only [bad, Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · intro h
        exact ⟨-(β + j), h, by ring⟩
      · rintro ⟨x, hx, rfl⟩
        convert hx using 2
        ring
    rw [hEq]
    exact hD.image _
  let B : Set ℝ := ⋃ k : ℕ, ⋃ j ∈ J, bad k j
  have hB_cnt : B.Countable := Set.countable_iUnion fun k => hJ.biUnion fun j _ => hbad_cnt k j
  -- `volume (Ioo α₀ α₁) > 0` while `volume B = 0`, so `Ioo α₀ α₁ \ B` is nonempty.
  have hvol_pos : (0 : ENNReal) < volume (Ioo α₀ α₁) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hα)
  have hvol_B : volume B = 0 := hB_cnt.measure_zero volume
  have hne : (Ioo α₀ α₁ \ B).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    have hle : volume (Ioo α₀ α₁) ≤ volume B := measure_mono hempty
    rw [hvol_B] at hle
    exact (not_le_of_gt hvol_pos) hle
  obtain ⟨β, hβI, hβnotB⟩ := hne
  refine ⟨β, hβI, fun k j hj => ?_⟩
  by_contra hdisc
  exact hβnotB (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion₂.mpr ⟨j, hj, hdisc⟩⟩)

/-! ### 3. Diagonal rational-cutoff gap selection -/

/-- Right-continuous monotone extension of a monotone bounded function `L : ℚ → ℝ` to `ℝ`. -/
private noncomputable def extMonotone (L : ℚ → ℝ) (x : ℝ) : ℝ :=
  sInf ((fun q : ℚ => L q) '' {q : ℚ | x < (q : ℝ)})

private lemma extMonotone_bddBelow {L : ℚ → ℝ} (hL0 : ∀ q, 0 ≤ L q) (x : ℝ) :
    BddBelow ((fun q : ℚ => L q) '' {q : ℚ | x < (q : ℝ)}) :=
  ⟨0, by rintro _ ⟨q, _, rfl⟩; exact hL0 q⟩

private lemma extMonotone_nonempty (L : ℚ → ℝ) (x : ℝ) :
    ((fun q : ℚ => L q) '' {q : ℚ | x < (q : ℝ)}).Nonempty := by
  obtain ⟨q, hq⟩ := exists_rat_gt x
  exact ⟨L q, q, hq, rfl⟩

private lemma extMonotone_mono {L : ℚ → ℝ} (hL0 : ∀ q, 0 ≤ L q) :
    Monotone (extMonotone L) := by
  intro x y hxy
  refine csInf_le_csInf (extMonotone_bddBelow hL0 x) (extMonotone_nonempty L y) ?_
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨q, lt_of_le_of_lt hxy hq, rfl⟩

private lemma extMonotone_le_of_lt {L : ℚ → ℝ} (hL0 : ∀ q, 0 ≤ L q) {x : ℝ} {q : ℚ}
    (hxq : x < (q : ℝ)) : extMonotone L x ≤ L q :=
  csInf_le (extMonotone_bddBelow hL0 x) ⟨q, hxq, rfl⟩

private lemma le_extMonotone_of_lt {L : ℚ → ℝ} (hLmono : Monotone L) {q : ℚ} {x : ℝ}
    (hqx : (q : ℝ) < x) : L q ≤ extMonotone L x := by
  refine le_csInf (extMonotone_nonempty L x) ?_
  rintro _ ⟨r, hxr, rfl⟩
  exact hLmono (Rat.cast_lt.mp (lt_trans hqx hxr)).le

/-- given a countable family of bounded monotone cumulative
energy sequences `E k n : ℝ → ℝ`, a countable shift set `J`, and a nonempty open interval
`(α₀, α₁)`, there exist a strictly increasing subsequence `φ` and `β ∈ (α₀, α₁)` such that
every `-(β + j)` (`j ∈ J`) has arbitrarily small limiting annulus energy for every `k`. -/
theorem exists_gap_exponent {M : ℕ → ℝ} (hM : ∀ k, 0 ≤ M k)
    (E : ℕ → ℕ → ℝ → ℝ) (hE_mono : ∀ k n, Monotone (E k n))
    (hE_bd : ∀ k n x, E k n x ∈ Icc 0 (M k))
    {J : Set ℝ} (hJ : J.Countable) {α₀ α₁ : ℝ} (hα : α₀ < α₁) :
    ∃ (φ : ℕ → ℕ) (β : ℝ),
      StrictMono φ ∧ β ∈ Ioo α₀ α₁ ∧
      ∀ k : ℕ, ∀ j ∈ J, ∀ ε > 0, ∃ δ > 0,
        ∀ᶠ n in atTop, E k (φ n) (-(β + j) + δ) - E k (φ n) (-(β + j) - δ) < ε := by
  -- Extract a diagonal subsequence converging at all `(k, q) ∈ ℕ × ℚ`.
  let M' : ℕ × ℚ → ℝ := fun p => M p.1
  let F : ℕ × ℚ → ℕ → ℝ := fun p n => E p.1 n (p.2 : ℝ)
  have hF_bd : ∀ p n, F p n ∈ Icc (-M' p) (M' p) := fun p n =>
    ⟨by linarith [(hE_bd p.1 n p.2).1, hM p.1], (hE_bd p.1 n p.2).2⟩
  obtain ⟨φ, L', hφ_mono, hφ_lim⟩ := exists_diagonal_subseq F hF_bd
  let L : ℕ → ℚ → ℝ := fun k q => L' (k, q)
  have hL_lim : ∀ (k : ℕ) (q : ℚ), Tendsto (fun n => E k (φ n) (q : ℝ)) atTop (𝓝 (L k q)) :=
    fun k q => hφ_lim (k, q)
  have hL_nonneg : ∀ k q, 0 ≤ L k q := fun k q =>
    ge_of_tendsto' (hL_lim k q) fun n => (hE_bd k (φ n) q).1
  have hL_mono : ∀ k, Monotone (L k) := fun k q₁ q₂ hq =>
    le_of_tendsto_of_tendsto (hL_lim k q₁) (hL_lim k q₂)
      (Eventually.of_forall fun n => hE_mono k (φ n) (Rat.cast_le.mpr hq))
  -- Define monotone extensions `G k : ℝ → ℝ` and select `β ∈ (α₀, α₁)` avoiding all discontinuities.
  let G : ℕ → ℝ → ℝ := fun k => extMonotone (L k)
  obtain ⟨β, hβI, hβcont⟩ := exists_continuity_exponent G (fun k => extMonotone_mono (hL_nonneg k)) hJ hα
  refine ⟨φ, β, hφ_mono, hβI, fun k j hj ε hε => ?_⟩
  set x₀ : ℝ := -(β + j)
  have hcont : ContinuousAt (G k) x₀ := hβcont k j hj
  -- By continuity at `x₀`, choose `η > 0` so `|G k y - G k x₀| < ε / 4` on `(x₀ - η, x₀ + η)`.
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨η, hηpos, hη⟩ := hcont (ε / 4) (by linarith)
  -- Pick rationals `q₁ ∈ (x₀ - η, x₀)` and `q₂ ∈ (x₀, x₀ + η)`, then pick `δ > 0` strictly inside `(q₁, q₂)`.
  obtain ⟨q₁, hq₁_gt, hq₁_lt⟩ := exists_rat_btwn (show x₀ - η < x₀ by linarith)
  obtain ⟨q₂, hq₂_gt, hq₂_lt⟩ := exists_rat_btwn (show x₀ < x₀ + η by linarith)
  -- Also pick auxiliary rationals `r₁ ∈ (x₀ - η, q₁)` and `r₂ ∈ (q₂, x₀ + η)` to sandwich `L k q₁` and `L k q₂`.
  obtain ⟨r₁, hr₁_gt, hr₁_lt⟩ := exists_rat_btwn hq₁_gt
  obtain ⟨r₂, hr₂_gt, hr₂_lt⟩ := exists_rat_btwn hq₂_lt
  -- Note `G k r₁ ≤ L k q₁` and `L k q₂ ≤ G k r₂`!
  have hLq₁_ge : G k r₁ ≤ L k q₁ := extMonotone_le_of_lt (hL_nonneg k) hr₁_lt
  have hLq₂_le : L k q₂ ≤ G k r₂ := le_extMonotone_of_lt (hL_mono k) hr₂_gt
  have hGr₁ : |G k r₁ - G k x₀| < ε / 4 := by
    have hdist : dist (r₁ : ℝ) x₀ < η := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    simpa [Real.dist_eq] using hη hdist
  have hGr₂ : |G k r₂ - G k x₀| < ε / 4 := by
    have hdist : dist (r₂ : ℝ) x₀ < η := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    simpa [Real.dist_eq] using hη hdist
  have hLdiff : L k q₂ - L k q₁ < ε / 2 := by
    have h1 := (abs_lt.mp hGr₁).1
    have h2 := (abs_lt.mp hGr₂).2
    linarith
  -- Choose `δ = min (x₀ - q₁) (q₂ - x₀) / 2 > 0`, so `q₁ < x₀ - δ` and `x₀ + δ < q₂`.
  refine ⟨min (x₀ - q₁) (q₂ - x₀) / 2, by positivity, ?_⟩
  have hlim_diff : Tendsto (fun n => E k (φ n) (q₂ : ℝ) - E k (φ n) (q₁ : ℝ))
      atTop (𝓝 (L k q₂ - L k q₁)) := (hL_lim k q₂).sub (hL_lim k q₁)
  have hev : ∀ᶠ n in atTop, E k (φ n) (q₂ : ℝ) - E k (φ n) (q₁ : ℝ) < ε :=
    hlim_diff.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hev] with n hn
  have hle1 : (q₁ : ℝ) ≤ x₀ - min (x₀ - q₁) (q₂ - x₀) / 2 := by
    have : min (x₀ - q₁) (q₂ - x₀) ≤ x₀ - q₁ := min_le_left _ _
    linarith
  have hle2 : x₀ + min (x₀ - q₁) (q₂ - x₀) / 2 ≤ (q₂ : ℝ) := by
    have : min (x₀ - q₁) (q₂ - x₀) ≤ q₂ - x₀ := min_le_right _ _
    linarith
  have hmono1 := hE_mono k (φ n) hle1
  have hmono2 := hE_mono k (φ n) hle2
  linarith

/-- Corollary of `exists_gap_exponent`: along a sequence
`H n → ∞`, for every fixed annulus factor `A > 1`, the energy in the log-base-`H` annulus
`[-(β + j) - log_H A, -(β + j) + log_H A]` tends to `0`. -/
theorem exists_gap_annulus_tendsto_zero {M : ℕ → ℝ} (hM : ∀ k, 0 ≤ M k)
    (E : ℕ → ℕ → ℝ → ℝ) (hE_mono : ∀ k n, Monotone (E k n))
    (hE_bd : ∀ k n x, E k n x ∈ Icc 0 (M k))
    {J : Set ℝ} (hJ : J.Countable) {α₀ α₁ : ℝ} (hα : α₀ < α₁)
    {H : ℕ → ℝ} (hH : Tendsto H atTop atTop) :
    ∃ (φ : ℕ → ℕ) (β : ℝ),
      StrictMono φ ∧ β ∈ Ioo α₀ α₁ ∧
      ∀ k : ℕ, ∀ j ∈ J, ∀ A > (1 : ℝ),
        Tendsto (fun n =>
          E k (φ n) (-(β + j) + Real.log A / Real.log (H (φ n))) -
          E k (φ n) (-(β + j) - Real.log A / Real.log (H (φ n)))) atTop (𝓝 0) := by
  obtain ⟨φ, β, hφ_mono, hβI, hgap⟩ := exists_gap_exponent hM E hE_mono hE_bd hJ hα
  refine ⟨φ, β, hφ_mono, hβI, fun k j hj A hA => ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδpos, hev_gap⟩ := hgap k j hj ε hε
  have hlogA_pos : 0 < Real.log A := Real.log_pos hA
  have hHφ : Tendsto (H ∘ φ) atTop atTop := hH.comp hφ_mono.tendsto_atTop
  have hlogH : Tendsto (fun n => Real.log (H (φ n))) atTop atTop :=
    Real.tendsto_log_atTop.comp hHφ
  have hsmall : ∀ᶠ n in atTop, 0 < Real.log (H (φ n)) ∧ Real.log A / Real.log (H (φ n)) < δ := by
    have h1 : ∀ᶠ n in atTop, Real.log A / δ < Real.log (H (φ n)) :=
      hlogH.eventually_gt_atTop (Real.log A / δ)
    filter_upwards [h1] with n hn
    have hpos : 0 < Real.log (H (φ n)) := lt_trans (div_pos hlogA_pos hδpos) hn
    refine ⟨hpos, ?_⟩
    rw [div_lt_iff₀ hpos]
    have := (div_lt_iff₀ hδpos).mp hn
    linarith
  have hall : ∀ᶠ n in atTop,
      dist (E k (φ n) (-(β + j) + Real.log A / Real.log (H (φ n))) -
            E k (φ n) (-(β + j) - Real.log A / Real.log (H (φ n)))) 0 < ε := by
    filter_upwards [hev_gap, hsmall] with n hgn ⟨hpos, hlt⟩
    have hnonneg : 0 ≤ E k (φ n) (-(β + j) + Real.log A / Real.log (H (φ n))) -
        E k (φ n) (-(β + j) - Real.log A / Real.log (H (φ n))) := by
      have hdiv_pos : 0 ≤ Real.log A / Real.log (H (φ n)) := div_nonneg hlogA_pos.le hpos.le
      have hle := hE_mono k (φ n) (show -(β + j) - Real.log A / Real.log (H (φ n)) ≤
        -(β + j) + Real.log A / Real.log (H (φ n)) by linarith)
      linarith
    have hupper : E k (φ n) (-(β + j) + Real.log A / Real.log (H (φ n))) -
        E k (φ n) (-(β + j) - Real.log A / Real.log (H (φ n))) ≤
        E k (φ n) (-(β + j) + δ) - E k (φ n) (-(β + j) - δ) := by
      have h1 := hE_mono k (φ n) (show -(β + j) + Real.log A / Real.log (H (φ n)) ≤ -(β + j) + δ by linarith)
      have h2 := hE_mono k (φ n) (show -(β + j) - δ ≤ -(β + j) - Real.log A / Real.log (H (φ n)) by linarith)
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    linarith
  exact Filter.eventually_atTop.mp hall

/-! ### 4. Three-region spectral split at a gap -/

/-- Three-region (low / middle / high frequency)
spectral vanishing at a gap.
If `μ n` are finite nonnegative measures on `ℝ` supported on `[0, ∞)` with total mass `≤ M`
whose annulus mass `μ n (Ioo (A⁻¹ / r n) (A / r n)) → 0` for every fixed `A > 1`, and
`K n : ℝ → ℝ` are measurable weights bounded globally by `B`, by `C_lo * (r n * ρ)` for
`ρ ∈ [0, (A * r n)⁻¹]`, and by `C_hi / (r n * ρ)` for `ρ ≥ A / r n`, then `∫ K n d(μ n) → 0`. -/
theorem spectral_multiplier_tendsto_zero_of_gap
    {M B C_lo C_hi : ℝ} (hB : 0 ≤ B) (hClo : 0 ≤ C_lo) (hChi : 0 ≤ C_hi)
    (μ : ℕ → Measure ℝ) (hμ_mass : ∀ n, (μ n Set.univ).toReal ≤ M)
    (hμ_fin : ∀ n, IsFiniteMeasure (μ n))
    (hμ_supp : ∀ n, μ n (Iio 0) = 0)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n)
    (hgap : ∀ A > (1 : ℝ), Tendsto (fun n => (μ n (Ioo (A⁻¹ / r n) (A / r n))).toReal) atTop (𝓝 0))
    (K : ℕ → ℝ → ℝ) (hK_meas : ∀ n, Measurable (K n))
    (hK_nonneg : ∀ n ρ, 0 ≤ K n ρ) (hK_bd : ∀ n ρ, K n ρ ≤ B)
    (hK_lo : ∀ n ρ, 0 ≤ ρ → K n ρ ≤ C_lo * (r n * ρ))
    (hK_hi : ∀ n ρ, 0 < ρ → K n ρ ≤ C_hi / (r n * ρ)) :
    Tendsto (fun n => ∫ ρ, K n ρ ∂(μ n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Choose `A > 1` large enough that `(C_lo + C_hi) * M / A < ε / 2`.
  let A : ℝ := max 2 (2 * (C_lo + C_hi) * (M + 1) / ε + 1)
  have hA1 : 1 < A := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hApos : 0 < A := by linarith
  have hA_tail : (C_lo + C_hi) * M / A < ε / 2 := by
    have hA_ge : 2 * (C_lo + C_hi) * (M + 1) / ε < A :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have h1 : 2 * (C_lo + C_hi) * (M + 1) < ε * A := by
      have := (div_lt_iff₀ hε).mp hA_ge
      linarith
    have h2 : (C_lo + C_hi) * M ≤ (C_lo + C_hi) * (M + 1) := by nlinarith
    rw [div_lt_iff₀ hApos]
    linarith
  have hmid_lim := hgap A hA1
  have hmid_ev : ∀ᶠ n in atTop, (B + 1) * (μ n (Ioo (A⁻¹ / r n) (A / r n))).toReal < ε / 2 := by
    have hlim' : Tendsto (fun n => (B + 1) * (μ n (Ioo (A⁻¹ / r n) (A / r n))).toReal)
        atTop (𝓝 ((B + 1) * 0)) := hmid_lim.const_mul (B + 1)
    rw [mul_zero] at hlim'
    exact hlim'.eventually (gt_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hmid_ev
  refine ⟨N, fun n hn => ?_⟩
  have : IsFiniteMeasure (μ n) := hμ_fin n
  have hr_pos : 0 < r n := hr n
  have hInt : Integrable (K n) (μ n) :=
    ⟨(hK_meas n).aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := B)
      (Eventually.of_forall fun ρ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hK_nonneg n ρ)]
        exact hK_bd n ρ)⟩
  have hInt_nonneg : 0 ≤ ∫ ρ, K n ρ ∂(μ n) := integral_nonneg (hK_nonneg n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hInt_nonneg]
  -- Pointwise domination by `(C_lo / A + C_hi / A) + B * 1_{Ioo (A⁻¹ / r n) (A / r n)}` on `[0, ∞)`!
  let S_mid : Set ℝ := Ioo (A⁻¹ / r n) (A / r n)
  have hpt : ∀ ρ ≥ (0 : ℝ),
      K n ρ ≤ (C_lo + C_hi) / A + B * S_mid.indicator (1 : ℝ → ℝ) ρ := by
    intro ρ hρ
    by_cases h1 : ρ ≤ A⁻¹ / r n
    · have hK1 : K n ρ ≤ C_lo / A := by
        calc K n ρ ≤ C_lo * (r n * ρ) := hK_lo n ρ hρ
          _ ≤ C_lo * (r n * (A⁻¹ / r n)) := by gcongr
          _ = C_lo / A := by
              have hrne : r n ≠ 0 := ne_of_gt (hr n)
              field_simp
      have hind : 0 ≤ B * S_mid.indicator (1 : ℝ → ℝ) ρ :=
        mul_nonneg hB (Set.indicator_nonneg (fun _ _ => zero_le_one) ρ)
      have hChi_div : 0 ≤ C_hi / A := div_nonneg hChi hApos.le
      linarith [show (C_lo + C_hi) / A = C_lo / A + C_hi / A by ring]
    · push Not at h1
      by_cases h2 : ρ < A / r n
      · have hmem : ρ ∈ S_mid := ⟨h1, h2⟩
        rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
        have htail_nonneg : 0 ≤ (C_lo + C_hi) / A := div_nonneg (by linarith) hApos.le
        linarith [hK_bd n ρ]
      · push Not at h2
        have hρpos : 0 < ρ := lt_of_le_of_lt (div_nonneg (inv_nonneg.mpr hApos.le) (hr n).le) h1
        have hK2 : K n ρ ≤ C_hi / A := by
          calc K n ρ ≤ C_hi / (r n * ρ) := hK_hi n ρ hρpos
            _ ≤ C_hi / (r n * (A / r n)) := by
                refine div_le_div_of_nonneg_left hChi (by positivity) ?_
                exact mul_le_mul_of_nonneg_left h2 (hr n).le
            _ = C_hi / A := by
                have hrne : r n ≠ 0 := ne_of_gt (hr n)
                field_simp
        have hind : 0 ≤ B * S_mid.indicator (1 : ℝ → ℝ) ρ :=
          mul_nonneg hB (Set.indicator_nonneg (fun _ _ => zero_le_one) ρ)
        have hClo_div : 0 ≤ C_lo / A := div_nonneg hClo hApos.le
        linarith [show (C_lo + C_hi) / A = C_lo / A + C_hi / A by ring]
  have hae : ∀ᵐ ρ ∂(μ n), K n ρ ≤ (C_lo + C_hi) / A + B * S_mid.indicator (1 : ℝ → ℝ) ρ := by
    have hmem_ae : ∀ᵐ ρ ∂(μ n), ρ ∉ Iio (0 : ℝ) := by
      rw [ae_iff]
      have hset : {a : ℝ | ¬a ∉ Iio (0 : ℝ)} = Iio (0 : ℝ) := by ext a; simp
      rw [hset]
      exact hμ_supp n
    filter_upwards [hmem_ae] with ρ hρ
    exact hpt ρ (not_lt.mp hρ)
  have hS_int : Integrable (fun ρ => B * S_mid.indicator (1 : ℝ → ℝ) ρ) (μ n) :=
    ((integrable_const (1 : ℝ)).indicator (s := S_mid) measurableSet_Ioo).const_mul B
  have hRHS_int : Integrable (fun ρ => (C_lo + C_hi) / A + B * S_mid.indicator (1 : ℝ → ℝ) ρ) (μ n) :=
    (integrable_const _).add hS_int
  have hle_int : ∫ ρ, K n ρ ∂(μ n) ≤
      ∫ ρ, ((C_lo + C_hi) / A + B * S_mid.indicator (1 : ℝ → ℝ) ρ) ∂(μ n) :=
    integral_mono_ae hInt hRHS_int hae
  have hRHS_val :
      ∫ ρ, ((C_lo + C_hi) / A + B * S_mid.indicator (1 : ℝ → ℝ) ρ) ∂(μ n) =
        ((C_lo + C_hi) / A) * (μ n Set.univ).toReal + B * (μ n S_mid).toReal := by
    rw [integral_add (integrable_const _) hS_int,
      integral_const, smul_eq_mul, Measure.real_def, integral_const_mul,
      integral_indicator measurableSet_Ioo]
    simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    ring
  rw [hRHS_val] at hle_int
  have hterm1 : ((C_lo + C_hi) / A) * (μ n Set.univ).toReal ≤ (C_lo + C_hi) * M / A := by
    rw [show (C_lo + C_hi) * M / A = ((C_lo + C_hi) / A) * M by ring]
    exact mul_le_mul_of_nonneg_left (hμ_mass n) (div_nonneg (by linarith) hApos.le)
  have hterm2 : B * (μ n S_mid).toReal ≤ (B + 1) * (μ n S_mid).toReal :=
    mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg
  have hmid_lt := hN n hn
  linarith

#print axioms exists_diagonal_subseq
#print axioms exists_continuity_exponent
#print axioms exists_gap_exponent
#print axioms exists_gap_annulus_tendsto_zero
#print axioms spectral_multiplier_tendsto_zero_of_gap

end Graham.GapSelection
