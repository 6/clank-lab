import Product
import Tail
import Density
import KernelTools
import KPoint
import ThreePoint
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorem (`thm:main` in `MainTheorem.lean`)

Assembles:
- Concrete definitions of:
  - spherical pair density `sphericalDensity` (`ω_n ∝ (1 - t^2)^{(n-3)/2}`),
  - normalized Gegenbauer polynomials `gegenbauerPoly` / `gegenbauerEval` (`P_j^n`),
  - Salmon's Perron envelopes `salmonVFinite`, `salmonVLimit`, vertical rate `salmonq`,
    and vertical maximum `salmonm` (Salmon `arXiv:2610.21263v1`, §§2–3),
  - Bachoc–Vallentin unsymmetrized and symmetrized polynomial blocks `bvY`, `bvS`
    (Bachoc–Vallentin `arXiv:math/0608426v4`, Theorems 3.1–3.2),
  - `BOKernel` and `DLKernel` on independent anchors (`IndepTupleSet`) and all slots.
    The auxiliary local tests admit only slots compatible with the anchor.
- Proved steps:
  - `Tail.laplace_normLogMod_le_salmonVFinite` (subharmonicity of `n⁻¹ log |ĝ|/M` + Perron
    domination, paper.tex lines 126–133),
  - `KernelTools.signed_concentration` (`lem:tail`),
  - `KernelTools.pair_density_existence` (`lem:density`),
  - `F_S_pos_of_salmon` (`0 < F_S s`, paper.tex line 111, proved from `D_n ≥ 1`, Salmon
    Theorem 1.1, continuity of `F_S`, and injectivity from Salmon Theorem 4.8 on `(0, 1)`),
  - `KernelTools.exists_strict_delsarte_poly` and `KernelTools.delsartePolyVal_eq_delsarteVal`
    (using Schur product + PSD of `P_j` + orthogonality, with no nonnegative-linearization axiom),
  - `KPoint` (`bo_product_feasible`, `dl_product_feasible`, `bo_le_dl_primal`,
    `dl_weak_duality`, `dl_dual_le_delsartePoly`),
  - `ThreePoint` (`bv_product_feasible`, `bvInf_bounds`, `bv_weak_duality_ereal`),

into the full statement of Theorem 1 (`thm:main`).
-/

open MeasureTheory Filter Topology Real
open scoped BigOperators Matrix RealInnerProductSpace

namespace KissingSDP

/-! ### Explicit named hypothesis bundles (external classical & literature inputs) -/

/-- Uniform Haar probability measure `μ_n` on `S^{n-1}` whose pair inner-product law is
the concrete spherical pair measure `sphericalPairMeasure (sphericalDensity n)` [S, §2]. -/
def SphericalMeasureSetup (μ : ∀ n, Measure (Sphere n)) : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    IsProbabilityMeasure (μ n) ∧
    ((μ n).prod (μ n)).map (fun p : Sphere n × Sphere n => sphereDot p.1 p.2) =
      sphericalPairMeasure (sphericalDensity n)

/-- Classical properties of the concrete normalized Gegenbauer polynomials `gegenbauerEval n j`
on `S^{n-1}` (`n ≥ 3`): boundedness `|P_j(t)| ≤ 1` on `[-1, 1]`, pairwise orthogonality
`∫ P_j P_k dν = 0` (`j ≠ k`), and positive-semidefinite zonal kernels `P_j(x ⬝ y)`
[S, §2; BV, §2]. Note that `P_0 = 1`, `P_1(t) = t`, `P_j(1) = 1`, polynomiality, and
polynomial span are all proved directly in `KernelTools.lean`. -/
def GegenbauerSetup : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    (∀ j, ∀ t ∈ Set.Icc (-1 : ℝ) 1, |gegenbauerEval n j t| ≤ 1) ∧
    (∀ j k : ℕ, j ≠ k →
      ∫ t, gegenbauerEval n j t * gegenbauerEval n k t ∂(sphericalPairMeasure (sphericalDensity n)) = 0) ∧
    (∀ j,
      IsPSDKernel (fun p : Sphere n × Sphere n => gegenbauerEval n j (sphereDot p.1 p.2)))

/-- Bachoc–Vallentin Theorem 3.1 Gram factorization `Y_k^n(x⬝y, x⬝z, y⬝z) = E(y) E(z)ᵀ`
for the concrete polynomial matrix blocks `bvY` (`ThreePoint.lean`) [BV, Theorem 3.1].
Continuity, symmetry, `S_3`-averaging (`bvS`), and `sort3`-invariance are all proved
directly in `ThreePoint.lean`. -/
def BVBlocksGram : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ d (x : Sphere n) (k : Fin (d + 1)),
    ∃ (r : ℕ) (E_mat : Sphere n → Matrix (Fin (d - k.1 + 1)) (Fin r) ℝ),
      Continuous E_mat ∧
      ∀ y z : Sphere n, bvY n d k (sphereDot x y, sphereDot x z, sphereDot y z) =
        E_mat y * (E_mat z)ᵀ

/-! ### Proved positivity of `F_S(s)` on `(0, 1)` (`paper.tex`, line 111) -/

/-- **Positivity of `F_S(s)` (`paper.tex`, line 111):**
Proved from `D_n(u) ≥ 1`, Salmon Theorem 1.1 (`n⁻¹ log D_n(u) → F_S(u)` on `(0, 1)`),
continuity of `F_S` on `(0, 1)`, and injectivity of `F_S` on `(0, 1)` implied by Salmon
Theorem 4.8 (`inf_{σ > 0} m_{F_S(u)}(σ) / σ = u`). -/
theorem F_S_pos_of_salmon
    (F_S : ℝ → ℝ)
    (μ : ∀ n, Measure (Sphere n))
    (h_measure : SphericalMeasureSetup μ)
    (h_gegenbauer : GegenbauerSetup)
    (hFS_cont : ContinuousOn F_S (Set.Ioo (0 : ℝ) 1))
    (h_salmon_1_1 : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun n : ℕ => Real.log (delsarteVal u (gegenbauerEval n)) / (n : ℝ))
        atTop (𝓝 (F_S u)))
    (h_salmon_4_8 : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      SalmonTheorem4_8 sphericalDensity gegenbauerEval u (F_S u))
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    0 < F_S s := by
  have hμ_prob : ∀ n : ℕ, 3 ≤ n → IsProbabilityMeasure (μ n) := fun n hn => (h_measure n hn).1
  have hlaw : ∀ n : ℕ, 3 ≤ n →
      ((μ n).prod (μ n)).map (fun p : Sphere n × Sphere n => sphereDot p.1 p.2) =
        sphericalPairMeasure (sphericalDensity n) := fun n hn => (h_measure n hn).2
  have hP_bd : ∀ n : ℕ, 3 ≤ n → ∀ j, ∀ t ∈ Set.Icc (-1 : ℝ) 1, |gegenbauerEval n j t| ≤ 1 :=
    fun n hn => (h_gegenbauer n hn).1
  have hP_orth : ∀ n : ℕ, 3 ≤ n → ∀ j k : ℕ, j ≠ k →
      ∫ t, gegenbauerEval n j t * gegenbauerEval n k t ∂(sphericalPairMeasure (sphericalDensity n)) = 0 :=
    fun n hn => (h_gegenbauer n hn).2.1
  have hP_psd : ∀ n : ℕ, 3 ≤ n → ∀ j,
      IsPSDKernel (fun p : Sphere n × Sphere n => gegenbauerEval n j (sphereDot p.1 p.2)) :=
    fun n hn => (h_gegenbauer n hn).2.2
  -- Step 1: For every u ∈ (0, 1) and n ≥ 3, D_n(u) ≥ 1, hence F_S(u) ≥ 0.
  have hFS_nonneg : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ F_S u := by
    intro u hu
    have hge_ev : ∀ᶠ n : ℕ in atTop,
        0 ≤ Real.log (delsarteVal u (gegenbauerEval n)) / (n : ℝ) := by
      filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
      have : IsProbabilityMeasure (μ n) := hμ_prob n hn
      have : IsProbabilityMeasure (sphericalPairMeasure (sphericalDensity n)) :=
        sphericalDensity_isProb hn
      have hP_cont : ∀ j, Continuous (gegenbauerEval n j) := fun j =>
        (gegenbauerPoly n j).continuous
      have hP_int : ∀ j, Integrable (gegenbauerEval n j)
          (sphericalPairMeasure (sphericalDensity n)) := fun j => by
        refine Integrable.of_bound (hP_cont j).aestronglyMeasurable 1 ?_
        filter_upwards [ae_mem_Icc (sphericalDensity n)] with t ht
        simpa [Real.norm_eq_abs] using hP_bd n hn j t ht
      obtain ⟨d₀, c₀, η, hη, hc0, hc_nn, hc_supp, hc_strict⟩ :=
        exists_strict_delsarte_poly hu.1 hu.2 (μ n) (hlaw n hn)
          (measure_Icc_compl_zero (sphericalDensity n))
          (fun a b ha hab hb => sphericalDensity_cap_pos hn ha hab hb)
          hP_cont (gegenbauerEval_zero n) (gegenbauerEval_at_one (by omega))
          hP_int (hP_orth n hn) (gegenbauerPoly_span (by omega)) (hP_psd n hn)
      have hser_ne : { v : ℝ | ∃ a, IsDelsarteSeries u (gegenbauerEval n) a ∧
          v = ∑' j, a j }.Nonempty := by
        refine ⟨∑' j, c₀ j, c₀, ⟨hc0, hc_nn, ?_, fun t ht => ?_⟩, rfl⟩
        · exact summable_of_ne_finset_zero (s := Finset.range (d₀ + 1)) fun j hj =>
            hc_supp j (by simp only [Finset.mem_range, not_lt] at hj; omega)
        · rw [tsum_eq_sum (s := Finset.range (d₀ + 1)) fun j hj => by
            simp only [Finset.mem_range, not_lt] at hj; rw [hc_supp j (by omega), zero_mul]]
          exact (hc_strict t ht).trans (by linarith)
      have hD_ge1 : 1 ≤ delsarteVal u (gegenbauerEval n) := by
        refine le_csInf hser_ne ?_
        rintro _ ⟨a, ⟨ha0, ha_nn, ha_sum, _⟩, rfl⟩
        have h0 : a 0 ≤ ∑' j, a j := ha_sum.le_tsum 0 fun j _ => ha_nn j
        linarith
      exact div_nonneg (Real.log_nonneg hD_ge1) (Nat.cast_nonneg n)
    exact ge_of_tendsto (h_salmon_1_1 u hu) hge_ev
  -- Step 2: Injectivity of F_S on (0, 1) from Salmon Theorem 4.8.
  have hFS_inj : Set.InjOn F_S (Set.Ioo (0 : ℝ) 1) := by
    intro u₁ hu₁ u₂ hu₂ hEq
    have h1 := h_salmon_4_8 u₁ hu₁
    have h2 := h_salmon_4_8 u₂ hu₂
    unfold SalmonTheorem4_8 at h1 h2
    rw [hEq] at h1
    have hEReal : (u₁ : EReal) = (u₂ : EReal) := h1.symm.trans h2
    exact EReal.coe_eq_coe_iff.mp hEReal
  -- Step 3: Continuity + nonnegativity + injectivity on (0, 1) implies F_S s > 0.
  by_contra hle
  push Not at hle
  have hFs0 : F_S s = 0 := le_antisymm hle (hFS_nonneg s hs)
  set u₁ : ℝ := s / 2
  set u₂ : ℝ := (s + 1) / 2
  have hu₁ : u₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [u₁]; linarith [hs.1], by dsimp [u₁]; linarith [hs.2]⟩
  have hu₂ : u₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [u₂]; linarith [hs.1], by dsimp [u₂]; linarith [hs.2]⟩
  have hu₁_lt : u₁ < s := by dsimp [u₁]; linarith [hs.1]
  have hu₂_gt : s < u₂ := by dsimp [u₂]; linarith [hs.2]
  have hFu₁_pos : 0 < F_S u₁ := lt_of_le_of_ne (hFS_nonneg u₁ hu₁)
    (fun h => hu₁_lt.ne (hFS_inj hu₁ hs (h.symm.trans hFs0.symm)))
  have hFu₂_pos : 0 < F_S u₂ := lt_of_le_of_ne (hFS_nonneg u₂ hu₂)
    (fun h => hu₂_gt.ne' (hFS_inj hu₂ hs (h.symm.trans hFs0.symm)))
  set y : ℝ := min (F_S u₁) (F_S u₂) / 2
  have hy_pos : 0 < y := by dsimp [y]; positivity
  have hy_lt1 : y < F_S u₁ := by
    have := min_le_left (F_S u₁) (F_S u₂); dsimp [y]; linarith
  have hy_lt2 : y < F_S u₂ := by
    have := min_le_right (F_S u₁) (F_S u₂); dsimp [y]; linarith
  have hsub1 : Set.Icc u₁ s ⊆ Set.Ioo (0 : ℝ) 1 := fun x hx =>
    ⟨lt_of_lt_of_le hu₁.1 hx.1, lt_of_le_of_lt hx.2 hs.2⟩
  have hsub2 : Set.Icc s u₂ ⊆ Set.Ioo (0 : ℝ) 1 := fun x hx =>
    ⟨lt_of_lt_of_le hs.1 hx.1, lt_of_le_of_lt hx.2 hu₂.2⟩
  have ha_ex : y ∈ F_S '' Set.Icc u₁ s :=
    intermediate_value_Icc' hu₁_lt.le (hFS_cont.mono hsub1) ⟨by linarith [hFs0], hy_lt1.le⟩
  have hb_ex : y ∈ F_S '' Set.Icc s u₂ :=
    intermediate_value_Icc hu₂_gt.le (hFS_cont.mono hsub2) ⟨by linarith [hFs0], hy_lt2.le⟩
  obtain ⟨a, ha_mem, ha_eq⟩ := ha_ex
  obtain ⟨b, hb_mem, hb_eq⟩ := hb_ex
  have ha_ne_s : a ≠ s := fun h => by subst h; linarith [ha_eq, hFs0]
  have ha_lt_s : a < s := lt_of_le_of_ne ha_mem.2 ha_ne_s
  have ha_lt_b : a < b := lt_of_lt_of_le ha_lt_s hb_mem.1
  exact ha_lt_b.ne (hFS_inj (hsub1 ha_mem) (hsub2 hb_mem) (ha_eq.trans hb_eq.symm))

/-- Helper: given a positive sequence `U n` sandwiched between eventually-`exp (n * r)` for every
`0 < r < L` and `D n` with `log (D n) / n → L`, we have `log (U n) / n → L`. -/
private lemma tendsto_log_div_of_sandwich {L : ℝ} (hL : 0 < L)
    (U D : ℕ → ℝ)
    (h_upper : ∀ᶠ n : ℕ in atTop, U n ≤ D n)
    (h_D_tend : Tendsto (fun n : ℕ => Real.log (D n) / (n : ℝ)) atTop (𝓝 L))
    (h_lower : ∀ r : ℝ, 0 < r → r < L → ∀ᶠ n : ℕ in atTop, Real.exp ((n : ℝ) * r) ≤ U n) :
    Tendsto (fun n : ℕ => Real.log (U n) / (n : ℝ)) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hD_ev : ∀ᶠ n : ℕ in atTop, Real.log (D n) / (n : ℝ) < L + ε / 2 :=
    h_D_tend.eventually (gt_mem_nhds (by linarith))
  set r : ℝ := max (L / 2) (L - ε / 2)
  have hr_pos : 0 < r := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hr_lt : r < L := max_lt (by linarith) (by linarith)
  have hr_ge : L - ε / 2 ≤ r := le_max_right _ _
  have hU_ev := h_lower r hr_pos hr_lt
  have hall : ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧ Real.exp ((n : ℝ) * r) ≤ U n ∧ U n ≤ D n ∧
      Real.log (D n) / (n : ℝ) < L + ε / 2 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), hU_ev, h_upper, hD_ev] with n hn1 hlo hup hD
    exact ⟨hn1, hlo, hup, hD⟩
  rw [Filter.eventually_atTop] at hall
  obtain ⟨N, hN⟩ := hall
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hn1, hlo, hup, hD⟩ := hN n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hU_pos : 0 < U n := lt_of_lt_of_le (Real.exp_pos _) hlo
  have hlog_lo : r ≤ Real.log (U n) / (n : ℝ) := by
    have h1 : (n : ℝ) * r ≤ Real.log (U n) := by
      rw [← Real.log_exp ((n : ℝ) * r)]
      exact Real.log_le_log (Real.exp_pos _) hlo
    rw [le_div_iff₀ hn_pos]
    linarith
  have hlog_hi : Real.log (U n) / (n : ℝ) ≤ Real.log (D n) / (n : ℝ) :=
    div_le_div_of_nonneg_right (Real.log_le_log hU_pos hup) hn_pos.le
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Theorem 1 (`thm:main`):** Conditional on Salmon's spherical estimates and rate theorem
(`arXiv:2610.21263v1`) and the classical spherical harmonic / Bachoc–Vallentin inputs, all five
semidefinite relaxation families (with global-slot kernels `BOKernel`, `DLKernel`, and
concrete `gegenbauerEval`, `bvS`) share the Delsarte rate for subexponential k and after
optimizing the three-point degrees. The lower bound holds uniformly up to `k ≤ exp(c n)`
and for every finite degree `d`. -/
theorem main_theorem
    (s : ℝ)
    (F_S : ℝ → ℝ)
    (μ : ∀ n, Measure (Sphere n))
    (hs : 0 < s ∧ s < 1)
    (hFS_cont : ContinuousOn F_S (Set.Ioo (0 : ℝ) 1))
    (h_measure : SphericalMeasureSetup μ)
    (h_gegenbauer : GegenbauerSetup)
    (h_harmonics : SphericalHarmonicsSetup gegenbauerEval μ)
    (h_bv_gram : BVBlocksGram)
    (h_salmon_3_9 : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      SalmonLemma3_9 sphericalDensity gegenbauerEval (F_S u))
    (h_salmon_4_8 : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      SalmonTheorem4_8 sphericalDensity gegenbauerEval u (F_S u))
    (h_salmon_1_1 : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun n : ℕ => Real.log (delsarteVal u (gegenbauerEval n)) / (n : ℝ))
        atTop (𝓝 (F_S u))) :
    -- Part (A): Uniform exponential lower bound for every 0 < r < F_S s
    (∀ r : ℝ, 0 < r → r < F_S s →
      ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        (∀ (k : ℕ) (hk : 2 ≤ k), (k : ℝ) ≤ Real.exp (c * (n : ℝ)) →
          Real.exp ((n : ℝ) * r) ≤ boVal n s k hk ∧
          Real.exp ((n : ℝ) * r) ≤ dlPrimalVal n s k hk ∧
          Real.exp ((n : ℝ) * r) ≤ dlDualVal n s k) ∧
        (Real.exp ((n : ℝ) * r) ≤ bvPrimalInf s (gegenbauerEval n) (bvS n) ∧
         Real.exp ((n : ℝ) * r) ≤ bvDualInf s (gegenbauerEval n) (bvS n)) ∧
        (∀ d : ℕ,
          ((Real.exp ((n : ℝ) * r) : ℝ) : EReal) ≤ bvPrimalValE s d (gegenbauerEval n) (bvS n d) ∧
          ((Real.exp ((n : ℝ) * r) : ℝ) : EReal) ≤ bvDualValE s d (gegenbauerEval n) (bvS n d))) ∧
    -- Part (B): Exact exponential rate F_S(s) for all five programs
    (∀ (k : ℕ → ℕ) (hk : ∀ n, 2 ≤ k n),
      Tendsto (fun n : ℕ => Real.log (k n : ℝ) / (n : ℝ)) atTop (𝓝 0) →
      Tendsto (fun n : ℕ => Real.log (boVal n s (k n) (hk n)) / (n : ℝ)) atTop (𝓝 (F_S s)) ∧
      Tendsto (fun n : ℕ => Real.log (dlPrimalVal n s (k n) (hk n)) / (n : ℝ)) atTop (𝓝 (F_S s)) ∧
      Tendsto (fun n : ℕ => Real.log (dlDualVal n s (k n)) / (n : ℝ)) atTop (𝓝 (F_S s)) ∧
      Tendsto (fun n : ℕ => Real.log (bvPrimalInf s (gegenbauerEval n) (bvS n)) / (n : ℝ)) atTop (𝓝 (F_S s)) ∧
      Tendsto (fun n : ℕ => Real.log (bvDualInf s (gegenbauerEval n) (bvS n)) / (n : ℝ)) atTop (𝓝 (F_S s))) := by
  obtain ⟨hs0, hs1⟩ := hs
  have hs_mem : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs0, hs1⟩
  have hFS_pos : 0 < F_S s :=
    F_S_pos_of_salmon F_S μ h_measure h_gegenbauer hFS_cont h_salmon_1_1 h_salmon_4_8 hs_mem
  have hμ_prob : ∀ n : ℕ, 3 ≤ n → IsProbabilityMeasure (μ n) := fun n hn => (h_measure n hn).1
  have hlaw : ∀ n : ℕ, 3 ≤ n →
      ((μ n).prod (μ n)).map (fun p : Sphere n × Sphere n => sphereDot p.1 p.2) =
        sphericalPairMeasure (sphericalDensity n) := fun n hn => (h_measure n hn).2
  have hP_bd : ∀ n : ℕ, 3 ≤ n → ∀ j, ∀ t ∈ Set.Icc (-1 : ℝ) 1, |gegenbauerEval n j t| ≤ 1 :=
    fun n hn => (h_gegenbauer n hn).1
  have hP_orth : ∀ n : ℕ, 3 ≤ n → ∀ j k : ℕ, j ≠ k →
      ∫ t, gegenbauerEval n j t * gegenbauerEval n k t ∂(sphericalPairMeasure (sphericalDensity n)) = 0 :=
    fun n hn => (h_gegenbauer n hn).2.1
  have hP_psd : ∀ n : ℕ, 3 ≤ n → ∀ j,
      IsPSDKernel (fun p : Sphere n × Sphere n => gegenbauerEval n j (sphereDot p.1 p.2)) :=
    fun n hn => (h_gegenbauer n hn).2.2
  have hν_prob : ∀ n : ℕ, 3 ≤ n → IsProbabilityMeasure (sphericalPairMeasure (sphericalDensity n)) :=
    fun _ hn => sphericalDensity_isProb hn
  have hP0 : ∀ n : ℕ, 3 ≤ n → ∀ t, gegenbauerEval n 0 t = 1 :=
    fun n _ t => gegenbauerEval_zero n t
  have hP_one : ∀ n : ℕ, 3 ≤ n → ∀ j, gegenbauerEval n j 1 = 1 :=
    fun _ hn j => gegenbauerEval_at_one (by omega) j
  have hP_cont : ∀ n : ℕ, 3 ≤ n → ∀ j, Continuous (gegenbauerEval n j) :=
    fun n _ j => (gegenbauerPoly n j).continuous
  have hP_orth0 : ∀ n : ℕ, 3 ≤ n → ∀ j ≥ 1,
      ∫ t, gegenbauerEval n j t ∂(sphericalPairMeasure (sphericalDensity n)) = 0 := fun n hn j hj => by
    have h := hP_orth n hn j 0 (by omega)
    simpa [gegenbauerEval_zero] using h
  have hP_int : ∀ n : ℕ, 3 ≤ n → ∀ j,
      Integrable (gegenbauerEval n j) (sphericalPairMeasure (sphericalDensity n)) := fun n hn j => by
    have : IsProbabilityMeasure (sphericalPairMeasure (sphericalDensity n)) := hν_prob n hn
    refine Integrable.of_bound (hP_cont n hn j).aestronglyMeasurable 1 ?_
    filter_upwards [ae_mem_Icc (sphericalDensity n)] with t ht
    simpa [Real.norm_eq_abs] using hP_bd n hn j t ht
  have h_poly_eq : ∀ n : ℕ, 3 ≤ n →
      { v : ℝ | ∃ d a, IsDelsartePoly s (gegenbauerEval n) d a ∧
        v = ∑ j ∈ Finset.range (d + 1), a j }.Nonempty ∧
      delsartePolyVal s (gegenbauerEval n) = delsarteVal s (gegenbauerEval n) := by
    intro n hn
    have : IsProbabilityMeasure (μ n) := hμ_prob n hn
    have : IsProbabilityMeasure (sphericalPairMeasure (sphericalDensity n)) := hν_prob n hn
    have hsupp : sphericalPairMeasure (sphericalDensity n) (Set.Icc (-1 : ℝ) 1)ᶜ = 0 :=
      ae_iff.mp (ae_mem_Icc (sphericalDensity n))
    obtain ⟨d₀, c₀, η, hη, hc0, hc_nn, hc_supp, hc_strict⟩ :=
      exists_strict_delsarte_poly hs0 hs1 (μ n) (hlaw n hn) hsupp
        (fun a b ha hab hb => sphericalDensity_cap_pos hn ha hab hb)
        (hP_cont n hn) (hP0 n hn) (hP_one n hn) (hP_int n hn) (hP_orth n hn)
        (gegenbauerPoly_span (by omega)) (hP_psd n hn)
    refine ⟨⟨_, d₀, c₀, ⟨hc0, hc_nn, hc_supp, fun t ht => (hc_strict t ht).trans (by linarith)⟩, rfl⟩,
      delsartePolyVal_eq_delsarteVal hs0 hs1 (μ n) (hlaw n hn) hsupp
        (fun a b ha hab hb => sphericalDensity_cap_pos hn ha hab hb)
        (hP_cont n hn) (hP0 n hn) (hP_one n hn) (hP_bd n hn) (hP_int n hn) (hP_orth n hn)
        (gegenbauerPoly_span (by omega)) (hP_psd n hn)⟩
  have h_core : ∀ r : ℝ, 0 < r → r < F_S s →
      ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        (∀ (k : ℕ) (hk : 2 ≤ k), (k : ℝ) ≤ Real.exp (c * (n : ℝ)) →
          Real.exp ((n : ℝ) * r) ≤ boVal n s k hk ∧
          boVal n s k hk ≤ dlPrimalVal n s k hk ∧
          dlPrimalVal n s k hk ≤ dlDualVal n s k ∧
          dlDualVal n s k ≤ delsarteVal s (gegenbauerEval n)) ∧
        (Real.exp ((n : ℝ) * r) ≤ bvPrimalInf s (gegenbauerEval n) (bvS n) ∧
         bvPrimalInf s (gegenbauerEval n) (bvS n) ≤ bvDualInf s (gegenbauerEval n) (bvS n) ∧
         bvDualInf s (gegenbauerEval n) (bvS n) ≤ delsarteVal s (gegenbauerEval n)) ∧
        (∀ d : ℕ,
          ((Real.exp ((n : ℝ) * r) : ℝ) : EReal) ≤ bvPrimalValE s d (gegenbauerEval n) (bvS n d) ∧
          bvPrimalValE s d (gegenbauerEval n) (bvS n d) ≤ bvDualValE s d (gegenbauerEval n) (bvS n d)) := by
    intro r hr_pos hr_lt
    have hcont_at : ContinuousAt F_S s :=
      hFS_cont.continuousAt (isOpen_Ioo.mem_nhds hs_mem)
    have h_nbhd : ∀ᶠ u in 𝓝 s, r < F_S u := hcont_at.eventually (Ioi_mem_nhds hr_lt)
    rw [Metric.eventually_nhds_iff] at h_nbhd
    obtain ⟨δ, hδ_pos, hδ⟩ := h_nbhd
    set u : ℝ := max (s / 2) (s - δ / 2)
    have hu_pos : 0 < u := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hu_lt : u < s := max_lt (by linarith) (by linarith)
    have hu_mem : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu_pos, hu_lt.trans hs1⟩
    have hu_dist : dist u s < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu_lt)]
      have : s - δ / 2 ≤ u := le_max_right _ _
      linarith
    set R : ℝ := F_S u
    have hR_gt : r < R := hδ hu_dist
    have hR_pos : 0 < R := lt_trans hr_pos hR_gt
    obtain ⟨γ, hγ_pos, N_tail, h_tail⟩ := signed_concentration s u R ⟨hu_pos, hu_lt, hs1⟩
      hP_bd (h_salmon_3_9 u hu_mem) (h_salmon_4_8 u hu_mem)
    obtain ⟨N₁, hN₁⟩ := pair_density_existence s R γ ⟨hs0, hs1⟩ hR_pos hγ_pos
      μ hμ_prob hlaw hP_bd h_harmonics N_tail h_tail
    set c : ℝ := min (γ / 2) (R / 2)
    have hc_pos : 0 < c := lt_min (by linarith) (by linarith)
    have h_ev_h : ∀ᶠ n : ℕ in atTop, Real.exp (-(n : ℝ) * R) ≤ 1 / 2 := by
      have h1 : Tendsto (fun n : ℕ => -(n : ℝ) * R) atTop atBot := by
        have : (fun n : ℕ => -(n : ℝ) * R) = fun n : ℕ => (-R) * (n : ℝ) := by ext n; ring
        rw [this]
        exact Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hR_pos) tendsto_natCast_atTop_atTop
      exact (Real.tendsto_exp_atBot.comp h1).eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    have h_ev_Lh : ∀ᶠ n : ℕ in atTop,
        Real.exp ((n : ℝ) * r) * Real.exp (-(n : ℝ) * R) ≤ 1 / 4 := by
      have h1 : Tendsto (fun n : ℕ => (-(R - r)) * (n : ℝ)) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop
      filter_upwards [(Real.tendsto_exp_atBot.comp h1).eventually
        (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with n hn
      rw [← Real.exp_add]
      have heq : (n : ℝ) * r + -(n : ℝ) * R = (-(R - r)) * (n : ℝ) := by ring
      rw [heq]; exact hn
    have h_ev_q : ∀ᶠ n : ℕ in atTop,
        Real.exp (c * (n : ℝ)) * (2 * Real.exp (-γ * (n : ℝ)) + Real.exp (-(n : ℝ) * R)) ≤ 1 / 4 := by
      have h1 : Tendsto (fun n : ℕ => (c - γ) * (n : ℝ)) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by have := min_le_left (γ / 2) (R / 2); linarith)
          tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun n : ℕ => (c - R) * (n : ℝ)) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by have := min_le_right (γ / 2) (R / 2); linarith)
          tendsto_natCast_atTop_atTop
      have hsum : Tendsto (fun n : ℕ =>
          2 * Real.exp ((c - γ) * (n : ℝ)) + Real.exp ((c - R) * (n : ℝ))) atTop (𝓝 0) := by
        simpa using ((Real.tendsto_exp_atBot.comp h1).const_mul 2).add (Real.tendsto_exp_atBot.comp h2)
      filter_upwards [hsum.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with n hn
      have heq : Real.exp (c * (n : ℝ)) * (2 * Real.exp (-γ * (n : ℝ)) + Real.exp (-(n : ℝ) * R)) =
          2 * Real.exp ((c - γ) * (n : ℝ)) + Real.exp ((c - R) * (n : ℝ)) := by
        rw [mul_add, ← mul_assoc, mul_comm (Real.exp (c * (n : ℝ))) 2, mul_assoc,
          ← Real.exp_add, ← Real.exp_add]
        congr 2
        · congr 1; ring
        · ring
      rw [heq]; exact hn
    have h_ev_1 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ Real.exp (c * (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop (0 : ℕ)] with n _
      exact Real.one_le_exp (by positivity)
    have h_ev_all : ∀ᶠ n : ℕ in atTop,
        N₁ ≤ n ∧
        Real.exp (-(n : ℝ) * R) ≤ 1 / 2 ∧
        Real.exp ((n : ℝ) * r) * Real.exp (-(n : ℝ) * R) ≤ 1 / 4 ∧
        Real.exp (c * (n : ℝ)) * (2 * Real.exp (-γ * (n : ℝ)) + Real.exp (-(n : ℝ) * R)) ≤ 1 / 4 ∧
        (1 : ℝ) ≤ Real.exp (c * (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop N₁, h_ev_h, h_ev_Lh, h_ev_q, h_ev_1] with n a1 a2 a3 a4 a5
      exact ⟨a1, a2, a3, a4, a5⟩
    rw [Filter.eventually_atTop] at h_ev_all
    obtain ⟨N, hN⟩ := h_ev_all
    refine ⟨c, hc_pos, N, fun n hn => ?_⟩
    obtain ⟨hn1, hh_half, hLh, hq_bd, h1_le_exp⟩ := hN n hn
    obtain ⟨hn3, b, hb_meas, hb_bd, hb_bounds, hb_gt, hb_int1, hb_orth, hspec⟩ := hN₁ n hn1
    have : IsProbabilityMeasure (μ n) := hμ_prob n hn3
    have : IsProbabilityMeasure (sphericalPairMeasure (sphericalDensity n)) := hν_prob n hn3
    set L : ℝ := Real.exp ((n : ℝ) * r)
    set h : ℝ := Real.exp (-(n : ℝ) * R)
    set ε : ℝ := 2 * Real.exp (-γ * (n : ℝ))
    set C : ℝ := (1 + ε) / (1 - h)
    set ρ : ℝ := h / (1 - h)
    have hL_pos : 0 < L := Real.exp_pos _
    have hh_nn : 0 ≤ h := (Real.exp_pos _).le
    have hε_nn : 0 ≤ ε := by positivity
    have h1mh_pos : 0 < 1 - h := by linarith
    have hC_nn : 0 ≤ C := by positivity
    have hρ_nn : 0 ≤ ρ := by positivity
    have hC_mul : C * (1 - h) ≤ 1 + ε := by
      dsimp only [C]; rw [div_mul_cancel₀ _ h1mh_pos.ne']
    have hρ_mul : ρ * (1 - h) ≤ h := by
      dsimp only [ρ]; rw [div_mul_cancel₀ _ h1mh_pos.ne']
    have hsmall_of : ∀ q : ℕ, (q : ℝ) ≤ Real.exp (c * (n : ℝ)) → L * ρ * C ^ q ≤ 1 := by
      intro q hq_le
      have hq_err : (q : ℝ) * (ε + h) ≤ 1 / 4 :=
        (mul_le_mul_of_nonneg_right hq_le (by positivity)).trans hq_bd
      exact ProductWitness.smallness hC_nn hL_pos.le hρ_nn hε_nn hh_nn hh_half hC_mul hρ_mul hLh hq_err
    obtain ⟨h_poly_ne, h_poly_val⟩ := h_poly_eq n hn3
    refine ⟨?_, ?_, ?_⟩
    · intro k hk hk_le
      have hsmall_k : ∀ q : Fin (k - 1), L * ρ * C ^ q.1 ≤ 1 := fun q =>
        hsmall_of q.1 ((Nat.cast_le.mpr (by omega : q.1 ≤ k)).trans hk_le)
      have hbo_feas := bo_product_feasible hk (μ n) (hlaw n hn3) hL_pos.le hρ_nn hC_nn hsmall_k
        hb_meas hb_bounds hb_gt hb_bd hspec
      obtain ⟨Λ_dl, hΛ_dl, hΛ_dl_val⟩ := dl_product_feasible hk (μ n) (hlaw n hn3) hL_pos hρ_nn hC_nn
        hsmall_k hb_meas hb_bounds hb_gt hb_int1 hb_bd hspec
      have ⟨_, d₀, a₀, ha₀, _⟩ := h_poly_ne
      have hdl_dual_ne : { v : ℝ | ∃ c' H, DLDualFeasible n s k c' H ∧ v = 1 + c' }.Nonempty := by
        obtain ⟨c', H', hfeas', _⟩ := dl_dual_feasible_of_delsartePoly hk
          (hP_cont n hn3) (hP0 n hn3) (hP_one n hn3) (hP_psd n hn3) ha₀
        exact ⟨_, c', H', hfeas', rfl⟩
      have hdl_dual_bdd : BddBelow { v : ℝ | ∃ c' H, DLDualFeasible n s k c' H ∧ v = 1 + c' } := by
        refine ⟨1 + L, ?_⟩
        rintro _ ⟨c', H', hdual', rfl⟩
        have hpw := dl_pairwise_duality hk hΛ_dl hdual'
        linarith
      have hdl_primal_bdd : BddAbove { v : ℝ | ∃ Λ, DLPrimalFeasible n s k hk Λ ∧
          v = 1 + 2 * (Λ ⟨2, by omega⟩ Set.univ).toReal } := by
        obtain ⟨v_d, c', H', hdual', rfl⟩ := hdl_dual_ne
        exact ⟨1 + c', fun _ ⟨Λ, hΛ, hv⟩ => hv ▸ dl_pairwise_duality hk hΛ hdual'⟩
      have hbo_ne : { v : ℝ | ∃ Λ, BOFeasible n s k Λ ∧ v = (Λ ⟨1, by omega⟩ Set.univ).toReal }.Nonempty :=
        ⟨_, _, hbo_feas, rfl⟩
      have hdl_primal_ne : { v : ℝ | ∃ Λ, DLPrimalFeasible n s k hk Λ ∧
          v = 1 + 2 * (Λ ⟨2, by omega⟩ Set.univ).toReal }.Nonempty :=
        ⟨_, Λ_dl, hΛ_dl, rfl⟩
      have hbo_bdd : BddAbove { v : ℝ | ∃ Λ, BOFeasible n s k Λ ∧ v = (Λ ⟨1, by omega⟩ Set.univ).toReal } := by
        refine ⟨dlPrimalVal n s k hk, ?_⟩
        rintro _ ⟨Λ, hΛ, rfl⟩
        exact bo_single_le_dl_primal hk hΛ hdl_primal_bdd ⟨Λ_dl, hΛ_dl⟩
      have h1 : L ≤ boVal n s k hk :=
        boVal_ge_of_product hk (μ n) (hlaw n hn3) hL_pos.le hρ_nn hC_nn hsmall_k
          hb_meas hb_bounds hb_gt hb_bd hspec hbo_bdd
      have h2 : boVal n s k hk ≤ dlPrimalVal n s k hk :=
        bo_le_dl_primal hk hbo_ne hdl_primal_bdd ⟨Λ_dl, hΛ_dl⟩
      have h3 : dlPrimalVal n s k hk ≤ dlDualVal n s k :=
        dl_weak_duality hk hdl_primal_ne hdl_dual_ne
      have h4 : dlDualVal n s k ≤ delsarteVal s (gegenbauerEval n) := by
        rw [← h_poly_val]
        exact dl_dual_le_delsartePoly hk (hP_cont n hn3) (hP0 n hn3) (hP_one n hn3)
          (hP_psd n hn3) hdl_dual_bdd h_poly_ne
      exact ⟨h1, h2, h3, h4⟩
    · have hsmall0 : L * ρ ≤ 1 := by simpa using hsmall_of 0 (by simp [(Real.exp_pos _).le])
      have hsmall1 : L * ρ * C ≤ 1 := by simpa using hsmall_of 1 (by simpa using h1_le_exp)
      have hsupp : sphericalPairMeasure (sphericalDensity n) (Set.Icc (-1 : ℝ) 1)ᶜ = 0 :=
        ae_iff.mp (ae_mem_Icc (sphericalDensity n))
      have h_bv_all : ∀ d : ℕ, ∃ x0 xD, BVPrimalFeasible s d (gegenbauerEval n) (bvS n d) x0 xD ∧
          1 + (1 / 3 : ℝ) * (x0.sum fun _ c => c) = 1 + L := fun d =>
        bv_product_feasible (by linarith) (μ n) (hlaw n hn3) hsupp hL_pos.le hρ_nn hC_nn
          hsmall0 hsmall1 hb_meas hb_bounds hb_gt hb_int1 hb_bd hspec (gegenbauerEval n)
          (hP_cont n hn3) hb_orth d (bvS n d) (bvY n d) (continuous_bvS n d) (continuous_bvY n d)
          (bvS_eq_avg n d) (bvS_sort3 n d) (h_bv_gram n hn3 d)
      obtain ⟨hbv1, hbv2, hbv3⟩ :=
        bvInf_bounds (hP0 n hn3) (bvS_isHermitian n) h_bv_all h_poly_ne
      rw [h_poly_val] at hbv3
      exact ⟨by linarith, hbv2, hbv3⟩
    · intro d
      have hsmall0 : L * ρ ≤ 1 := by simpa using hsmall_of 0 (by simp [(Real.exp_pos _).le])
      have hsmall1 : L * ρ * C ≤ 1 := by simpa using hsmall_of 1 (by simpa using h1_le_exp)
      have hsupp : sphericalPairMeasure (sphericalDensity n) (Set.Icc (-1 : ℝ) 1)ᶜ = 0 :=
        ae_iff.mp (ae_mem_Icc (sphericalDensity n))
      obtain ⟨x0, xD, hp, hval⟩ := bv_product_feasible (by linarith) (μ n) (hlaw n hn3) hsupp
        hL_pos.le hρ_nn hC_nn hsmall0 hsmall1 hb_meas hb_bounds hb_gt hb_int1 hb_bd hspec
        (gegenbauerEval n) (hP_cont n hn3) hb_orth d (bvS n d) (bvY n d)
        (continuous_bvS n d) (continuous_bvY n d) (bvS_eq_avg n d) (bvS_sort3 n d)
        (h_bv_gram n hn3 d)
      have h1 : ((L : ℝ) : EReal) ≤ bvPrimalValE s d (gegenbauerEval n) (bvS n d) :=
        (EReal.coe_le_coe_iff.mpr (by linarith : L ≤ 1 + L)).trans
          (le_sSup ⟨x0, xD, hp, congrArg ((↑) : ℝ → EReal) hval.symm⟩)
      exact ⟨h1, bv_weak_duality_ereal (bvS_isHermitian n d)⟩
  refine ⟨fun r hr0 hrl => ?_, fun k hk hk_subexp => ?_⟩
  · obtain ⟨c, hc, N, hN⟩ := h_core r hr0 hrl
    refine ⟨c, hc, N, fun n hn => ?_⟩
    obtain ⟨hk_all, hbv_inf, hbv_deg⟩ := hN n hn
    refine ⟨fun k hk hk_le => ?_, ⟨hbv_inf.1, hbv_inf.1.trans hbv_inf.2.1⟩, fun d => ?_⟩
    · obtain ⟨h1, h2, h3, _⟩ := hk_all k hk hk_le
      exact ⟨h1, h1.trans h2, (h1.trans h2).trans h3⟩
    · exact ⟨(hbv_deg d).1, (hbv_deg d).1.trans (hbv_deg d).2⟩
  · have h_k_le : ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop, (k n : ℝ) ≤ Real.exp (c * (n : ℝ)) := by
      intro c hc
      have h1 := hk_subexp.eventually (gt_mem_nhds hc)
      filter_upwards [eventually_ge_atTop (1 : ℕ), h1] with n hn1 hlog
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr (by have := hk n; omega)
      have h2 : Real.log (k n : ℝ) ≤ c * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hlog |>.le
      calc (k n : ℝ) = Real.exp (Real.log (k n : ℝ)) := (Real.exp_log hk_pos).symm
        _ ≤ Real.exp (c * (n : ℝ)) := Real.exp_le_exp.mpr h2
    obtain ⟨c₀, hc₀, N₀, hN₀⟩ := h_core (F_S s / 2) (by linarith) (by linarith)
    have h_up_all : ∀ᶠ n : ℕ in atTop,
        boVal n s (k n) (hk n) ≤ delsarteVal s (gegenbauerEval n) ∧
        dlPrimalVal n s (k n) (hk n) ≤ delsarteVal s (gegenbauerEval n) ∧
        dlDualVal n s (k n) ≤ delsarteVal s (gegenbauerEval n) ∧
        bvPrimalInf s (gegenbauerEval n) (bvS n) ≤ delsarteVal s (gegenbauerEval n) ∧
        bvDualInf s (gegenbauerEval n) (bvS n) ≤ delsarteVal s (gegenbauerEval n) := by
      filter_upwards [eventually_ge_atTop N₀, h_k_le c₀ hc₀] with n hn hkle
      obtain ⟨hk_all, hbv_inf, _⟩ := hN₀ n hn
      obtain ⟨_, h2, h3, h4⟩ := hk_all (k n) (hk n) hkle
      exact ⟨(h2.trans h3).trans h4, h3.trans h4, h4, hbv_inf.2.1.trans hbv_inf.2.2, hbv_inf.2.2⟩
    have h_salmon_s := h_salmon_1_1 s hs_mem
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine tendsto_log_div_of_sandwich hFS_pos _ _ (h_up_all.mono fun _ h => h.1) h_salmon_s
        (fun r hr0 hrl => ?_)
      obtain ⟨c, hc, N, hN⟩ := h_core r hr0 hrl
      filter_upwards [eventually_ge_atTop N, h_k_le c hc] with n hn hkle
      exact ((hN n hn).1 (k n) (hk n) hkle).1
    · refine tendsto_log_div_of_sandwich hFS_pos _ _ (h_up_all.mono fun _ h => h.2.1) h_salmon_s
        (fun r hr0 hrl => ?_)
      obtain ⟨c, hc, N, hN⟩ := h_core r hr0 hrl
      filter_upwards [eventually_ge_atTop N, h_k_le c hc] with n hn hkle
      have h := (hN n hn).1 (k n) (hk n) hkle
      exact h.1.trans h.2.1
    · refine tendsto_log_div_of_sandwich hFS_pos _ _ (h_up_all.mono fun _ h => h.2.2.1) h_salmon_s
        (fun r hr0 hrl => ?_)
      obtain ⟨c, hc, N, hN⟩ := h_core r hr0 hrl
      filter_upwards [eventually_ge_atTop N, h_k_le c hc] with n hn hkle
      have h := (hN n hn).1 (k n) (hk n) hkle
      exact (h.1.trans h.2.1).trans h.2.2.1
    · refine tendsto_log_div_of_sandwich hFS_pos _ _ (h_up_all.mono fun _ h => h.2.2.2.1) h_salmon_s
        (fun r hr0 hrl => ?_)
      obtain ⟨_, _, N, hN⟩ := h_core r hr0 hrl
      filter_upwards [eventually_ge_atTop N] with n hn
      exact (hN n hn).2.1.1
    · refine tendsto_log_div_of_sandwich hFS_pos _ _ (h_up_all.mono fun _ h => h.2.2.2.2) h_salmon_s
        (fun r hr0 hrl => ?_)
      obtain ⟨_, _, N, hN⟩ := h_core r hr0 hrl
      filter_upwards [eventually_ge_atTop N] with n hn
      exact (hN n hn).2.1.1.trans (hN n hn).2.1.2.1

end KissingSDP
