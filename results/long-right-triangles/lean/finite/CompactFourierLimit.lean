import ArcOverlap
import CompactDual
import GapSelection
import TriangleMotion
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Data.Finsupp.Encodable

/-!
# Compact Fourier Limit for Part I, Eq. (2)

This module formalizes Part I, Eq. (2):
1. `volume_domainD`: exact area `3 / 100` of the hexagonal domain
   `D = {(u, v) ∈ (-1/10, 1/10)² : v - u ∈ (-1/10, 1/10)}`.
2. `eq2_tendsto_arcL`: given `ChristIliopoulouThm1_5` and measurable `[0, 1]`-valued
   sequences `a_n, b_n, c_n` converging weakly on `[-1/10, 1/10]` to constants `a, b, c`,
   the limit `L` of the `ν`-averages of `arcL (a_n u) (b_n v) (c_n (v - u))` satisfies
   `arcL a b c ≤ L`.
3. `eq2_tendsto_smoothArcL`: the same lower bound for the smooth mollification `smoothArcL ε`
   (`ε ∈ [0, 1]`), deduced from `eq2_tendsto_arcL` via Fatou's lemma and Fubini.
-/

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped ComplexConjugate ENNReal Interval Classical

namespace Graham.CompactFourierLimit

open Graham.ArcOverlap
open Graham.Pontryagin
open Graham.GapSelection
open Graham.TriangleMotion

/-! ### 1. Domain `intervalI`, `domainD`, `nuAvg`, and `volume_domainD` -/

/-- The open interval `I = (-1/10, 1/10)`. -/
def intervalI : Set ℝ := Set.Ioo (-(1 : ℝ) / 10) (1 / 10)

/-- The hexagonal domain `D = {(u, v) : u ∈ I, v ∈ I, v - u ∈ I}`. -/
def domainD : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ intervalI ∧ p.2 ∈ intervalI ∧ p.2 - p.1 ∈ intervalI}

/-- Normalized average over `domainD` (total area `3 / 100`). -/
noncomputable def nuAvg (F : ℝ × ℝ → ℝ) : ℝ :=
  (100 / 3 : ℝ) * ∫ p in domainD, F p

lemma measurableSet_intervalI : MeasurableSet intervalI := measurableSet_Ioo

lemma measurableSet_domainD : MeasurableSet domainD := by
  have h1 : MeasurableSet {p : ℝ × ℝ | p.1 ∈ intervalI} :=
    measurableSet_intervalI.preimage measurable_fst
  have h2 : MeasurableSet {p : ℝ × ℝ | p.2 ∈ intervalI} :=
    measurableSet_intervalI.preimage measurable_snd
  have h3 : MeasurableSet {p : ℝ × ℝ | p.2 - p.1 ∈ intervalI} :=
    measurableSet_intervalI.preimage (measurable_snd.sub measurable_fst)
  exact h1.inter (h2.inter h3)

lemma volume_domainD_lt_top : volume domainD < ⊤ := by
  have hsub : domainD ⊆ intervalI ×ˢ intervalI := fun p hp => ⟨hp.1, hp.2.1⟩
  refine lt_of_le_of_lt (measure_mono hsub) ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, intervalI, Real.volume_Ioo]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- The area of `domainD` is `3 / 100`. -/
theorem volume_domainD : MeasureTheory.volume.real domainD = 3 / 100 := by
  have hind : volume.real domainD = ∫ p : ℝ × ℝ, domainD.indicator (fun _ => (1 : ℝ)) p := by
    rw [integral_indicator measurableSet_domainD, setIntegral_const, smul_eq_mul, mul_one]
  rw [hind, Measure.volume_eq_prod]
  have hint_prod : Integrable (domainD.indicator (fun _ : ℝ × ℝ => (1 : ℝ))) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (integrableOn_const (hs := volume_domainD_lt_top.ne)).integrable_indicator
      measurableSet_domainD
  rw [MeasureTheory.integral_prod _ hint_prod]
  have hinner : ∀ x : ℝ,
      (∫ y : ℝ, domainD.indicator (fun _ => (1 : ℝ)) (x, y)) =
        intervalI.indicator (fun u => (1 : ℝ) / 5 - |u|) x := by
    intro x
    by_cases hx : x ∈ intervalI
    · rw [Set.indicator_of_mem hx]
      have hset : (fun y : ℝ => domainD.indicator (fun _ => (1 : ℝ)) (x, y)) =
          (Ioo (max (-(1 : ℝ) / 10) (x - 1 / 10)) (min (1 / 10) (x + 1 / 10))).indicator
            (fun _ => (1 : ℝ)) := by
        ext y
        by_cases hmem : (x, y) ∈ domainD
        · have hy : y ∈ Ioo (max (-(1 : ℝ) / 10) (x - 1 / 10)) (min (1 / 10) (x + 1 / 10)) :=
            ⟨max_lt hmem.2.1.1 (by linarith [hmem.2.2.1]),
              lt_min hmem.2.1.2 (by linarith [hmem.2.2.2])⟩
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hy]
        · have hy : y ∉ Ioo (max (-(1 : ℝ) / 10) (x - 1 / 10)) (min (1 / 10) (x + 1 / 10)) := by
            intro hy'
            apply hmem
            refine ⟨hx, ⟨(le_max_left _ _).trans_lt hy'.1, hy'.2.trans_le (min_le_left _ _)⟩, ?_⟩
            have hlo : x - 1 / 10 < y := (le_max_right _ _).trans_lt hy'.1
            have hhi : y < x + 1 / 10 := hy'.2.trans_le (min_le_right _ _)
            exact ⟨by dsimp; linarith, by dsimp; linarith⟩
          rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hy]
      rw [hset, integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real_def, Real.volume_Ioo]
      have hlen : min ((1 : ℝ) / 10) (x + 1 / 10) - max (-(1 : ℝ) / 10) (x - 1 / 10) =
          1 / 5 - |x| := by
        rcases le_total 0 x with h0 | h0
        · rw [abs_of_nonneg h0, min_eq_left (by linarith), max_eq_right (by linarith)]; ring
        · rw [abs_of_nonpos h0, min_eq_right (by linarith), max_eq_left (by linarith)]; ring
      rw [hlen, ENNReal.toReal_ofReal]
      have hxabs : |x| ≤ 1 / 10 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      linarith
    · rw [Set.indicator_of_notMem hx]
      have hzero : (fun y : ℝ => domainD.indicator (fun _ => (1 : ℝ)) (x, y)) = fun _ => 0 := by
        ext y
        exact Set.indicator_of_notMem (fun h => hx h.1) _
      rw [hzero, integral_zero]
  simp_rw [hinner]
  rw [integral_indicator measurableSet_intervalI, intervalI, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-(1 : ℝ) / 10) ≤ 1 / 10)]
  have hcont : Continuous (fun u : ℝ => (1 : ℝ) / 5 - |u|) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-(1 : ℝ) / 10) 0) (hcont.intervalIntegrable 0 (1 / 10))]
  have hleft : ∫ u in (-(1 : ℝ) / 10)..0, ((1 : ℝ) / 5 - |u|) =
      ∫ u in (0 : ℝ)..(1 / 10), ((1 : ℝ) / 5 - u) := by
    have hcomp := intervalIntegral.integral_comp_neg (f := fun u : ℝ => (1 : ℝ) / 5 - |u|)
      (a := -(1 : ℝ) / 10) (b := 0)
    simp only [neg_zero, neg_div, neg_neg, abs_neg] at hcomp
    rw [show (-(1 : ℝ) / 10) = -((1 : ℝ) / 10) by ring, hcomp]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 10)] at hu
    simp [abs_of_nonneg hu.1]
  have hright : ∫ u in (0 : ℝ)..(1 / 10), ((1 : ℝ) / 5 - |u|) =
      ∫ u in (0 : ℝ)..(1 / 10), ((1 : ℝ) / 5 - u) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 10)] at hu
    simp [abs_of_nonneg hu.1]
  rw [hleft, hright]
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) (1 / 10),
      HasDerivAt (fun x : ℝ => x / 5 - x ^ 2 / 2) ((1 : ℝ) / 5 - u) u := fun u _ => by
    have h1 : HasDerivAt (fun x : ℝ => x / 5) ((1 : ℝ) / 5) u := by
      simpa using (hasDerivAt_id u).div_const (5 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) u u := by
      have hd := (hasDerivAt_pow 2 u).div_const (2 : ℝ)
      exact hd.congr_deriv (by ring)
    exact h1.sub h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun u : ℝ => (1 : ℝ) / 5 - u).intervalIntegrable _ _)]
  norm_num

/-! ### 2. General Character-Basis Fourier Framework on Compact Abelian Groups -/

/-- A countable group of continuous characters on a compact Hausdorff abelian topological group
`X` separating points and nontrivial at every nonzero index. -/
structure CharSystem (X : Type*) [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    (ι : Type*) [AddCommGroup ι] [Countable ι] where
  ch : ι → C(X, ℂ)
  ch_zero : ch 0 = 1
  ch_add : ∀ i j x, ch (i + j) x = ch i x * ch j x
  ch_neg : ∀ i x, ch (-i) x = conj (ch i x)
  ch_map_add : ∀ i x y, ch i (x + y) = ch i x * ch i y
  separates : ∀ x y : X, (∀ i : ι, ch i x = ch i y) → x = y
  nontrivial : ∀ i : ι, i ≠ 0 → ∃ x : X, ch i x ≠ 1

namespace CharSystem

section PureChar

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [CompactSpace X] [T2Space X] [SecondCountableTopology X]
  {ι : Type*} [AddCommGroup ι] [Countable ι]

lemma ch_norm_eq_one (S : CharSystem X ι) (i : ι) (x : X) : ‖S.ch i x‖ = 1 := by
  have h1 : S.ch i x * conj (S.ch i x) = 1 := by
    rw [← S.ch_neg, ← S.ch_add, add_neg_cancel, S.ch_zero]; rfl
  have hsq : ‖S.ch i x‖ ^ 2 = 1 := by
    have := congrArg Complex.re h1
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at this
    exact this
  have hnn : 0 ≤ ‖S.ch i x‖ := norm_nonneg _
  nlinarith

lemma ch_map_zero (S : CharSystem X ι) (i : ι) : S.ch i 0 = 1 := by
  have h := S.ch_map_add i 0 0
  rw [add_zero] at h
  have hne : S.ch i 0 ≠ 0 := by
    intro h0
    have := S.ch_norm_eq_one i 0
    rw [h0, norm_zero] at this
    norm_num at this
  exact mul_left_cancel₀ hne (by simpa using h.symm)

lemma ch_map_sub (S : CharSystem X ι) (i : ι) (x y : X) :
    S.ch i (x - y) = S.ch i x * conj (S.ch i y) := by
  have h1 : S.ch i (x - y) * S.ch i y = S.ch i x := by
    rw [← S.ch_map_add, sub_add_cancel]
  have h2 : S.ch i y * conj (S.ch i y) = 1 := by
    rw [← S.ch_neg, ← S.ch_add, add_neg_cancel, S.ch_zero]; rfl
  calc S.ch i (x - y) = S.ch i (x - y) * (S.ch i y * conj (S.ch i y)) := by rw [h2, mul_one]
    _ = (S.ch i (x - y) * S.ch i y) * conj (S.ch i y) := by ring
    _ = S.ch i x * conj (S.ch i y) := by rw [h1]

/-- The star subalgebra of `C(X, ℂ)` generated by `S.ch`. -/
def starSubalgebra (S : CharSystem X ι) : StarSubalgebra ℂ C(X, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (Set.range S.ch)
  star_mem' := by
    change Algebra.adjoin ℂ (Set.range S.ch) ≤ star (Algebra.adjoin ℂ (Set.range S.ch))
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    refine Algebra.subset_adjoin ⟨-i, ?_⟩
    ext x
    simp [S.ch_neg]

lemma starSubalgebra_toSubmodule (S : CharSystem X ι) :
    S.starSubalgebra.toSubalgebra.toSubmodule = Submodule.span ℂ (Set.range S.ch) := by
  apply Algebra.adjoin_eq_span_of_subset
  intro f hf
  refine Submodule.subset_span ?_
  refine Submonoid.closure_induction (fun _ h => h) ⟨0, S.ch_zero⟩ ?_ hf
  rintro _ _ _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  exact ⟨i + j, by ext x; exact S.ch_add i j x⟩

lemma span_closure_eq_top (S : CharSystem X ι) :
    (Submodule.span ℂ (Set.range S.ch)).topologicalClosure = ⊤ := by
  have hsep : S.starSubalgebra.SeparatesPoints := by
    intro x y hxy
    by_contra h
    apply hxy
    refine S.separates x y fun i => ?_
    by_contra hne
    exact h ⟨_, ⟨S.ch i, Algebra.subset_adjoin ⟨i, rfl⟩, rfl⟩, hne⟩
  have htop : S.starSubalgebra.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ hsep
  rw [← S.starSubalgebra_toSubmodule]
  exact congrArg (Subalgebra.toSubmodule ∘ StarSubalgebra.toSubalgebra) htop

end PureChar

section MeasureChar

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [CompactSpace X] [T2Space X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  {ι : Type*} [AddCommGroup ι] [Countable ι]

lemma integral_ch (S : CharSystem X ι) (μ : Measure X)
    [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] (i : ι) :
    ∫ x, S.ch i x ∂μ = by classical exact if i = 0 then 1 else 0 := by
  classical
  split_ifs with hi
  · subst hi; simp [S.ch_zero]
  · obtain ⟨x₀, hx₀⟩ := S.nontrivial i hi
    have hshift : ∫ x, S.ch i (x₀ + x) ∂μ = ∫ x, S.ch i x ∂μ :=
      MeasureTheory.integral_add_left_eq_self (fun x => S.ch i x) x₀
    have hmul : ∫ x, S.ch i (x₀ + x) ∂μ = S.ch i x₀ * ∫ x, S.ch i x ∂μ := by
      simp_rw [S.ch_map_add, integral_const_mul]
    have hEq : (S.ch i x₀ - 1) * ∫ x, S.ch i x ∂μ = 0 := by
      rw [sub_mul, one_mul, ← hmul, hshift, sub_self]
    exact (mul_eq_zero.mp hEq).resolve_left (sub_ne_zero.mpr hx₀)

/-- Characters as elements of `Lp ℂ 2 μ`. -/
def chLp (S : CharSystem X ι) (μ : Measure X) [IsFiniteMeasure μ] (i : ι) : Lp ℂ 2 μ :=
  ContinuousMap.toLp (E := ℂ) 2 μ ℂ (S.ch i)

lemma orthonormal_chLp (S : CharSystem X ι) (μ : Measure X)
    [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] :
    Orthonormal ℂ (S.chLp μ) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [chLp, chLp, ContinuousMap.inner_toLp]
  have hfun : (fun x : X => S.ch j x * conj (S.ch i x)) = fun x => S.ch (j - i) x := by
    ext x
    rw [sub_eq_add_neg, S.ch_add, S.ch_neg]
  change ∫ x, S.ch j x * conj (S.ch i x) ∂μ = if i = j then 1 else 0
  rw [hfun, S.integral_ch μ]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : j - i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
    simp [hij, hne]

lemma span_chLp_closure_eq_top (S : CharSystem X ι) (μ : Measure X)
    [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] :
    (Submodule.span ℂ (Set.range (S.chLp μ))).topologicalClosure = ⊤ := by
  have : μ.Regular := Measure.instRegularOfIsAddHaarMeasureOfCompactSpace μ
  have hdense := ContinuousMap.toLp_denseRange (α := X) ℂ μ ℂ (p := 2) (by norm_num)
  have h := hdense.topologicalClosure_map_submodule S.span_closure_eq_top
  have hcomp : (fun a : C(X, ℂ) => ContinuousMap.toLp (E := ℂ) 2 μ ℂ a) ∘ S.ch = S.chLp μ := rfl
  simpa only [Submodule.map_span, ContinuousLinearMap.coe_coe, ← Set.range_comp, hcomp] using h

/-- Hilbert basis of `L²(X, μ)` given by `S.ch`. -/
def basis (S : CharSystem X ι) (μ : Measure X)
    [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] :
    HilbertBasis ι ℂ (Lp ℂ 2 μ) :=
  HilbertBasis.mk (S.orthonormal_chLp μ) (S.span_chLp_closure_eq_top μ).ge

@[simp] lemma coe_basis (S : CharSystem X ι) (μ : Measure X)
    [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] :
    ⇑(S.basis μ) = S.chLp μ :=
  HilbertBasis.coe_mk _ _

/-- Fourier coefficient of `f : X → ℂ` at index `i : ι`. -/
def coeff (S : CharSystem X ι) (μ : Measure X) (f : X → ℂ) (i : ι) : ℂ :=
  ∫ x, conj (S.ch i x) * f x ∂μ

lemma basis_repr (S : CharSystem X ι) (μ : Measure X)
    [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] (f : Lp ℂ 2 μ) (i : ι) :
    (S.basis μ).repr f i = S.coeff μ f i := by
  rw [HilbertBasis.repr_apply_apply, coe_basis, MeasureTheory.L2.inner_def]
  unfold coeff chLp
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ) μ (S.ch i)] with x hx
  rw [hx, RCLike.inner_apply, mul_comm]

lemma hasSum_prod_coeff (S : CharSystem X ι) (μ : Measure X)
    [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] (f g : Lp ℂ 2 μ) :
    HasSum (fun i => conj (S.coeff μ f i) * S.coeff μ g i) (∫ x, conj (f x) * g x ∂μ) := by
  have h := (S.basis μ).hasSum_inner_mul_inner f g
  have hinner : inner ℂ f g = ∫ x, conj (f x) * g x ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change inner ℂ (f x) (g x) = conj (f x) * g x
    rw [RCLike.inner_apply, mul_comm]
  rw [hinner] at h
  refine h.congr_fun fun i => ?_
  rw [← S.basis_repr μ f i, ← S.basis_repr μ g i,
    HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, inner_conj_symm, mul_comm]

lemma hasSum_sq_coeff (S : CharSystem X ι) (μ : Measure X)
    [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] (f : Lp ℂ 2 μ) :
    HasSum (fun i => ‖S.coeff μ f i‖ ^ 2) (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  have h := RCLike.hasSum_re ℂ (S.hasSum_prod_coeff μ f f)
  have h1 : (fun i => RCLike.re (conj (S.coeff μ f i) * S.coeff μ f i)) =
      fun i => ‖S.coeff μ f i‖ ^ 2 := by
    ext i
    rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, RCLike.re_to_complex, Complex.ofReal_re]
  have h2 : RCLike.re (∫ x, conj (f x) * f x ∂μ) = ∫ x, ‖f x‖ ^ 2 ∂μ := by
    have hint : Integrable (fun x => conj (f x) * f x) μ := by
      simpa only [RCLike.inner_apply, mul_comm] using L2.integrable_inner (𝕜 := ℂ) f f
    show Complex.reCLM (∫ x, conj (f x) * f x ∂μ) = ∫ x, ‖f x‖ ^ 2 ∂μ
    rw [← Complex.reCLM.integral_comp_comm hint]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change (conj (f x) * f x).re = ‖f x‖ ^ 2
    rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  rwa [h1, h2] at h

/-- Helper to convert a bounded measurable function `f : X → ℂ` to `Lp ℂ 2 μ`. -/
def toLp2 (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℂ} (hf : Measurable f)
    {C : ℝ} (hbd : ∀ x, ‖f x‖ ≤ C) : Lp ℂ 2 μ :=
  (MemLp.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hbd)).toLp f

omit [BorelSpace X] in
lemma coeff_toLp2 (S : CharSystem X ι) (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℂ} (hf : Measurable f) {C : ℝ} (hbd : ∀ x, ‖f x‖ ≤ C) (i : ι) :
    S.coeff μ (toLp2 μ hf hbd) i = S.coeff μ f i := by
  unfold coeff toLp2
  refine integral_congr_ae ?_
  filter_upwards [(MemLp.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hbd)).coeFn_toLp]
    with x hx
  rw [hx]

/-- Fourier uniqueness on `X`: if two `L²` functions have identical Fourier coefficients,
they are equal almost everywhere. -/
lemma ae_eq_of_coeff_eq (S : CharSystem X ι) (μ : Measure X)
    [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f g : Lp ℂ 2 μ}
    (h : ∀ i : ι, S.coeff μ f i = S.coeff μ g i) :
    (f : X → ℂ) =ᵐ[μ] (g : X → ℂ) := by
  have hrepr : (S.basis μ).repr f = (S.basis μ).repr g := by
    ext i
    rw [S.basis_repr, S.basis_repr, h i]
  have hfg : f = g := (S.basis μ).repr.injective hrepr
  rw [hfg]

/-- Fourier coefficient of convolution `(f * g)(x) = ∫ y, f(x - y) * g(y) dμ`. -/
lemma coeff_conv (S : CharSystem X ι) (μ : Measure X)
    [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    {f g : X → ℂ} (hf : Measurable f) (hg : Measurable g)
    {Cf Cg : ℝ} (hCf : ∀ x, ‖f x‖ ≤ Cf) (hCg : ∀ x, ‖g x‖ ≤ Cg) (i : ι) :
    S.coeff μ (fun x => ∫ y, f (x - y) * g y ∂μ) i = S.coeff μ f i * S.coeff μ g i := by
  unfold coeff
  have hCf0 : 0 ≤ Cf := (norm_nonneg (f 0)).trans (hCf 0)
  have hjoint : Integrable (fun p : X × X => conj (S.ch i p.1) * (f (p.1 - p.2) * g p.2))
      (μ.prod μ) := by
    have hmeas : Measurable (fun p : X × X => conj (S.ch i p.1) * (f (p.1 - p.2) * g p.2)) :=
      (Complex.continuous_conj.measurable.comp ((S.ch i).continuous.measurable.comp measurable_fst)).mul
        ((hf.comp (measurable_fst.sub measurable_snd)).mul (hg.comp measurable_snd))
    refine ⟨hmeas.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := Cf * Cg)
      (Eventually.of_forall fun p => ?_)⟩
    rw [norm_mul, RCLike.norm_conj, S.ch_norm_eq_one, one_mul, norm_mul]
    exact mul_le_mul (hCf _) (hCg _) (norm_nonneg _) hCf0
  have hpull : (fun x : X => conj (S.ch i x) * ∫ y, f (x - y) * g y ∂μ) =
      fun x : X => ∫ y, conj (S.ch i x) * (f (x - y) * g y) ∂μ := by
    ext x; rw [integral_const_mul]
  rw [hpull, MeasureTheory.integral_integral_swap hjoint]
  have hinner : ∀ y : X,
      (∫ x, conj (S.ch i x) * (f (x - y) * g y) ∂μ) =
        (∫ u, conj (S.ch i u) * f u ∂μ) * (conj (S.ch i y) * g y) := by
    intro y
    have hrew : (fun x : X => conj (S.ch i x) * (f (x - y) * g y)) =
        fun x : X => (conj (S.ch i (x - y)) * f (x - y)) * (conj (S.ch i y) * g y) := by
      ext x
      have hx : S.ch i x = S.ch i (x - y) * S.ch i y := by
        rw [← S.ch_map_add, sub_add_cancel]
      rw [hx, map_mul]
      ring
    rw [hrew, integral_mul_const]
    congr 1
    exact MeasureTheory.integral_sub_right_eq_self (fun u => conj (S.ch i u) * f u) y
  simp_rw [hinner, integral_const_mul]

/-- Fourier Parseval representation of `triplePairing X μ f g h` for real `[0, 1]`-valued
measurable functions `f, g, h`. -/
lemma hasSum_triplePairing (S : CharSystem X ι) (μ : Measure X)
    [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    {f g h : X → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hf01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1)
    (hh01 : ∀ x, h x ∈ Icc (0 : ℝ) 1) :
    HasSum
      (fun i : ι =>
        S.coeff μ (fun x => (f x : ℂ)) i * S.coeff μ (fun x => (g x : ℂ)) i *
          conj (S.coeff μ (fun x => (h x : ℂ)) i))
      ((triplePairing X μ f g h : ℝ) : ℂ) := by
  let fC : X → ℂ := fun x => (f x : ℂ)
  let gC : X → ℂ := fun x => (g x : ℂ)
  let hC : X → ℂ := fun x => (h x : ℂ)
  have hfC_m : Measurable fC := Complex.continuous_ofReal.measurable.comp hf
  have hgC_m : Measurable gC := Complex.continuous_ofReal.measurable.comp hg
  have hhC_m : Measurable hC := Complex.continuous_ofReal.measurable.comp hh
  have hfC_bd : ∀ x, ‖fC x‖ ≤ 1 := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf01 x).1]; exact (hf01 x).2
  have hgC_bd : ∀ x, ‖gC x‖ ≤ 1 := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hg01 x).1]; exact (hg01 x).2
  have hhC_bd : ∀ x, ‖hC x‖ ≤ 1 := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hh01 x).1]; exact (hh01 x).2
  let conv : X → ℂ := fun x => ∫ y, fC (x - y) * gC y ∂μ
  have hconv_m : Measurable conv :=
    (StronglyMeasurable.integral_prod_right'
      (f := fun p : X × X => fC (p.1 - p.2) * gC p.2)
      (((hfC_m.comp (measurable_fst.sub measurable_snd)).mul
        (hgC_m.comp measurable_snd)).stronglyMeasurable)).measurable
  have hmul1 : ∀ x y : X, ‖fC (x - y) * gC y‖ ≤ 1 := fun x y => by
    rw [norm_mul]
    calc ‖fC (x - y)‖ * ‖gC y‖ ≤ 1 * 1 :=
          mul_le_mul (hfC_bd _) (hgC_bd _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hconv_bd : ∀ x, ‖conv x‖ ≤ 1 := fun x => by
    calc ‖∫ y, fC (x - y) * gC y ∂μ‖
        ≤ ∫ y, ‖fC (x - y) * gC y‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : X, (1 : ℝ) ∂μ := by
          refine integral_mono ?_ (integrable_const 1) (hmul1 x)
          exact ⟨((hfC_m.comp (measurable_const.sub measurable_id)).mul hgC_m).norm.aestronglyMeasurable,
            HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun y => by
              rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
              exact hmul1 x y)⟩
      _ = 1 := by simp
  let hLp : Lp ℂ 2 μ := toLp2 μ hhC_m hhC_bd
  let cLp : Lp ℂ 2 μ := toLp2 μ hconv_m hconv_bd
  have hparseval := S.hasSum_prod_coeff μ hLp cLp
  have hint_eq : ∫ x, conj (hLp x) * cLp x ∂μ = ((triplePairing X μ f g h : ℝ) : ℂ) := by
    have hae1 : (hLp : X → ℂ) =ᵐ[μ] hC :=
      (MemLp.of_bound hhC_m.aestronglyMeasurable 1 (Eventually.of_forall hhC_bd)).coeFn_toLp
    have hae2 : (cLp : X → ℂ) =ᵐ[μ] conv :=
      (MemLp.of_bound hconv_m.aestronglyMeasurable 1 (Eventually.of_forall hconv_bd)).coeFn_toLp
    calc ∫ x, conj (hLp x) * cLp x ∂μ
        = ∫ x, conj (hC x) * conv x ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [hae1, hae2] with x hx1 hx2
          rw [hx1, hx2]
      _ = ∫ x, (((∫ y, f (x - y) * g y ∂μ) * h x : ℝ) : ℂ) ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          have hinner : conv x = ((∫ y, f (x - y) * g y ∂μ : ℝ) : ℂ) := by
            dsimp only [conv, fC, gC]
            simp_rw [← Complex.ofReal_mul]
            exact integral_ofReal
          dsimp only
          rw [hinner]
          simp only [hC, Complex.conj_ofReal, Complex.ofReal_mul]
          ring
      _ = ((triplePairing X μ f g h : ℝ) : ℂ) := integral_ofReal
  rw [hint_eq] at hparseval
  refine hparseval.congr_fun fun i => ?_
  rw [S.coeff_toLp2 μ hhC_m hhC_bd i, S.coeff_toLp2 μ hconv_m hconv_bd i,
    S.coeff_conv μ hfC_m hgC_m hfC_bd hgC_bd i]
  ring

/-- If `h : X → ℝ` is in `L²(X, μ)` and `∫ f * h ≥ 0` for every nonnegative `f : C(X, ℝ)`,
then `h ≥ 0` almost everywhere. -/
lemma ae_nonneg_of_continuous_integral_nonneg (μ : Measure X)
    [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    {h : X → ℝ} (hh : MemLp h 2 μ)
    (hpos : ∀ f : C(X, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ ∫ x, f x * h x ∂μ) :
    ∀ᵐ x ∂μ, 0 ≤ h x := by
  have : μ.Regular := Measure.instRegularOfIsAddHaarMeasureOfCompactSpace μ
  let u : X → ℝ := fun x => max 0 (-h x)
  have hu_meas : AEStronglyMeasurable u μ :=
    (continuous_const.max continuous_neg).comp_aestronglyMeasurable hh.aestronglyMeasurable
  have hu_mem : MemLp u 2 μ := by
    refine hh.mono hu_meas (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le (abs_nonneg _) (neg_le_abs _)
  let uLp : Lp ℝ 2 μ := hu_mem.toLp u
  let hLp : Lp ℝ 2 μ := hh.toLp h
  have hdense := ContinuousMap.toLp_denseRange (α := X) ℝ μ ℝ (p := 2) (by norm_num)
  have hmem_cl : uLp ∈ closure (Set.range (ContinuousMap.toLp (E := ℝ) 2 μ ℝ)) :=
    hdense uLp
  rw [Metric.mem_closure_iff] at hmem_cl
  have hex : ∀ n : ℕ, ∃ φ : C(X, ℝ), dist uLp (φ.toLp 2 μ ℝ) < 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨_, ⟨φ, rfl⟩, hlt⟩ := hmem_cl (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨φ, hlt⟩
  choose φ hφ using hex
  let f : ℕ → C(X, ℝ) := fun n => ⟨fun x => max 0 (φ n x), continuous_const.max (φ n).continuous⟩
  have hf_nonneg : ∀ n x, 0 ≤ f n x := fun n x => le_max_left _ _
  have hf_tendsto : Tendsto (fun n => (f n).toLp 2 μ ℝ) atTop (𝓝 uLp) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn => ?_⟩
    have hdist_le : dist ((f n).toLp 2 μ ℝ) uLp ≤ dist ((φ n).toLp 2 μ ℝ) uLp := by
      rw [dist_eq_norm, dist_eq_norm, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
      refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
      filter_upwards [ContinuousMap.coeFn_toLp (E := ℝ) (p := 2) (𝕜 := ℝ) μ (f n),
        ContinuousMap.coeFn_toLp (E := ℝ) (p := 2) (𝕜 := ℝ) μ (φ n),
        hu_mem.coeFn_toLp, Lp.coeFn_sub ((f n).toLp 2 μ ℝ) uLp,
        Lp.coeFn_sub ((φ n).toLp 2 μ ℝ) uLp] with x hfx hφx hux hsub1 hsub2
      change ‖((f n).toLp 2 μ ℝ - uLp : Lp ℝ 2 μ) x‖ ≤ ‖((φ n).toLp 2 μ ℝ - uLp : Lp ℝ 2 μ) x‖
      rw [hsub1, hsub2, Pi.sub_apply, Pi.sub_apply, hfx, hφx, hux]
      change ‖max 0 (φ n x) - max 0 (-h x)‖ ≤ ‖φ n x - max 0 (-h x)‖
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      have hux0 : 0 ≤ max 0 (-h x) := le_max_left _ _
      rcases le_total 0 (φ n x) with h0 | h0
      · rw [max_eq_right h0]
      · rw [max_eq_left h0, zero_sub, abs_neg, abs_of_nonneg hux0,
          abs_of_nonpos (by linarith)]
        linarith
    have hlt1 : dist ((φ n).toLp 2 μ ℝ) uLp < 1 / ((n : ℝ) + 1) := by
      rw [dist_comm]; exact hφ n
    have hlt2 : 1 / ((n : ℝ) + 1) < ε := by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hpos]
      have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h1 : 1 < ε * (N : ℝ) := by
        have := (div_lt_iff₀ hε).mp hN
        linarith
      nlinarith
    linarith
  have hlim_inner : Tendsto (fun n => inner ℝ ((f n).toLp 2 μ ℝ) hLp) atTop (𝓝 (inner ℝ uLp hLp)) :=
    (Continuous.inner continuous_id continuous_const).continuousAt.tendsto.comp hf_tendsto
  have hinner_fn : ∀ n, inner ℝ ((f n).toLp 2 μ ℝ) hLp = ∫ x, f n x * h x ∂μ := fun n => by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (E := ℝ) (p := 2) (𝕜 := ℝ) μ (f n),
      hh.coeFn_toLp] with x hfx hhx
    rw [hfx, hhx, RCLike.inner_apply, conj_trivial, mul_comm]
  have hinner_u : inner ℝ uLp hLp = -∫ x, u x ^ 2 ∂μ := by
    rw [MeasureTheory.L2.inner_def, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hu_mem.coeFn_toLp, hh.coeFn_toLp] with x hux hhx
    rw [hux, hhx, RCLike.inner_apply, conj_trivial]
    change h x * max 0 (-h x) = -(max 0 (-h x) ^ 2)
    rcases le_total 0 (-h x) with h0 | h0
    · rw [max_eq_right h0]; ring
    · rw [max_eq_left h0]; ring
  have hnonneg_lim : 0 ≤ inner ℝ uLp hLp :=
    ge_of_tendsto' hlim_inner fun n => by rw [hinner_fn n]; exact hpos (f n) (hf_nonneg n)
  rw [hinner_u] at hnonneg_lim
  have hu2_int : Integrable (fun x => u x ^ 2) μ := by
    have h1 := hu_mem.integrable_norm_rpow (by norm_num) (by norm_num)
    refine h1.congr (Eventually.of_forall fun x => ?_)
    have h2 : ENNReal.toReal 2 = (2 : ℝ) := by norm_num
    change ‖u x‖ ^ ENNReal.toReal 2 = u x ^ 2
    rw [h2, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hu2_zero : ∫ x, u x ^ 2 ∂μ = 0 :=
    le_antisymm (by linarith) (integral_nonneg fun x => sq_nonneg _)
  have hu2_ae : (fun x => u x ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (u x)) hu2_int).mp hu2_zero
  filter_upwards [hu2_ae] with x hx
  have hux0 : u x = 0 := sq_eq_zero_iff.mp hx
  have hle0 : -h x ≤ 0 := by
    have := le_max_right (0 : ℝ) (-h x)
    linarith [show max 0 (-h x) = 0 from hux0]
  linarith

end MeasureChar

end CharSystem

/-! ### 3. Three Character Systems: `T × T`, `CompactDual Γ`, `CompactDual Γ × T` -/

abbrev Circle1 : Type := AddCircle (1 : ℝ)

instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

/-- Normalized Haar probability measure on `AddCircle (1 : ℝ)`. -/
def μT : Measure Circle1 := @AddCircle.haarAddCircle 1 ⟨one_pos⟩

instance : μT.IsAddHaarMeasure := by unfold μT; infer_instance
instance : IsProbabilityMeasure μT := by unfold μT; infer_instance

/-- Normalized Haar probability measure on `AddCircle 1 × AddCircle 1`. -/
def μT2 : Measure (Circle1 × Circle1) := μT.prod μT

instance : μT2.IsAddHaarMeasure := by unfold μT2; infer_instance
instance : IsProbabilityMeasure μT2 := by unfold μT2; infer_instance

lemma fourier_one_half_ne_one : fourier (1 : ℤ) (((1 / 2 : ℝ) : Circle1)) ≠ 1 := by
  rw [fourier_coe_apply]
  have harg : 2 * ↑π * Complex.I * ↑(1 : ℤ) * ↑(1 / 2 : ℝ) / ↑(1 : ℝ) = ↑π * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_pi_mul_I]
  norm_num

lemma fourier_one_add (x y : Circle1) :
    fourier (1 : ℤ) (x + y) = fourier (1 : ℤ) x * fourier (1 : ℤ) y := by
  simp only [fourier_apply, one_zsmul, AddCircle.toCircle_add, Circle.coe_mul]

lemma fourier_one_neg (x : Circle1) :
    fourier (1 : ℤ) (-x) = conj (fourier (1 : ℤ) x) := by
  rw [← fourier_neg, fourier_apply, fourier_apply]
  simp

lemma fourier_one_injective : Function.Injective (fourier (1 : ℤ) : Circle1 → ℂ) := by
  intro x y h
  rw [fourier_one, fourier_one] at h
  exact AddCircle.injective_toCircle one_ne_zero (Subtype.ext h)

/-- Character system on `Circle1 × Circle1` indexed by `ℤ × ℤ`. -/
def charT2 : CharSystem (Circle1 × Circle1) (ℤ × ℤ) where
  ch p := {
    toFun := fun z => fourier p.1 z.1 * fourier p.2 z.2
    continuous_toFun := ((fourier p.1).continuous.comp continuous_fst).mul
      ((fourier p.2).continuous.comp continuous_snd)
  }
  ch_zero := by ext z; simp
  ch_add p q z := by
    simp only [Prod.fst_add, Prod.snd_add, fourier_add, ContinuousMap.coe_mk]
    ring
  ch_neg p z := by
    simp only [Prod.fst_neg, Prod.snd_neg, fourier_neg, ContinuousMap.coe_mk, map_mul]
  ch_map_add p z w := by
    simp only [Prod.fst_add, Prod.snd_add, ContinuousMap.coe_mk, fourier_apply, smul_add,
      AddCircle.toCircle_add, Circle.coe_mul]
    ring
  separates z w h := by
    have h1 := h (1, 0)
    have h2 := h (0, 1)
    simp only [ContinuousMap.coe_mk, fourier_zero, mul_one, one_mul] at h1 h2
    exact Prod.ext (fourier_one_injective h1) (fourier_one_injective h2)
  nontrivial p hp := by
    by_cases hk : p.1 ≠ 0
    · refine ⟨(((1 / (2 * (p.1 : ℝ)) : ℝ) : Circle1), 0), ?_⟩
      simp only [ContinuousMap.coe_mk, fourier_eval_zero, mul_one, fourier_coe_apply]
      have hkC : (p.1 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
      have harg : 2 * ↑π * Complex.I * ↑p.1 * ↑(1 / (2 * (p.1 : ℝ))) / ↑(1 : ℝ) =
          ↑π * Complex.I := by
        push_cast
        rw [div_one, one_div, mul_inv,
          show 2 * (π : ℂ) * Complex.I * (p.1 : ℂ) * ((2 : ℂ)⁻¹ * (p.1 : ℂ)⁻¹) =
            (π : ℂ) * Complex.I * (2 * (2 : ℂ)⁻¹) * ((p.1 : ℂ) * (p.1 : ℂ)⁻¹) by ring,
          mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), mul_inv_cancel₀ hkC, mul_one, mul_one]
      rw [harg, Complex.exp_pi_mul_I]
      norm_num
    · push Not at hk
      have hl : p.2 ≠ 0 := by intro hl; exact hp (Prod.ext hk hl)
      refine ⟨(0, ((1 / (2 * (p.2 : ℝ)) : ℝ) : Circle1)), ?_⟩
      simp only [ContinuousMap.coe_mk, fourier_eval_zero, one_mul, fourier_coe_apply]
      have hlC : (p.2 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hl
      have harg : 2 * ↑π * Complex.I * ↑p.2 * ↑(1 / (2 * (p.2 : ℝ))) / ↑(1 : ℝ) =
          ↑π * Complex.I := by
        push_cast
        rw [div_one, one_div, mul_inv,
          show 2 * (π : ℂ) * Complex.I * (p.2 : ℂ) * ((2 : ℂ)⁻¹ * (p.2 : ℂ)⁻¹) =
            (π : ℂ) * Complex.I * (2 * (2 : ℂ)⁻¹) * ((p.2 : ℂ) * (p.2 : ℂ)⁻¹) by ring,
          mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), mul_inv_cancel₀ hlC, mul_one, mul_one]
      rw [harg, Complex.exp_pi_mul_I]
      norm_num

/-- `CompactDual Γ` is second-countable whenever `Γ` is countable. -/
instance secondCountable_compactDual (Γ : AddSubgroup EventualInt) [Countable Γ] :
    SecondCountableTopology (CompactDual Γ) := by
  have : SecondCountableTopology (Γ → Circle1) := inferInstance
  exact (Topology.IsEmbedding.subtypeVal :
    Topology.IsEmbedding (Subtype.val : CompactDual Γ → (Γ → Circle1))).secondCountableTopology

instance measurableAdd_compactDual (Γ : AddSubgroup EventualInt) [Countable Γ] :
    MeasurableAdd (CompactDual Γ) :=
  ⟨fun _ => (continuous_const_add _).measurable, fun _ => (continuous_add_const _).measurable⟩

instance measurableAdd_dualKernel (Γ : AddSubgroup EventualInt) (h1 : constOne ∈ Γ) [Countable Γ] :
    MeasurableAdd (DualKernel Γ h1) :=
  ⟨fun _ => (continuous_const_add _).measurable, fun _ => (continuous_add_const _).measurable⟩

/-- Every subgroup `Γ ≤ EventualInt` is torsion-free. -/
instance isTorsionFree_subgroup_eventualInt (Γ : AddSubgroup EventualInt) :
    Module.IsTorsionFree ℤ Γ :=
  Function.Injective.moduleIsTorsionFree (Subtype.val : Γ → EventualInt)
    Subtype.val_injective (fun _ _ => rfl)

/-- Character system on `CompactDual Γ` indexed by `Γ` (for countable `Γ ≤ EventualInt`). -/
def charDual (Γ : AddSubgroup EventualInt) [Countable Γ] :
    CharSystem (CompactDual Γ) Γ where
  ch g := {
    toFun := fun ξ => fourier (1 : ℤ) (ξ.1 g)
    continuous_toFun :=
      (fourier (1 : ℤ)).continuous.comp ((continuous_apply g).comp continuous_subtype_val)
  }
  ch_zero := by
    ext ξ
    change fourier (1 : ℤ) (ξ.toAddMonoidHom 0) = 1
    rw [map_zero, fourier_eval_zero]
  ch_add g₁ g₂ ξ := by
    change fourier (1 : ℤ) (ξ.toAddMonoidHom (g₁ + g₂)) =
      fourier (1 : ℤ) (ξ.toAddMonoidHom g₁) * fourier (1 : ℤ) (ξ.toAddMonoidHom g₂)
    rw [map_add, fourier_one_add]
  ch_neg g ξ := by
    change fourier (1 : ℤ) (ξ.toAddMonoidHom (-g)) = conj (fourier (1 : ℤ) (ξ.toAddMonoidHom g))
    rw [map_neg, fourier_one_neg]
  ch_map_add g ξ η := by
    change fourier (1 : ℤ) (ξ.1 g + η.1 g) = fourier (1 : ℤ) (ξ.1 g) * fourier (1 : ℤ) (η.1 g)
    exact fourier_one_add _ _
  separates ξ η h := by
    apply Subtype.ext
    ext g
    exact fourier_one_injective (h g)
  nontrivial g hg := by
    have hinf : ∀ k : ℤ, k • g = 0 → k = 0 := fun k hk =>
      (smul_eq_zero.mp hk).resolve_right hg
    obtain ⟨ξ, hξ⟩ := dual_eval_surjective hinf ((1 / 2 : ℝ) : Circle1)
    refine ⟨ξ, ?_⟩
    change fourier (1 : ℤ) (ξ.1 g) ≠ 1
    have hξ' : ξ.1 g = ((1 / 2 : ℝ) : Circle1) := hξ
    rw [hξ']
    exact fourier_one_half_ne_one

/-- Character system on `CompactDual Γ × Circle1` indexed by `Γ × ℤ`. -/
def charDualProd (Γ : AddSubgroup EventualInt) [Countable Γ] :
    CharSystem (CompactDual Γ × Circle1) (Γ × ℤ) where
  ch p := {
    toFun := fun x => fourier (1 : ℤ) (x.1.1 p.1) * fourier p.2 x.2
    continuous_toFun :=
      (((charDual Γ).ch p.1).continuous.comp continuous_fst).mul
        ((fourier p.2).continuous.comp continuous_snd)
  }
  ch_zero := by
    ext x
    change fourier (1 : ℤ) (x.1.toAddMonoidHom 0) * fourier 0 x.2 = 1
    rw [map_zero, fourier_eval_zero, fourier_zero, one_mul]
  ch_add p q x := by
    change fourier (1 : ℤ) (x.1.toAddMonoidHom (p.1 + q.1)) * fourier (p.2 + q.2) x.2 =
      (fourier (1 : ℤ) (x.1.toAddMonoidHom p.1) * fourier p.2 x.2) *
      (fourier (1 : ℤ) (x.1.toAddMonoidHom q.1) * fourier q.2 x.2)
    rw [map_add, fourier_one_add, fourier_add]
    ring
  ch_neg p x := by
    change fourier (1 : ℤ) (x.1.toAddMonoidHom (-p.1)) * fourier (-p.2) x.2 =
      conj (fourier (1 : ℤ) (x.1.toAddMonoidHom p.1) * fourier p.2 x.2)
    rw [map_neg, fourier_one_neg, fourier_neg, map_mul]
  ch_map_add p x y := by
    change fourier (1 : ℤ) (x.1.1 p.1 + y.1.1 p.1) * fourier p.2 (x.2 + y.2) =
      (fourier (1 : ℤ) (x.1.1 p.1) * fourier p.2 x.2) *
      (fourier (1 : ℤ) (y.1.1 p.1) * fourier p.2 y.2)
    rw [fourier_one_add]
    have h2 : fourier p.2 (x.2 + y.2) = fourier p.2 x.2 * fourier p.2 y.2 := by
      simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]
    rw [h2]; ring
  separates x y h := by
    ext
    · have hx : x.1 = y.1 := (charDual Γ).separates x.1 y.1 fun g => by
        have hg := h (g, 0)
        change fourier (1 : ℤ) (x.1.1 g) * fourier 0 x.2 =
          fourier (1 : ℤ) (y.1.1 g) * fourier 0 y.2 at hg
        rw [fourier_zero, fourier_zero, mul_one, mul_one] at hg
        exact hg
      exact congrFun (congrArg Subtype.val hx) _
    · have ht := h (0, 1)
      change fourier (1 : ℤ) (x.1.toAddMonoidHom 0) * fourier 1 x.2 =
        fourier (1 : ℤ) (y.1.toAddMonoidHom 0) * fourier 1 y.2 at ht
      simp only [map_zero, fourier_eval_zero, one_mul] at ht
      exact fourier_one_injective ht
  nontrivial p hp := by
    by_cases hg : p.1 ≠ 0
    · obtain ⟨ξ, hξ⟩ := (charDual Γ).nontrivial p.1 hg
      refine ⟨(ξ, 0), ?_⟩
      change fourier (1 : ℤ) (ξ.1 p.1) * fourier p.2 0 ≠ 1
      rw [fourier_eval_zero, mul_one]
      exact hξ
    · push Not at hg
      have hl : p.2 ≠ 0 := fun hl => hp (Prod.ext hg hl)
      obtain ⟨z, hz⟩ := charT2.nontrivial (0, p.2) (fun h => hl (congrArg Prod.snd h))
      refine ⟨(0, z.2), ?_⟩
      change fourier (1 : ℤ) ((0 : CompactDual Γ).1 p.1) * fourier p.2 z.2 ≠ 1
      rw [hg]
      have h0 : fourier (1 : ℤ) ((0 : CompactDual Γ).toAddMonoidHom 0) = 1 := by
        rw [map_zero, fourier_eval_zero]
      change fourier (1 : ℤ) ((0 : CompactDual Γ).toAddMonoidHom 0) * fourier p.2 z.2 ≠ 1
      rw [h0, one_mul]
      simpa [charT2, fourier_zero] using hz

/-! ### 4. Lifting `a_n, b_n, c_n` to `Circle1 × Circle1`, Triple Pairing, and Vertical Fourier Bounds -/

/-- Canonical representative of `u : Circle1 = AddCircle 1` in `(-1/2, 1/2]`. -/
def liftU (u : Circle1) : ℝ :=
  (AddCircle.equivIoc (1 : ℝ) (-(1 : ℝ) / 2) u).1

lemma liftU_mem (u : Circle1) : liftU u ∈ Ioc (-(1 : ℝ) / 2) (1 / 2) := by
  have h := (AddCircle.equivIoc (1 : ℝ) (-(1 : ℝ) / 2) u).2
  unfold liftU
  exact ⟨h.1, by linarith [h.2]⟩

lemma measurable_liftU : Measurable liftU :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (1 : ℝ) (-(1 : ℝ) / 2)).measurable

lemma liftU_coe {x : ℝ} (hx : x ∈ Ioc (-(1 : ℝ) / 2) (1 / 2)) : liftU (x : Circle1) = x := by
  have hx' : x ∈ Ioc (-(1 : ℝ) / 2) (-(1 : ℝ) / 2 + 1) := ⟨hx.1, by linarith [hx.2]⟩
  change (AddCircle.equivIoc (1 : ℝ) (-(1 : ℝ) / 2)
    ((AddCircle.equivIoc (1 : ℝ) (-(1 : ℝ) / 2)).symm ⟨x, hx'⟩)).1 = x
  rw [(AddCircle.equivIoc (1 : ℝ) (-(1 : ℝ) / 2)).apply_symm_apply]

lemma coe_liftU (u : Circle1) : (liftU u : Circle1) = u := by
  exact (AddCircle.equivIoc (1 : ℝ) (-(1 : ℝ) / 2)).symm_apply_apply u

/-- Complement of `centeredArc (1 - b)`: agrees with the arc of length `b` centered at `1/2`
modulo endpoints, and satisfies `(antiCenteredArc b).indicator 1 = 1 - (centeredArc (1 - b)).indicator 1`
everywhere. -/
def antiCenteredArc (b : ℝ) : Set Circle1 := (centeredArc (1 - b))ᶜ

/-- Exact membership characterization of `centeredArc L` via `liftU` for every `L ∈ [0, 1]`. -/
lemma mem_centeredArc_iff_abs_liftU {L : ℝ} (hL : L ∈ Icc (0 : ℝ) 1) (v : Circle1) :
    v ∈ centeredArc L ↔ |liftU v| < L / 2 := by
  have hv := liftU_mem v
  constructor
  · rintro ⟨s, hs, hEq⟩
    have hEq' : (s : Circle1) = (liftU v : Circle1) := hEq.trans (coe_liftU v).symm
    obtain ⟨k, hk⟩ := QuotientAddGroup.eq.mp hEq'
    simp only [zsmul_eq_mul, mul_one] at hk
    have hk_lt : |(k : ℝ)| < 1 := by
      rw [hk, abs_lt]
      -- `-s + liftU v ∈ (-1/2 - 1/2, 1/2 + 1/2) = (-1, 1)` since `|s| < L/2 ≤ 1/2` and `liftU v ∈ (-1/2, 1/2]`.
      exact ⟨by linarith [hs.2, hv.1, hL.2], by linarith [hs.1, hv.2, hL.2]⟩
    have hk0 : k = 0 := by
      have h1 := abs_lt.mp hk_lt
      have h2 : (-1 : ℤ) < k := by exact_mod_cast h1.1
      have h3 : k < (1 : ℤ) := by exact_mod_cast h1.2
      omega
    have hst : liftU v = s := by
      rw [hk0, Int.cast_zero] at hk; linarith
    rw [hst, abs_lt]
    exact ⟨by linarith [hs.1], hs.2⟩
  · intro habs
    have hmem : liftU v ∈ Ioo (-L / 2) (L / 2) := by
      have h := abs_lt.mp habs
      exact ⟨by linarith [h.1], h.2⟩
    exact ⟨liftU v, hmem, coe_liftU v⟩

lemma measurableSet_centeredArc {L : ℝ} (hL : L ∈ Icc (0 : ℝ) 1) :
    MeasurableSet (centeredArc L) := by
  have hEq : centeredArc L = {v : Circle1 | |liftU v| < L / 2} := by
    ext v; exact mem_centeredArc_iff_abs_liftU hL v
  rw [hEq]
  exact measurableSet_lt (continuous_abs.measurable.comp measurable_liftU) measurable_const

lemma measurableSet_antiCenteredArc {L : ℝ} (hL : L ∈ Icc (0 : ℝ) 1) :
    MeasurableSet (antiCenteredArc L) :=
  (measurableSet_centeredArc ⟨by linarith [hL.2], by linarith [hL.1]⟩).compl

lemma integral_muT_eq_Ioc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Circle1 → E) :
    ∫ v, f v ∂μT = ∫ t in Ioc (-(1 : ℝ) / 2) (1 / 2), f (t : Circle1) := by
  unfold μT
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul,
    ← AddCircle.integral_preimage (T := (1 : ℝ)) (t := -(1 : ℝ) / 2),
    show -(1 : ℝ) / 2 + 1 = 1 / 2 by ring]

lemma integral_centeredArc_real {L : ℝ} (hL : L ∈ Icc (0 : ℝ) 1) :
    ∫ v, (centeredArc L).indicator (1 : Circle1 → ℝ) v ∂μT = L := by
  rw [integral_muT_eq_Ioc]
  have hfun : EqOn (fun t : ℝ => (centeredArc L).indicator (1 : Circle1 → ℝ) (t : Circle1))
      ((Ioo (-L / 2) (L / 2)).indicator (fun _ => (1 : ℝ))) (Ioc (-(1 : ℝ) / 2) (1 / 2)) := by
    intro t ht
    dsimp only
    by_cases hmem : t ∈ Ioo (-L / 2) (L / 2)
    · have h1 : (t : Circle1) ∈ centeredArc L :=
        (mem_centeredArc_iff_abs_liftU hL (t : Circle1)).mpr (by
          rw [liftU_coe ht, abs_lt]; exact ⟨by linarith [hmem.1], hmem.2⟩)
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem hmem]; rfl
    · have h1 : (t : Circle1) ∉ centeredArc L := by
        intro hmem'
        have habs := (mem_centeredArc_iff_abs_liftU hL (t : Circle1)).mp hmem'
        rw [liftU_coe ht, abs_lt] at habs
        exact hmem ⟨by linarith [habs.1], habs.2⟩
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem hmem]
  rw [setIntegral_congr_fun measurableSet_Ioc hfun, setIntegral_indicator measurableSet_Ioo]
  have hsub : Ioo (-L / 2) (L / 2) ⊆ Ioc (-(1 : ℝ) / 2) (1 / 2) := fun t ht =>
    ⟨by linarith [ht.1, hL.2], by linarith [ht.2, hL.2]⟩
  rw [inter_eq_right.mpr hsub, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
    Real.volume_Ioo, show L / 2 - -L / 2 = L by ring, ENNReal.toReal_ofReal hL.1]

/-- Vertical triple pairing of `centeredArc a`, `centeredArc c`, and `antiCenteredArc b`
equals `arcL a b c` for all `a, b, c ∈ [0, 1]`. -/
lemma triplePairing_centeredArc_anti {a b c : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) :
    triplePairing Circle1 μT
      ((centeredArc a).indicator 1) ((centeredArc c).indicator 1) ((antiCenteredArc b).indicator 1) =
      arcL a b c := by
  have hb' : 1 - b ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hb.2], by linarith [hb.1]⟩
  let f : Circle1 → ℝ := (centeredArc a).indicator 1
  let h : Circle1 → ℝ := (centeredArc c).indicator 1
  let g : Circle1 → ℝ := (centeredArc (1 - b)).indicator 1
  have hanti : (antiCenteredArc b).indicator (1 : Circle1 → ℝ) = fun x => 1 - g x := by
    ext x
    unfold antiCenteredArc g
    by_cases hx : x ∈ centeredArc (1 - b)
    · rw [Set.indicator_of_notMem (by simp [hx]), Set.indicator_of_mem hx]; simp
    · rw [Set.indicator_of_mem (by simp [hx]), Set.indicator_of_notMem hx]; simp
  have hf_m : Measurable f := measurable_const.indicator (measurableSet_centeredArc ha)
  have hh_m : Measurable h := measurable_const.indicator (measurableSet_centeredArc hc)
  have hg_m : Measurable g := measurable_const.indicator (measurableSet_centeredArc hb')
  have h01 (s : Set Circle1) (x : Circle1) : s.indicator (1 : Circle1 → ℝ) x ∈ Icc (0 : ℝ) 1 := by
    by_cases hx : x ∈ s <;> simp [hx]
  have hconv_m : Measurable (fun x => ∫ y, f (x - y) * h y ∂μT) :=
    (StronglyMeasurable.integral_prod_right'
      (f := fun p : Circle1 × Circle1 => f (p.1 - p.2) * h p.2)
      (((hf_m.comp (measurable_fst.sub measurable_snd)).mul (hh_m.comp measurable_snd)).stronglyMeasurable)).measurable
  have hconv_bd : ∀ x, |∫ y, f (x - y) * h y ∂μT| ≤ 1 := fun x => by
    rw [abs_of_nonneg (integral_nonneg fun y => mul_nonneg (h01 (centeredArc a) (x - y)).1 (h01 (centeredArc c) y).1)]
    calc ∫ y, f (x - y) * h y ∂μT
        ≤ ∫ _ : Circle1, (1 : ℝ) ∂μT := by
          refine integral_mono ?_ (integrable_const 1) fun y => ?_
          · exact ⟨((hf_m.comp (measurable_const.sub measurable_id)).mul hh_m).aestronglyMeasurable,
              HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun y => by
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h01 (centeredArc a) (x - y)).1,
                  abs_of_nonneg (h01 (centeredArc c) y).1]
                nlinarith [(h01 (centeredArc a) (x - y)).1, (h01 (centeredArc a) (x - y)).2,
                  (h01 (centeredArc c) y).1, (h01 (centeredArc c) y).2])⟩
          · nlinarith [(h01 (centeredArc a) (x - y)).1, (h01 (centeredArc a) (x - y)).2,
              (h01 (centeredArc c) y).1, (h01 (centeredArc c) y).2]
      _ = 1 := by simp
  have hconv_int : Integrable (fun x => ∫ y, f (x - y) * h y ∂μT) μT :=
    ⟨hconv_m.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1)
      (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hconv_bd x)⟩
  have hconv_g_int : Integrable (fun x => (∫ y, f (x - y) * h y ∂μT) * g x) μT :=
    ⟨(hconv_m.mul hg_m).aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h01 (centeredArc (1 - b)) x).1]
        nlinarith [hconv_bd x, (h01 (centeredArc (1 - b)) x).1, (h01 (centeredArc (1 - b)) x).2])⟩
  have hprod : ∫ x, (∫ y, f (x - y) * h y ∂μT) ∂μT = a * c := by
    have hjoint : Integrable (Function.uncurry fun x y : Circle1 => f (x - y) * h y) (μT.prod μT) :=
      ⟨((hf_m.comp (measurable_fst.sub measurable_snd)).mul (hh_m.comp measurable_snd)).aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun p => by
          change |f (p.1 - p.2) * h p.2| ≤ 1
          rw [abs_mul, abs_of_nonneg (h01 (centeredArc a) (p.1 - p.2)).1,
            abs_of_nonneg (h01 (centeredArc c) p.2).1]
          nlinarith [(h01 (centeredArc a) (p.1 - p.2)).1, (h01 (centeredArc a) (p.1 - p.2)).2,
            (h01 (centeredArc c) p.2).1, (h01 (centeredArc c) p.2).2])⟩
    rw [MeasureTheory.integral_integral_swap hjoint]
    have hshift : ∀ y : Circle1, ∫ x, f (x - y) * h y ∂μT = a * h y := fun y => by
      rw [integral_mul_const, MeasureTheory.integral_sub_right_eq_self f y, integral_centeredArc_real ha]
    simp_rw [hshift]
    rw [integral_const_mul]
    exact congrArg (a * ·) (integral_centeredArc_real hc)
  have hexpand : triplePairing Circle1 μT f h ((antiCenteredArc b).indicator 1) =
      (∫ x, (∫ y, f (x - y) * h y ∂μT) ∂μT) - triplePairing Circle1 μT f h g := by
    unfold triplePairing
    rw [hanti]
    have hfun : (fun x => (∫ y, f (x - y) * h y ∂μT) * (1 - g x)) =
        fun x => (∫ y, f (x - y) * h y ∂μT) - (∫ y, f (x - y) * h y ∂μT) * g x := by
      ext x; ring
    rw [hfun, integral_sub hconv_int hconv_g_int]
  change triplePairing Circle1 μT f h ((antiCenteredArc b).indicator 1) = arcL a b c
  rw [hexpand, hprod]
  have hup : triplePairing Circle1 μT f h g = circleUpper a c (1 - b) := rfl
  rw [hup, circleUpper_eq ha hc hb', sub_sub_cancel, arcL_comm_bc]
  ring

/-- 1D Fourier coefficient of `centeredArc L` at `l = 0` is `L`. -/
lemma fourierCoeff_centeredArc_zero {L : ℝ} (hL : L ∈ Icc (0 : ℝ) 1) :
    ∫ v, (centeredArc L).indicator (fun _ => (1 : ℂ)) v ∂μT = (L : ℂ) := by
  have hfun : (centeredArc L).indicator (fun _ => (1 : ℂ)) =
      fun v => (((centeredArc L).indicator (1 : Circle1 → ℝ) v : ℝ) : ℂ) := by
    ext v; by_cases hv : v ∈ centeredArc L <;> simp [hv]
  rw [hfun]
  exact (integral_ofReal (f := fun v => (centeredArc L).indicator (1 : Circle1 → ℝ) v)).trans
    (congrArg Complex.ofReal (integral_centeredArc_real hL))

/-- 1D Fourier coefficient of `antiCenteredArc L` at `l = 0` is `L`. -/
lemma fourierCoeff_antiCenteredArc_zero {L : ℝ} (hL : L ∈ Icc (0 : ℝ) 1) :
    ∫ v, (antiCenteredArc L).indicator (fun _ => (1 : ℂ)) v ∂μT = (L : ℂ) := by
  have hL' : 1 - L ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hL.2], by linarith [hL.1]⟩
  have hfun : (antiCenteredArc L).indicator (fun _ => (1 : ℂ)) =
      fun v => (1 : ℂ) - (centeredArc (1 - L)).indicator (fun _ => (1 : ℂ)) v := by
    ext v; unfold antiCenteredArc
    by_cases hv : v ∈ centeredArc (1 - L) <;> simp [hv]
  have hint : Integrable ((centeredArc (1 - L)).indicator (fun _ => (1 : ℂ))) μT :=
    (integrable_const (1 : ℂ)).indicator (measurableSet_centeredArc hL')
  rw [hfun, integral_sub (integrable_const 1) hint, fourierCoeff_centeredArc_zero hL']
  simp

/-- 1D Fourier coefficient decay for `centeredArc L`: `‖c_l‖ ≤ 1 / (π * |l|)` for `l ≠ 0`. -/
lemma norm_fourierCoeff_centeredArc_le {L : ℝ} (hL : L ∈ Icc (0 : ℝ) 1) {l : ℤ} (hl : l ≠ 0) :
    ‖∫ v, conj (fourier l v) * (centeredArc L).indicator (fun _ => (1 : ℂ)) v ∂μT‖ ≤
      1 / (Real.pi * |(l : ℝ)|) := by
  rw [integral_muT_eq_Ioc]
  have hfun : EqOn
      (fun t : ℝ => conj (fourier l (t : Circle1)) *
        (centeredArc L).indicator (fun _ => (1 : ℂ)) (t : Circle1))
      ((Ioo (-L / 2) (L / 2)).indicator (fun t : ℝ => Complex.exp ((-(2 * π * (l : ℝ)) : ℂ) * Complex.I * (t : ℂ))))
      (Ioc (-(1 : ℝ) / 2) (1 / 2)) := by
    intro t ht
    dsimp only
    by_cases hmem : t ∈ Ioo (-L / 2) (L / 2)
    · have h1 : (t : Circle1) ∈ centeredArc L :=
        (mem_centeredArc_iff_abs_liftU hL (t : Circle1)).mpr (by
          rw [liftU_coe ht, abs_lt]; exact ⟨by linarith [hmem.1], hmem.2⟩)
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem hmem, mul_one, ← fourier_neg,
        fourier_coe_apply]
      congr 1; push_cast; ring
    · have h1 : (t : Circle1) ∉ centeredArc L := by
        intro hmem'
        have habs := (mem_centeredArc_iff_abs_liftU hL (t : Circle1)).mp hmem'
        rw [liftU_coe ht, abs_lt] at habs
        exact hmem ⟨by linarith [habs.1], habs.2⟩
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem hmem, mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioc hfun, setIntegral_indicator measurableSet_Ioo]
  have hsub : Ioo (-L / 2) (L / 2) ⊆ Ioc (-(1 : ℝ) / 2) (1 / 2) := fun t ht =>
    ⟨by linarith [ht.1, hL.2], by linarith [ht.2, hL.2]⟩
  rw [inter_eq_right.mpr hsub, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [hL.1] : -L / 2 ≤ L / 2)]
  set c : ℂ := (-(2 * π * (l : ℝ)) : ℂ) * Complex.I
  have hc_ne : c ≠ 0 := by
    have hlR : (l : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hl
    have hreal : -(2 * π * (l : ℝ)) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_pos.ne') hlR)
    have h1 : (-(2 * π * (l : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast hreal
    exact mul_ne_zero h1 Complex.I_ne_zero
  have hderiv : ∀ t ∈ Set.uIcc (-L / 2) (L / 2),
      HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c) (Complex.exp (c * (t : ℂ))) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c t := by
      have hid : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
      simpa using hid.const_mul c
    have h2 : HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ))) (Complex.exp (c * (t : ℂ)) * c) t :=
      h1.cexp
    simpa [mul_div_cancel_right₀ _ hc_ne] using h2.div_const c
  have hcont : Continuous (fun x : ℝ => Complex.exp (c * (x : ℂ))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _),
    ← sub_div, norm_div]
  have hnum : ‖Complex.exp (c * ((L / 2 : ℝ) : ℂ)) - Complex.exp (c * ((-L / 2 : ℝ) : ℂ))‖ ≤ 2 := by
    have hnorm1 (x : ℝ) : ‖Complex.exp (c * (x : ℂ))‖ = 1 := by
      have heq : c * (x : ℂ) = (((-(2 * π * (l : ℝ)) * x : ℝ) : ℂ) * Complex.I) := by
        dsimp only [c]; push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    calc ‖Complex.exp (c * ((L / 2 : ℝ) : ℂ)) - Complex.exp (c * ((-L / 2 : ℝ) : ℂ))‖
        ≤ ‖Complex.exp (c * ((L / 2 : ℝ) : ℂ))‖ + ‖Complex.exp (c * ((-L / 2 : ℝ) : ℂ))‖ :=
          norm_sub_le _ _
      _ = 1 + 1 := by rw [hnorm1, hnorm1]
      _ = 2 := by norm_num
  have hden : ‖c‖ = 2 * π * |(l : ℝ)| := by
    dsimp only [c]
    rw [norm_mul, Complex.norm_I, mul_one, norm_neg, norm_mul, norm_mul,
      show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hden]
  have hpos : 0 < π * |(l : ℝ)| := mul_pos Real.pi_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hl))
  calc ‖Complex.exp (c * ↑(L / 2)) - Complex.exp (c * ↑(-L / 2))‖ / (2 * π * |(l : ℝ)|)
      ≤ 2 / (2 * π * |(l : ℝ)|) := by gcongr
    _ = 1 / (π * |(l : ℝ)|) := by
        rw [mul_assoc, div_mul_eq_div_div, div_self two_ne_zero]

/-- 1D Fourier coefficient decay for `antiCenteredArc L`: `‖c_l‖ ≤ 1 / (π * |l|)` for `l ≠ 0`. -/
lemma norm_fourierCoeff_antiCenteredArc_le {L : ℝ} (hL : L ∈ Icc (0 : ℝ) 1) {l : ℤ} (hl : l ≠ 0) :
    ‖∫ v, conj (fourier l v) * (antiCenteredArc L).indicator (fun _ => (1 : ℂ)) v ∂μT‖ ≤
      1 / (Real.pi * |(l : ℝ)|) := by
  have hL' : 1 - L ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hL.2], by linarith [hL.1]⟩
  have hfun : (fun v : Circle1 => conj (fourier l v) * (antiCenteredArc L).indicator (fun _ => (1 : ℂ)) v) =
      fun v => conj (fourier l v) - conj (fourier l v) * (centeredArc (1 - L)).indicator (fun _ => (1 : ℂ)) v := by
    ext v; unfold antiCenteredArc
    by_cases hv : v ∈ centeredArc (1 - L) <;> simp [hv]
  have hint1 : Integrable (fun v : Circle1 => conj (fourier l v)) μT :=
    (Complex.continuous_conj.comp (fourier l).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun v : Circle1 => conj (fourier l v) *
      (centeredArc (1 - L)).indicator (fun _ => (1 : ℂ)) v) μT := by
    refine ⟨((Complex.continuous_conj.measurable.comp (fourier l).continuous.measurable).mul
      (measurable_const.indicator (measurableSet_centeredArc hL'))).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun v => ?_)⟩
    rw [norm_mul, RCLike.norm_conj, fourier_apply, Circle.norm_coe, one_mul]
    by_cases hv : v ∈ centeredArc (1 - L) <;> simp [hv]
  have hzero : ∫ v, conj (fourier l v) ∂μT = 0 := by
    have h := charT2.integral_ch μT2 (0, -l)
    have hne : ((0 : ℤ), -l) ≠ 0 := fun heq => hl (neg_eq_zero.mp (congrArg Prod.snd heq))
    simp only [hne, ite_false] at h
    have hprod : ∫ z : Circle1 × Circle1, charT2.ch (0, -l) z ∂μT2 = ∫ v, conj (fourier l v) ∂μT := by
      unfold μT2 charT2
      simp only [ContinuousMap.coe_mk, fourier_zero, one_mul, fourier_neg]
      rw [MeasureTheory.integral_prod _ (hint1.comp_snd _)]
      simp
    exact hprod.symm.trans h
  rw [hfun, integral_sub hint1 hint2, hzero, zero_sub, norm_neg]
  exact norm_fourierCoeff_centeredArc_le hL' hl

/-- Vertical lift of `f : ℝ → [0, 1]` using `centeredArc`. -/
def lift0 (f : ℝ → ℝ) (p : Circle1 × Circle1) : ℝ :=
  if liftU p.1 ∈ intervalI ∧ p.2 ∈ centeredArc (f (liftU p.1)) then 1 else 0

/-- Vertical lift of `f : ℝ → [0, 1]` using `antiCenteredArc`. -/
def lift1 (f : ℝ → ℝ) (p : Circle1 × Circle1) : ℝ :=
  if liftU p.1 ∈ intervalI ∧ p.2 ∈ antiCenteredArc (f (liftU p.1)) then 1 else 0

lemma lift0_mem_Icc (f : ℝ → ℝ) (p : Circle1 × Circle1) : lift0 f p ∈ Icc (0 : ℝ) 1 := by
  unfold lift0; split_ifs <;> norm_num

lemma lift1_mem_Icc (f : ℝ → ℝ) (p : Circle1 × Circle1) : lift1 f p ∈ Icc (0 : ℝ) 1 := by
  unfold lift1; split_ifs <;> norm_num

lemma measurable_lift0 {f : ℝ → ℝ} (hf : Measurable f) (hf01 : ∀ u, f u ∈ Icc (0 : ℝ) 1) :
    Measurable (lift0 f) := by
  have hset : MeasurableSet {p : Circle1 × Circle1 | liftU p.1 ∈ intervalI ∧ p.2 ∈ centeredArc (f (liftU p.1))} := by
    have h1 : MeasurableSet {p : Circle1 × Circle1 | liftU p.1 ∈ intervalI} :=
      measurableSet_intervalI.preimage (measurable_liftU.comp measurable_fst)
    have h2 : {p : Circle1 × Circle1 | p.2 ∈ centeredArc (f (liftU p.1))} =
        {p : Circle1 × Circle1 | |liftU p.2| < f (liftU p.1) / 2} := by
      ext p; exact mem_centeredArc_iff_abs_liftU (hf01 _) p.2
    have h2m : MeasurableSet {p : Circle1 × Circle1 | p.2 ∈ centeredArc (f (liftU p.1))} := by
      rw [h2]
      exact measurableSet_lt
        (continuous_abs.measurable.comp (measurable_liftU.comp measurable_snd))
        ((hf.comp (measurable_liftU.comp measurable_fst)).div_const 2)
    exact h1.inter h2m
  exact Measurable.ite hset measurable_const measurable_const

lemma measurable_lift1 {f : ℝ → ℝ} (hf : Measurable f) (hf01 : ∀ u, f u ∈ Icc (0 : ℝ) 1) :
    Measurable (lift1 f) := by
  have hset : MeasurableSet {p : Circle1 × Circle1 | liftU p.1 ∈ intervalI ∧ p.2 ∈ antiCenteredArc (f (liftU p.1))} := by
    have h1 : MeasurableSet {p : Circle1 × Circle1 | liftU p.1 ∈ intervalI} :=
      measurableSet_intervalI.preimage (measurable_liftU.comp measurable_fst)
    have h2 : {p : Circle1 × Circle1 | p.2 ∈ antiCenteredArc (f (liftU p.1))} =
        {p : Circle1 × Circle1 | |liftU p.2| < (1 - f (liftU p.1)) / 2}ᶜ := by
      ext p
      have hf' : 1 - f (liftU p.1) ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [(hf01 (liftU p.1)).2], by linarith [(hf01 (liftU p.1)).1]⟩
      change p.2 ∉ centeredArc (1 - f (liftU p.1)) ↔ ¬(|liftU p.2| < (1 - f (liftU p.1)) / 2)
      rw [mem_centeredArc_iff_abs_liftU hf' p.2]
    have h2m : MeasurableSet {p : Circle1 × Circle1 | p.2 ∈ antiCenteredArc (f (liftU p.1))} := by
      rw [h2]
      exact (measurableSet_lt
        (continuous_abs.measurable.comp (measurable_liftU.comp measurable_snd))
        (((measurable_const.sub (hf.comp (measurable_liftU.comp measurable_fst))).div_const 2))).compl
    exact h1.inter h2m
  exact Measurable.ite hset measurable_const measurable_const

/-- Inner fibre reduction of `triplePairing_lifts`: for fixed horizontal coordinate `x₁`,
the vertical integral evaluates to `arcL (a (x₁ - y₁)) (b x₁) (c y₁)`. -/
private lemma triplePairing_lifts_fiber {a b c : ℝ → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    (ha01 : ∀ u, a u ∈ Icc (0 : ℝ) 1) (hb01 : ∀ u, b u ∈ Icc (0 : ℝ) 1)
    (hc01 : ∀ u, c u ∈ Icc (0 : ℝ) 1) (x₁ : Circle1) :
    (∫ x₂ : Circle1,
      (∫ y₁ : Circle1, ∫ y₂ : Circle1, lift0 a (x₁ - y₁, x₂ - y₂) * lift0 c (y₁, y₂) ∂μT ∂μT) *
        lift1 b (x₁, x₂) ∂μT) =
    ∫ y₁ : Circle1,
      (if liftU x₁ ∈ intervalI ∧ liftU y₁ ∈ intervalI ∧ liftU (x₁ - y₁) ∈ intervalI
       then arcL (a (liftU (x₁ - y₁))) (b (liftU x₁)) (c (liftU y₁)) else 0) ∂μT := by
  let A := lift0 a
  let C := lift0 c
  let B := lift1 b
  have hAm := measurable_lift0 ha ha01
  have hCm := measurable_lift0 hc hc01
  have hBm := measurable_lift1 hb hb01
  have hpull : (fun x₂ : Circle1 =>
      (∫ y₁ : Circle1, ∫ y₂ : Circle1, A (x₁ - y₁, x₂ - y₂) * C (y₁, y₂) ∂μT ∂μT) * B (x₁, x₂)) =
      fun x₂ => ∫ y₁ : Circle1, (∫ y₂ : Circle1, A (x₁ - y₁, x₂ - y₂) * C (y₁, y₂) ∂μT) * B (x₁, x₂) ∂μT := by
    ext x₂; rw [integral_mul_const]
  change (∫ x₂ : Circle1,
      (∫ y₁ : Circle1, ∫ y₂ : Circle1, A (x₁ - y₁, x₂ - y₂) * C (y₁, y₂) ∂μT ∂μT) * B (x₁, x₂) ∂μT) = _
  rw [hpull]
  have hjoint2 : Integrable (fun p : Circle1 × Circle1 =>
      (∫ y₂ : Circle1, A (x₁ - p.2, p.1 - y₂) * C (p.2, y₂) ∂μT) * B (x₁, p.1)) (μT.prod μT) := by
    have hm1 : Measurable (fun p : Circle1 × Circle1 =>
        ∫ y₂ : Circle1, A (x₁ - p.2, p.1 - y₂) * C (p.2, y₂) ∂μT) :=
      (StronglyMeasurable.integral_prod_right'
        (f := fun q : (Circle1 × Circle1) × Circle1 =>
          A (x₁ - q.1.2, q.1.1 - q.2) * C (q.1.2, q.2))
        (((hAm.comp ((measurable_const.sub (measurable_snd.comp measurable_fst)).prodMk
          ((measurable_fst.comp measurable_fst).sub measurable_snd))).mul
          (hCm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).stronglyMeasurable)).measurable
    refine ⟨(hm1.mul (hBm.comp (measurable_const.prodMk measurable_fst))).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun p => ?_)⟩
    have hnn : 0 ≤ ∫ y₂ : Circle1, A (x₁ - p.2, p.1 - y₂) * C (p.2, y₂) ∂μT :=
      integral_nonneg fun y₂ => mul_nonneg (lift0_mem_Icc _ _).1 (lift0_mem_Icc _ _).1
    have hle1 : ∫ y₂ : Circle1, A (x₁ - p.2, p.1 - y₂) * C (p.2, y₂) ∂μT ≤ 1 := by
      calc _ ≤ ∫ _ : Circle1, (1 : ℝ) ∂μT := by
            refine integral_mono ?_ (integrable_const 1) fun y₂ => ?_
            · exact ⟨((hAm.comp (measurable_const.prodMk (measurable_const.sub measurable_id))).mul
                (hCm.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable,
                HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun y₂ => by
                  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (lift0_mem_Icc a (x₁ - p.2, p.1 - y₂)).1,
                    abs_of_nonneg (lift0_mem_Icc c (p.2, y₂)).1]
                  nlinarith [(lift0_mem_Icc a (x₁ - p.2, p.1 - y₂)).1,
                    (lift0_mem_Icc a (x₁ - p.2, p.1 - y₂)).2,
                    (lift0_mem_Icc c (p.2, y₂)).1, (lift0_mem_Icc c (p.2, y₂)).2])⟩
            · nlinarith [(lift0_mem_Icc a (x₁ - p.2, p.1 - y₂)).1,
                (lift0_mem_Icc a (x₁ - p.2, p.1 - y₂)).2,
                (lift0_mem_Icc c (p.2, y₂)).1, (lift0_mem_Icc c (p.2, y₂)).2]
        _ = 1 := by simp
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, abs_of_nonneg (lift1_mem_Icc _ _).1]
    nlinarith [(lift1_mem_Icc b (x₁, p.1)).1, (lift1_mem_Icc b (x₁, p.1)).2]
  rw [MeasureTheory.integral_integral_swap hjoint2]
  refine integral_congr_ae (Eventually.of_forall fun y₁ => ?_)
  by_cases hcond : liftU x₁ ∈ intervalI ∧ liftU y₁ ∈ intervalI ∧ liftU (x₁ - y₁) ∈ intervalI
  · simp only [hcond, and_self, ite_true]
    have hEq : (fun x₂ : Circle1 => (∫ y₂ : Circle1, A (x₁ - y₁, x₂ - y₂) * C (y₁, y₂) ∂μT) * B (x₁, x₂)) =
        fun x₂ => (∫ y₂ : Circle1,
          (centeredArc (a (liftU (x₁ - y₁)))).indicator (1 : Circle1 → ℝ) (x₂ - y₂) *
          (centeredArc (c (liftU y₁))).indicator (1 : Circle1 → ℝ) y₂ ∂μT) *
          (antiCenteredArc (b (liftU x₁))).indicator (1 : Circle1 → ℝ) x₂ := by
      ext x₂
      congr 1
      · refine integral_congr_ae (Eventually.of_forall fun y₂ => ?_)
        simp only [A, C, lift0, hcond.2.2, hcond.2.1, true_and, Set.indicator_apply, Pi.one_apply]
      · simp only [B, lift1, hcond.1, true_and, Set.indicator_apply, Pi.one_apply]
    rw [hEq]
    exact triplePairing_centeredArc_anti (ha01 _) (hb01 _) (hc01 _)
  · simp only [hcond, ite_false]
    have hzero : (fun x₂ : Circle1 => (∫ y₂ : Circle1, A (x₁ - y₁, x₂ - y₂) * C (y₁, y₂) ∂μT) * B (x₁, x₂)) =
        fun _ => 0 := by
      ext x₂
      by_cases hx1 : liftU x₁ ∈ intervalI
      · by_cases hy1 : liftU y₁ ∈ intervalI
        · have hxy : liftU (x₁ - y₁) ∉ intervalI := fun h => hcond ⟨hx1, hy1, h⟩
          have hA0 : ∀ y₂, A (x₁ - y₁, x₂ - y₂) = 0 := fun y₂ => by simp [A, lift0, hxy]
          simp [hA0]
        · have hC0 : ∀ y₂, C (y₁, y₂) = 0 := fun y₂ => by simp [C, lift0, hy1]
          simp [hC0]
      · have hB0 : B (x₁, x₂) = 0 := by simp [B, lift1, hx1]
        simp [hB0]
    rw [hzero, integral_zero]

lemma arcL_le_one {x y z : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    arcL x y z ≤ 1 := by
  unfold arcL
  dsimp only
  set s := max 0 ((x + y + z - 1) / 2)
  have hs0 : 0 ≤ s := le_max_left _ _
  have hs1 : s ≤ 1 := max_le zero_le_one (by linarith [hx.2, hy.2, hz.2])
  have hsq : s ^ 2 ≤ 1 := by nlinarith
  have h1 : 0 ≤ max 0 (s - x) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ max 0 (s - y) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ max 0 (s - z) ^ 2 := sq_nonneg _
  linarith

lemma measurable_arcL_comp {α : Type*} [MeasurableSpace α] {f g h : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable (fun x => arcL (f x) (g x) (h x)) := by
  unfold arcL
  have hs : Measurable (fun x => max 0 ((f x + g x + h x - 1) / 2)) :=
    measurable_const.max (((hf.add hg).add hh |>.sub measurable_const).div_const 2)
  exact (((hs.pow_const 2).sub ((measurable_const.max (hs.sub hf)).pow_const 2)).sub
    ((measurable_const.max (hs.sub hg)).pow_const 2)).sub
    ((measurable_const.max (hs.sub hh)).pow_const 2)

/-- Horizontal integral reduction of `triplePairing_lifts`: converts the `(x₁, y₁)` integral
on `Circle1 × Circle1` into the integral over `domainD ⊆ ℝ × ℝ`. -/
private lemma triplePairing_lifts_real {a b c : ℝ → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    (ha01 : ∀ u, a u ∈ Icc (0 : ℝ) 1) (hb01 : ∀ u, b u ∈ Icc (0 : ℝ) 1)
    (hc01 : ∀ u, c u ∈ Icc (0 : ℝ) 1) :
    (∫ x₁ : Circle1, ∫ y₁ : Circle1,
      (if liftU x₁ ∈ intervalI ∧ liftU y₁ ∈ intervalI ∧ liftU (x₁ - y₁) ∈ intervalI
       then arcL (a (liftU (x₁ - y₁))) (b (liftU x₁)) (c (liftU y₁)) else 0) ∂μT ∂μT) =
      ∫ p in domainD, arcL (a p.1) (b p.2) (c (p.2 - p.1)) := by
  rw [integral_muT_eq_Ioc]
  have hmeas_arc : Measurable (fun p : ℝ × ℝ => arcL (a p.1) (b p.2) (c (p.2 - p.1))) :=
    measurable_arcL_comp (ha.comp measurable_fst) (hb.comp measurable_snd)
      (hc.comp (measurable_snd.sub measurable_fst))
  let G : ℝ × ℝ → ℝ := domainD.indicator (fun p => arcL (a p.1) (b p.2) (c (p.2 - p.1)))
  have hinner_Ioc : ∀ x₁ : ℝ, x₁ ∈ Ioc (-(1 : ℝ) / 2) (1 / 2) →
      (∫ y₁ : Circle1,
        (if liftU (x₁ : Circle1) ∈ intervalI ∧ liftU y₁ ∈ intervalI ∧ liftU ((x₁ : Circle1) - y₁) ∈ intervalI
         then arcL (a (liftU ((x₁ : Circle1) - y₁))) (b (liftU (x₁ : Circle1))) (c (liftU y₁)) else 0) ∂μT) =
      ∫ u : ℝ, G (u, x₁) := by
    intro x₁ hx₁
    rw [integral_muT_eq_Ioc, liftU_coe hx₁]
    have hfun : EqOn
        (fun y₁ : ℝ =>
          if x₁ ∈ intervalI ∧ liftU (y₁ : Circle1) ∈ intervalI ∧ liftU ((x₁ : Circle1) - (y₁ : Circle1)) ∈ intervalI
          then arcL (a (liftU ((x₁ : Circle1) - (y₁ : Circle1)))) (b x₁) (c (liftU (y₁ : Circle1))) else 0)
        (fun y₁ : ℝ => G (x₁ - y₁, x₁))
        (Ioc (-(1 : ℝ) / 2) (1 / 2)) := by
      intro y₁ hy₁
      dsimp only [G]
      rw [liftU_coe hy₁]
      by_cases h1 : x₁ ∈ intervalI ∧ y₁ ∈ intervalI
      · have hdiff : x₁ - y₁ ∈ Ioc (-(1 : ℝ) / 2) (1 / 2) :=
          ⟨by linarith [h1.1.1, h1.2.2], by linarith [h1.1.2, h1.2.1]⟩
        have hlift : liftU ((x₁ : Circle1) - (y₁ : Circle1)) = x₁ - y₁ := by
          rw [← QuotientAddGroup.mk_sub]; exact liftU_coe hdiff
        rw [hlift]
        by_cases h2 : x₁ - y₁ ∈ intervalI
        · have hmem : (x₁ - y₁, x₁) ∈ domainD := by
            refine ⟨h2, h1.1, ?_⟩
            show x₁ - (x₁ - y₁) ∈ intervalI
            rw [sub_sub_cancel]; exact h1.2
          rw [Set.indicator_of_mem hmem]
          simp only [h1.1, h1.2, h2, and_self, ite_true, sub_sub_cancel]
        · have hnot : (x₁ - y₁, x₁) ∉ domainD := fun h => h2 h.1
          rw [Set.indicator_of_notMem hnot]
          simp only [h2, and_false, ite_false]
      · have hn1 : ¬(x₁ ∈ intervalI ∧ y₁ ∈ intervalI ∧
            liftU ((x₁ : Circle1) - (y₁ : Circle1)) ∈ intervalI) := fun h => h1 ⟨h.1, h.2.1⟩
        have hnot : (x₁ - y₁, x₁) ∉ domainD := by
          intro h; apply h1; refine ⟨h.2.1, ?_⟩
          have h2 : x₁ - (x₁ - y₁) ∈ intervalI := h.2.2
          rwa [sub_sub_cancel] at h2
        rw [Set.indicator_of_notMem hnot]
        simp only [hn1, ite_false]
    rw [setIntegral_congr_fun measurableSet_Ioc hfun]
    have hsupp : ∫ y₁ in Ioc (-(1 : ℝ) / 2) (1 / 2), G (x₁ - y₁, x₁) = ∫ y₁ : ℝ, G (x₁ - y₁, x₁) := by
      rw [← integral_indicator measurableSet_Ioc]
      congr 1; ext y₁
      by_cases hy₁ : y₁ ∈ Ioc (-(1 : ℝ) / 2) (1 / 2)
      · rw [Set.indicator_of_mem hy₁]
      · rw [Set.indicator_of_notMem hy₁]
        have hnot : (x₁ - y₁, x₁) ∉ domainD := by
          intro h
          have h2 : x₁ - (x₁ - y₁) ∈ intervalI := h.2.2
          rw [sub_sub_cancel] at h2
          exact hy₁ ⟨by linarith [h2.1], by linarith [h2.2]⟩
        exact (Set.indicator_of_notMem hnot _).symm
    rw [hsupp]
    exact MeasureTheory.integral_sub_left_eq_self (fun u : ℝ => G (u, x₁)) volume x₁
  rw [setIntegral_congr_fun measurableSet_Ioc hinner_Ioc]
  have hout_ext : (∫ x₁ in Ioc (-(1 : ℝ) / 2) (1 / 2), ∫ u : ℝ, G (u, x₁)) =
      ∫ x₁ : ℝ, ∫ u : ℝ, G (u, x₁) := by
    rw [← integral_indicator measurableSet_Ioc]
    congr 1; ext x₁
    by_cases hx₁ : x₁ ∈ Ioc (-(1 : ℝ) / 2) (1 / 2)
    · rw [Set.indicator_of_mem hx₁]
    · rw [Set.indicator_of_notMem hx₁]
      have hzero : (fun u : ℝ => G (u, x₁)) = fun _ => 0 := by
        ext u
        exact Set.indicator_of_notMem (fun h => hx₁ ⟨by linarith [h.2.1.1], by linarith [h.2.1.2]⟩) _
      rw [hzero, integral_zero]
  rw [hout_ext]
  have hint_D : Integrable G (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    refine (integrableOn_const (C := (1 : ℝ)) (hs := volume_domainD_lt_top.ne)).integrable_indicator
      measurableSet_domainD |>.mono' (hmeas_arc.indicator measurableSet_domainD).aestronglyMeasurable ?_
    filter_upwards with p
    dsimp only [G]
    by_cases hp : p ∈ domainD
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, Real.norm_eq_abs,
        abs_of_nonneg (Graham.ArcOverlap.arcL_nonneg (ha01 p.1) (hb01 p.2) (hc01 (p.2 - p.1)))]
      exact arcL_le_one (ha01 p.1) (hb01 p.2) (hc01 (p.2 - p.1))
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, norm_zero]
  have hsymm : ∫ p : ℝ × ℝ, G p ∂(volume.prod volume) = ∫ x₁ : ℝ, ∫ u : ℝ, G (u, x₁) :=
    MeasureTheory.integral_prod_symm G hint_D
  rw [← hsymm, ← Measure.volume_eq_prod]
  exact integral_indicator measurableSet_domainD

/-- `triplePairing` of the lifted functions on `Circle1 × Circle1` equals the integral of
`arcL (a u) (b v) (c (v - u))` over `domainD`. -/
lemma triplePairing_lifts {a b c : ℝ → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    (ha01 : ∀ u, a u ∈ Icc (0 : ℝ) 1) (hb01 : ∀ u, b u ∈ Icc (0 : ℝ) 1)
    (hc01 : ∀ u, c u ∈ Icc (0 : ℝ) 1) :
    triplePairing (Circle1 × Circle1) μT2 (lift0 a) (lift0 c) (lift1 b) =
      ∫ p in domainD, arcL (a p.1) (b p.2) (c (p.2 - p.1)) := by
  have hAm := measurable_lift0 ha ha01
  have hCm := measurable_lift0 hc hc01
  have hBm := measurable_lift1 hb hb01
  have hconv_prod : ∀ x : Circle1 × Circle1,
      (∫ y : Circle1 × Circle1, lift0 a (x - y) * lift0 c y ∂μT2) =
        ∫ y₁ : Circle1, ∫ y₂ : Circle1, lift0 a (x.1 - y₁, x.2 - y₂) * lift0 c (y₁, y₂) ∂μT ∂μT := by
    intro x
    unfold μT2
    refine MeasureTheory.integral_prod _ ?_
    exact ⟨((hAm.comp (measurable_const.sub measurable_id)).mul hCm).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (lift0_mem_Icc a (x - y)).1,
          abs_of_nonneg (lift0_mem_Icc c y).1]
        nlinarith [(lift0_mem_Icc a (x - y)).1, (lift0_mem_Icc a (x - y)).2,
          (lift0_mem_Icc c y).1, (lift0_mem_Icc c y).2])⟩
  unfold triplePairing
  have hrew : (fun x : Circle1 × Circle1 =>
      (∫ y : Circle1 × Circle1, lift0 a (x - y) * lift0 c y ∂μT2) * lift1 b x) =
      fun x => (∫ y₁ : Circle1, ∫ y₂ : Circle1,
        lift0 a (x.1 - y₁, x.2 - y₂) * lift0 c (y₁, y₂) ∂μT ∂μT) * lift1 b x :=
    funext fun x => congrArg (· * lift1 b x) (hconv_prod x)
  rw [hrew]
  have hout_int : Integrable (fun x : Circle1 × Circle1 =>
      (∫ y₁ : Circle1, ∫ y₂ : Circle1, lift0 a (x.1 - y₁, x.2 - y₂) * lift0 c (y₁, y₂) ∂μT ∂μT) *
        lift1 b x) (μT.prod μT) := by
    rw [← hrew]
    have h1 : Measurable (fun x : Circle1 × Circle1 =>
        ∫ y : Circle1 × Circle1, lift0 a (x - y) * lift0 c y ∂μT2) :=
      (StronglyMeasurable.integral_prod_right'
        (f := fun p : (Circle1 × Circle1) × (Circle1 × Circle1) => lift0 a (p.1 - p.2) * lift0 c p.2)
        (((hAm.comp (measurable_fst.sub measurable_snd)).mul (hCm.comp measurable_snd)).stronglyMeasurable)).measurable
    refine ⟨(h1.mul hBm).aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1)
      (Eventually.of_forall fun x => ?_)⟩
    have hnn : 0 ≤ ∫ y : Circle1 × Circle1, lift0 a (x - y) * lift0 c y ∂μT2 :=
      integral_nonneg fun y => mul_nonneg (lift0_mem_Icc a (x - y)).1 (lift0_mem_Icc c y).1
    have hle1 : ∫ y : Circle1 × Circle1, lift0 a (x - y) * lift0 c y ∂μT2 ≤ 1 := by
      calc _ ≤ ∫ _ : Circle1 × Circle1, (1 : ℝ) ∂μT2 := by
            refine integral_mono ?_ (integrable_const 1) fun y => ?_
            · exact ⟨((hAm.comp (measurable_const.sub measurable_id)).mul hCm).aestronglyMeasurable,
                HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun y => by
                  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (lift0_mem_Icc a (x - y)).1,
                    abs_of_nonneg (lift0_mem_Icc c y).1]
                  nlinarith [(lift0_mem_Icc a (x - y)).1, (lift0_mem_Icc a (x - y)).2,
                    (lift0_mem_Icc c y).1, (lift0_mem_Icc c y).2])⟩
            · nlinarith [(lift0_mem_Icc a (x - y)).1, (lift0_mem_Icc a (x - y)).2,
                (lift0_mem_Icc c y).1, (lift0_mem_Icc c y).2]
        _ = 1 := by simp
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, abs_of_nonneg (lift1_mem_Icc b x).1]
    nlinarith [(lift1_mem_Icc b x).1, (lift1_mem_Icc b x).2]
  rw [show μT2 = μT.prod μT from rfl, MeasureTheory.integral_prod _ hout_int]
  simp_rw [triplePairing_lifts_fiber ha hb hc ha01 hb01 hc01]
  exact triplePairing_lifts_real ha hb hc ha01 hb01 hc01

/-- Horizontal Parseval bound at fixed vertical frequency `l ≠ 0` for `lift0` and `lift1`. -/
lemma sum_sq_coeff_lift_le_aux {F : Circle1 × Circle1 → ℝ} (hFm : Measurable F)
    (hF01 : ∀ z, F z ∈ Icc (0 : ℝ) 1) {l : ℤ} {B : ℝ}
    (hfib : ∀ u : Circle1, ‖∫ v : Circle1, conj (fourier l v) * (F (u, v) : ℂ) ∂μT‖ ≤ B)
    (S : Finset ℤ) :
    ∑ k ∈ S, ‖charT2.coeff μT2 (fun z => (F z : ℂ)) (k, l)‖ ^ 2 ≤ B ^ 2 := by
  let h : Circle1 → ℂ := fun u => ∫ v : Circle1, conj (fourier l v) * (F (u, v) : ℂ) ∂μT
  have hhm : Measurable h :=
    (StronglyMeasurable.integral_prod_right'
      (f := fun p : Circle1 × Circle1 => conj (fourier l p.2) * (F (p.1, p.2) : ℂ))
      (((Complex.continuous_conj.measurable.comp ((fourier l).continuous.measurable.comp measurable_snd)).mul
        (Complex.continuous_ofReal.measurable.comp hFm)).stronglyMeasurable)).measurable
  have hcoeff_eq : ∀ k : ℤ, charT2.coeff μT2 (fun z => (F z : ℂ)) (k, l) = fourierCoeff h k := by
    intro k
    unfold CharSystem.coeff charT2 μT2 fourierCoeff
    simp only [ContinuousMap.coe_mk, map_mul]
    have hjoint : Integrable (fun p : Circle1 × Circle1 =>
        conj (fourier k p.1) * conj (fourier l p.2) * (F p : ℂ)) (μT.prod μT) := by
      refine ⟨(((Complex.continuous_conj.measurable.comp ((fourier k).continuous.measurable.comp measurable_fst)).mul
        (Complex.continuous_conj.measurable.comp ((fourier l).continuous.measurable.comp measurable_snd))).mul
        (Complex.continuous_ofReal.measurable.comp hFm)).aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun p => ?_)⟩
      rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj, fourier_apply, fourier_apply,
        Circle.norm_coe, Circle.norm_coe, one_mul, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hF01 p).1]
      exact (hF01 p).2
    rw [MeasureTheory.integral_prod _ hjoint]
    change (∫ u : Circle1, ∫ v : Circle1, conj (fourier k u) * conj (fourier l v) * (F (u, v) : ℂ) ∂μT ∂μT) =
      ∫ u : Circle1, fourier (-k) u • h u ∂μT
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    rw [fourier_neg, smul_eq_mul]
    dsimp only [h]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    ring
  simp_rw [hcoeff_eq]
  -- Apply 1D Parseval on `Circle1` (`hasSum_sq_fourierCoeff`).
  let hLp : Lp ℂ 2 (@AddCircle.haarAddCircle 1 ⟨one_pos⟩) :=
    (MemLp.of_bound hhm.aestronglyMeasurable B (Eventually.of_forall hfib)).toLp h
  have hparseval := hasSum_sq_fourierCoeff hLp
  have hcoeff_lp : ∀ k : ℤ, fourierCoeff (hLp : Circle1 → ℂ) k = fourierCoeff h k := fun k => by
    unfold fourierCoeff
    refine integral_congr_ae ?_
    filter_upwards [(MemLp.of_bound hhm.aestronglyMeasurable B (Eventually.of_forall hfib)).coeFn_toLp]
      with u hu
    rw [hu]
  have hint_le : ∫ u : Circle1, ‖hLp u‖ ^ 2 ∂(@AddCircle.haarAddCircle 1 ⟨one_pos⟩) ≤ B ^ 2 := by
    have hae : (hLp : Circle1 → ℂ) =ᵐ[μT] h :=
      (MemLp.of_bound (μ := μT) hhm.aestronglyMeasurable B (Eventually.of_forall hfib)).coeFn_toLp
    calc ∫ u : Circle1, ‖hLp u‖ ^ 2 ∂(@AddCircle.haarAddCircle 1 ⟨one_pos⟩)
        = ∫ u : Circle1, ‖h u‖ ^ 2 ∂μT := by
          refine integral_congr_ae ?_
          filter_upwards [hae] with u hu
          rw [hu]
      _ ≤ ∫ _ : Circle1, B ^ 2 ∂μT := by
          refine integral_mono ?_ (integrable_const (B ^ 2)) fun u => ?_
          · exact ⟨(hhm.norm.pow_const 2).aestronglyMeasurable,
              HasFiniteIntegral.of_bounded (C := B ^ 2) (Eventually.of_forall fun u => by
                rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
                exact pow_le_pow_left₀ (norm_nonneg _) (hfib u) 2)⟩
          · exact pow_le_pow_left₀ (norm_nonneg _) (hfib u) 2
      _ = B ^ 2 := by simp
  have hsum_le : ∑ k ∈ S, ‖fourierCoeff (hLp : Circle1 → ℂ) k‖ ^ 2 ≤
      ∫ u : Circle1, ‖hLp u‖ ^ 2 ∂(@AddCircle.haarAddCircle 1 ⟨one_pos⟩) := by
    rw [← hparseval.tsum_eq]
    exact hparseval.summable.sum_le_tsum S (fun _ _ => sq_nonneg _)
  simp_rw [hcoeff_lp] at hsum_le
  exact hsum_le.trans hint_le

lemma sum_sq_coeff_lift0_le {f : ℝ → ℝ} (hf : Measurable f) (hf01 : ∀ u, f u ∈ Icc (0 : ℝ) 1)
    {l : ℤ} (hl : l ≠ 0) (S : Finset ℤ) :
    ∑ k ∈ S, ‖charT2.coeff μT2 (fun z => (lift0 f z : ℂ)) (k, l)‖ ^ 2 ≤
      1 / (Real.pi * (l : ℝ)) ^ 2 := by
  have hB : 0 ≤ 1 / (Real.pi * |(l : ℝ)|) := by positivity
  have h := sum_sq_coeff_lift_le_aux (l := l) (B := 1 / (Real.pi * |(l : ℝ)|))
    (measurable_lift0 hf hf01) (lift0_mem_Icc f) (fun u => ?_) S
  · refine h.trans_eq ?_
    rw [div_pow, one_pow, mul_pow, sq_abs, ← mul_pow]
  · by_cases hu : liftU u ∈ intervalI
    · have hfun : (fun v : Circle1 => conj (fourier l v) * (lift0 f (u, v) : ℂ)) =
          fun v => conj (fourier l v) * (centeredArc (f (liftU u))).indicator (fun _ => (1 : ℂ)) v := by
        ext v; simp only [lift0, hu, true_and, Set.indicator_apply]
        split_ifs <;> simp
      rw [hfun]
      exact norm_fourierCoeff_centeredArc_le (hf01 _) hl
    · have hfun : (fun v : Circle1 => conj (fourier l v) * (lift0 f (u, v) : ℂ)) = fun _ => 0 := by
        ext v; simp [lift0, hu]
      rw [hfun, integral_zero, norm_zero]
      exact hB

lemma sum_sq_coeff_lift1_le {f : ℝ → ℝ} (hf : Measurable f) (hf01 : ∀ u, f u ∈ Icc (0 : ℝ) 1)
    {l : ℤ} (hl : l ≠ 0) (S : Finset ℤ) :
    ∑ k ∈ S, ‖charT2.coeff μT2 (fun z => (lift1 f z : ℂ)) (k, l)‖ ^ 2 ≤
      1 / (Real.pi * (l : ℝ)) ^ 2 := by
  have hB : 0 ≤ 1 / (Real.pi * |(l : ℝ)|) := by positivity
  have h := sum_sq_coeff_lift_le_aux (l := l) (B := 1 / (Real.pi * |(l : ℝ)|))
    (measurable_lift1 hf hf01) (lift1_mem_Icc f) (fun u => ?_) S
  · refine h.trans_eq ?_
    rw [div_pow, one_pow, mul_pow, sq_abs, ← mul_pow]
  · by_cases hu : liftU u ∈ intervalI
    · have hfun : (fun v : Circle1 => conj (fourier l v) * (lift1 f (u, v) : ℂ)) =
          fun v => conj (fourier l v) * (antiCenteredArc (f (liftU u))).indicator (fun _ => (1 : ℂ)) v := by
        ext v; simp only [lift1, hu, true_and, Set.indicator_apply]
        split_ifs <;> simp
      rw [hfun]
      exact norm_fourierCoeff_antiCenteredArc_le (hf01 _) hl
    · have hfun : (fun v : Circle1 => conj (fourier l v) * (lift1 f (u, v) : ℂ)) = fun _ => 0 := by
        ext v; simp [lift1, hu]
      rw [hfun, integral_zero, norm_zero]
      exact hB

/-- At vertical frequency `l = 0`, the Fourier coefficient of `lift0 f` (resp. `lift1 f`) is the
1D Fourier coefficient of `1_I * f`. -/
lemma coeff_lift0_zero {f : ℝ → ℝ} (hf : Measurable f) (hf01 : ∀ u, f u ∈ Icc (0 : ℝ) 1) (k : ℤ) :
    charT2.coeff μT2 (fun z => (lift0 f z : ℂ)) (k, 0) =
      ∫ u in intervalI, conj (fourier k (u : Circle1)) * (f u : ℂ) := by
  unfold CharSystem.coeff charT2 μT2
  simp only [ContinuousMap.coe_mk, fourier_zero, mul_one]
  have hjoint : Integrable (fun p : Circle1 × Circle1 =>
      conj (fourier k p.1) * (lift0 f p : ℂ)) (μT.prod μT) := by
    refine ⟨((Complex.continuous_conj.measurable.comp ((fourier k).continuous.measurable.comp measurable_fst)).mul
      (Complex.continuous_ofReal.measurable.comp (measurable_lift0 hf hf01))).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun p => ?_)⟩
    rw [norm_mul, RCLike.norm_conj, fourier_apply, Circle.norm_coe, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (lift0_mem_Icc _ _).1]
    exact (lift0_mem_Icc _ _).2
  rw [MeasureTheory.integral_prod _ hjoint]
  have hinner : ∀ u : Circle1,
      (∫ v : Circle1, conj (fourier k u) * (lift0 f (u, v) : ℂ) ∂μT) =
        if liftU u ∈ intervalI then conj (fourier k u) * (f (liftU u) : ℂ) else 0 := by
    intro u
    rw [integral_const_mul]
    by_cases hu : liftU u ∈ intervalI
    · simp only [hu, ite_true]
      have hfun : (fun v : Circle1 => (lift0 f (u, v) : ℂ)) =
          (centeredArc (f (liftU u))).indicator (fun _ => (1 : ℂ)) := by
        ext v; simp only [lift0, hu, true_and, Set.indicator_apply]; split_ifs <;> simp
      rw [hfun, fourierCoeff_centeredArc_zero (hf01 _)]
    · simp only [hu, ite_false]
      have hfun : (fun v : Circle1 => (lift0 f (u, v) : ℂ)) = fun _ => 0 := by
        ext v; simp [lift0, hu]
      rw [hfun, integral_zero, mul_zero]
  simp_rw [hinner]
  rw [integral_muT_eq_Ioc]
  have hfun : EqOn
      (fun u : ℝ => if liftU (u : Circle1) ∈ intervalI
        then conj (fourier k (u : Circle1)) * (f (liftU (u : Circle1)) : ℂ) else 0)
      (intervalI.indicator (fun u : ℝ => conj (fourier k (u : Circle1)) * (f u : ℂ)))
      (Ioc (-(1 : ℝ) / 2) (1 / 2)) := by
    intro u hu
    dsimp only
    rw [liftU_coe hu]
    by_cases hI : u ∈ intervalI
    · simp only [hI, ite_true, Set.indicator_of_mem hI]
    · simp only [hI, ite_false, Set.indicator_of_notMem hI]
  rw [setIntegral_congr_fun measurableSet_Ioc hfun, setIntegral_indicator measurableSet_intervalI]
  have hsub : intervalI ⊆ Ioc (-(1 : ℝ) / 2) (1 / 2) := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rw [inter_eq_right.mpr hsub]

lemma coeff_lift1_zero {f : ℝ → ℝ} (hf : Measurable f) (hf01 : ∀ u, f u ∈ Icc (0 : ℝ) 1) (k : ℤ) :
    charT2.coeff μT2 (fun z => (lift1 f z : ℂ)) (k, 0) =
      ∫ u in intervalI, conj (fourier k (u : Circle1)) * (f u : ℂ) := by
  unfold CharSystem.coeff charT2 μT2
  simp only [ContinuousMap.coe_mk, fourier_zero, mul_one]
  have hjoint : Integrable (fun p : Circle1 × Circle1 =>
      conj (fourier k p.1) * (lift1 f p : ℂ)) (μT.prod μT) := by
    refine ⟨((Complex.continuous_conj.measurable.comp ((fourier k).continuous.measurable.comp measurable_fst)).mul
      (Complex.continuous_ofReal.measurable.comp (measurable_lift1 hf hf01))).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun p => ?_)⟩
    rw [norm_mul, RCLike.norm_conj, fourier_apply, Circle.norm_coe, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (lift1_mem_Icc _ _).1]
    exact (lift1_mem_Icc _ _).2
  rw [MeasureTheory.integral_prod _ hjoint]
  have hinner : ∀ u : Circle1,
      (∫ v : Circle1, conj (fourier k u) * (lift1 f (u, v) : ℂ) ∂μT) =
        if liftU u ∈ intervalI then conj (fourier k u) * (f (liftU u) : ℂ) else 0 := by
    intro u
    rw [integral_const_mul]
    by_cases hu : liftU u ∈ intervalI
    · simp only [hu, ite_true]
      have hfun : (fun v : Circle1 => (lift1 f (u, v) : ℂ)) =
          (antiCenteredArc (f (liftU u))).indicator (fun _ => (1 : ℂ)) := by
        ext v; simp only [lift1, hu, true_and, Set.indicator_apply]; split_ifs <;> simp
      rw [hfun, fourierCoeff_antiCenteredArc_zero (hf01 _)]
    · simp only [hu, ite_false]
      have hfun : (fun v : Circle1 => (lift1 f (u, v) : ℂ)) = fun _ => 0 := by
        ext v; simp [lift1, hu]
      rw [hfun, integral_zero, mul_zero]
  simp_rw [hinner]
  rw [integral_muT_eq_Ioc]
  have hfun : EqOn
      (fun u : ℝ => if liftU (u : Circle1) ∈ intervalI
        then conj (fourier k (u : Circle1)) * (f (liftU (u : Circle1)) : ℂ) else 0)
      (intervalI.indicator (fun u : ℝ => conj (fourier k (u : Circle1)) * (f u : ℂ)))
      (Ioc (-(1 : ℝ) / 2) (1 / 2)) := by
    intro u hu
    dsimp only
    rw [liftU_coe hu]
    by_cases hI : u ∈ intervalI
    · simp only [hI, ite_true, Set.indicator_of_mem hI]
    · simp only [hI, ite_false, Set.indicator_of_notMem hI]
  rw [setIntegral_congr_fun measurableSet_Ioc hfun, setIntegral_indicator measurableSet_intervalI]
  have hsub : intervalI ⊆ Ioc (-(1 : ℝ) / 2) (1 / 2) := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rw [inter_eq_right.mpr hsub]

/-! ### 5. Tail Bounds, Diagonal Frequency Extraction, `L²` Reconstruction, and Triple Pairing Convergence -/

/-- Elementary telescoping bound: `∑_{m=j}^{N-1} 1 / (m + 1)² ≤ 1 / j` for `1 ≤ j`. -/
private lemma sum_inv_succ_sq_le {j : ℕ} (hj : 1 ≤ j) (N : ℕ) :
    ∑ m ∈ Finset.Ico j N, (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (j : ℝ) := by
  have hterm : ∀ m ∈ Finset.Ico j N,
      (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
    intro m hm
    have hm1 : 1 ≤ m := hj.trans (Finset.mem_Ico.mp hm).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hdiff : 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) = 1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
      rw [div_sub_div _ _ hm_pos.ne' hm1_pos.ne']
      congr 1; push_cast; ring
    rw [hdiff]
    refine div_le_div_of_nonneg_left zero_le_one (mul_pos hm_pos hm1_pos) ?_
    rw [sq]
    gcongr
    have : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
    exact_mod_cast (show m ≤ m + 1 by omega)
  calc ∑ m ∈ Finset.Ico j N, (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2
      ≤ ∑ m ∈ Finset.Ico j N, (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum hterm
    _ ≤ 1 / (j : ℝ) := by
        induction N with
        | zero => simp
        | succ N _ =>
          by_cases hle : j ≤ N
          · rw [Finset.sum_Ico_succ_top hle]
            -- Prove directly by telescoping formula: for `j ≤ N`, sum equals `1/j - 1/N`.
            have htel : ∀ k : ℕ, j ≤ k →
                ∑ m ∈ Finset.Ico j k, (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) =
                  1 / (j : ℝ) - 1 / (k : ℝ) := by
              intro k hk
              induction k with
              | zero => omega
              | succ k ihk =>
                by_cases hjk : j ≤ k
                · rw [Finset.sum_Ico_succ_top hjk, ihk hjk]; ring
                · have hEq : j = k + 1 := by omega
                  subst hEq
                  simp
            rw [htel N hle]
            have hpos : 0 ≤ 1 / ((N + 1 : ℕ) : ℝ) := by positivity
            linarith
          · rw [Finset.Ico_eq_empty_of_le (by omega : N + 1 ≤ j), Finset.sum_empty]
            positivity

/-- Tail sum bound over integers `|l| > j`: `∑_{l ∈ S} 1 / (π * l)² ≤ 1 / j`. -/
lemma sum_inv_pi_sq_tail_le {j : ℕ} (hj : 1 ≤ j) (S : Finset ℤ)
    (hS : ∀ l ∈ S, (j : ℤ) < |l|) :
    ∑ l ∈ S, 1 / (Real.pi * (l : ℝ)) ^ 2 ≤ 1 / (j : ℝ) := by
  let M : ℕ := S.sup (fun l => l.natAbs) + 1
  let Spos := S.filter (fun l => 0 < l)
  let Sneg := S.filter (fun l => l < 0)
  have hnat_gt : ∀ l ∈ S, j < l.natAbs := fun l hl => by
    have h1 : (j : ℤ) < (l.natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact hS l hl
    exact_mod_cast h1
  have hpart : S = Spos ∪ Sneg := by
    ext l
    simp only [Finset.mem_union, Finset.mem_filter, Spos, Sneg]
    constructor
    · intro hl
      have hgt := hnat_gt l hl
      have hne : l ≠ 0 := by intro h0; subst h0; simp at hgt
      rcases lt_or_gt_of_ne hne with hlt | hgt'
      · exact Or.inr ⟨hl, hlt⟩
      · exact Or.inl ⟨hl, hgt'⟩
    · rintro (⟨hl, _⟩ | ⟨hl, _⟩) <;> exact hl
  have hdisj : Disjoint Spos Sneg := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hhalf (T : Finset ℤ) (hT : T ⊆ S) (hinj : ∀ l₁ ∈ T, ∀ l₂ ∈ T, l₁.natAbs = l₂.natAbs → l₁ = l₂) :
      ∑ l ∈ T, (1 : ℝ) / (l : ℝ) ^ 2 ≤ 1 / (j : ℝ) := by
    have hrew : ∑ l ∈ T, (1 : ℝ) / (l : ℝ) ^ 2 =
        ∑ m ∈ T.image (fun l => l.natAbs - 1), (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun l hl => ?_
        have hgt := hnat_gt l (hT hl)
        have hnat : 1 ≤ l.natAbs := by omega
        have hcast : (((l.natAbs - 1) + 1 : ℕ) : ℝ) = |(l : ℝ)| := by
          rw [Nat.sub_add_cancel hnat, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        rw [hcast, sq_abs]
      · intro l₁ hl₁ l₂ hl₂ heq
        dsimp only at heq
        have h1 : 1 ≤ l₁.natAbs := by have := hnat_gt l₁ (hT hl₁); omega
        have h2 : 1 ≤ l₂.natAbs := by have := hnat_gt l₂ (hT hl₂); omega
        exact hinj l₁ hl₁ l₂ hl₂ (by omega)
    rw [hrew]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun _ _ _ => by positivity)).trans
      (sum_inv_succ_sq_le hj M)
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hm
    have hlS : l ∈ S := hT hl
    have hgt := hnat_gt l hlS
    have hle : l.natAbs ≤ S.sup (fun x => x.natAbs) := Finset.le_sup (f := fun x : ℤ => x.natAbs) hlS
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hpos_le : ∑ l ∈ Spos, (1 : ℝ) / (l : ℝ) ^ 2 ≤ 1 / (j : ℝ) :=
    hhalf Spos (Finset.filter_subset _ _) fun l₁ h1 l₂ h2 heq => by
      have hp1 := (Finset.mem_filter.mp h1).2
      have hp2 := (Finset.mem_filter.mp h2).2
      omega
  have hneg_le : ∑ l ∈ Sneg, (1 : ℝ) / (l : ℝ) ^ 2 ≤ 1 / (j : ℝ) :=
    hhalf Sneg (Finset.filter_subset _ _) fun l₁ h1 l₂ h2 heq => by
      have hn1 := (Finset.mem_filter.mp h1).2
      have hn2 := (Finset.mem_filter.mp h2).2
      omega
  have hsum_Z : ∑ l ∈ S, (1 : ℝ) / (l : ℝ) ^ 2 ≤ 2 / (j : ℝ) := by
    rw [hpart, Finset.sum_union hdisj]
    have h2j : 1 / (j : ℝ) + 1 / (j : ℝ) = 2 / (j : ℝ) := by ring
    linarith
  have hfactor : ∑ l ∈ S, 1 / (Real.pi * (l : ℝ)) ^ 2 =
      (1 / Real.pi ^ 2) * ∑ l ∈ S, (1 : ℝ) / (l : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_pow]; ring
  rw [hfactor]
  have hpi2 : (2 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hpi2_pos : 0 < Real.pi ^ 2 := by positivity
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  calc (1 / Real.pi ^ 2) * ∑ l ∈ S, (1 : ℝ) / (l : ℝ) ^ 2
      ≤ (1 / Real.pi ^ 2) * (2 / (j : ℝ)) := by gcongr
    _ = (2 / Real.pi ^ 2) * (1 / (j : ℝ)) := by ring
    _ ≤ 1 * (1 / (j : ℝ)) := by
        gcongr
        rw [div_le_one hpi2_pos]
        exact hpi2
    _ = 1 / (j : ℝ) := one_mul _

/-- Uniform tail bound for the triple Fourier sum `∑' p, cA p * cC p * conj (cB p)` outside
`F × [-j, j]`: holds simultaneously on `ℤ × ℤ` and on `Γ × ℤ`. -/
lemma norm_tsum_triple_sub_finset_le {α : Type*}
    (cA cB cC : α × ℤ → ℂ) (T : ℂ)
    (hsum : HasSum (fun p : α × ℤ => cA p * cC p * conj (cB p)) T)
    (hA1 : ∀ p, ‖cA p‖ ≤ 1)
    (hB2 : ∀ S : Finset (α × ℤ), ∑ p ∈ S, ‖cB p‖ ^ 2 ≤ 1)
    (hC2 : ∀ S : Finset (α × ℤ), ∑ p ∈ S, ‖cC p‖ ^ 2 ≤ 1)
    (hBl : ∀ l : ℤ, l ≠ 0 → ∀ F : Finset α, ∑ k ∈ F, ‖cB (k, l)‖ ^ 2 ≤ 1 / (Real.pi * (l : ℝ)) ^ 2)
    (hCl : ∀ l : ℤ, l ≠ 0 → ∀ F : Finset α, ∑ k ∈ F, ‖cC (k, l)‖ ^ 2 ≤ 1 / (Real.pi * (l : ℝ)) ^ 2)
    {j : ℕ} (hj : 1 ≤ j) (F : Finset α)
    (hF : ∀ k ∉ F, ∀ l : ℤ, ‖cA (k, l)‖ ≤ 1 / (j : ℝ)) :
    ‖T - ∑ p ∈ F ×ˢ Finset.Icc (-(j : ℤ)) (j : ℤ), cA p * cC p * conj (cB p)‖ ≤ 2 / (j : ℝ) := by
  let E : Finset (α × ℤ) := F ×ˢ Finset.Icc (-(j : ℤ)) (j : ℤ)
  let f : α × ℤ → ℂ := fun p => cA p * cC p * conj (cB p)
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Show `‖T - ∑ p ∈ E, f p‖ ≤ 2 / j + ε` for every `ε > 0`.
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hsum' : Tendsto (fun s : Finset (α × ℤ) => ∑ p ∈ s, f p) atTop (𝓝 T) := hsum
  obtain ⟨S₀, hS₀⟩ := Metric.tendsto_atTop.mp hsum' ε hε
  let S : Finset (α × ℤ) := S₀ ∪ E
  have hS_dist : ‖(∑ p ∈ S, f p) - T‖ < ε := by
    simpa [dist_eq_norm] using hS₀ S Finset.subset_union_left
  have hsplit : (∑ p ∈ S, f p) - (∑ p ∈ E, f p) = ∑ p ∈ S \ E, f p := by
    rw [sub_eq_iff_eq_add, ← Finset.sum_sdiff (s₁ := E) (s₂ := S) Finset.subset_union_right]
  -- Bound `∑ p ∈ S \ E, ‖f p‖ ≤ 2 / j` by splitting into `|l| ≤ j` and `|l| > j`.
  let R := S \ E
  let R₁ := R.filter (fun p => |p.2| ≤ (j : ℤ))
  let R₂ := R.filter (fun p => (j : ℤ) < |p.2|)
  have hR_part : R = R₁ ∪ R₂ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, R₁, R₂]
    constructor
    · intro hp
      rcases le_or_gt |p.2| (j : ℤ) with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hR_disj : Disjoint R₁ R₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => not_lt.mpr h1 h2
  have hR₁_le : ∑ p ∈ R₁, ‖f p‖ ≤ 1 / (j : ℝ) := by
    have hterm : ∀ p ∈ R₁, ‖f p‖ ≤ (1 / (2 * (j : ℝ))) * (‖cC p‖ ^ 2 + ‖cB p‖ ^ 2) := by
      intro p hp
      have hpR : p ∈ R := (Finset.mem_filter.mp hp).1
      have hpl : |p.2| ≤ (j : ℤ) := (Finset.mem_filter.mp hp).2
      have hp_notE : p ∉ E := (Finset.mem_sdiff.mp hpR).2
      have hpk : p.1 ∉ F := by
        intro hk
        apply hp_notE
        exact Finset.mem_product.mpr ⟨hk, Finset.mem_Icc.mpr (abs_le.mp hpl)⟩
      have hAp : ‖cA p‖ ≤ 1 / (j : ℝ) := hF p.1 hpk p.2
      have hCB : ‖cC p‖ * ‖cB p‖ ≤ (‖cC p‖ ^ 2 + ‖cB p‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖cC p‖ - ‖cB p‖)]
      dsimp only [f]
      rw [norm_mul, norm_mul, RCLike.norm_conj, mul_assoc]
      calc ‖cA p‖ * (‖cC p‖ * ‖cB p‖)
          ≤ (1 / (j : ℝ)) * ((‖cC p‖ ^ 2 + ‖cB p‖ ^ 2) / 2) :=
            mul_le_mul hAp hCB (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
        _ = (1 / (2 * (j : ℝ))) * (‖cC p‖ ^ 2 + ‖cB p‖ ^ 2) := by ring
    calc ∑ p ∈ R₁, ‖f p‖
        ≤ ∑ p ∈ R₁, (1 / (2 * (j : ℝ))) * (‖cC p‖ ^ 2 + ‖cB p‖ ^ 2) := Finset.sum_le_sum hterm
      _ = (1 / (2 * (j : ℝ))) * ((∑ p ∈ R₁, ‖cC p‖ ^ 2) + (∑ p ∈ R₁, ‖cB p‖ ^ 2)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ (1 / (2 * (j : ℝ))) * (1 + 1) := by
          gcongr
          · exact hC2 R₁
          · exact hB2 R₁
      _ = 1 / (j : ℝ) := by ring
  have hR₂_le : ∑ p ∈ R₂, ‖f p‖ ≤ 1 / (j : ℝ) := by
    let Lset : Finset ℤ := R₂.image Prod.snd
    have hLgt : ∀ l ∈ Lset, (j : ℤ) < |l| := fun l hl => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hl
      exact (Finset.mem_filter.mp hp).2
    -- Group `R₂` by second coordinate `l ∈ Lset`.
    have hfiber : ∑ p ∈ R₂, ‖f p‖ =
        ∑ l ∈ Lset, ∑ p ∈ R₂.filter (fun q => q.2 = l), ‖f p‖ := by
      exact (Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (fun p hp => Finset.mem_image_of_mem _ hp) _).symm
    rw [hfiber]
    have hslice : ∀ l ∈ Lset,
        ∑ p ∈ R₂.filter (fun q => q.2 = l), ‖f p‖ ≤ 1 / (Real.pi * (l : ℝ)) ^ 2 := by
      intro l hl
      have hlj : (j : ℤ) < |l| := hLgt l hl
      have hl0 : l ≠ 0 := by intro h0; subst h0; simp at hlj; omega
      let Kl : Finset α := (R₂.filter (fun q => q.2 = l)).image Prod.fst
      have hterm : ∀ p ∈ R₂.filter (fun q => q.2 = l),
          ‖f p‖ ≤ (1 / 2 : ℝ) * (‖cC (p.1, l)‖ ^ 2 + ‖cB (p.1, l)‖ ^ 2) := by
        intro p hp
        have hpl : p.2 = l := (Finset.mem_filter.mp hp).2
        have hpeq : p = (p.1, l) := Prod.ext rfl hpl
        dsimp only [f]
        rw [hpeq, norm_mul, norm_mul, RCLike.norm_conj, mul_assoc]
        have hCB : ‖cC (p.1, l)‖ * ‖cB (p.1, l)‖ ≤ (‖cC (p.1, l)‖ ^ 2 + ‖cB (p.1, l)‖ ^ 2) / 2 := by
          nlinarith [sq_nonneg (‖cC (p.1, l)‖ - ‖cB (p.1, l)‖)]
        calc ‖cA (p.1, l)‖ * (‖cC (p.1, l)‖ * ‖cB (p.1, l)‖)
            ≤ 1 * ((‖cC (p.1, l)‖ ^ 2 + ‖cB (p.1, l)‖ ^ 2) / 2) :=
              mul_le_mul (hA1 _) hCB (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
          _ = (1 / 2 : ℝ) * (‖cC (p.1, l)‖ ^ 2 + ‖cB (p.1, l)‖ ^ 2) := by ring
      have hsum_img : ∑ p ∈ R₂.filter (fun q => q.2 = l),
            ((1 / 2 : ℝ) * (‖cC (p.1, l)‖ ^ 2 + ‖cB (p.1, l)‖ ^ 2)) =
          ∑ k ∈ Kl, ((1 / 2 : ℝ) * (‖cC (k, l)‖ ^ 2 + ‖cB (k, l)‖ ^ 2)) := by
        rw [Finset.sum_image]
        intro p₁ hp₁ p₂ hp₂ heq
        exact Prod.ext heq ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
      calc ∑ p ∈ R₂.filter (fun q => q.2 = l), ‖f p‖
          ≤ ∑ p ∈ R₂.filter (fun q => q.2 = l), ((1 / 2 : ℝ) * (‖cC (p.1, l)‖ ^ 2 + ‖cB (p.1, l)‖ ^ 2)) :=
            Finset.sum_le_sum hterm
        _ = (1 / 2 : ℝ) * ((∑ k ∈ Kl, ‖cC (k, l)‖ ^ 2) + (∑ k ∈ Kl, ‖cB (k, l)‖ ^ 2)) := by
            rw [hsum_img, ← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ (1 / 2 : ℝ) * (1 / (Real.pi * (l : ℝ)) ^ 2 + 1 / (Real.pi * (l : ℝ)) ^ 2) := by
            gcongr
            · exact hCl l hl0 Kl
            · exact hBl l hl0 Kl
        _ = 1 / (Real.pi * (l : ℝ)) ^ 2 := by ring
    exact (Finset.sum_le_sum hslice).trans (sum_inv_pi_sq_tail_le hj Lset hLgt)
  have htail : ‖(∑ p ∈ S, f p) - (∑ p ∈ E, f p)‖ ≤ 2 / (j : ℝ) := by
    rw [hsplit]
    calc ‖∑ p ∈ R, f p‖ ≤ ∑ p ∈ R, ‖f p‖ := norm_sum_le R f
      _ = (∑ p ∈ R₁, ‖f p‖) + (∑ p ∈ R₂, ‖f p‖) := by rw [hR_part, Finset.sum_union hR_disj]
      _ ≤ 1 / (j : ℝ) + 1 / (j : ℝ) := add_le_add hR₁_le hR₂_le
      _ = 2 / (j : ℝ) := by ring
  have htri : ‖T - ∑ p ∈ E, f p‖ ≤ ‖(∑ p ∈ S, f p) - (∑ p ∈ E, f p)‖ + ‖(∑ p ∈ S, f p) - T‖ := by
    have heq : T - ∑ p ∈ E, f p = ((∑ p ∈ S, f p) - ∑ p ∈ E, f p) - ((∑ p ∈ S, f p) - T) := by ring
    rw [heq]
    exact norm_sub_le _ _
  linarith

/-- Finite set of large horizontal frequencies for three `[0, 1]`-valued functions on `Circle1 × Circle1`. -/
private lemma exists_large_freq_finset (A B C : Circle1 × Circle1 → ℝ)
    (hAm : Measurable A) (hBm : Measurable B) (hCm : Measurable C)
    (hA01 : ∀ z, A z ∈ Icc (0 : ℝ) 1) (hB01 : ∀ z, B z ∈ Icc (0 : ℝ) 1)
    (hC01 : ∀ z, C z ∈ Icc (0 : ℝ) 1) {j : ℕ} (hj : 1 ≤ j) :
    ∃ K : Finset ℤ, K.card ≤ 3 * j ^ 2 ∧
      ∀ k ∉ K, ∀ l : ℤ,
        ‖charT2.coeff μT2 (fun z => (A z : ℂ)) (k, l)‖ < 1 / (j : ℝ) ∧
        ‖charT2.coeff μT2 (fun z => (B z : ℂ)) (k, l)‖ < 1 / (j : ℝ) ∧
        ‖charT2.coeff μT2 (fun z => (C z : ℂ)) (k, l)‖ < 1 / (j : ℝ) := by
  let cA := charT2.coeff μT2 (fun z => (A z : ℂ))
  let cB := charT2.coeff μT2 (fun z => (B z : ℂ))
  let cC := charT2.coeff μT2 (fun z => (C z : ℂ))
  have hL2 (F : Circle1 × Circle1 → ℝ) (hFm : Measurable F) (hF01 : ∀ z, F z ∈ Icc (0 : ℝ) 1)
      (S : Finset (ℤ × ℤ)) :
      ∑ p ∈ S, ‖charT2.coeff μT2 (fun z => (F z : ℂ)) p‖ ^ 2 ≤ 1 := by
    let fC : Circle1 × Circle1 → ℂ := fun z => (F z : ℂ)
    have hfCm : Measurable fC := Complex.continuous_ofReal.measurable.comp hFm
    have hfC1 : ∀ z, ‖fC z‖ ≤ 1 := fun z => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hF01 z).1]; exact (hF01 z).2
    let fLp := CharSystem.toLp2 μT2 hfCm hfC1
    have hparseval := charT2.hasSum_sq_coeff μT2 fLp
    have hcoeff : ∀ p, charT2.coeff μT2 fLp p = charT2.coeff μT2 fC p :=
      fun p => charT2.coeff_toLp2 μT2 hfCm hfC1 p
    have hint_le : ∫ z, ‖fLp z‖ ^ 2 ∂μT2 ≤ 1 := by
      have hae : (fLp : Circle1 × Circle1 → ℂ) =ᵐ[μT2] fC :=
        (MemLp.of_bound (μ := μT2) hfCm.aestronglyMeasurable 1 (Eventually.of_forall hfC1)).coeFn_toLp
      calc ∫ z, ‖fLp z‖ ^ 2 ∂μT2 = ∫ z, ‖fC z‖ ^ 2 ∂μT2 := by
            refine integral_congr_ae ?_; filter_upwards [hae] with z hz; rw [hz]
        _ ≤ ∫ _ : Circle1 × Circle1, (1 : ℝ) ∂μT2 := by
            refine integral_mono ?_ (integrable_const 1) fun z => ?_
            · exact ⟨(hfCm.norm.pow_const 2).aestronglyMeasurable,
                HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun z => by
                  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
                  nlinarith [norm_nonneg (fC z), hfC1 z])⟩
            · nlinarith [norm_nonneg (fC z), hfC1 z]
        _ = 1 := by simp
    have hsum_le : ∑ p ∈ S, ‖charT2.coeff μT2 fLp p‖ ^ 2 ≤ ∫ z, ‖fLp z‖ ^ 2 ∂μT2 := by
      rw [← hparseval.tsum_eq]
      exact hparseval.summable.sum_le_tsum S (fun _ _ => sq_nonneg _)
    simp_rw [hcoeff] at hsum_le
    exact hsum_le.trans hint_le
  let bad : Set (ℤ × ℤ) := {p | 1 / (j : ℝ) ≤ max ‖cA p‖ (max ‖cB p‖ ‖cC p‖)}
  have hcard_le : ∀ T : Finset (ℤ × ℤ), (T : Set (ℤ × ℤ)) ⊆ bad → T.card ≤ 3 * j ^ 2 := by
    intro T hT
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hterm : ∀ p ∈ T, 1 / (j : ℝ) ^ 2 ≤ ‖cA p‖ ^ 2 + ‖cB p‖ ^ 2 + ‖cC p‖ ^ 2 := by
      intro p hp
      have hbp : 1 / (j : ℝ) ≤ max ‖cA p‖ (max ‖cB p‖ ‖cC p‖) := hT hp
      have hsq : 1 / (j : ℝ) ^ 2 ≤ (max ‖cA p‖ (max ‖cB p‖ ‖cC p‖)) ^ 2 := by
        rw [← one_div_pow]
        exact pow_le_pow_left₀ (by positivity) hbp 2
      rcases max_choice ‖cA p‖ (max ‖cB p‖ ‖cC p‖) with h1 | h1
      · rw [h1] at hsq; nlinarith [sq_nonneg ‖cB p‖, sq_nonneg ‖cC p‖]
      · rw [h1] at hsq
        rcases max_choice ‖cB p‖ ‖cC p‖ with h2 | h2
        · rw [h2] at hsq; nlinarith [sq_nonneg ‖cA p‖, sq_nonneg ‖cC p‖]
        · rw [h2] at hsq; nlinarith [sq_nonneg ‖cA p‖, sq_nonneg ‖cB p‖]
    have hsum1 : (T.card : ℝ) * (1 / (j : ℝ) ^ 2) ≤ 3 := by
      calc (T.card : ℝ) * (1 / (j : ℝ) ^ 2) = ∑ _p ∈ T, (1 / (j : ℝ) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ T, (‖cA p‖ ^ 2 + ‖cB p‖ ^ 2 + ‖cC p‖ ^ 2) := Finset.sum_le_sum hterm
        _ = (∑ p ∈ T, ‖cA p‖ ^ 2) + (∑ p ∈ T, ‖cB p‖ ^ 2) + (∑ p ∈ T, ‖cC p‖ ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ ≤ 1 + 1 + 1 := add_le_add (add_le_add (hL2 A hAm hA01 T) (hL2 B hBm hB01 T)) (hL2 C hCm hC01 T)
        _ = 3 := by norm_num
    have hcardR : (T.card : ℝ) ≤ (3 * j ^ 2 : ℕ) := by
      have hj2 : (0 : ℝ) < (j : ℝ) ^ 2 := sq_pos_of_pos hj_pos
      have h1 : (T.card : ℝ) ≤ 3 * (j : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_right hsum1 hj2.le
        rw [mul_assoc, one_div_mul_cancel hj2.ne', mul_one] at this
        exact this
      exact_mod_cast h1
    exact_mod_cast hcardR
  have hbad_fin : bad.Finite := by
    by_contra hinf
    obtain ⟨T, hTsub, hTcard⟩ := Set.Infinite.exists_subset_card_eq hinf (3 * j ^ 2 + 1)
    have hle := hcard_le T hTsub
    omega
  let K : Finset ℤ := hbad_fin.toFinset.image Prod.fst
  refine ⟨K, (Finset.card_image_le).trans (hcard_le hbad_fin.toFinset (by simp)), fun k hk l => ?_⟩
  have hnotbad : (k, l) ∉ bad := by
    intro hmem
    apply hk
    exact Finset.mem_image.mpr ⟨(k, l), hbad_fin.mem_toFinset.mpr hmem, rfl⟩
  have hlt : max ‖cA (k, l)‖ (max ‖cB (k, l)‖ ‖cC (k, l)‖) < 1 / (j : ℝ) := not_le.mp hnotbad
  exact ⟨(le_max_left _ _).trans_lt hlt,
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hlt,
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hlt⟩

/-- Reconstruction of a `[0, 1]`-valued measurable function on `CompactDual Γ × Circle1`
whose Fourier coefficients are the pointwise limits of those of `F_n (φ n)` along `rep`. -/
lemma reconstruct_real_on_dual (Γ : AddSubgroup EventualInt) [Countable Γ]
    (μG : Measure (CompactDual Γ)) [μG.IsAddHaarMeasure] [IsProbabilityMeasure μG]
    (F_n : ℕ → Circle1 × Circle1 → ℝ) (hFm : ∀ n, Measurable (F_n n))
    (hF01 : ∀ n z, F_n n z ∈ Icc (0 : ℝ) 1)
    (rep : Γ → ℕ → ℤ)
    (hrep_ne : ∀ g₁ g₂ : Γ, g₁ ≠ g₂ → ∀ᶠ n in atTop, rep g₁ n ≠ rep g₂ n)
    (hrep_sub : ∀ g₁ g₂ : Γ, ∀ᶠ n in atTop, rep (g₁ - g₂) n = rep g₁ n - rep g₂ n)
    (c : Γ × ℤ → ℂ)
    (hc_lim : ∀ g : Γ, ∀ l : ℤ,
      Tendsto (fun n => charT2.coeff μT2 (fun z => (F_n n z : ℂ)) (rep g n, l)) atTop (𝓝 (c (g, l)))) :
    ∃ F : CompactDual Γ × Circle1 → ℝ,
      Measurable F ∧ (∀ x, F x ∈ Icc (0 : ℝ) 1) ∧
      ∀ p : Γ × ℤ, (charDualProd Γ).coeff (μG.prod μT) (fun x => (F x : ℂ)) p = c p := by
  let μX : Measure (CompactDual Γ × Circle1) := μG.prod μT
  have : μX.IsAddHaarMeasure := by unfold μX; infer_instance
  have : IsProbabilityMeasure μX := by unfold μX; infer_instance
  -- Step 1: Parseval bound `∑_{p ∈ S} ‖c p‖² ≤ 1` for every finite `S : Finset (Γ × ℤ)`.
  have hsum_le1 : ∀ S : Finset (Γ × ℤ), ∑ p ∈ S, ‖c p‖ ^ 2 ≤ 1 := by
    intro S
    let Gfin : Finset Γ := S.image Prod.fst
    have hinj_ev : ∀ᶠ n in atTop, ∀ g₁ ∈ Gfin, ∀ g₂ ∈ Gfin, g₁ ≠ g₂ → rep g₁ n ≠ rep g₂ n := by
      rw [Filter.eventually_all_finset]
      intro g₁ _
      rw [Filter.eventually_all_finset]
      intro g₂ _
      by_cases h : g₁ = g₂
      · exact Eventually.of_forall fun _ hne => False.elim (hne h)
      · filter_upwards [hrep_ne g₁ g₂ h] with n hn _ using hn
    have hlim_sum : Tendsto
        (fun n => ∑ p ∈ S, ‖charT2.coeff μT2 (fun z => (F_n n z : ℂ)) (rep p.1 n, p.2)‖ ^ 2)
        atTop (𝓝 (∑ p ∈ S, ‖c p‖ ^ 2)) :=
      tendsto_finsetSum S fun p _ => ((hc_lim p.1 p.2).norm).pow 2
    refine le_of_tendsto hlim_sum ?_
    filter_upwards [hinj_ev] with n hinj
    have hmap_inj : Set.InjOn (fun p : Γ × ℤ => (rep p.1 n, p.2)) (S : Set (Γ × ℤ)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      have h2 : p₁.2 = p₂.2 := congrArg (Prod.snd : ℤ × ℤ → ℤ) heq
      have h1 : p₁.1 = p₂.1 := by
        by_contra hne
        exact hinj p₁.1 (Finset.mem_image_of_mem _ hp₁) p₂.1 (Finset.mem_image_of_mem _ hp₂) hne
          (congrArg (Prod.fst : ℤ × ℤ → ℤ) heq)
      exact Prod.ext h1 h2
    let Sn : Finset (ℤ × ℤ) := S.image (fun p => (rep p.1 n, p.2))
    have hEq_sum : ∑ p ∈ S, ‖charT2.coeff μT2 (fun z => (F_n n z : ℂ)) (rep p.1 n, p.2)‖ ^ 2 =
        ∑ q ∈ Sn, ‖charT2.coeff μT2 (fun z => (F_n n z : ℂ)) q‖ ^ 2 :=
      (Finset.sum_image (f := fun q => ‖charT2.coeff μT2 (fun z => (F_n n z : ℂ)) q‖ ^ 2) hmap_inj).symm
    rw [hEq_sum]
    let fC : Circle1 × Circle1 → ℂ := fun z => (F_n n z : ℂ)
    have hfCm : Measurable fC := Complex.continuous_ofReal.measurable.comp (hFm n)
    have hfC1 : ∀ z, ‖fC z‖ ≤ 1 := fun z => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hF01 n z).1]; exact (hF01 n z).2
    let fLp := CharSystem.toLp2 μT2 hfCm hfC1
    have hparseval := charT2.hasSum_sq_coeff μT2 fLp
    have hcoeff : ∀ q, charT2.coeff μT2 fLp q = charT2.coeff μT2 fC q :=
      fun q => charT2.coeff_toLp2 μT2 hfCm hfC1 q
    have hint_le : ∫ z, ‖fLp z‖ ^ 2 ∂μT2 ≤ 1 := by
      have hae : (fLp : Circle1 × Circle1 → ℂ) =ᵐ[μT2] fC :=
        (MemLp.of_bound (μ := μT2) hfCm.aestronglyMeasurable 1 (Eventually.of_forall hfC1)).coeFn_toLp
      calc ∫ z, ‖fLp z‖ ^ 2 ∂μT2 = ∫ z, ‖fC z‖ ^ 2 ∂μT2 := by
            refine integral_congr_ae ?_; filter_upwards [hae] with z hz; rw [hz]
        _ ≤ ∫ _ : Circle1 × Circle1, (1 : ℝ) ∂μT2 := by
            refine integral_mono ?_ (integrable_const 1) fun z => ?_
            · exact ⟨(hfCm.norm.pow_const 2).aestronglyMeasurable,
                HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun z => by
                  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
                  nlinarith [norm_nonneg (fC z), hfC1 z])⟩
            · nlinarith [norm_nonneg (fC z), hfC1 z]
        _ = 1 := by simp
    have hsum_Sn : ∑ q ∈ Sn, ‖charT2.coeff μT2 fLp q‖ ^ 2 ≤ ∫ z, ‖fLp z‖ ^ 2 ∂μT2 := by
      rw [← hparseval.tsum_eq]
      exact hparseval.summable.sum_le_tsum Sn (fun _ _ => sq_nonneg _)
    simp_rw [hcoeff] at hsum_Sn
    exact hsum_Sn.trans hint_le
  -- Step 2: Reconstruct `FLp : Lp ℂ 2 μX` with Fourier coefficients `c`.
  have hc_mem : Memℓp c 2 := by
    refine memℓp_gen' (C := 1) fun s => ?_
    have h2 : ENNReal.toReal 2 = (2 : ℝ) := by norm_num
    simp_rw [h2, Real.rpow_two]
    exact hsum_le1 s
  let cl2 : lp (fun _ : Γ × ℤ => ℂ) 2 := ⟨c, hc_mem⟩
  let FLp : Lp ℂ 2 μX := ((charDualProd Γ).basis μX).repr.symm cl2
  have hFLp_coeff : ∀ p : Γ × ℤ, (charDualProd Γ).coeff μX FLp p = c p := fun p => by
    rw [← (charDualProd Γ).basis_repr μX FLp p]
    change (((charDualProd Γ).basis μX).repr (((charDualProd Γ).basis μX).repr.symm cl2)) p = c p
    rw [LinearIsometryEquiv.apply_symm_apply]
  -- Step 3: For every trig polynomial `P = ∑ p ∈ S, α p • ch p`, `∫ ‖P‖² * FLp` is real and in `[0, ∫ ‖P‖²]`.
  have htrig : ∀ (S : Finset (Γ × ℤ)) (α : Γ × ℤ → ℂ),
      let P : C(CompactDual Γ × Circle1, ℂ) := ∑ p ∈ S, α p • (charDualProd Γ).ch p
      (∫ x, ((‖P x‖ ^ 2 : ℝ) : ℂ) * FLp x ∂μX).im = 0 ∧
      0 ≤ (∫ x, ((‖P x‖ ^ 2 : ℝ) : ℂ) * FLp x ∂μX).re ∧
      (∫ x, ((‖P x‖ ^ 2 : ℝ) : ℂ) * FLp x ∂μX).re ≤ ∫ x, ‖P x‖ ^ 2 ∂μX := by
    intro S α P
    have hFLp_int : Integrable (FLp : CompactDual Γ × Circle1 → ℂ) μX :=
      (Lp.memLp FLp).integrable one_le_two
    -- Expand `‖P x‖² = ∑ p ∈ S, ∑ q ∈ S, conj (α p) * α q * conj (ch (p - q) x)`.
    have hP_sq : ∀ x, ((‖P x‖ ^ 2 : ℝ) : ℂ) =
        ∑ p ∈ S, ∑ q ∈ S, conj (α p) * α q * conj ((charDualProd Γ).ch (p - q) x) := by
      intro x
      have h1 : ((‖P x‖ ^ 2 : ℝ) : ℂ) = conj (P x) * P x := by
        rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]
      rw [h1]
      have hPx : P x = ∑ p ∈ S, α p * (charDualProd Γ).ch p x := by
        simp [P, ContinuousMap.coe_sum, Finset.sum_apply]
      rw [hPx, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_mul, sub_eq_add_neg, (charDualProd Γ).ch_add, (charDualProd Γ).ch_neg,
        map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
    have hLHS_eq : ∫ x, ((‖P x‖ ^ 2 : ℝ) : ℂ) * FLp x ∂μX =
        ∑ p ∈ S, ∑ q ∈ S, conj (α p) * α q * c (p - q) := by
      have hfun : (fun x => ((‖P x‖ ^ 2 : ℝ) : ℂ) * FLp x) =
          fun x => ∑ p ∈ S, ∑ q ∈ S, (conj (α p) * α q) * (conj ((charDualProd Γ).ch (p - q) x) * FLp x) := by
        ext x
        rw [hP_sq x, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => by ring
      rw [hfun]
      have hint_term (p q : Γ × ℤ) :
          Integrable (fun x => (conj (α p) * α q) * (conj ((charDualProd Γ).ch (p - q) x) * FLp x)) μX := by
        refine (hFLp_int.norm.const_mul ‖conj (α p) * α q‖).mono' ?_ (Eventually.of_forall fun x => ?_)
        · exact ((continuous_const.mul (Complex.continuous_conj.comp
            ((charDualProd Γ).ch (p - q)).continuous)).aestronglyMeasurable.mul
            hFLp_int.aestronglyMeasurable).congr (Eventually.of_forall fun x => by
              change (conj (α p) * α q * conj ((charDualProd Γ).ch (p - q) x)) * FLp x = _
              ring)
        · simp only [norm_mul, RCLike.norm_conj, (charDualProd Γ).ch_norm_eq_one, one_mul, le_rfl]
      rw [integral_finsetSum S (fun p _ => integrable_finsetSum S fun q _ => hint_term p q)]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [integral_finsetSum S (fun q _ => hint_term p q)]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [integral_const_mul, ← hFLp_coeff (p - q)]; rfl
    have hnormP_eq : ∫ x, ‖P x‖ ^ 2 ∂μX = ∑ p ∈ S, ‖α p‖ ^ 2 := by
      have hC : ((∫ x, ‖P x‖ ^ 2 ∂μX : ℝ) : ℂ) = ((∑ p ∈ S, ‖α p‖ ^ 2 : ℝ) : ℂ) := by
        have hof : ∫ x, ((‖P x‖ ^ 2 : ℝ) : ℂ) ∂μX = ((∫ x, ‖P x‖ ^ 2 ∂μX : ℝ) : ℂ) := integral_ofReal
        rw [← hof]
        have hfun : (fun x => ((‖P x‖ ^ 2 : ℝ) : ℂ)) =
            fun x => ∑ p ∈ S, ∑ q ∈ S, (conj (α p) * α q) * (charDualProd Γ).ch (q - p) x := by
          ext x
          rw [hP_sq x]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          rw [← (charDualProd Γ).ch_neg, neg_sub]
        rw [hfun]
        have hint_t (p q : Γ × ℤ) :
            Integrable (fun x => (conj (α p) * α q) * (charDualProd Γ).ch (q - p) x) μX :=
          (continuous_const.mul ((charDualProd Γ).ch (q - p)).continuous).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [integral_finsetSum S (fun p _ => integrable_finsetSum S fun q _ => hint_t p q)]
        simp_rw [integral_finsetSum S (fun q _ => hint_t _ q), integral_const_mul,
          (charDualProd Γ).integral_ch μX]
        push_cast
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.sum_eq_single p]
        · simp [mul_comm, Complex.mul_conj']
        · intro q _ hqp
          have hne : q - p ≠ 0 := sub_ne_zero.mpr hqp
          simp only [hne, ite_false, mul_zero]
        · intro hnp; exact False.elim (hnp hp)
      exact Complex.ofReal_injective hC
    -- Approximate via `P_n` on `Circle1 × Circle1`!
    let P_n : ℕ → Circle1 × Circle1 → ℂ := fun n z =>
      ∑ p ∈ S, α p * charT2.ch (rep p.1 n, p.2) z
    have hsub_ev : ∀ᶠ n in atTop, ∀ p ∈ S, ∀ q ∈ S,
        rep (p.1 - q.1) n = rep p.1 n - rep q.1 n ∧
        (p.1 ≠ q.1 → rep p.1 n ≠ rep q.1 n) := by
      rw [Filter.eventually_all_finset]; intro p _
      rw [Filter.eventually_all_finset]; intro q _
      by_cases h : p.1 = q.1
      · filter_upwards [hrep_sub p.1 q.1] with n hn
        exact ⟨hn, fun hne => False.elim (hne h)⟩
      · filter_upwards [hrep_sub p.1 q.1, hrep_ne p.1 q.1 h] with n hn1 hn2
        exact ⟨hn1, fun _ => hn2⟩
    have hPn_int : ∀ᶠ n in atTop,
        (∫ z, ((‖P_n n z‖ ^ 2 : ℝ) : ℂ) * (F_n n z : ℂ) ∂μT2 =
          ∑ p ∈ S, ∑ q ∈ S, conj (α p) * α q *
            charT2.coeff μT2 (fun z => (F_n n z : ℂ)) (rep (p.1 - q.1) n, p.2 - q.2)) ∧
        (∫ z, ‖P_n n z‖ ^ 2 ∂μT2 = ∑ p ∈ S, ‖α p‖ ^ 2) := by
      filter_upwards [hsub_ev] with n hsub
      constructor
      · have hsq : ∀ z, ((‖P_n n z‖ ^ 2 : ℝ) : ℂ) * (F_n n z : ℂ) =
            ∑ p ∈ S, ∑ q ∈ S, (conj (α p) * α q) *
              (conj (charT2.ch (rep (p.1 - q.1) n, p.2 - q.2) z) * (F_n n z : ℂ)) := by
          intro z
          have h1 : ((‖P_n n z‖ ^ 2 : ℝ) : ℂ) = conj (P_n n z) * P_n n z := by
            rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]
          rw [h1]
          dsimp only [P_n]
          rw [map_sum, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun q hq => ?_
          have hrep := (hsub p hp q hq).1
          rw [hrep]
          have hch : conj (charT2.ch (rep p.1 n - rep q.1 n, p.2 - q.2) z) =
              conj (charT2.ch (rep p.1 n, p.2) z) * charT2.ch (rep q.1 n, q.2) z := by
            have hsubp : (rep p.1 n - rep q.1 n, p.2 - q.2) =
                (rep p.1 n, p.2) + -(rep q.1 n, q.2) := by ext <;> simp [sub_eq_add_neg]
            rw [hsubp, charT2.ch_add, charT2.ch_neg, map_mul, RingHomCompTriple.comp_apply,
              RingHom.id_apply]
          rw [hch, map_mul]; ring
        have hint_t (p q : Γ × ℤ) : Integrable (fun z => (conj (α p) * α q) *
            (conj (charT2.ch (rep (p.1 - q.1) n, p.2 - q.2) z) * (F_n n z : ℂ))) μT2 := by
          refine ⟨(continuous_const.measurable.mul
            ((Complex.continuous_conj.measurable.comp (charT2.ch _).continuous.measurable).mul
              (Complex.continuous_ofReal.measurable.comp (hFm n)))).aestronglyMeasurable,
            HasFiniteIntegral.of_bounded (C := ‖conj (α p) * α q‖) (Eventually.of_forall fun z => ?_)⟩
          have h1 : ‖(conj (α p) * α q) *
              (conj (charT2.ch (rep (p.1 - q.1) n, p.2 - q.2) z) * (F_n n z : ℂ))‖ =
              ‖conj (α p) * α q‖ * F_n n z := by
            simp only [norm_mul, RCLike.norm_conj, charT2.ch_norm_eq_one, one_mul,
              Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hF01 n z).1]
          rw [h1]
          exact mul_le_of_le_one_right (norm_nonneg _) (hF01 n z).2
        simp_rw [hsq]
        rw [integral_finsetSum S (fun p _ => integrable_finsetSum S fun q _ => hint_t p q)]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [integral_finsetSum S (fun q _ => hint_t p q)]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [integral_const_mul]; rfl
      · have hC : ((∫ z, ‖P_n n z‖ ^ 2 ∂μT2 : ℝ) : ℂ) = ((∑ p ∈ S, ‖α p‖ ^ 2 : ℝ) : ℂ) := by
          have hof : ∫ z, ((‖P_n n z‖ ^ 2 : ℝ) : ℂ) ∂μT2 = ((∫ z, ‖P_n n z‖ ^ 2 ∂μT2 : ℝ) : ℂ) :=
            integral_ofReal
          rw [← hof]
          have hsq : ∀ z, ((‖P_n n z‖ ^ 2 : ℝ) : ℂ) =
              ∑ p ∈ S, ∑ q ∈ S, (conj (α p) * α q) *
                charT2.ch ((rep q.1 n, q.2) - (rep p.1 n, p.2)) z := by
            intro z
            have h1 : ((‖P_n n z‖ ^ 2 : ℝ) : ℂ) = conj (P_n n z) * P_n n z := by
              rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]
            rw [h1]
            dsimp only [P_n]
            rw [map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [map_mul, sub_eq_add_neg, charT2.ch_add, charT2.ch_neg]; ring
          simp_rw [hsq]
          have hint_t (p q : Γ × ℤ) : Integrable (fun z => (conj (α p) * α q) *
              charT2.ch ((rep q.1 n, q.2) - (rep p.1 n, p.2)) z) μT2 :=
            (continuous_const.mul (charT2.ch _).continuous).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          rw [integral_finsetSum S (fun p _ => integrable_finsetSum S fun q _ => hint_t p q)]
          simp_rw [integral_finsetSum S (fun q _ => hint_t _ q), integral_const_mul,
            charT2.integral_ch μT2]
          push_cast
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.sum_eq_single p]
          · simp [mul_comm, Complex.mul_conj']
          · intro q hq hqp
            have hne : (rep q.1 n, q.2) - (rep p.1 n, p.2) ≠ 0 := by
              intro h0
              have heq := sub_eq_zero.mp h0
              have h2 : q.2 = p.2 := congrArg (Prod.snd : ℤ × ℤ → ℤ) heq
              have h1 : q.1 = p.1 := by
                by_contra hne1
                exact (hsub p hp q hq).2 (Ne.symm hne1) (congrArg (Prod.fst : ℤ × ℤ → ℤ) heq).symm
              exact hqp (Prod.ext h1 h2)
            simp only [hne, ite_false, mul_zero]
          · intro hnp; exact False.elim (hnp hp)
        exact Complex.ofReal_injective hC
    have hlim_val : Tendsto (fun n => ∫ z, ((‖P_n n z‖ ^ 2 : ℝ) : ℂ) * (F_n n z : ℂ) ∂μT2)
        atTop (𝓝 (∫ x, ((‖P x‖ ^ 2 : ℝ) : ℂ) * FLp x ∂μX)) := by
      rw [hLHS_eq]
      have hlim_sum : Tendsto
          (fun n => ∑ p ∈ S, ∑ q ∈ S, conj (α p) * α q *
            charT2.coeff μT2 (fun z => (F_n n z : ℂ)) (rep (p.1 - q.1) n, p.2 - q.2))
          atTop (𝓝 (∑ p ∈ S, ∑ q ∈ S, conj (α p) * α q * c (p - q))) :=
        tendsto_finsetSum S fun p _ => tendsto_finsetSum S fun q _ =>
          (hc_lim (p.1 - q.1) (p.2 - q.2)).const_mul _
      refine hlim_sum.congr' ?_
      filter_upwards [hPn_int] with n hn using hn.1.symm
    have hPn_real : ∀ n, ∫ z, ((‖P_n n z‖ ^ 2 : ℝ) : ℂ) * (F_n n z : ℂ) ∂μT2 =
        ((∫ z, ‖P_n n z‖ ^ 2 * F_n n z ∂μT2 : ℝ) : ℂ) := fun n => by
      simp_rw [← Complex.ofReal_mul]
      exact integral_ofReal
    have hPn_im : ∀ n, (∫ z, ((‖P_n n z‖ ^ 2 : ℝ) : ℂ) * (F_n n z : ℂ) ∂μT2).im = 0 := fun n => by
      rw [hPn_real n, Complex.ofReal_im]
    have hPn_re_nn : ∀ n, 0 ≤ (∫ z, ((‖P_n n z‖ ^ 2 : ℝ) : ℂ) * (F_n n z : ℂ) ∂μT2).re := fun n => by
      rw [hPn_real n, Complex.ofReal_re]
      exact integral_nonneg fun z => mul_nonneg (sq_nonneg _) (hF01 n z).1
    have hPn_re_le : ∀ n, (∫ z, ((‖P_n n z‖ ^ 2 : ℝ) : ℂ) * (F_n n z : ℂ) ∂μT2).re ≤
        ∫ z, ‖P_n n z‖ ^ 2 ∂μT2 := fun n => by
      rw [hPn_real n, Complex.ofReal_re]
      have hcont_Pn : Continuous (fun z => ‖P_n n z‖ ^ 2) := by
        dsimp only [P_n]; fun_prop
      refine integral_mono ?_
        (hcont_Pn.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        fun z => mul_le_of_le_one_right (sq_nonneg _) (hF01 n z).2
      refine (hcont_Pn.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).mono'
        ((hcont_Pn.measurable.mul (hFm n)).aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (hF01 n z).1]
      exact mul_le_of_le_one_right (sq_nonneg _) (hF01 n z).2
    refine ⟨?_, ?_, ?_⟩
    · have him_lim : Tendsto (fun n => (∫ z, ((‖P_n n z‖ ^ 2 : ℝ) : ℂ) * (F_n n z : ℂ) ∂μT2).im)
          atTop (𝓝 (∫ x, ((‖P x‖ ^ 2 : ℝ) : ℂ) * FLp x ∂μX).im) :=
        Complex.continuous_im.continuousAt.tendsto.comp hlim_val
      have him_zero : Tendsto (fun n => (∫ z, ((‖P_n n z‖ ^ 2 : ℝ) : ℂ) * (F_n n z : ℂ) ∂μT2).im)
          atTop (𝓝 0) := by
        simp_rw [hPn_im]; exact tendsto_const_nhds
      exact tendsto_nhds_unique him_lim him_zero
    · exact ge_of_tendsto' (Complex.continuous_re.continuousAt.tendsto.comp hlim_val) hPn_re_nn
    · rw [hnormP_eq]
      refine le_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hlim_val) ?_
      filter_upwards [hPn_int] with n hn
      exact (hPn_re_le n).trans_eq hn.2
  -- Step 4: Extend from `‖P‖²` to all nonnegative `f : C(CompactDual Γ × Circle1, ℝ)` via Stone–Weierstrass.
  have hcont_pos : ∀ f : C(CompactDual Γ × Circle1, ℝ), (∀ x, 0 ≤ f x) →
      (∫ x, (f x : ℂ) * FLp x ∂μX).im = 0 ∧
      0 ≤ (∫ x, (f x : ℂ) * FLp x ∂μX).re ∧
      (∫ x, (f x : ℂ) * FLp x ∂μX).re ≤ ∫ x, f x ∂μX := by
    intro f hf0
    let g : C(CompactDual Γ × Circle1, ℂ) :=
      ⟨fun x => (Real.sqrt (f x) : ℂ), Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp f.continuous)⟩
    have hdense := (charDualProd Γ).span_closure_eq_top
    have hg_mem : g ∈ closure (Submodule.span ℂ (Set.range (charDualProd Γ).ch) : Set (C(CompactDual Γ × Circle1, ℂ))) := by
      have h1 : g ∈ (⊤ : Submodule ℂ C(CompactDual Γ × Circle1, ℂ)) := trivial
      rwa [← hdense] at h1
    rw [Metric.mem_closure_iff] at hg_mem
    have hex : ∀ m : ℕ, ∃ P ∈ Submodule.span ℂ (Set.range (charDualProd Γ).ch),
        dist g P < 1 / ((m : ℝ) + 1) := fun m => hg_mem (1 / ((m : ℝ) + 1)) (by positivity)
    choose Pm hPm_mem hPm_dist using hex
    have hPm_tendsto : Tendsto Pm atTop (𝓝 g) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun m hm => ?_⟩
      rw [dist_comm]
      have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hlt2 : 1 / ((m : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ hpos]
        have hm' : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have h1 : 1 < ε * (N : ℝ) := by have := (div_lt_iff₀ hε).mp hN; linarith
        nlinarith
      exact (hPm_dist m).trans hlt2
    -- Each `Pm m ∈ span ℂ (range ch)` can be written as a finite linear combination `∑ p ∈ S, α p • ch p`.
    have hPm_prop : ∀ m : ℕ,
        (∫ x, ((‖Pm m x‖ ^ 2 : ℝ) : ℂ) * FLp x ∂μX).im = 0 ∧
        0 ≤ (∫ x, ((‖Pm m x‖ ^ 2 : ℝ) : ℂ) * FLp x ∂μX).re ∧
        (∫ x, ((‖Pm m x‖ ^ 2 : ℝ) : ℂ) * FLp x ∂μX).re ≤ ∫ x, ‖Pm m x‖ ^ 2 ∂μX := by
      intro m
      obtain ⟨α, hα⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hPm_mem m)
      have hEq : Pm m = ∑ p ∈ α.support, α p • (charDualProd Γ).ch p := hα.symm
      rw [hEq]
      exact htrig α.support α
    -- Uniform convergence `‖Pm m x‖² → ‖g x‖² = f x` implies `L¹` convergence against `FLp` and `1`.
    have hg_sq : ∀ x, ‖g x‖ ^ 2 = f x := fun x => by
      change ‖(Real.sqrt (f x) : ℂ)‖ ^ 2 = f x
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hf0 x)]
    have hFLp_int : Integrable (FLp : CompactDual Γ × Circle1 → ℂ) μX :=
      (Lp.memLp FLp).integrable one_le_two
    have hlim_F : Tendsto (fun m => ∫ x, ((‖Pm m x‖ ^ 2 : ℝ) : ℂ) * FLp x ∂μX)
        atTop (𝓝 (∫ x, (f x : ℂ) * FLp x ∂μX)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let M : ℝ := ‖g‖ + 1
      let C : ℝ := ∫ x, ‖FLp x‖ ∂μX
      have hC0 : 0 ≤ C := integral_nonneg fun _ => norm_nonneg _
      have hMpos : 0 < 2 * M + 1 := by have : 0 ≤ ‖g‖ := norm_nonneg _; linarith
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hPm_tendsto)
        (min 1 (ε / ((2 * M + 1) * (C + 1)))) (lt_min one_pos (by positivity))
      refine ⟨N, fun m hm => ?_⟩
      have hd := hN m hm
      have hd1 : dist (Pm m) g < 1 := lt_of_lt_of_le hd (min_le_left _ _)
      have hd2 : dist (Pm m) g < ε / ((2 * M + 1) * (C + 1)) := lt_of_lt_of_le hd (min_le_right _ _)
      have hpt : ∀ x, ‖((‖Pm m x‖ ^ 2 : ℝ) : ℂ) - (f x : ℂ)‖ ≤ (2 * M + 1) * dist (Pm m) g := by
        intro x
        rw [← hg_sq x, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          show ‖Pm m x‖ ^ 2 - ‖g x‖ ^ 2 = (‖Pm m x‖ + ‖g x‖) * (‖Pm m x‖ - ‖g x‖) by ring,
          abs_mul]
        have hdiff : |‖Pm m x‖ - ‖g x‖| ≤ dist (Pm m) g :=
          (abs_norm_sub_norm_le _ _).trans (by
            rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist x)
        have hsum : |‖Pm m x‖ + ‖g x‖| ≤ 2 * M + 1 := by
          rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
          have hg_le : ‖g x‖ ≤ ‖g‖ := ContinuousMap.norm_coe_le_norm g x
          have hP_le : ‖Pm m x‖ ≤ ‖g‖ + 1 := by
            have := (abs_le.mp hdiff).2; linarith
          dsimp only [M]; linarith
        exact mul_le_mul hsum hdiff (abs_nonneg _) (by positivity)
      have hint1 : Integrable (fun x => ((‖Pm m x‖ ^ 2 : ℝ) : ℂ) * FLp x) μX :=
        (hFLp_int.norm.const_mul (‖Pm m‖ ^ 2)).mono'
          ((Complex.continuous_ofReal.comp ((Pm m).continuous.norm.pow 2)).aestronglyMeasurable.mul
            hFLp_int.aestronglyMeasurable)
          (Eventually.of_forall fun x => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm (Pm m) x) 2)
              (norm_nonneg _))
      have hint2 : Integrable (fun x => (f x : ℂ) * FLp x) μX :=
        (hFLp_int.norm.const_mul ‖f‖).mono'
          ((Complex.continuous_ofReal.comp f.continuous).aestronglyMeasurable.mul
            hFLp_int.aestronglyMeasurable)
          (Eventually.of_forall fun x => by
            rw [norm_mul, Complex.norm_real]
            exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm f x) (norm_nonneg _))
      rw [dist_eq_norm, ← integral_sub hint1 hint2]
      calc ‖∫ x, (((‖Pm m x‖ ^ 2 : ℝ) : ℂ) * FLp x - (f x : ℂ) * FLp x) ∂μX‖
          ≤ ∫ x, ‖((‖Pm m x‖ ^ 2 : ℝ) : ℂ) * FLp x - (f x : ℂ) * FLp x‖ ∂μX :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x, ((2 * M + 1) * dist (Pm m) g) * ‖FLp x‖ ∂μX := by
            refine integral_mono (hint1.sub hint2).norm (hFLp_int.norm.const_mul _) fun x => ?_
            rw [← sub_mul, norm_mul]
            exact mul_le_mul_of_nonneg_right (hpt x) (norm_nonneg _)
        _ = ((2 * M + 1) * dist (Pm m) g) * C := integral_const_mul _ _
        _ ≤ ((2 * M + 1) * dist (Pm m) g) * (C + 1) := by
            have : 0 ≤ (2 * M + 1) * dist (Pm m) g := mul_nonneg hMpos.le dist_nonneg
            linarith
        _ < ε := by
            have h1 := (lt_div_iff₀ (mul_pos hMpos (by linarith : 0 < C + 1))).mp hd2
            linarith
    have hlim_1 : Tendsto (fun m => ∫ x, ‖Pm m x‖ ^ 2 ∂μX) atTop (𝓝 (∫ x, f x ∂μX)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let M : ℝ := ‖g‖ + 1
      have hMpos : 0 < 2 * M + 1 := by have : 0 ≤ ‖g‖ := norm_nonneg _; linarith
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hPm_tendsto)
        (min 1 (ε / (2 * M + 1))) (lt_min one_pos (by positivity))
      refine ⟨N, fun m hm => ?_⟩
      have hd := hN m hm
      have hd1 : dist (Pm m) g < 1 := lt_of_lt_of_le hd (min_le_left _ _)
      have hd2 : dist (Pm m) g < ε / (2 * M + 1) := lt_of_lt_of_le hd (min_le_right _ _)
      have hint1 : Integrable (fun x => ‖Pm m x‖ ^ 2) μX :=
        ((Pm m).continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint2 : Integrable f μX :=
        f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [dist_eq_norm, ← integral_sub hint1 hint2]
      calc ‖∫ x, (‖Pm m x‖ ^ 2 - f x) ∂μX‖
          ≤ ∫ x, ‖‖Pm m x‖ ^ 2 - f x‖ ∂μX := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : CompactDual Γ × Circle1, (2 * M + 1) * dist (Pm m) g ∂μX := by
            refine integral_mono (hint1.sub hint2).norm (integrable_const _) fun x => ?_
            rw [← hg_sq x, Real.norm_eq_abs,
              show ‖Pm m x‖ ^ 2 - ‖g x‖ ^ 2 = (‖Pm m x‖ + ‖g x‖) * (‖Pm m x‖ - ‖g x‖) by ring,
              abs_mul]
            have hdiff : |‖Pm m x‖ - ‖g x‖| ≤ dist (Pm m) g :=
              (abs_norm_sub_norm_le _ _).trans (by
                rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist x)
            have hsum : |‖Pm m x‖ + ‖g x‖| ≤ 2 * M + 1 := by
              rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
              have hg_le : ‖g x‖ ≤ ‖g‖ := ContinuousMap.norm_coe_le_norm g x
              have hP_le : ‖Pm m x‖ ≤ ‖g‖ + 1 := by have := (abs_le.mp hdiff).2; linarith
              dsimp only [M]; linarith
            exact mul_le_mul hsum hdiff (abs_nonneg _) (by positivity)
        _ = (2 * M + 1) * dist (Pm m) g := by simp
        _ < ε := by
            have := (lt_div_iff₀ hMpos).mp hd2
            linarith
    refine ⟨?_, ?_, ?_⟩
    · have him_lim : Tendsto (fun m => (∫ x, ((‖Pm m x‖ ^ 2 : ℝ) : ℂ) * FLp x ∂μX).im)
          atTop (𝓝 (∫ x, (f x : ℂ) * FLp x ∂μX).im) :=
        Complex.continuous_im.continuousAt.tendsto.comp hlim_F
      have him_zero : Tendsto (fun m => (∫ x, ((‖Pm m x‖ ^ 2 : ℝ) : ℂ) * FLp x ∂μX).im)
          atTop (𝓝 0) := by
        simp_rw [fun m => (hPm_prop m).1]; exact tendsto_const_nhds
      exact tendsto_nhds_unique him_lim him_zero
    · exact ge_of_tendsto' (Complex.continuous_re.continuousAt.tendsto.comp hlim_F)
        (fun m => (hPm_prop m).2.1)
    · exact le_of_tendsto_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hlim_F)
        hlim_1 (Eventually.of_forall fun m => (hPm_prop m).2.2)
  -- Step 5: Deduce `(FLp x).im = 0` a.e. and `(FLp x).re ∈ [0, 1]` a.e.
  have hFLp_mem : MemLp (FLp : CompactDual Γ × Circle1 → ℂ) 2 μX := Lp.memLp FLp
  have hre_mem : MemLp (fun x => (FLp x).re) 2 μX :=
    hFLp_mem.mono (Complex.continuous_re.comp_aestronglyMeasurable hFLp_mem.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm (FLp x))
  have him_mem : MemLp (fun x => (FLp x).im) 2 μX :=
    hFLp_mem.mono (Complex.continuous_im.comp_aestronglyMeasurable hFLp_mem.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact Complex.abs_im_le_norm (FLp x))
  have hFLp_int : Integrable (FLp : CompactDual Γ × Circle1 → ℂ) μX := hFLp_mem.integrable one_le_two
  have hint_fF (f : C(CompactDual Γ × Circle1, ℝ)) :
      Integrable (fun x => (f x : ℂ) * FLp x) μX :=
    (hFLp_int.norm.const_mul ‖f‖).mono'
      ((Complex.continuous_ofReal.comp f.continuous).aestronglyMeasurable.mul
        hFLp_int.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm f x) (norm_nonneg _))
  have hre_int (f : C(CompactDual Γ × Circle1, ℝ)) :
      (∫ x, (f x : ℂ) * FLp x ∂μX).re = ∫ x, f x * (FLp x).re ∂μX := by
    change Complex.reCLM (∫ x, (f x : ℂ) * FLp x ∂μX) = _
    rw [← Complex.reCLM.integral_comp_comm (hint_fF f)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change ((f x : ℂ) * FLp x).re = f x * (FLp x).re
    simp
  have him_int (f : C(CompactDual Γ × Circle1, ℝ)) :
      (∫ x, (f x : ℂ) * FLp x ∂μX).im = ∫ x, f x * (FLp x).im ∂μX := by
    change Complex.imCLM (∫ x, (f x : ℂ) * FLp x ∂μX) = _
    rw [← Complex.imCLM.integral_comp_comm (hint_fF f)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change ((f x : ℂ) * FLp x).im = f x * (FLp x).im
    simp
  have hae_im_ge : ∀ᵐ x ∂μX, 0 ≤ (FLp x).im :=
    CharSystem.ae_nonneg_of_continuous_integral_nonneg μX him_mem fun f hf0 => by
      rw [← him_int f, (hcont_pos f hf0).1]
  have hae_im_le : ∀ᵐ x ∂μX, 0 ≤ -(FLp x).im :=
    CharSystem.ae_nonneg_of_continuous_integral_nonneg μX him_mem.neg fun f hf0 => by
      have hneg : (fun x => f x * -(FLp x).im) = fun x => -(f x * (FLp x).im) := by ext x; ring
      rw [hneg, integral_neg, ← him_int f, (hcont_pos f hf0).1, neg_zero]
  have hae_re_ge : ∀ᵐ x ∂μX, 0 ≤ (FLp x).re :=
    CharSystem.ae_nonneg_of_continuous_integral_nonneg μX hre_mem fun f hf0 => by
      rw [← hre_int f]; exact (hcont_pos f hf0).2.1
  have hae_re_le : ∀ᵐ x ∂μX, 0 ≤ 1 - (FLp x).re :=
    CharSystem.ae_nonneg_of_continuous_integral_nonneg μX ((memLp_const (1 : ℝ)).sub hre_mem)
      fun f hf0 => by
        have hsub : (fun x => f x * (1 - (FLp x).re)) = fun x => f x - f x * (FLp x).re := by
          ext x; ring
        have hint_f : Integrable f μX :=
          f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hint_fre : Integrable (fun x => f x * (FLp x).re) μX := by
          have := Complex.reCLM.integrable_comp (hint_fF f)
          refine this.congr (Eventually.of_forall fun x => ?_)
          change ((f x : ℂ) * FLp x).re = f x * (FLp x).re; simp
        rw [hsub, integral_sub hint_f hint_fre, ← hre_int f]
        linarith [(hcont_pos f hf0).2.2]
  -- Step 6: Build a measurable clamped representative `F : CompactDual Γ × Circle1 → [0, 1]`.
  let Fraw : CompactDual Γ × Circle1 → ℂ := hFLp_mem.aestronglyMeasurable.mk FLp
  have hFraw_m : Measurable Fraw := (hFLp_mem.aestronglyMeasurable.stronglyMeasurable_mk).measurable
  have hFraw_ae : (FLp : CompactDual Γ × Circle1 → ℂ) =ᵐ[μX] Fraw :=
    hFLp_mem.aestronglyMeasurable.ae_eq_mk
  let F : CompactDual Γ × Circle1 → ℝ := fun x => max 0 (min 1 (Fraw x).re)
  have hFm_out : Measurable F :=
    measurable_const.max (measurable_const.min (Complex.continuous_re.measurable.comp hFraw_m))
  have hF01_out : ∀ x, F x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hF_ae : (fun x => (F x : ℂ)) =ᵐ[μX] FLp := by
    filter_upwards [hFraw_ae, hae_im_ge, hae_im_le, hae_re_ge, hae_re_le] with x hraw him1 him2 hre1 hre2
    have him0 : (FLp x).im = 0 := by linarith
    have hre_clamp : max 0 (min 1 (Fraw x).re) = (FLp x).re := by
      rw [← hraw, min_eq_right (by linarith), max_eq_right hre1]
    apply Complex.ext
    · simpa [F] using hre_clamp
    · simp [him0]
  refine ⟨F, hFm_out, hF01_out, fun p => ?_⟩
  rw [← hFLp_coeff p]
  unfold CharSystem.coeff
  refine integral_congr_ae ?_
  filter_upwards [hF_ae] with x hx
  rw [hx]

/-! ### 6. Weak Convergence on `intervalI`, Haar Fibre Averaging, and `eq2_tendsto_arcL` -/

/-- Weak convergence of `[0, 1]`-valued functions on all subintervals `[p, q] ⊆ [-1/10, 1/10]`
upgrades to convergence against every continuous test function `g : ℝ → ℂ` on `intervalI`. -/
lemma weak_lim_continuous {f_n : ℕ → ℝ → ℝ} {α : ℝ}
    (hf_m : ∀ n, Measurable (f_n n)) (hf01 : ∀ n u, f_n n u ∈ Icc (0 : ℝ) 1)
    (hα : α ∈ Icc (0 : ℝ) 1)
    (hf_lim : ∀ p q : ℝ, -(1 : ℝ) / 10 ≤ p → p ≤ q → q ≤ 1 / 10 →
      Tendsto (fun n => ∫ u in Icc p q, f_n n u) atTop (𝓝 ((q - p) * α)))
    (g : ℝ → ℂ) (hg : Continuous g) :
    Tendsto (fun n => ∫ u in intervalI, g u * (f_n n u : ℂ)) atTop
      (𝓝 ((α : ℂ) * ∫ u in intervalI, g u)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Uniform continuity of `g` on the compact interval `[-1/10, 1/10]`.
  have huc : UniformContinuousOn g (Icc (-(1 : ℝ) / 10) (1 / 10)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδpos, hδ⟩ := huc (ε / 2) (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 / 5 : ℝ) / δ)
  have hNpos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0
    have : (0 : ℝ) < (1 / 5 : ℝ) / δ := by positivity
    linarith
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  let t : ℕ → ℝ := fun i => -(1 : ℝ) / 10 + (i : ℝ) * ((1 / 5 : ℝ) / (N : ℝ))
  have ht_step : ∀ i : ℕ, t (i + 1) - t i = (1 / 5 : ℝ) / (N : ℝ) := fun i => by
    dsimp only [t]; push_cast; ring
  have ht_lt_δ : (1 / 5 : ℝ) / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hNR_pos]
    have h1 := (div_lt_iff₀ hδpos).mp hN
    linarith
  have ht_mono : ∀ i : ℕ, t i ≤ t (i + 1) := fun i => by
    have : 0 ≤ (1 / 5 : ℝ) / (N : ℝ) := by positivity
    linarith [ht_step i]
  have ht_bounds : ∀ i ≤ N, -(1 : ℝ) / 10 ≤ t i ∧ t i ≤ 1 / 10 := fun i hi => by
    dsimp only [t]
    have hiR : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast hi
    have h1 : 0 ≤ (i : ℝ) * ((1 / 5 : ℝ) / (N : ℝ)) := by positivity
    have h2 : (i : ℝ) * ((1 / 5 : ℝ) / (N : ℝ)) ≤ 1 / 5 := by
      calc (i : ℝ) * ((1 / 5 : ℝ) / (N : ℝ))
          ≤ (N : ℝ) * ((1 / 5 : ℝ) / (N : ℝ)) := by gcongr
        _ = 1 / 5 := mul_div_cancel₀ _ hNR_pos.ne'
    exact ⟨by linarith, by linarith⟩
  have ht0 : t 0 = -(1 : ℝ) / 10 := by simp [t]
  have htN : t N = 1 / 10 := by
    dsimp only [t]; rw [mul_div_cancel₀ _ hNR_pos.ne']; ring
  -- Integral split of any integrable function over `Ioc (t 0) (t N)` into `∑_{i=0}^{N-1} ∫_{Ioc (t i) (t (i+1))}`.
  have hsplit_int : ∀ (φ : ℝ → ℂ), IntegrableOn φ (Icc (-(1 : ℝ) / 10) (1 / 10)) →
      ∫ u in intervalI, φ u = ∑ i ∈ Finset.range N, ∫ u in Icc (t i) (t (i + 1)), φ u := by
    intro φ hφ
    have hI_ae : intervalI =ᵐ[volume] Ioc (t 0) (t N) := by
      rw [intervalI, ht0, htN]; exact Ioo_ae_eq_Ioc
    rw [setIntegral_congr_set hI_ae]
    have hsum_k : ∀ k ≤ N,
        ∫ u in Ioc (t 0) (t k), φ u = ∑ i ∈ Finset.range k, ∫ u in Ioc (t i) (t (i + 1)), φ u := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hkN : k ≤ N := by omega
        have h0k : t 0 ≤ t k := by rw [ht0]; exact (ht_bounds k hkN).1
        have hkk1 : t k ≤ t (k + 1) := ht_mono k
        have hunion : Ioc (t 0) (t (k + 1)) = Ioc (t 0) (t k) ∪ Ioc (t k) (t (k + 1)) :=
          (Set.Ioc_union_Ioc_eq_Ioc h0k hkk1).symm
        have hdisj : Disjoint (Ioc (t 0) (t k)) (Ioc (t k) (t (k + 1))) :=
          Set.Ioc_disjoint_Ioc_of_le le_rfl
        have hsub1 : Ioc (t 0) (t k) ⊆ Icc (-(1 : ℝ) / 10) (1 / 10) := fun u hu =>
          ⟨by linarith [hu.1, ht0], hu.2.trans (ht_bounds k hkN).2⟩
        have hsub2 : Ioc (t k) (t (k + 1)) ⊆ Icc (-(1 : ℝ) / 10) (1 / 10) := fun u hu =>
          ⟨(ht_bounds k hkN).1.trans hu.1.le, hu.2.trans (ht_bounds (k + 1) hk).2⟩
        rw [hunion, setIntegral_union hdisj measurableSet_Ioc (hφ.mono_set hsub1) (hφ.mono_set hsub2),
          ih hkN, Finset.sum_range_succ]
    rw [hsum_k N le_rfl]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact setIntegral_congr_set Ioc_ae_eq_Icc
  -- Step function approximation `S_n` and `S_lim`.
  let S_n : ℕ → ℂ := fun n => ∑ i ∈ Finset.range N, g (t i) * ((∫ u in Icc (t i) (t (i + 1)), f_n n u : ℝ) : ℂ)
  let S_lim : ℂ := ∑ i ∈ Finset.range N, g (t i) * (((t (i + 1) - t i) * α : ℝ) : ℂ)
  have hS_tendsto : Tendsto S_n atTop (𝓝 S_lim) := by
    refine tendsto_finsetSum (Finset.range N) fun i hi => ?_
    have hiN : i < N := Finset.mem_range.mp hi
    have hlim_i := hf_lim (t i) (t (i + 1)) (ht_bounds i (by omega)).1 (ht_mono i) (ht_bounds (i + 1) (by omega)).2
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_i).const_mul (g (t i))
  have hS_close_n : ∀ n : ℕ, ‖(∫ u in intervalI, g u * (f_n n u : ℂ)) - S_n n‖ ≤ ε / 5 := by
    intro n
    have hint_gf : IntegrableOn (fun u => g u * (f_n n u : ℂ)) (Icc (-(1 : ℝ) / 10) (1 / 10)) := by
      have h1 : IntegrableOn g (Icc (-(1 : ℝ) / 10) (1 / 10)) := hg.continuousOn.integrableOn_Icc
      refine h1.norm.mono' ((hg.measurable.mul (Complex.continuous_ofReal.measurable.comp (hf_m n))).aestronglyMeasurable)
        (Eventually.of_forall fun u => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf01 n u).1]
      exact mul_le_of_le_one_right (norm_nonneg _) (hf01 n u).2
    rw [hsplit_int _ hint_gf]
    dsimp only [S_n]
    rw [← Finset.sum_sub_distrib]
    have hpiece : ∀ i ∈ Finset.range N,
        ‖(∫ u in Icc (t i) (t (i + 1)), g u * (f_n n u : ℂ)) -
          g (t i) * ((∫ u in Icc (t i) (t (i + 1)), f_n n u : ℝ) : ℂ)‖ ≤
          (ε / 2) * (t (i + 1) - t i) := by
      intro i hi
      have hiN : i < N := Finset.mem_range.mp hi
      have hsub : Icc (t i) (t (i + 1)) ⊆ Icc (-(1 : ℝ) / 10) (1 / 10) := fun u hu =>
        ⟨(ht_bounds i (by omega)).1.trans hu.1, hu.2.trans (ht_bounds (i + 1) (by omega)).2⟩
      have hconst_eq : g (t i) * ((∫ u in Icc (t i) (t (i + 1)), f_n n u : ℝ) : ℂ) =
          ∫ u in Icc (t i) (t (i + 1)), g (t i) * (f_n n u : ℂ) := by
        have hof : ∫ u in Icc (t i) (t (i + 1)), (f_n n u : ℂ) =
            ((∫ u in Icc (t i) (t (i + 1)), f_n n u : ℝ) : ℂ) := integral_ofReal
        rw [integral_const_mul, hof]
      rw [hconst_eq]
      have hint1 : IntegrableOn (fun u => g u * (f_n n u : ℂ)) (Icc (t i) (t (i + 1))) :=
        hint_gf.mono_set hsub
      have hint2 : IntegrableOn (fun u => g (t i) * (f_n n u : ℂ)) (Icc (t i) (t (i + 1))) := by
        have hvol : volume (Icc (t i) (t (i + 1))) < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
        refine (integrableOn_const (C := ‖g (t i)‖) (hs := hvol.ne)).mono'
          ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp (hf_m n))).aestronglyMeasurable)
          (Eventually.of_forall fun u => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf01 n u).1]
        exact mul_le_of_le_one_right (norm_nonneg _) (hf01 n u).2
      rw [← integral_sub hint1 hint2]
      calc ‖∫ u in Icc (t i) (t (i + 1)), (g u * (f_n n u : ℂ) - g (t i) * (f_n n u : ℂ))‖
          ≤ ∫ u in Icc (t i) (t (i + 1)), ‖g u * (f_n n u : ℂ) - g (t i) * (f_n n u : ℂ)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Icc (t i) (t (i + 1)), (ε / 2 : ℝ) := by
            have hvol : volume (Icc (t i) (t (i + 1))) < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
            refine setIntegral_mono_on (hint1.sub hint2).norm
              (integrableOn_const (hs := hvol.ne)) measurableSet_Icc fun u hu => ?_
            rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf01 n u).1]
            have hdist : dist u (t i) < δ := by
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
              have : u - t i ≤ t (i + 1) - t i := by linarith [hu.2]
              linarith [ht_step i]
            have hgu : ‖g u - g (t i)‖ < ε / 2 := by
              rw [← dist_eq_norm]
              exact hδ u (hsub hu) (t i) (ht_bounds i (by omega)) hdist
            calc ‖g u - g (t i)‖ * f_n n u ≤ ‖g u - g (t i)‖ * 1 :=
                  mul_le_mul_of_nonneg_left (hf01 n u).2 (norm_nonneg _)
              _ = ‖g u - g (t i)‖ := mul_one _
              _ ≤ ε / 2 := hgu.le
        _ = (ε / 2) * (t (i + 1) - t i) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
              ENNReal.toReal_ofReal (sub_nonneg.mpr (ht_mono i)), mul_comm]
    calc ‖∑ i ∈ Finset.range N, ((∫ u in Icc (t i) (t (i + 1)), g u * (f_n n u : ℂ)) -
            g (t i) * ((∫ u in Icc (t i) (t (i + 1)), f_n n u : ℝ) : ℂ))‖
        ≤ ∑ i ∈ Finset.range N, ‖(∫ u in Icc (t i) (t (i + 1)), g u * (f_n n u : ℂ)) -
            g (t i) * ((∫ u in Icc (t i) (t (i + 1)), f_n n u : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range N, (ε / 2) * (t (i + 1) - t i) := Finset.sum_le_sum hpiece
      _ = (ε / 2) * ∑ i ∈ Finset.range N, ((1 / 5 : ℝ) / (N : ℝ)) := by
          rw [← Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun i _ => ht_step i
      _ = (ε / 2) * (1 / 5) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hNR_pos.ne']
      _ ≤ ε / 5 := by linarith
  have hS_close_lim : ‖(α : ℂ) * (∫ u in intervalI, g u) - S_lim‖ ≤ ε / 5 := by
    have hint_g : IntegrableOn g (Icc (-(1 : ℝ) / 10) (1 / 10)) := hg.continuousOn.integrableOn_Icc
    rw [hsplit_int g hint_g, Finset.mul_sum]
    dsimp only [S_lim]
    rw [← Finset.sum_sub_distrib]
    have hpiece : ∀ i ∈ Finset.range N,
        ‖(α : ℂ) * (∫ u in Icc (t i) (t (i + 1)), g u) -
          g (t i) * (((t (i + 1) - t i) * α : ℝ) : ℂ)‖ ≤ (ε / 2) * (t (i + 1) - t i) := by
      intro i hi
      have hiN : i < N := Finset.mem_range.mp hi
      have hsub : Icc (t i) (t (i + 1)) ⊆ Icc (-(1 : ℝ) / 10) (1 / 10) := fun u hu =>
        ⟨(ht_bounds i (by omega)).1.trans hu.1, hu.2.trans (ht_bounds (i + 1) (by omega)).2⟩
      have hvol : volume (Icc (t i) (t (i + 1))) < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
      have hconst_eq : g (t i) * (((t (i + 1) - t i) * α : ℝ) : ℂ) =
          (α : ℂ) * ∫ _ in Icc (t i) (t (i + 1)), g (t i) := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr (ht_mono i)), Complex.real_smul, Complex.ofReal_mul]
        ring
      rw [hconst_eq, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα.1,
        ← integral_sub (hint_g.mono_set hsub) (integrableOn_const (hs := hvol.ne))]
      calc α * ‖∫ u in Icc (t i) (t (i + 1)), (g u - g (t i))‖
          ≤ 1 * ∫ u in Icc (t i) (t (i + 1)), ‖g u - g (t i)‖ :=
            mul_le_mul hα.2 (norm_integral_le_integral_norm _) (norm_nonneg _) zero_le_one
        _ = ∫ u in Icc (t i) (t (i + 1)), ‖g u - g (t i)‖ := one_mul _
        _ ≤ ∫ _ in Icc (t i) (t (i + 1)), (ε / 2 : ℝ) := by
            refine setIntegral_mono_on ((hint_g.mono_set hsub).sub (integrableOn_const (hs := hvol.ne))).norm
              (integrableOn_const (hs := hvol.ne)) measurableSet_Icc fun u hu => ?_
            have hdist : dist u (t i) < δ := by
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
              have : u - t i ≤ t (i + 1) - t i := by linarith [hu.2]
              linarith [ht_step i]
            exact (by rw [← dist_eq_norm]; exact hδ u (hsub hu) (t i) (ht_bounds i (by omega)) hdist :
              ‖g u - g (t i)‖ < ε / 2).le
        _ = (ε / 2) * (t (i + 1) - t i) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
              ENNReal.toReal_ofReal (sub_nonneg.mpr (ht_mono i)), mul_comm]
    calc ‖∑ i ∈ Finset.range N, ((α : ℂ) * (∫ u in Icc (t i) (t (i + 1)), g u) -
            g (t i) * (((t (i + 1) - t i) * α : ℝ) : ℂ))‖
        ≤ ∑ i ∈ Finset.range N, ‖(α : ℂ) * (∫ u in Icc (t i) (t (i + 1)), g u) -
            g (t i) * (((t (i + 1) - t i) * α : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range N, (ε / 2) * (t (i + 1) - t i) := Finset.sum_le_sum hpiece
      _ = (ε / 2) * (1 / 5) := by
          rw [← Finset.mul_sum]
          have hsum_step : ∑ i ∈ Finset.range N, (t (i + 1) - t i) = 1 / 5 := by
            rw [Finset.sum_congr rfl fun i _ => ht_step i, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul, mul_div_cancel₀ _ hNR_pos.ne']
          rw [hsum_step]
      _ ≤ ε / 5 := by linarith
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hS_tendsto (ε / 5) (by linarith)
  refine ⟨M, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have hmid : ‖S_n n - S_lim‖ < ε / 5 := by simpa [dist_eq_norm] using hM n hn
  have htri : (∫ u in intervalI, g u * (f_n n u : ℂ)) - (α : ℂ) * (∫ u in intervalI, g u) =
      ((∫ u in intervalI, g u * (f_n n u : ℂ)) - S_n n) + (S_n n - S_lim) -
      ((α : ℂ) * (∫ u in intervalI, g u) - S_lim) := by ring
  rw [htri]
  have h1 := norm_sub_le ((∫ u in intervalI, g u * (f_n n u : ℂ)) - S_n n + (S_n n - S_lim))
    ((α : ℂ) * (∫ u in intervalI, g u) - S_lim)
  have h2 := norm_add_le ((∫ u in intervalI, g u * (f_n n u : ℂ)) - S_n n) (S_n n - S_lim)
  linarith [hS_close_n n, hS_close_lim]

/-- The pushforward of the normalized Haar probability measure on `CompactDual Γ` along
`π = dualEvalConstOne Γ h1 : CompactDual Γ →+ Circle1` is `μT`. -/
lemma map_dualEvalConstOne_eq_muT (Γ : AddSubgroup EventualInt) (h1 : constOne ∈ Γ) [Countable Γ]
    (μG : Measure (CompactDual Γ)) [μG.IsAddHaarMeasure] [IsProbabilityMeasure μG] :
    Measure.map (dualEvalConstOne Γ h1) μG = μT := by
  let pi1 := dualEvalConstOne Γ h1
  have hπ_cont : Continuous pi1 := continuous_dualEvalConstOne Γ h1
  have hπ_meas : Measurable pi1 := hπ_cont.measurable
  have hπ_surj : Function.Surjective pi1 := dualEvalConstOne_surjective Γ h1
  have : IsProbabilityMeasure (Measure.map pi1 μG) :=
    ⟨by rw [Measure.map_apply hπ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hleft : (Measure.map pi1 μG).IsAddLeftInvariant := by
    refine ⟨fun t => ?_⟩
    obtain ⟨g₀, rfl⟩ := hπ_surj t
    rw [Measure.map_map (continuous_const_add (pi1 g₀)).measurable hπ_meas]
    have hcomp : ((fun x : Circle1 => pi1 g₀ + x) ∘ (pi1 : CompactDual Γ → Circle1)) =
        (pi1 : CompactDual Γ → Circle1) ∘ (fun g => g₀ + g) := by
      ext g; exact (pi1.map_add g₀ g).symm
    rw [hcomp, ← Measure.map_map hπ_meas (continuous_const_add g₀).measurable,
      MeasureTheory.map_add_left_eq_self μG g₀]
  have hopen : (Measure.map pi1 μG).IsOpenPosMeasure := by
    refine ⟨fun U hU hUne => ?_⟩
    rw [Measure.map_apply hπ_meas hU.measurableSet]
    obtain ⟨y, hy⟩ := hUne
    obtain ⟨g, rfl⟩ := hπ_surj y
    exact (hU.preimage hπ_cont).measure_ne_zero μG ⟨g, hy⟩
  have : (Measure.map pi1 μG).IsAddHaarMeasure :=
    { toIsAddLeftInvariant := hleft
      toIsOpenPosMeasure := hopen
      lt_top_of_isCompact := fun _ _ => measure_lt_top _ _ }
  exact Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure (Measure.map pi1 μG) μT

/-- For `g ∉ ℤ·constOne`, the integral of the character `k ↦ ch g k.1` over `DualKernel Γ h1` is `0`. -/
lemma integral_dualKernel_char_eq_zero (Γ : AddSubgroup EventualInt) (h1 : constOne ∈ Γ)
    [Countable Γ] (μK : Measure (DualKernel Γ h1)) [μK.IsAddHaarMeasure] [IsProbabilityMeasure μK]
    {g : Γ} (hg : g ∉ AddSubgroup.zmultiples (⟨constOne, h1⟩ : Γ)) :
    ∫ k : DualKernel Γ h1, (charDual Γ).ch g k.1 ∂μK = 0 := by
  let Q := Γ ⧸ AddSubgroup.zmultiples (⟨constOne, h1⟩ : Γ)
  have hq_ne : (QuotientAddGroup.mk g : Q) ≠ 0 := by
    rw [Ne, QuotientAddGroup.eq_zero_iff]; exact hg
  have hinf : ∀ m : ℤ, m • (QuotientAddGroup.mk g : Q) = 0 → m = 0 := fun m hm => by
    have h := (smul_eq_zero (R := ℤ) (M := Q)).mp hm
    exact h.resolve_right hq_ne
  obtain ⟨ψ, hψ⟩ := dual_eval_surjective (A := Q) (a := QuotientAddGroup.mk g)
    (fun k hk => hinf k hk) ((1 / 2 : ℝ) : Circle1)
  let k₀ : DualKernel Γ h1 :=
    ⟨⟨fun x => ψ.1 (QuotientAddGroup.mk x), fun x₁ x₂ => by
        dsimp only; rw [QuotientAddGroup.mk_add, ψ.2]⟩, by
      change ψ.1 (QuotientAddGroup.mk (⟨constOne, h1⟩ : Γ)) = 0
      have h0 : (QuotientAddGroup.mk (⟨constOne, h1⟩ : Γ) : Q) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples _)
      rw [h0]; exact ψ.toAddMonoidHom.map_zero⟩
  have hk₀_ne : (charDual Γ).ch g k₀.1 ≠ 1 := by
    change fourier (1 : ℤ) (ψ.1 (QuotientAddGroup.mk g)) ≠ 1
    have hψ' : ψ.1 (QuotientAddGroup.mk g) = ((1 / 2 : ℝ) : Circle1) := hψ
    rw [hψ']
    exact fourier_one_half_ne_one
  have hshift : ∫ k : DualKernel Γ h1, (charDual Γ).ch g (k₀ + k).1 ∂μK =
      ∫ k : DualKernel Γ h1, (charDual Γ).ch g k.1 ∂μK :=
    MeasureTheory.integral_add_left_eq_self (fun k : DualKernel Γ h1 => (charDual Γ).ch g k.1) k₀
  have hmul : ∫ k : DualKernel Γ h1, (charDual Γ).ch g (k₀ + k).1 ∂μK =
      (charDual Γ).ch g k₀.1 * ∫ k : DualKernel Γ h1, (charDual Γ).ch g k.1 ∂μK := by
    have hfun : (fun k : DualKernel Γ h1 => (charDual Γ).ch g (k₀ + k).1) =
        fun k => (charDual Γ).ch g k₀.1 * (charDual Γ).ch g k.1 := funext fun k =>
      (charDual Γ).ch_map_add g k₀.1 k.1
    rw [hfun, integral_const_mul]
  have hEq : ((charDual Γ).ch g k₀.1 - 1) * ∫ k : DualKernel Γ h1, (charDual Γ).ch g k.1 ∂μK = 0 := by
    rw [sub_mul, one_mul, ← hmul, hshift, sub_self]
  exact (mul_eq_zero.mp hEq).resolve_left (sub_ne_zero.mpr hk₀_ne)

/-- Haar fibre averaging identity: `triplePairing` on `CompactDual Γ × Circle1` equals the
`(μG × μG)`-average of the fibre `triplePairing`s on `DualKernel Γ h1 × Circle1`. -/
lemma triplePairing_haar_fiber_avg (Γ : AddSubgroup EventualInt) (h1 : constOne ∈ Γ) [Countable Γ]
    (μG : Measure (CompactDual Γ)) [μG.IsAddHaarMeasure] [IsProbabilityMeasure μG]
    (μK : Measure (DualKernel Γ h1)) [μK.IsAddHaarMeasure] [IsProbabilityMeasure μK]
    {A B C : CompactDual Γ × Circle1 → ℝ}
    (hAm : Measurable A) (hBm : Measurable B) (hCm : Measurable C)
    (hA01 : ∀ x, A x ∈ Icc (0 : ℝ) 1) (hB01 : ∀ x, B x ∈ Icc (0 : ℝ) 1)
    (hC01 : ∀ x, C x ∈ Icc (0 : ℝ) 1) :
    triplePairing (CompactDual Γ × Circle1) (μG.prod μT) A C B =
      ∫ g₁ : CompactDual Γ, ∫ g₂ : CompactDual Γ,
        triplePairing (DualKernel Γ h1 × Circle1) (μK.prod μT)
          (fun p => A (g₁ + p.1.1, p.2))
          (fun p => C (g₂ + p.1.1, p.2))
          (fun p => B (g₁ + g₂ + p.1.1, p.2)) ∂μG ∂μG := by
  let G := CompactDual Γ
  let K := DualKernel Γ h1
  let μX : Measure (G × Circle1) := μG.prod μT
  let μKT : Measure (K × Circle1) := μK.prod μT
  -- Define the 4-variable integrand `Φ (g₁, g₂) (x, y) = A(g₁ + x.1 - y.1, x.2 - y.2) * C(g₂ + y.1, y.2) * B(g₁ + g₂ + x.1, x.2)`.
  let Φ : (G × G) × ((K × Circle1) × (K × Circle1)) → ℝ := fun q =>
    A (q.1.1 + (q.2.1.1 - q.2.2.1).1, q.2.1.2 - q.2.2.2) *
    C (q.1.2 + q.2.2.1.1, q.2.2.2) *
    B (q.1.1 + q.1.2 + q.2.1.1.1, q.2.1.2)
  have hΦ_m : Measurable Φ := by
    have hKsub : Measurable (Subtype.val : K → G) := continuous_subtype_val.measurable
    have hmA : Measurable (fun q : (G × G) × ((K × Circle1) × (K × Circle1)) =>
        A (q.1.1 + (q.2.1.1 - q.2.2.1).1, q.2.1.2 - q.2.2.2)) :=
      hAm.comp (((measurable_fst.comp measurable_fst).add
        (hKsub.comp ((measurable_fst.comp (measurable_fst.comp measurable_snd)).sub
          (measurable_fst.comp (measurable_snd.comp measurable_snd))))).prodMk
        ((measurable_snd.comp (measurable_fst.comp measurable_snd)).sub
          (measurable_snd.comp (measurable_snd.comp measurable_snd))))
    have hmC : Measurable (fun q : (G × G) × ((K × Circle1) × (K × Circle1)) =>
        C (q.1.2 + q.2.2.1.1, q.2.2.2)) :=
      hCm.comp (((measurable_snd.comp measurable_fst).add
        (hKsub.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    have hmB : Measurable (fun q : (G × G) × ((K × Circle1) × (K × Circle1)) =>
        B (q.1.1 + q.1.2 + q.2.1.1.1, q.2.1.2)) :=
      hBm.comp ((((measurable_fst.comp measurable_fst).add (measurable_snd.comp measurable_fst)).add
        (hKsub.comp (measurable_fst.comp (measurable_fst.comp measurable_snd)))).prodMk
        (measurable_snd.comp (measurable_fst.comp measurable_snd)))
    exact (hmA.mul hmC).mul hmB
  have hΦ_01 : ∀ q, Φ q ∈ Icc (0 : ℝ) 1 := fun q => by
    have h1 := hA01 (q.1.1 + (q.2.1.1 - q.2.2.1).1, q.2.1.2 - q.2.2.2)
    have h2 := hC01 (q.1.2 + q.2.2.1.1, q.2.2.2)
    have h3 := hB01 (q.1.1 + q.1.2 + q.2.1.1.1, q.2.1.2)
    have h12 : A (q.1.1 + (q.2.1.1 - q.2.2.1).1, q.2.1.2 - q.2.2.2) * C (q.1.2 + q.2.2.1.1, q.2.2.2) ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg h1.1 h2.1, by nlinarith [h1.1, h1.2, h2.1, h2.2]⟩
    exact ⟨mul_nonneg h12.1 h3.1, by nlinarith [h12.1, h12.2, h3.1, h3.2]⟩
  have hΦ_int : Integrable Φ ((μG.prod μG).prod (μKT.prod μKT)) :=
    ⟨hΦ_m.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hΦ_01 q).1]; exact (hΦ_01 q).2)⟩
  -- Step 1: Identify RHS with `∫ p : (G × G), ∫ r : (K × Circle1) × (K × Circle1), Φ (p, r)`.
  have hRHS_eq :
      (∫ g₁ : G, ∫ g₂ : G,
        triplePairing (K × Circle1) μKT
          (fun p => A (g₁ + p.1.1, p.2))
          (fun p => C (g₂ + p.1.1, p.2))
          (fun p => B (g₁ + g₂ + p.1.1, p.2)) ∂μG ∂μG) =
      ∫ p : G × G, ∫ r : (K × Circle1) × (K × Circle1), Φ (p, r) ∂(μKT.prod μKT) ∂(μG.prod μG) := by
    have hinner : ∀ p : G × G,
        triplePairing (K × Circle1) μKT
          (fun x => A (p.1 + x.1.1, x.2))
          (fun x => C (p.2 + x.1.1, x.2))
          (fun x => B (p.1 + p.2 + x.1.1, x.2)) =
        ∫ r : (K × Circle1) × (K × Circle1), Φ (p, r) ∂(μKT.prod μKT) := by
      intro p
      have hint_r : Integrable (fun r : (K × Circle1) × (K × Circle1) => Φ (p, r)) (μKT.prod μKT) :=
        ⟨(hΦ_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable,
          HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun r => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hΦ_01 (p, r)).1]; exact (hΦ_01 (p, r)).2)⟩
      rw [MeasureTheory.integral_prod _ hint_r]
      unfold triplePairing
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [← integral_mul_const]
      rfl
    have hint_outer : Integrable (fun p : G × G => ∫ r : (K × Circle1) × (K × Circle1), Φ (p, r) ∂(μKT.prod μKT))
        (μG.prod μG) := hΦ_int.integral_prod_left
    rw [MeasureTheory.integral_prod _ hint_outer]
    refine integral_congr_ae (Eventually.of_forall fun g₁ => ?_)
    refine integral_congr_ae (Eventually.of_forall fun g₂ => ?_)
    exact hinner (g₁, g₂)
  -- Step 2: By Fubini, swap `(G × G)` and `(K × Circle1) × (K × Circle1)`.
  rw [hRHS_eq, ← MeasureTheory.integral_prod _ hΦ_int, MeasureTheory.integral_prod_symm _ hΦ_int]
  -- Step 3: For fixed `r = ((k₁, t₁), (k₂, t₂))`, shift `g₁, g₂` by Haar invariance so `k₁, k₂` disappear!
  have hshift_r : ∀ r : (K × Circle1) × (K × Circle1),
      (∫ p : G × G, Φ (p, r) ∂(μG.prod μG)) =
        ∫ g₁ : G, ∫ g₂ : G, A (g₁ - g₂, r.1.2 - r.2.2) * C (g₂, r.2.2) * B (g₁, r.1.2) ∂μG ∂μG := by
    intro r
    have hint_p : Integrable (fun p : G × G => Φ (p, r)) (μG.prod μG) :=
      ⟨(hΦ_m.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hΦ_01 (p, r)).1]; exact (hΦ_01 (p, r)).2)⟩
    rw [MeasureTheory.integral_prod _ hint_p]
    -- Shift `g₂ ↦ g₂ + r.2.1.1` inside the `g₂`-integral.
    have hstep1 : ∀ g₁ : G,
        (∫ g₂ : G, Φ ((g₁, g₂), r) ∂μG) =
          ∫ g₂ : G, A (g₁ + r.1.1.1 - r.2.1.1, r.1.2 - r.2.2) * C (g₂, r.2.2) *
            B (g₁ + g₂ + r.1.1.1 - r.2.1.1, r.1.2) ∂μG := by
      intro g₁
      rw [← MeasureTheory.integral_add_right_eq_self
        (fun g₂ : G => A (g₁ + r.1.1.1 - r.2.1.1, r.1.2 - r.2.2) * C (g₂, r.2.2) *
          B (g₁ + g₂ + r.1.1.1 - r.2.1.1, r.1.2)) r.2.1.1]
      refine integral_congr_ae (Eventually.of_forall fun g₂ => ?_)
      dsimp only [Φ]
      have hsub : g₁ + (r.1.1 - r.2.1).1 = g₁ + r.1.1.1 - r.2.1.1 := by
        show g₁ + (r.1.1.1 - r.2.1.1) = _; abel
      have hadd : g₁ + (g₂ + r.2.1.1) + r.1.1.1 - r.2.1.1 = g₁ + g₂ + r.1.1.1 := by abel
      rw [hsub, hadd]
    simp_rw [hstep1]
    -- Swap `g₁` and `g₂`, shift `g₁ ↦ g₁ + (r.1.1.1 - r.2.1.1)`, then shift `g₁ ↦ g₁ - g₂`!
    let Ψ : G × G → ℝ := fun p =>
      A (p.1 + r.1.1.1 - r.2.1.1, r.1.2 - r.2.2) * C (p.2, r.2.2) *
      B (p.1 + p.2 + r.1.1.1 - r.2.1.1, r.1.2)
    have hΨ_int : Integrable Ψ (μG.prod μG) := by
      have hm : Measurable Ψ :=
        (((hAm.comp (((measurable_fst.add measurable_const).sub measurable_const).prodMk measurable_const)).mul
          (hCm.comp (measurable_snd.prodMk measurable_const))).mul
          (hBm.comp ((((measurable_fst.add measurable_snd).add measurable_const).sub measurable_const).prodMk measurable_const)))
      refine ⟨hm.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun p => ?_)⟩
      have h1 := hA01 (p.1 + r.1.1.1 - r.2.1.1, r.1.2 - r.2.2)
      have h2 := hC01 (p.2, r.2.2)
      have h3 := hB01 (p.1 + p.2 + r.1.1.1 - r.2.1.1, r.1.2)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg h1.1 h2.1) h3.1)]
      have h12 : A (p.1 + r.1.1.1 - r.2.1.1, r.1.2 - r.2.2) * C (p.2, r.2.2) ≤ 1 := by
        nlinarith [h1.1, h1.2, h2.1, h2.2]
      nlinarith [mul_nonneg h1.1 h2.1, h3.1, h3.2]
    change ∫ g₁ : G, ∫ g₂ : G, Ψ (g₁, g₂) ∂μG ∂μG = _
    rw [MeasureTheory.integral_integral_swap hΨ_int]
    have hstep2 : ∀ g₂ : G,
        (∫ g₁ : G, Ψ (g₁, g₂) ∂μG) =
          ∫ g₁ : G, A (g₁ - g₂, r.1.2 - r.2.2) * C (g₂, r.2.2) * B (g₁, r.1.2) ∂μG := by
      intro g₂
      rw [← MeasureTheory.integral_add_right_eq_self
        (fun u : G => A (u - g₂, r.1.2 - r.2.2) * C (g₂, r.2.2) * B (u, r.1.2))
        (g₂ + r.1.1.1 - r.2.1.1)]
      refine integral_congr_ae (Eventually.of_forall fun g₁ => ?_)
      dsimp only [Ψ]
      have h1 : g₁ + (g₂ + r.1.1.1 - r.2.1.1) - g₂ = g₁ + r.1.1.1 - r.2.1.1 := by abel
      have h2 : g₁ + (g₂ + r.1.1.1 - r.2.1.1) = g₁ + g₂ + r.1.1.1 - r.2.1.1 := by abel
      rw [h1, h2]
    refine (integral_congr_ae (Eventually.of_forall hstep2)).trans ?_
    let Θ : G × G → ℝ := fun p => A (p.1 - p.2, r.1.2 - r.2.2) * C (p.2, r.2.2) * B (p.1, r.1.2)
    have hΘ_int : Integrable Θ (μG.prod μG) := by
      have hm : Measurable Θ :=
        (((hAm.comp ((measurable_fst.sub measurable_snd).prodMk measurable_const)).mul
          (hCm.comp (measurable_snd.prodMk measurable_const))).mul
          (hBm.comp (measurable_fst.prodMk measurable_const)))
      refine ⟨hm.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun p => ?_)⟩
      have h1 := hA01 (p.1 - p.2, r.1.2 - r.2.2)
      have h2 := hC01 (p.2, r.2.2)
      have h3 := hB01 (p.1, r.1.2)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg h1.1 h2.1) h3.1)]
      have h12 : A (p.1 - p.2, r.1.2 - r.2.2) * C (p.2, r.2.2) ≤ 1 := by nlinarith [h1.1, h1.2, h2.1, h2.2]
      nlinarith [mul_nonneg h1.1 h2.1, h3.1, h3.2]
    exact (MeasureTheory.integral_integral_swap hΘ_int).symm
  simp_rw [hshift_r]
  -- Step 4: Integrate over `(K × Circle1) × (K × Circle1)` and regroup as `triplePairing` on `G × Circle1`!
  have hLHS_eq : triplePairing (G × Circle1) μX A C B =
      ∫ t₁ : Circle1, ∫ t₂ : Circle1,
        (∫ g₁ : G, ∫ g₂ : G, A (g₁ - g₂, t₁ - t₂) * C (g₂, t₂) * B (g₁, t₁) ∂μG ∂μG) ∂μT ∂μT := by
    have hint_all (t₁ : Circle1) (g₁ : G) :
        Integrable (fun p : G × Circle1 => A (g₁ - p.1, t₁ - p.2) * C p * B (g₁, t₁)) (μG.prod μT) := by
      have hm : Measurable (fun p : G × Circle1 => A (g₁ - p.1, t₁ - p.2) * C p * B (g₁, t₁)) :=
        ((hAm.comp ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd))).mul hCm).mul
          measurable_const
      refine ⟨hm.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun p => ?_)⟩
      have h1 := hA01 (g₁ - p.1, t₁ - p.2); have h2 := hC01 p; have h3 := hB01 (g₁, t₁)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg h1.1 h2.1) h3.1)]
      have h12 : A (g₁ - p.1, t₁ - p.2) * C p ≤ 1 := by nlinarith [h1.1, h1.2, h2.1, h2.2]
      nlinarith [mul_nonneg h1.1 h2.1, h3.1, h3.2]
    have hstepA : triplePairing (G × Circle1) μX A C B =
        ∫ x : G × Circle1, ∫ t₂ : Circle1, ∫ g₂ : G,
          A (x.1 - g₂, x.2 - t₂) * C (g₂, t₂) * B (x.1, x.2) ∂μG ∂μT ∂μX := by
      unfold triplePairing
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [← integral_mul_const]
      exact MeasureTheory.integral_prod_symm _ (hint_all x.2 x.1)
    rw [hstepA]
    have hint_x : Integrable (fun x : G × Circle1 => ∫ t₂ : Circle1, ∫ g₂ : G,
        A (x.1 - g₂, x.2 - t₂) * C (g₂, t₂) * B (x.1, x.2) ∂μG ∂μT) (μG.prod μT) := by
      have hm_in : Measurable (fun q : (G × Circle1) × (G × Circle1) => A (q.1 - q.2) * C q.2 * B q.1) :=
        ((hAm.comp (measurable_fst.sub measurable_snd)).mul (hCm.comp measurable_snd)).mul
          (hBm.comp measurable_fst)
      have hm : Measurable (fun x : G × Circle1 => ∫ y : G × Circle1, A (x - y) * C y * B x ∂μX) :=
        (StronglyMeasurable.integral_prod_right' hm_in.stronglyMeasurable).measurable
      have heq : (fun x : G × Circle1 => ∫ t₂ : Circle1, ∫ g₂ : G,
            A (x.1 - g₂, x.2 - t₂) * C (g₂, t₂) * B (x.1, x.2) ∂μG ∂μT) =
          fun x => ∫ y : G × Circle1, A (x - y) * C y * B x ∂μX :=
        funext fun x => (MeasureTheory.integral_prod_symm _ (hint_all x.2 x.1)).symm
      rw [heq]
      refine ⟨hm.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun x => ?_)⟩
      have hnn : 0 ≤ ∫ y : G × Circle1, A (x - y) * C y * B x ∂μX :=
        integral_nonneg fun y => mul_nonneg (mul_nonneg (hA01 _).1 (hC01 _).1) (hB01 _).1
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      calc _ ≤ ∫ _ : G × Circle1, (1 : ℝ) ∂μX := by
            refine integral_mono (hint_all x.2 x.1) (integrable_const 1) fun y => ?_
            have h1 := hA01 (x - y); have h2 := hC01 y; have h3 := hB01 x
            have h12 : A (x - y) * C y ≤ 1 := by nlinarith [h1.1, h1.2, h2.1, h2.2]
            nlinarith [mul_nonneg h1.1 h2.1, h3.1, h3.2]
        _ = 1 := by simp
    rw [show μX = μG.prod μT from rfl, MeasureTheory.integral_prod_symm _ hint_x]
    refine integral_congr_ae (Eventually.of_forall fun t₁ => ?_)
    -- Swap `g₁` and `t₂`!
    have hint_gt : Integrable (fun p : G × Circle1 =>
        ∫ g₂ : G, A (p.1 - g₂, t₁ - p.2) * C (g₂, p.2) * B (p.1, t₁) ∂μG) (μG.prod μT) := by
      have hm1 : Measurable (fun q : (G × Circle1) × G =>
          A (q.1.1 - q.2, t₁ - q.1.2) * C (q.2, q.1.2) * B (q.1.1, t₁)) :=
        ((hAm.comp (((measurable_fst.comp measurable_fst).sub measurable_snd).prodMk
          (measurable_const.sub (measurable_snd.comp measurable_fst)))).mul
          (hCm.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).mul
          (hBm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_const))
      have hm : Measurable (fun p : G × Circle1 =>
          ∫ g₂ : G, A (p.1 - g₂, t₁ - p.2) * C (g₂, p.2) * B (p.1, t₁) ∂μG) :=
        (StronglyMeasurable.integral_prod_right' hm1.stronglyMeasurable).measurable
      refine ⟨hm.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun p => ?_)⟩
      have hnn : 0 ≤ ∫ g₂ : G, A (p.1 - g₂, t₁ - p.2) * C (g₂, p.2) * B (p.1, t₁) ∂μG :=
        integral_nonneg fun g₂ => mul_nonneg (mul_nonneg (hA01 _).1 (hC01 _).1) (hB01 _).1
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      calc _ ≤ ∫ _ : G, (1 : ℝ) ∂μG := by
            refine integral_mono ?_ (integrable_const 1) fun g₂ => ?_
            · exact ⟨(hm1.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable,
                HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun g₂ => by
                  have h1 := hA01 (p.1 - g₂, t₁ - p.2); have h2 := hC01 (g₂, p.2); have h3 := hB01 (p.1, t₁)
                  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg h1.1 h2.1) h3.1)]
                  have h12 : A (p.1 - g₂, t₁ - p.2) * C (g₂, p.2) ≤ 1 := by nlinarith [h1.1, h1.2, h2.1, h2.2]
                  nlinarith [mul_nonneg h1.1 h2.1, h3.1, h3.2])⟩
            · have h1 := hA01 (p.1 - g₂, t₁ - p.2); have h2 := hC01 (g₂, p.2); have h3 := hB01 (p.1, t₁)
              have h12 : A (p.1 - g₂, t₁ - p.2) * C (g₂, p.2) ≤ 1 := by nlinarith [h1.1, h1.2, h2.1, h2.2]
              nlinarith [mul_nonneg h1.1 h2.1, h3.1, h3.2]
        _ = 1 := by rw [integral_const, probReal_univ, one_smul]
    exact MeasureTheory.integral_integral_swap hint_gt
  rw [hLHS_eq]
  -- Evaluate the outer `μKT × μKT` integral (which only depends on `(r.1.2, r.2.2) : Circle1 × Circle1`).
  let J : Circle1 × Circle1 → ℝ := fun t =>
    ∫ g₁ : G, ∫ g₂ : G, A (g₁ - g₂, t.1 - t.2) * C (g₂, t.2) * B (g₁, t.1) ∂μG ∂μG
  have hJ_int : Integrable (fun r : (K × Circle1) × (K × Circle1) => J (r.1.2, r.2.2)) (μKT.prod μKT) := by
    have heq : (fun r : (K × Circle1) × (K × Circle1) => J (r.1.2, r.2.2)) =
        fun r => ∫ p : G × G, Φ (p, r) ∂(μG.prod μG) := funext fun r => (hshift_r r).symm
    rw [heq]
    exact hΦ_int.integral_prod_right
  have hmJ : Measurable J := by
    have hm1 : Measurable (fun q : (Circle1 × Circle1) × (G × G) =>
        A (q.2.1 - q.2.2, q.1.1 - q.1.2) * C (q.2.2, q.1.2) * B (q.2.1, q.1.1)) :=
      ((hAm.comp (((measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd)).prodMk
        ((measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst)))).mul
        (hCm.comp ((measurable_snd.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst)))).mul
        (hBm.comp ((measurable_fst.comp measurable_snd).prodMk (measurable_fst.comp measurable_fst)))
    have hm2 : Measurable (fun t : Circle1 × Circle1 =>
        ∫ g : G × G, A (g.1 - g.2, t.1 - t.2) * C (g.2, t.2) * B (g.1, t.1) ∂(μG.prod μG)) :=
      (StronglyMeasurable.integral_prod_right' hm1.stronglyMeasurable).measurable
    have heqJ : J = fun t => ∫ g : G × G, A (g.1 - g.2, t.1 - t.2) * C (g.2, t.2) * B (g.1, t.1) ∂(μG.prod μG) := by
      ext t
      have hint_g : Integrable (fun g : G × G =>
          A (g.1 - g.2, t.1 - t.2) * C (g.2, t.2) * B (g.1, t.1)) (μG.prod μG) := by
        refine ⟨(hm1.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable,
          HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun g => ?_)⟩
        have h1 := hA01 (g.1 - g.2, t.1 - t.2); have h2 := hC01 (g.2, t.2); have h3 := hB01 (g.1, t.1)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg h1.1 h2.1) h3.1)]
        have h12 : A (g.1 - g.2, t.1 - t.2) * C (g.2, t.2) ≤ 1 := by nlinarith [h1.1, h1.2, h2.1, h2.2]
        nlinarith [mul_nonneg h1.1 h2.1, h3.1, h3.2]
      exact (MeasureTheory.integral_prod _ hint_g).symm
    rw [heqJ]; exact hm2
  change _ = ∫ r : (K × Circle1) × (K × Circle1), J (r.1.2, r.2.2) ∂(μKT.prod μKT)
  rw [MeasureTheory.integral_prod _ hJ_int]
  have hmap : Measure.map (Prod.snd : K × Circle1 → Circle1) μKT = μT := by
    simp [μKT, Measure.map_snd_prod]
  have hinner_K : ∀ t₁ : Circle1,
      (∫ y : K × Circle1, J (t₁, y.2) ∂μKT) = ∫ t₂ : Circle1, J (t₁, t₂) ∂μT := fun t₁ => by
    calc ∫ y : K × Circle1, J (t₁, y.2) ∂μKT
        = ∫ t₂ : Circle1, J (t₁, t₂) ∂(Measure.map (Prod.snd : K × Circle1 → Circle1) μKT) :=
          (integral_map measurable_snd.aemeasurable
            (hmJ.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).symm
      _ = ∫ t₂ : Circle1, J (t₁, t₂) ∂μT := by rw [hmap]
  simp_rw [hinner_K]
  have hmeas_out : Measurable (fun t₁ : Circle1 => ∫ t₂ : Circle1, J (t₁, t₂) ∂μT) :=
    (StronglyMeasurable.integral_prod_right' hmJ.stronglyMeasurable).measurable
  symm
  calc ∫ x : K × Circle1, ∫ t₂ : Circle1, J (x.2, t₂) ∂μT ∂μKT
      = ∫ t₁ : Circle1, ∫ t₂ : Circle1, J (t₁, t₂) ∂μT ∂(Measure.map (Prod.snd : K × Circle1 → Circle1) μKT) :=
        (integral_map measurable_snd.aemeasurable hmeas_out.aestronglyMeasurable).symm
    _ = ∫ t₁ : Circle1, ∫ t₂ : Circle1, J (t₁, t₂) ∂μT ∂μT := by rw [hmap]

/-- Fourier identification of the fibre-averaged function `g ↦ ∫_{K × T} F(g + k, t) d(μK × μT)`
with `α * 1_{I}(π g)` almost everywhere on `CompactDual Γ`. -/
lemma fibreMean_ae_eq (Γ : AddSubgroup EventualInt) (h1 : constOne ∈ Γ) [Countable Γ]
    (μG : Measure (CompactDual Γ)) [μG.IsAddHaarMeasure] [IsProbabilityMeasure μG]
    (μK : Measure (DualKernel Γ h1)) [μK.IsAddHaarMeasure] [IsProbabilityMeasure μK]
    {F : CompactDual Γ × Circle1 → ℝ} (hFm : Measurable F) (hF01 : ∀ x, F x ∈ Icc (0 : ℝ) 1)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (hcoeff : ∀ m : ℤ,
      (charDualProd Γ).coeff (μG.prod μT) (fun x => (F x : ℂ)) (m • ⟨constOne, h1⟩, 0) =
        (α : ℂ) * ∫ u in intervalI, conj (fourier m (u : Circle1))) :
    (fun g : CompactDual Γ => ∫ p : DualKernel Γ h1 × Circle1, F (g + p.1.1, p.2) ∂(μK.prod μT))
      =ᵐ[μG] fun g => if liftU (dualEvalConstOne Γ h1 g) ∈ intervalI then α else 0 := by
  let G := CompactDual Γ
  let K := DualKernel Γ h1
  let μKT : Measure (K × Circle1) := μK.prod μT
  let pi1 := dualEvalConstOne Γ h1
  let Fbar : G → ℝ := fun g => ∫ p : K × Circle1, F (g + p.1.1, p.2) ∂μKT
  let F0 : G → ℝ := fun g => if liftU (pi1 g) ∈ intervalI then α else 0
  have hFbar_m : Measurable Fbar := by
    have hKsub : Measurable (Subtype.val : K → G) := continuous_subtype_val.measurable
    have hm : Measurable (fun q : G × (K × Circle1) => F (q.1 + q.2.1.1, q.2.2)) :=
      hFm.comp ((measurable_fst.add (hKsub.comp (measurable_fst.comp measurable_snd))).prodMk
        (measurable_snd.comp measurable_snd))
    exact (StronglyMeasurable.integral_prod_right' hm.stronglyMeasurable).measurable
  have hFbar_01 : ∀ g, Fbar g ∈ Icc (0 : ℝ) 1 := fun g => by
    constructor
    · exact integral_nonneg fun p => (hF01 _).1
    · calc ∫ p : K × Circle1, F (g + p.1.1, p.2) ∂μKT
          ≤ ∫ _ : K × Circle1, (1 : ℝ) ∂μKT := by
            refine integral_mono ?_ (integrable_const 1) fun p => (hF01 _).2
            have hKsub : Measurable (Subtype.val : K → G) := continuous_subtype_val.measurable
            exact ⟨(hFm.comp ((measurable_const.add (hKsub.comp measurable_fst)).prodMk measurable_snd)).aestronglyMeasurable,
              HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun p => by
                rw [Real.norm_eq_abs, abs_of_nonneg (hF01 _).1]; exact (hF01 _).2)⟩
        _ = 1 := by simp
  have hF0_m : Measurable F0 := by
    have hset : MeasurableSet {g : G | liftU (pi1 g) ∈ intervalI} :=
      measurableSet_intervalI.preimage (measurable_liftU.comp (continuous_dualEvalConstOne Γ h1).measurable)
    exact Measurable.ite hset measurable_const measurable_const
  have hF0_01 : ∀ g, F0 g ∈ Icc (0 : ℝ) 1 := fun g => by
    dsimp only [F0]; split_ifs
    · exact hα
    · exact ⟨le_rfl, zero_le_one⟩
  let f1C : G → ℂ := fun g => (Fbar g : ℂ)
  let f2C : G → ℂ := fun g => (F0 g : ℂ)
  have hf1_m : Measurable f1C := Complex.continuous_ofReal.measurable.comp hFbar_m
  have hf2_m : Measurable f2C := Complex.continuous_ofReal.measurable.comp hF0_m
  have hf1_bd : ∀ g, ‖f1C g‖ ≤ 1 := fun g => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hFbar_01 g).1]; exact (hFbar_01 g).2
  have hf2_bd : ∀ g, ‖f2C g‖ ≤ 1 := fun g => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hF0_01 g).1]; exact (hF0_01 g).2
  -- Show `(charDual Γ).coeff μG f1C γ = (charDual Γ).coeff μG f2C γ` for every `γ : Γ`.
  have hcoeff_eq : ∀ γ : Γ, (charDual Γ).coeff μG f1C γ = (charDual Γ).coeff μG f2C γ := by
    intro γ
    -- First compute `(charDual Γ).coeff μG f1C γ = (∫ k : K, ch γ k.1 ∂μK) * (charDualProd Γ).coeff (μG.prod μT) F (γ, 0)`.
    have hLHS : (charDual Γ).coeff μG f1C γ =
        (∫ k : K, (charDual Γ).ch γ k.1 ∂μK) *
        (charDualProd Γ).coeff (μG.prod μT) (fun x => (F x : ℂ)) (γ, 0) := by
      unfold CharSystem.coeff
      have hKsub : Measurable (Subtype.val : K → G) := continuous_subtype_val.measurable
      have hjoint : Integrable (fun q : G × (K × Circle1) =>
          conj ((charDual Γ).ch γ q.1) * (F (q.1 + q.2.1.1, q.2.2) : ℂ)) (μG.prod μKT) := by
        have hm : Measurable (fun q : G × (K × Circle1) =>
            conj ((charDual Γ).ch γ q.1) * (F (q.1 + q.2.1.1, q.2.2) : ℂ)) :=
          (Complex.continuous_conj.measurable.comp (((charDual Γ).ch γ).continuous.measurable.comp measurable_fst)).mul
            (Complex.continuous_ofReal.measurable.comp
              (hFm.comp ((measurable_fst.add (hKsub.comp (measurable_fst.comp measurable_snd))).prodMk
                (measurable_snd.comp measurable_snd))))
        refine ⟨hm.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun q => ?_)⟩
        rw [norm_mul, RCLike.norm_conj, (charDual Γ).ch_norm_eq_one, one_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (hF01 _).1]
        exact (hF01 _).2
      have hpull : (fun g : G => conj ((charDual Γ).ch γ g) * f1C g) =
          fun g => ∫ p : K × Circle1, conj ((charDual Γ).ch γ g) * (F (g + p.1.1, p.2) : ℂ) ∂μKT := by
        ext g
        dsimp only [f1C, Fbar]
        have hof : ∫ p : K × Circle1, (F (g + p.1.1, p.2) : ℂ) ∂μKT =
            ((∫ p : K × Circle1, F (g + p.1.1, p.2) ∂μKT : ℝ) : ℂ) := integral_ofReal
        rw [← hof, integral_const_mul]
      rw [hpull, MeasureTheory.integral_integral_swap hjoint]
      have hinner : ∀ p : K × Circle1,
          (∫ g : G, conj ((charDual Γ).ch γ g) * (F (g + p.1.1, p.2) : ℂ) ∂μG) =
            (charDual Γ).ch γ p.1.1 * ∫ g' : G, conj ((charDual Γ).ch γ g') * (F (g', p.2) : ℂ) ∂μG := by
        intro p
        have hrew : (fun g : G => conj ((charDual Γ).ch γ g) * (F (g + p.1.1, p.2) : ℂ)) =
            fun g => (charDual Γ).ch γ p.1.1 * (conj ((charDual Γ).ch γ (g + p.1.1)) * (F (g + p.1.1, p.2) : ℂ)) := by
          ext g
          rw [(charDual Γ).ch_map_add, map_mul]
          have hunit : (charDual Γ).ch γ p.1.1 * conj ((charDual Γ).ch γ p.1.1) = 1 := by
            rw [← (charDual Γ).ch_neg, ← (charDual Γ).ch_add, add_neg_cancel, (charDual Γ).ch_zero]; rfl
          calc conj ((charDual Γ).ch γ g) * (F (g + p.1.1, p.2) : ℂ)
              = ((charDual Γ).ch γ p.1.1 * conj ((charDual Γ).ch γ p.1.1)) *
                  (conj ((charDual Γ).ch γ g) * (F (g + p.1.1, p.2) : ℂ)) := by rw [hunit, one_mul]
            _ = (charDual Γ).ch γ p.1.1 *
                  (conj ((charDual Γ).ch γ g) * conj ((charDual Γ).ch γ p.1.1) * (F (g + p.1.1, p.2) : ℂ)) := by ring
        rw [hrew, integral_const_mul]
        congr 1
        exact MeasureTheory.integral_add_right_eq_self
          (fun g' : G => conj ((charDual Γ).ch γ g') * (F (g', p.2) : ℂ)) p.1.1
      rw [integral_congr_ae (Eventually.of_forall hinner)]
      have hprod_split :
          (∫ p : K × Circle1, (charDual Γ).ch γ p.1.1 *
            (∫ g' : G, conj ((charDual Γ).ch γ g') * (F (g', p.2) : ℂ) ∂μG) ∂μKT) =
          (∫ k : K, (charDual Γ).ch γ k.1 ∂μK) *
          (∫ t : Circle1, ∫ g' : G, conj ((charDual Γ).ch γ g') * (F (g', t) : ℂ) ∂μG ∂μT) := by
        have hint_p : Integrable (fun p : K × Circle1 => (charDual Γ).ch γ p.1.1 *
            (∫ g' : G, conj ((charDual Γ).ch γ g') * (F (g', p.2) : ℂ) ∂μG)) (μK.prod μT) := by
          have hm1 : Measurable (fun t : Circle1 => ∫ g' : G, conj ((charDual Γ).ch γ g') * (F (g', t) : ℂ) ∂μG) :=
            (StronglyMeasurable.integral_prod_right'
              (f := fun q : Circle1 × G => conj ((charDual Γ).ch γ q.2) * (F (q.2, q.1) : ℂ))
              (((Complex.continuous_conj.measurable.comp (((charDual Γ).ch γ).continuous.measurable.comp measurable_snd)).mul
                (Complex.continuous_ofReal.measurable.comp (hFm.comp (measurable_snd.prodMk measurable_fst)))).stronglyMeasurable)).measurable
          refine ⟨((((charDual Γ).ch γ).continuous.measurable.comp (hKsub.comp measurable_fst)).mul
            (hm1.comp measurable_snd)).aestronglyMeasurable,
            HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun p => ?_)⟩
          rw [norm_mul, (charDual Γ).ch_norm_eq_one, one_mul]
          calc ‖∫ g' : G, conj ((charDual Γ).ch γ g') * (F (g', p.2) : ℂ) ∂μG‖
              ≤ ∫ g' : G, ‖conj ((charDual Γ).ch γ g') * (F (g', p.2) : ℂ)‖ ∂μG :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ _ : G, (1 : ℝ) ∂μG := by
                refine integral_mono ?_ (integrable_const 1) fun g' => ?_
                · exact ⟨(((Complex.continuous_conj.measurable.comp ((charDual Γ).ch γ).continuous.measurable).mul
                    (Complex.continuous_ofReal.measurable.comp (hFm.comp (measurable_id.prodMk measurable_const)))).norm).aestronglyMeasurable,
                    HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun g' => by
                      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul, RCLike.norm_conj,
                        (charDual Γ).ch_norm_eq_one, one_mul, Complex.norm_real, Real.norm_eq_abs,
                        abs_of_nonneg (hF01 _).1]; exact (hF01 _).2)⟩
                · rw [norm_mul, RCLike.norm_conj, (charDual Γ).ch_norm_eq_one, one_mul, Complex.norm_real,
                    Real.norm_eq_abs, abs_of_nonneg (hF01 _).1]; exact (hF01 _).2
            _ = 1 := by rw [integral_const, probReal_univ, one_smul]
        rw [show μKT = μK.prod μT from rfl, MeasureTheory.integral_prod _ hint_p]
        simp_rw [integral_const_mul, integral_mul_const]
      rw [hprod_split]
      congr 1
      -- Swap `t` and `g'` to match `(charDualProd Γ).coeff (μG.prod μT) F (γ, 0)`.
      have hint_gt : Integrable (fun x : G × Circle1 => conj ((charDual Γ).ch γ x.1) * (F x : ℂ)) (μG.prod μT) := by
        refine ⟨((Complex.continuous_conj.measurable.comp (((charDual Γ).ch γ).continuous.measurable.comp measurable_fst)).mul
          (Complex.continuous_ofReal.measurable.comp hFm)).aestronglyMeasurable,
          HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun x => ?_)⟩
        rw [norm_mul, RCLike.norm_conj, (charDual Γ).ch_norm_eq_one, one_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (hF01 _).1]; exact (hF01 _).2
      rw [← MeasureTheory.integral_prod_symm _ hint_gt]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      change conj ((charDual Γ).ch γ x.1) * (F x : ℂ) =
        conj (fourier (1 : ℤ) (x.1.1 γ) * fourier 0 x.2) * (F x : ℂ)
      rw [fourier_zero, mul_one]; rfl
    -- Now split by whether `γ ∈ ℤ·constOne`.
    by_cases hγ : γ ∈ AddSubgroup.zmultiples (⟨constOne, h1⟩ : Γ)
    · obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hγ
      have hK1 : ∫ k : K, (charDual Γ).ch (m • ⟨constOne, h1⟩) k.1 ∂μK = 1 := by
        have hfun : (fun k : K => (charDual Γ).ch (m • ⟨constOne, h1⟩) k.1) = fun _ => (1 : ℂ) := by
          ext k
          change fourier (1 : ℤ) (k.1.toAddMonoidHom (m • ⟨constOne, h1⟩)) = 1
          rw [map_zsmul]
          have hk0 : k.1.toAddMonoidHom ⟨constOne, h1⟩ = 0 := k.2
          rw [hk0, smul_zero, fourier_eval_zero]
        rw [hfun, integral_const, probReal_univ, one_smul]
      rw [hLHS, hK1, one_mul, hcoeff m]
      -- Compute `(charDual Γ).coeff μG f2C (m • ⟨constOne, h1⟩)` via `map_dualEvalConstOne_eq_muT`.
      unfold CharSystem.coeff
      have hch_m : ∀ g : G, (charDual Γ).ch (m • ⟨constOne, h1⟩) g = fourier m (pi1 g) := fun g => by
        change fourier (1 : ℤ) (g.toAddMonoidHom (m • ⟨constOne, h1⟩)) = fourier m (pi1 g)
        rw [map_zsmul, fourier_apply, fourier_apply, one_zsmul]; rfl
      have hpull_π : ∫ g : G, conj ((charDual Γ).ch (m • ⟨constOne, h1⟩) g) * f2C g ∂μG =
          ∫ t : Circle1, conj (fourier m t) * (if liftU t ∈ intervalI then (α : ℂ) else 0) ∂μT := by
        rw [← map_dualEvalConstOne_eq_muT Γ h1 μG]
        have hm_t : Measurable (fun t : Circle1 =>
            conj (fourier m t) * (if liftU t ∈ intervalI then (α : ℂ) else 0)) :=
          (Complex.continuous_conj.measurable.comp (fourier m).continuous.measurable).mul
            (Measurable.ite (measurableSet_intervalI.preimage measurable_liftU) measurable_const measurable_const)
        rw [integral_map (continuous_dualEvalConstOne Γ h1).measurable.aemeasurable hm_t.aestronglyMeasurable]
        refine integral_congr_ae (Eventually.of_forall fun g => ?_)
        dsimp only
        rw [hch_m g]; dsimp only [f2C, F0, pi1]; split_ifs <;> simp
      rw [hpull_π, integral_muT_eq_Ioc]
      have hfun_I : EqOn
          (fun u : ℝ => conj (fourier m (u : Circle1)) * (if liftU (u : Circle1) ∈ intervalI then (α : ℂ) else 0))
          (intervalI.indicator (fun u : ℝ => (α : ℂ) * conj (fourier m (u : Circle1))))
          (Ioc (-(1 : ℝ) / 2) (1 / 2)) := by
        intro u hu
        dsimp only
        rw [liftU_coe hu]
        by_cases huI : u ∈ intervalI
        · simp only [huI, ite_true, Set.indicator_of_mem huI]; ring
        · simp only [huI, ite_false, mul_zero, Set.indicator_of_notMem huI]
      rw [setIntegral_congr_fun measurableSet_Ioc hfun_I, setIntegral_indicator measurableSet_intervalI]
      have hsub : intervalI ⊆ Ioc (-(1 : ℝ) / 2) (1 / 2) := fun u hu =>
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rw [inter_eq_right.mpr hsub, integral_const_mul]
    · -- `γ ∉ ℤ·constOne`: both sides are `0`!
      have hK0 : ∫ k : K, (charDual Γ).ch γ k.1 ∂μK = 0 :=
        integral_dualKernel_char_eq_zero Γ h1 μK hγ
      rw [hLHS, hK0, zero_mul]
      -- For `f2C`, shifting by `-k.1` leaves `f2C (g - k.1) = f2C g` invariant!
      have hRHS0 : (charDual Γ).coeff μG f2C γ =
          (∫ k : K, (charDual Γ).ch γ k.1 ∂μK) * (charDual Γ).coeff μG f2C γ := by
        have hstep : ∀ k : K, (charDual Γ).coeff μG f2C γ =
            (charDual Γ).ch γ k.1 * (charDual Γ).coeff μG f2C γ := by
          intro k
          unfold CharSystem.coeff
          rw [← integral_const_mul, ← MeasureTheory.integral_sub_right_eq_self
            (fun g : G => conj ((charDual Γ).ch γ g) * f2C g) k.1]
          refine integral_congr_ae (Eventually.of_forall fun g => ?_)
          dsimp only
          have hπk : pi1 (g - k.1) = pi1 g := by rw [map_sub, k.2, sub_zero]
          have hf2k : f2C (g - k.1) = f2C g := by dsimp only [f2C, F0]; rw [hπk]
          rw [hf2k, (charDual Γ).ch_map_sub, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
          ring
        calc (charDual Γ).coeff μG f2C γ
            = ∫ _ : K, (charDual Γ).coeff μG f2C γ ∂μK := by
                rw [integral_const, probReal_univ, one_smul]
          _ = ∫ k : K, (charDual Γ).ch γ k.1 * (charDual Γ).coeff μG f2C γ ∂μK := by
              refine integral_congr_ae (Eventually.of_forall hstep)
          _ = (∫ k : K, (charDual Γ).ch γ k.1 ∂μK) * (charDual Γ).coeff μG f2C γ :=
              integral_mul_const _ _
      rw [hRHS0, hK0, zero_mul]
  -- Conclude by Fourier uniqueness on `G`!
  let Lp1 := CharSystem.toLp2 μG hf1_m hf1_bd
  let Lp2 := CharSystem.toLp2 μG hf2_m hf2_bd
  have hae_C : (Lp1 : G → ℂ) =ᵐ[μG] (Lp2 : G → ℂ) :=
    (charDual Γ).ae_eq_of_coeff_eq μG fun γ => by
      rw [(charDual Γ).coeff_toLp2 μG hf1_m hf1_bd γ, (charDual Γ).coeff_toLp2 μG hf2_m hf2_bd γ]
      exact hcoeff_eq γ
  have hae1 : (Lp1 : G → ℂ) =ᵐ[μG] f1C :=
    (MemLp.of_bound (μ := μG) hf1_m.aestronglyMeasurable 1 (Eventually.of_forall hf1_bd)).coeFn_toLp
  have hae2 : (Lp2 : G → ℂ) =ᵐ[μG] f2C :=
    (MemLp.of_bound (μ := μG) hf2_m.aestronglyMeasurable 1 (Eventually.of_forall hf2_bd)).coeFn_toLp
  filter_upwards [hae_C, hae1, hae2] with g h12 h1g h2g
  exact Complex.ofReal_injective (h1g.symm.trans (h12.trans h2g))

lemma arcL_eq_zero_of_zero {x y z : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1)
    (h0 : x = 0 ∨ y = 0 ∨ z = 0) : arcL x y z = 0 := by
  rw [arcL_eq_zero_iff_Phi_eq_zero hx hy hz, Graham.PathLimit.Phi_eq_zero_iff hx.1 hy.1 hz.1]
  rcases h0 with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))

/-- Evaluation of the constant-fibre integral of `arcL (a * 1_I(π g₁)) (b * 1_I(π(g₁+g₂))) (c * 1_I(π g₂))`
over `(CompactDual Γ)²`: equals `(3 / 100) * arcL a b c`. -/
lemma integral_arcL_on_dual (Γ : AddSubgroup EventualInt) (h1 : constOne ∈ Γ) [Countable Γ]
    (μG : Measure (CompactDual Γ)) [μG.IsAddHaarMeasure] [IsProbabilityMeasure μG]
    {a b c : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) :
    (∫ g₁ : CompactDual Γ, ∫ g₂ : CompactDual Γ,
      arcL
        (if liftU (dualEvalConstOne Γ h1 g₁) ∈ intervalI then a else 0)
        (if liftU (dualEvalConstOne Γ h1 (g₁ + g₂)) ∈ intervalI then b else 0)
        (if liftU (dualEvalConstOne Γ h1 g₂) ∈ intervalI then c else 0) ∂μG ∂μG) =
      (3 / 100 : ℝ) * arcL a b c := by
  let pi1 := dualEvalConstOne Γ h1
  let H : Circle1 × Circle1 → ℝ := fun t =>
    arcL
      (if liftU t.1 ∈ intervalI then a else 0)
      (if liftU (t.1 + t.2) ∈ intervalI then b else 0)
      (if liftU t.2 ∈ intervalI then c else 0)
  have hmH : Measurable H := by
    have h1m : Measurable (fun t : Circle1 × Circle1 => if liftU t.1 ∈ intervalI then a else 0) :=
      Measurable.ite (measurableSet_intervalI.preimage (measurable_liftU.comp measurable_fst))
        measurable_const measurable_const
    have h2m : Measurable (fun t : Circle1 × Circle1 => if liftU (t.1 + t.2) ∈ intervalI then b else 0) :=
      Measurable.ite (measurableSet_intervalI.preimage (measurable_liftU.comp (measurable_fst.add measurable_snd)))
        measurable_const measurable_const
    have h3m : Measurable (fun t : Circle1 × Circle1 => if liftU t.2 ∈ intervalI then c else 0) :=
      Measurable.ite (measurableSet_intervalI.preimage (measurable_liftU.comp measurable_snd))
        measurable_const measurable_const
    exact measurable_arcL_comp h1m h2m h3m
  have hpi_meas : Measurable pi1 := (continuous_dualEvalConstOne Γ h1).measurable
  have hmap : Measure.map pi1 μG = μT := map_dualEvalConstOne_eq_muT Γ h1 μG
  have hinner : ∀ g₁ : CompactDual Γ,
      (∫ g₂ : CompactDual Γ, H (pi1 g₁, pi1 g₂) ∂μG) =
        ∫ t₂ : Circle1, H (pi1 g₁, t₂) ∂μT := fun g₁ => by
    calc ∫ g₂ : CompactDual Γ, H (pi1 g₁, pi1 g₂) ∂μG
        = ∫ t₂ : Circle1, H (pi1 g₁, t₂) ∂(Measure.map pi1 μG) :=
          (integral_map hpi_meas.aemeasurable
            (hmH.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).symm
      _ = ∫ t₂ : Circle1, H (pi1 g₁, t₂) ∂μT := by rw [hmap]
  have hrew : (∫ g₁ : CompactDual Γ, ∫ g₂ : CompactDual Γ,
      arcL
        (if liftU (dualEvalConstOne Γ h1 g₁) ∈ intervalI then a else 0)
        (if liftU (dualEvalConstOne Γ h1 (g₁ + g₂)) ∈ intervalI then b else 0)
        (if liftU (dualEvalConstOne Γ h1 g₂) ∈ intervalI then c else 0) ∂μG ∂μG) =
      ∫ t₁ : Circle1, ∫ t₂ : Circle1, H (t₁, t₂) ∂μT ∂μT := by
    have h1 : ∀ g₁ g₂ : CompactDual Γ,
        arcL
          (if liftU (dualEvalConstOne Γ h1 g₁) ∈ intervalI then a else 0)
          (if liftU (dualEvalConstOne Γ h1 (g₁ + g₂)) ∈ intervalI then b else 0)
          (if liftU (dualEvalConstOne Γ h1 g₂) ∈ intervalI then c else 0) =
        H (pi1 g₁, pi1 g₂) := fun g₁ g₂ => by
      dsimp only [H, pi1]; rw [map_add]
    simp_rw [h1, hinner]
    have hm_out : Measurable (fun t₁ : Circle1 => ∫ t₂ : Circle1, H (t₁, t₂) ∂μT) :=
      (StronglyMeasurable.integral_prod_right' hmH.stronglyMeasurable).measurable
    calc ∫ g₁ : CompactDual Γ, ∫ t₂ : Circle1, H (pi1 g₁, t₂) ∂μT ∂μG
        = ∫ t₁ : Circle1, ∫ t₂ : Circle1, H (t₁, t₂) ∂μT ∂(Measure.map pi1 μG) :=
          (integral_map hpi_meas.aemeasurable hm_out.aestronglyMeasurable).symm
      _ = ∫ t₁ : Circle1, ∫ t₂ : Circle1, H (t₁, t₂) ∂μT ∂μT := by rw [hmap]
  rw [hrew, integral_muT_eq_Ioc]
  -- Evaluate `∫ t₁ ∈ Ioc (-1/2) (1/2), ∫ t₂ ∈ Circle1, H (t₁, t₂)` via `domainD`!
  have hinner_T : ∀ x₁ : ℝ, x₁ ∈ Ioc (-(1 : ℝ) / 2) (1 / 2) →
      (∫ t₂ : Circle1, H ((x₁ : Circle1), t₂) ∂μT) =
        ∫ y : ℝ, domainD.indicator (fun _ => arcL a b c) (x₁, y) := by
    intro x₁ hx₁
    rw [integral_muT_eq_Ioc]
    have hfun : EqOn (fun x₂ : ℝ => H ((x₁ : Circle1), (x₂ : Circle1)))
        (fun x₂ : ℝ => domainD.indicator (fun _ => arcL a b c) (x₁, x₁ + x₂))
        (Ioc (-(1 : ℝ) / 2) (1 / 2)) := by
      intro x₂ hx₂
      dsimp only [H]
      rw [liftU_coe hx₁, liftU_coe hx₂]
      by_cases h12 : x₁ ∈ intervalI ∧ x₂ ∈ intervalI
      · have hsum_mem : x₁ + x₂ ∈ Ioc (-(1 : ℝ) / 2) (1 / 2) :=
          ⟨by linarith [h12.1.1, h12.2.1], by linarith [h12.1.2, h12.2.2]⟩
        have hlift : liftU ((x₁ : Circle1) + (x₂ : Circle1)) = x₁ + x₂ := by
          rw [← QuotientAddGroup.mk_add]; exact liftU_coe hsum_mem
        rw [hlift]
        by_cases h3 : x₁ + x₂ ∈ intervalI
        · have hmemD : (x₁, x₁ + x₂) ∈ domainD := by
            refine ⟨h12.1, h3, ?_⟩
            show x₁ + x₂ - x₁ ∈ intervalI
            rw [add_sub_cancel_left]; exact h12.2
          simp only [h12.1, h12.2, h3, ite_true, Set.indicator_of_mem hmemD]
        · have hnotD : (x₁, x₁ + x₂) ∉ domainD := fun h => h3 h.2.1
          simp only [h12.1, h12.2, h3, ite_true, ite_false, Set.indicator_of_notMem hnotD]
          exact arcL_eq_zero_of_zero ha ⟨le_rfl, zero_le_one⟩ hc (Or.inr (Or.inl rfl))
      · have hnotD : (x₁, x₁ + x₂) ∉ domainD := by
          intro h; apply h12; refine ⟨h.1, ?_⟩
          have h2 : x₁ + x₂ - x₁ ∈ intervalI := h.2.2
          rwa [add_sub_cancel_left] at h2
        rw [Set.indicator_of_notMem hnotD]
        by_cases hx1I : x₁ ∈ intervalI
        · have hx2I : x₂ ∉ intervalI := fun h => h12 ⟨hx1I, h⟩
          simp only [hx1I, hx2I, ite_true, ite_false]
          have hb_if : (if liftU ((x₁ : Circle1) + (x₂ : Circle1)) ∈ intervalI then b else 0) ∈ Icc (0 : ℝ) 1 := by
            split_ifs
            · exact hb
            · exact ⟨le_rfl, zero_le_one⟩
          exact arcL_eq_zero_of_zero ha hb_if ⟨le_rfl, zero_le_one⟩ (Or.inr (Or.inr rfl))
        · simp only [hx1I, ite_false]
          have hb_if : (if liftU ((x₁ : Circle1) + (x₂ : Circle1)) ∈ intervalI then b else 0) ∈ Icc (0 : ℝ) 1 := by
            split_ifs
            · exact hb
            · exact ⟨le_rfl, zero_le_one⟩
          have hc_if : (if x₂ ∈ intervalI then c else 0) ∈ Icc (0 : ℝ) 1 := by
            split_ifs
            · exact hc
            · exact ⟨le_rfl, zero_le_one⟩
          exact arcL_eq_zero_of_zero ⟨le_rfl, zero_le_one⟩ hb_if hc_if (Or.inl rfl)
    rw [setIntegral_congr_fun measurableSet_Ioc hfun]
    have hsupp : (∫ x₂ in Ioc (-(1 : ℝ) / 2) (1 / 2),
        domainD.indicator (fun _ => arcL a b c) (x₁, x₁ + x₂)) =
        ∫ x₂ : ℝ, domainD.indicator (fun _ => arcL a b c) (x₁, x₁ + x₂) := by
      rw [← integral_indicator measurableSet_Ioc]
      congr 1; ext x₂
      by_cases hx₂ : x₂ ∈ Ioc (-(1 : ℝ) / 2) (1 / 2)
      · rw [Set.indicator_of_mem hx₂]
      · rw [Set.indicator_of_notMem hx₂]
        have hnotD : (x₁, x₁ + x₂) ∉ domainD := by
          intro h
          have h2 : x₁ + x₂ - x₁ ∈ intervalI := h.2.2
          rw [add_sub_cancel_left] at h2
          exact hx₂ ⟨by linarith [h2.1], by linarith [h2.2]⟩
        exact (Set.indicator_of_notMem hnotD _).symm
    rw [hsupp]
    exact MeasureTheory.integral_add_left_eq_self
      (fun y : ℝ => domainD.indicator (fun _ => arcL a b c) (x₁, y)) x₁
  rw [setIntegral_congr_fun measurableSet_Ioc hinner_T]
  have hout_ext : (∫ x₁ in Ioc (-(1 : ℝ) / 2) (1 / 2),
      ∫ y : ℝ, domainD.indicator (fun _ => arcL a b c) (x₁, y)) =
      ∫ x₁ : ℝ, ∫ y : ℝ, domainD.indicator (fun _ => arcL a b c) (x₁, y) := by
    rw [← integral_indicator measurableSet_Ioc]
    congr 1; ext x₁
    by_cases hx₁ : x₁ ∈ Ioc (-(1 : ℝ) / 2) (1 / 2)
    · rw [Set.indicator_of_mem hx₁]
    · rw [Set.indicator_of_notMem hx₁]
      have hzero : (fun y : ℝ => domainD.indicator (fun _ => arcL a b c) (x₁, y)) = fun _ => 0 := by
        ext y
        exact Set.indicator_of_notMem (fun h => hx₁ ⟨by linarith [h.1.1], by linarith [h.1.2]⟩) _
      rw [hzero, integral_zero]
  rw [hout_ext]
  have hint_D : Integrable (domainD.indicator (fun _ : ℝ × ℝ => arcL a b c)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (integrableOn_const (hs := volume_domainD_lt_top.ne)).integrable_indicator
      measurableSet_domainD
  rw [← MeasureTheory.integral_prod _ hint_D, ← Measure.volume_eq_prod,
    integral_indicator measurableSet_domainD, setIntegral_const, smul_eq_mul, volume_domainD]

/-- Diagonal frequency extraction package for three sequences of `[0, 1]`-valued functions on
`Circle1 × Circle1`: produces a subsequence `φ`, countable subgroup `Γ ≤ EventualInt` containing
`constOne`, representatives `rep : Γ → ℕ → ℤ`, limit Fourier coefficients `cA, cB, cC`, and
finite threshold sets `F_j : Finset Γ` for every `j ≥ 1`. -/
private lemma extract_diagonal_compact_limit
    (A_n B_n C_n : ℕ → Circle1 × Circle1 → ℝ)
    (hAm : ∀ n, Measurable (A_n n)) (hBm : ∀ n, Measurable (B_n n)) (hCm : ∀ n, Measurable (C_n n))
    (hA01 : ∀ n z, A_n n z ∈ Icc (0 : ℝ) 1) (hB01 : ∀ n z, B_n n z ∈ Icc (0 : ℝ) 1)
    (hC01 : ∀ n z, C_n n z ∈ Icc (0 : ℝ) 1) :
    ∃ (φ : ℕ → ℕ) (Γ : AddSubgroup EventualInt) (h1 : constOne ∈ Γ)
      (_ : Countable Γ) (rep : Γ → ℕ → ℤ) (cA cB cC : Γ × ℤ → ℂ),
      StrictMono φ ∧
      (∀ g₁ g₂ : Γ, g₁ ≠ g₂ → ∀ᶠ n in atTop, rep g₁ n ≠ rep g₂ n) ∧
      (∀ g₁ g₂ : Γ, ∀ᶠ n in atTop, rep (g₁ - g₂) n = rep g₁ n - rep g₂ n) ∧
      (∀ m : ℤ, ∀ᶠ n in atTop, rep (m • ⟨constOne, h1⟩) n = m) ∧
      (∀ g : Γ, ∀ l : ℤ,
        Tendsto (fun n => charT2.coeff μT2 (fun z => (A_n (φ n) z : ℂ)) (rep g n, l)) atTop (𝓝 (cA (g, l))) ∧
        Tendsto (fun n => charT2.coeff μT2 (fun z => (B_n (φ n) z : ℂ)) (rep g n, l)) atTop (𝓝 (cB (g, l))) ∧
        Tendsto (fun n => charT2.coeff μT2 (fun z => (C_n (φ n) z : ℂ)) (rep g n, l)) atTop (𝓝 (cC (g, l)))) ∧
      (∀ j : ℕ, 1 ≤ j → ∃ F : Finset Γ,
        (∀ᶠ n in atTop, ∀ k ∉ F.image (fun g => rep g n), ∀ l : ℤ,
          ‖charT2.coeff μT2 (fun z => (A_n (φ n) z : ℂ)) (k, l)‖ < 1 / (j : ℝ) ∧
          ‖charT2.coeff μT2 (fun z => (B_n (φ n) z : ℂ)) (k, l)‖ < 1 / (j : ℝ) ∧
          ‖charT2.coeff μT2 (fun z => (C_n (φ n) z : ℂ)) (k, l)‖ < 1 / (j : ℝ)) ∧
        (∀ g ∉ F, ∀ l : ℤ, ‖cA (g, l)‖ ≤ 1 / (j : ℝ))) := by
  -- Step 1: For each `n` and `j : ℕ`, choose `K n j : Finset ℤ` of size `≤ 3 * (j + 1)²` capturing all `≥ 1 / (j + 1)` frequencies.
  have hK_ex : ∀ (n j : ℕ), ∃ K : Finset ℤ, K.card ≤ 3 * (j + 1) ^ 2 ∧
      ∀ k ∉ K, ∀ l : ℤ,
        ‖charT2.coeff μT2 (fun z => (A_n n z : ℂ)) (k, l)‖ < 1 / ((j + 1 : ℕ) : ℝ) ∧
        ‖charT2.coeff μT2 (fun z => (B_n n z : ℂ)) (k, l)‖ < 1 / ((j + 1 : ℕ) : ℝ) ∧
        ‖charT2.coeff μT2 (fun z => (C_n n z : ℂ)) (k, l)‖ < 1 / ((j + 1 : ℕ) : ℝ) :=
    fun n j => exists_large_freq_finset (A_n n) (B_n n) (C_n n) (hAm n) (hBm n) (hCm n)
      (hA01 n) (hB01 n) (hC01 n) (Nat.succ_pos j)
  choose K hK_card hK_small using hK_ex
  -- Generator index set `I_gen = Option (Σ j : ℕ, Fin (3 * (j + 1)²))`.
  let I_gen : Type := Option (Σ j : ℕ, Fin (3 * (j + 1) ^ 2))
  let seq0 : I_gen → ℕ → ℤ
    | none, _ => 1
    | some ⟨j, r⟩, n => (K n j).toList.getD r.1 0
  let val : (I_gen →₀ ℤ) → ℕ → ℤ := fun w n => w.sum fun i c => c * seq0 i n
  -- Step 2: Single diagonal extraction via `exists_diagonal_subseq` on `(I_gen →₀ ℤ) ⊕ ((I_gen →₀ ℤ) × ℤ × Fin 6)`.
  let cAn (n : ℕ) := charT2.coeff μT2 (fun z => (A_n n z : ℂ))
  let cBn (n : ℕ) := charT2.coeff μT2 (fun z => (B_n n z : ℂ))
  let cCn (n : ℕ) := charT2.coeff μT2 (fun z => (C_n n z : ℂ))
  have hcoeff_bd (F : Circle1 × Circle1 → ℝ) (hFm : Measurable F) (hF01 : ∀ z, F z ∈ Icc (0 : ℝ) 1)
      (p : ℤ × ℤ) : ‖charT2.coeff μT2 (fun z => (F z : ℂ)) p‖ ≤ 1 := by
    unfold CharSystem.coeff
    calc ‖∫ z, conj (charT2.ch p z) * (F z : ℂ) ∂μT2‖
        ≤ ∫ z, ‖conj (charT2.ch p z) * (F z : ℂ)‖ ∂μT2 := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Circle1 × Circle1, (1 : ℝ) ∂μT2 := by
          refine integral_mono ?_ (integrable_const 1) fun z => ?_
          · exact ⟨(((Complex.continuous_conj.measurable.comp (charT2.ch p).continuous.measurable).mul
              (Complex.continuous_ofReal.measurable.comp hFm)).norm).aestronglyMeasurable,
              HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun z => by
                rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul, RCLike.norm_conj,
                  charT2.ch_norm_eq_one, one_mul, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonneg (hF01 z).1]; exact (hF01 z).2)⟩
          · rw [norm_mul, RCLike.norm_conj, charT2.ch_norm_eq_one, one_mul, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg (hF01 z).1]; exact (hF01 z).2
      _ = 1 := by simp
  let ι_diag : Type := (I_gen →₀ ℤ) ⊕ ((I_gen →₀ ℤ) × ℤ × Fin 6)
  have : Countable I_gen := inferInstance
  have : Countable ι_diag := inferInstance
  let Fdiag : ι_diag → ℕ → ℝ
    | Sum.inl w, n => if val w n = 0 then 1 else 0
    | Sum.inr (w, l, 0), n => (cAn n (val w n, l)).re
    | Sum.inr (w, l, 1), n => (cAn n (val w n, l)).im
    | Sum.inr (w, l, 2), n => (cBn n (val w n, l)).re
    | Sum.inr (w, l, 3), n => (cBn n (val w n, l)).im
    | Sum.inr (w, l, 4), n => (cCn n (val w n, l)).re
    | Sum.inr (w, l, 5), n => (cCn n (val w n, l)).im
  have hFdiag_bd : ∀ idx : ι_diag, ∀ n : ℕ, Fdiag idx n ∈ Icc (-(1 : ℝ)) 1 := by
    intro idx n
    rcases idx with w | ⟨w, l, r⟩
    · dsimp only [Fdiag]; split_ifs <;> norm_num
    · fin_cases r
      · exact abs_le.mp ((Complex.abs_re_le_norm _).trans (hcoeff_bd (A_n n) (hAm n) (hA01 n) _))
      · exact abs_le.mp ((Complex.abs_im_le_norm _).trans (hcoeff_bd (A_n n) (hAm n) (hA01 n) _))
      · exact abs_le.mp ((Complex.abs_re_le_norm _).trans (hcoeff_bd (B_n n) (hBm n) (hB01 n) _))
      · exact abs_le.mp ((Complex.abs_im_le_norm _).trans (hcoeff_bd (B_n n) (hBm n) (hB01 n) _))
      · exact abs_le.mp ((Complex.abs_re_le_norm _).trans (hcoeff_bd (C_n n) (hCm n) (hC01 n) _))
      · exact abs_le.mp ((Complex.abs_im_le_norm _).trans (hcoeff_bd (C_n n) (hCm n) (hC01 n) _))
  obtain ⟨φ, Ldiag, hφ_mono, hφ_lim⟩ := exists_diagonal_subseq (M := fun _ => (1 : ℝ)) Fdiag hFdiag_bd
  -- Dichotomy for `val w (φ n)`: eventually zero or eventually nonzero!
  have hdich : ∀ w : I_gen →₀ ℤ,
      (∀ᶠ n in atTop, val w (φ n) = 0) ∨ (∀ᶠ n in atTop, val w (φ n) ≠ 0) := by
    intro w
    have hlim := hφ_lim (Sum.inl w)
    by_cases hgt : (1 / 2 : ℝ) < Ldiag (Sum.inl w)
    · left
      have hev : ∀ᶠ n in atTop, (1 / 2 : ℝ) < Fdiag (Sum.inl w) (φ n) :=
        hlim.eventually (lt_mem_nhds hgt)
      filter_upwards [hev] with n hn
      dsimp only [Fdiag] at hn
      by_contra hne
      simp only [hne, ite_false] at hn
      linarith
    · right
      have hev : ∀ᶠ n in atTop, Fdiag (Sum.inl w) (φ n) < 3 / 4 :=
        hlim.eventually (gt_mem_nhds (by linarith))
      filter_upwards [hev] with n hn
      dsimp only [Fdiag] at hn
      intro h0
      simp only [h0, ite_true] at hn
      linarith
  -- Step 3: Build the countable subgroup `Γ ≤ EventualInt` as the range of `evalΓ : (I_gen →₀ ℤ) →+ EventualInt`.
  let evalΓ : (I_gen →₀ ℤ) →+ EventualInt := {
    toFun := fun w => QuotientAddGroup.mk (fun n => val w (φ n))
    map_zero' := by
      change QuotientAddGroup.mk (fun n => (0 : ℤ)) = 0
      rfl
    map_add' := fun w₁ w₂ => by
      rw [← QuotientAddGroup.mk_add]
      congr 1; ext n
      change val (w₁ + w₂) (φ n) = val w₁ (φ n) + val w₂ (φ n)
      dsimp only [val]
      exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)
  }
  let Γ : AddSubgroup EventualInt := evalΓ.range
  have h1 : constOne ∈ Γ := by
    refine ⟨Finsupp.single none 1, ?_⟩
    change QuotientAddGroup.mk (fun n => val (Finsupp.single none 1) (φ n)) = constOne
    congr 1; ext n
    simp [val, seq0]
  have hΓ_cnt : Countable Γ := by
    have hsurj : Function.Surjective (fun w : I_gen →₀ ℤ => (⟨evalΓ w, ⟨w, rfl⟩⟩ : Γ)) :=
      fun ⟨_, w, hw⟩ => ⟨w, Subtype.ext hw⟩
    exact hsurj.countable
  -- Choose a `Finsupp` witness `wit g : I_gen →₀ ℤ` for each `g : Γ`, and define `rep g n := val (wit g) (φ n)`.
  have hwit_ex : ∀ g : Γ, ∃ w : I_gen →₀ ℤ, evalΓ w = g.1 := fun g => g.2
  choose wit hwit using hwit_ex
  let rep : Γ → ℕ → ℤ := fun g n => val (wit g) (φ n)
  have heval_eq_iff : ∀ w₁ w₂ : I_gen →₀ ℤ,
      evalΓ w₁ = evalΓ w₂ ↔ ∀ᶠ n in atTop, val w₁ (φ n) = val w₂ (φ n) := by
    intro w₁ w₂
    change QuotientAddGroup.mk (fun n => val w₁ (φ n)) = QuotientAddGroup.mk (fun n => val w₂ (φ n)) ↔ _
    rw [QuotientAddGroup.eq, Filter.eventually_atTop]
    constructor
    · rintro ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      have h0 : -val w₁ (φ n) + val w₂ (φ n) = 0 := hN n hn
      omega
    · rintro ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      have h1 : val w₁ (φ n) = val w₂ (φ n) := hN n hn
      change -val w₁ (φ n) + val w₂ (φ n) = 0
      omega
  have hrep_ne : ∀ g₁ g₂ : Γ, g₁ ≠ g₂ → ∀ᶠ n in atTop, rep g₁ n ≠ rep g₂ n := by
    intro g₁ g₂ hne
    have hdiff_ne : evalΓ (wit g₁ - wit g₂) ≠ 0 := by
      rw [map_sub, hwit g₁, hwit g₂]
      intro h0
      exact hne (Subtype.ext (sub_eq_zero.mp h0))
    rcases hdich (wit g₁ - wit g₂) with h0 | hne'
    · exfalso
      apply hdiff_ne
      rw [← map_zero evalΓ, heval_eq_iff]
      filter_upwards [h0] with n hn
      simpa [val] using hn
    · filter_upwards [hne'] with n hn
      intro heq
      apply hn
      have hsub_val : val (wit g₁ - wit g₂) (φ n) = val (wit g₁) (φ n) - val (wit g₂) (φ n) := by
        dsimp only [val]
        rw [sub_eq_add_neg, Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)]
        have hneg : (-wit g₂).sum (fun i c => c * seq0 i (φ n)) =
            -(wit g₂).sum (fun i c => c * seq0 i (φ n)) := by
          simp only [Finsupp.sum, Finsupp.support_neg, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => by simp
        rw [hneg]; ring
      rw [hsub_val]
      exact sub_eq_zero.mpr heq
  have hrep_sub : ∀ g₁ g₂ : Γ, ∀ᶠ n in atTop, rep (g₁ - g₂) n = rep g₁ n - rep g₂ n := by
    intro g₁ g₂
    have heq : evalΓ (wit (g₁ - g₂)) = evalΓ (wit g₁ - wit g₂) := by
      rw [map_sub, hwit, hwit, hwit]; rfl
    filter_upwards [(heval_eq_iff _ _).mp heq] with n hn
    dsimp only [rep]
    rw [hn]
    dsimp only [val]
    rw [sub_eq_add_neg, Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)]
    have hneg : (-wit g₂).sum (fun i c => c * seq0 i (φ n)) =
        -(wit g₂).sum (fun i c => c * seq0 i (φ n)) := by
      simp only [Finsupp.sum, Finsupp.support_neg, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by simp
    rw [hneg]; ring
  have hrep_constOne : ∀ m : ℤ, ∀ᶠ n in atTop, rep (m • ⟨constOne, h1⟩) n = m := by
    intro m
    have heq : evalΓ (wit (m • ⟨constOne, h1⟩)) = evalΓ (Finsupp.single none m) := by
      rw [hwit]
      change (m • constOne : EventualInt) = QuotientAddGroup.mk (fun n => val (Finsupp.single none m) (φ n))
      rw [constOne, ← QuotientAddGroup.mk_zsmul]
      congr 1; ext n
      by_cases hm : m = 0
      · subst hm; simp [val]
      · simp [val, seq0]
    filter_upwards [(heval_eq_iff _ _).mp heq] with n hn
    dsimp only [rep]
    rw [hn]
    by_cases hm : m = 0
    · subst hm; simp [val]
    · simp [val, seq0]
  -- Define limit coefficients `cA, cB, cC`.
  let cA : Γ × ℤ → ℂ := fun p =>
    ⟨Ldiag (Sum.inr (wit p.1, p.2, 0)), Ldiag (Sum.inr (wit p.1, p.2, 1))⟩
  let cB : Γ × ℤ → ℂ := fun p =>
    ⟨Ldiag (Sum.inr (wit p.1, p.2, 2)), Ldiag (Sum.inr (wit p.1, p.2, 3))⟩
  let cC : Γ × ℤ → ℂ := fun p =>
    ⟨Ldiag (Sum.inr (wit p.1, p.2, 4)), Ldiag (Sum.inr (wit p.1, p.2, 5))⟩
  have hlim_all : ∀ g : Γ, ∀ l : ℤ,
      Tendsto (fun n => cAn (φ n) (rep g n, l)) atTop (𝓝 (cA (g, l))) ∧
      Tendsto (fun n => cBn (φ n) (rep g n, l)) atTop (𝓝 (cB (g, l))) ∧
      Tendsto (fun n => cCn (φ n) (rep g n, l)) atTop (𝓝 (cC (g, l))) := by
    intro g l
    have hmk (u : ℕ → ℂ) (re0 im0 : ℝ) (hre : Tendsto (fun n => (u n).re) atTop (𝓝 re0))
        (him : Tendsto (fun n => (u n).im) atTop (𝓝 im0)) :
        Tendsto u atTop (𝓝 (⟨re0, im0⟩ : ℂ)) := by
      have h1 := (Complex.continuous_ofReal.continuousAt.tendsto.comp hre).add
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp him).mul_const Complex.I)
      have hlim_eq : (re0 : ℂ) + (im0 : ℂ) * Complex.I = (⟨re0, im0⟩ : ℂ) := by
        apply Complex.ext <;> simp
      rw [hlim_eq] at h1
      exact h1.congr fun n => Complex.re_add_im (u n)
    refine ⟨hmk _ _ _ (hφ_lim (Sum.inr (wit g, l, 0))) (hφ_lim (Sum.inr (wit g, l, 1))),
      hmk _ _ _ (hφ_lim (Sum.inr (wit g, l, 2))) (hφ_lim (Sum.inr (wit g, l, 3))),
      hmk _ _ _ (hφ_lim (Sum.inr (wit g, l, 4))) (hφ_lim (Sum.inr (wit g, l, 5)))⟩
  -- Step 4: For each `j ≥ 1`, construct `F_j : Finset Γ` covering `K (φ n) (j - 1)`.
  have hF_ex : ∀ j : ℕ, 1 ≤ j → ∃ F : Finset Γ,
      (∀ᶠ n in atTop, ∀ k ∉ F.image (fun g => rep g n), ∀ l : ℤ,
        ‖cAn (φ n) (k, l)‖ < 1 / (j : ℝ) ∧
        ‖cBn (φ n) (k, l)‖ < 1 / (j : ℝ) ∧
        ‖cCn (φ n) (k, l)‖ < 1 / (j : ℝ)) ∧
      (∀ g ∉ F, ∀ l : ℤ, ‖cA (g, l)‖ ≤ 1 / (j : ℝ)) := by
    intro j hj
    let j0 : ℕ := j - 1
    have hj0_eq : j0 + 1 = j := Nat.sub_add_cancel hj
    let gen : Fin (3 * (j0 + 1) ^ 2) → Γ := fun r =>
      ⟨evalΓ (Finsupp.single (some ⟨j0, r⟩) 1), ⟨Finsupp.single (some ⟨j0, r⟩) 1, rfl⟩⟩
    let F : Finset Γ := Finset.univ.image gen
    have hgen_ev : ∀ᶠ n in atTop, ∀ r : Fin (3 * (j0 + 1) ^ 2),
        rep (gen r) n = seq0 (some ⟨j0, r⟩) (φ n) := by
      rw [Filter.eventually_all]
      intro r
      have heq : evalΓ (wit (gen r)) = evalΓ (Finsupp.single (some ⟨j0, r⟩) 1) := hwit (gen r)
      filter_upwards [(heval_eq_iff _ _).mp heq] with n hn
      dsimp only [rep]
      rw [hn]
      simp [val]
    have hcov_ev : ∀ᶠ n in atTop, ∀ k ∉ F.image (fun g => rep g n), ∀ l : ℤ,
        ‖cAn (φ n) (k, l)‖ < 1 / (j : ℝ) ∧
        ‖cBn (φ n) (k, l)‖ < 1 / (j : ℝ) ∧
        ‖cCn (φ n) (k, l)‖ < 1 / (j : ℝ) := by
      filter_upwards [hgen_ev] with n hgen k hk l
      have hk_notK : k ∉ K (φ n) j0 := by
        intro hkK
        apply hk
        have hmem_list : k ∈ (K (φ n) j0).toList := Finset.mem_toList.mpr hkK
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem_list
        have hlen : (K (φ n) j0).toList.length = (K (φ n) j0).card := Finset.length_toList _
        have hidx_lt' : idx < 3 * (j0 + 1) ^ 2 := lt_of_lt_of_le (hlen ▸ hidx_lt) (hK_card (φ n) j0)
        let r : Fin (3 * (j0 + 1) ^ 2) := ⟨idx, hidx_lt'⟩
        refine Finset.mem_image.mpr ⟨gen r, Finset.mem_image_of_mem _ (Finset.mem_univ r), ?_⟩
        rw [hgen r]
        dsimp only [seq0, r]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some, hidx_eq]
      have hsm := hK_small (φ n) j0 k hk_notK l
      rwa [hj0_eq] at hsm
    refine ⟨F, hcov_ev, fun g hg l => ?_⟩
    have hnot_img : ∀ᶠ n in atTop, rep g n ∉ F.image (fun g' => rep g' n) := by
      have hall : ∀ᶠ n in atTop, ∀ g' ∈ F, rep g n ≠ rep g' n := by
        rw [Filter.eventually_all_finset]
        intro g' hg'
        exact hrep_ne g g' (fun heq => hg (heq ▸ hg'))
      filter_upwards [hall] with n hn hmem
      obtain ⟨g', hg'F, hEq⟩ := Finset.mem_image.mp hmem
      exact hn g' hg'F hEq.symm
    refine le_of_tendsto (hlim_all g l).1.norm ?_
    filter_upwards [hcov_ev, hnot_img] with n hcov hni
    exact (hcov (rep g n) hni l).1.le
  exact ⟨φ, Γ, h1, hΓ_cnt, rep, cA, cB, cC, hφ_mono, hrep_ne, hrep_sub, hrep_constOne, hlim_all, hF_ex⟩

/-- General `[0, 1]` bound for `triplePairing` of measurable `[0, 1]`-valued functions on any
compact abelian group with a probability measure. -/
private lemma triplePairing_mem_Icc_of_mem_Icc
    {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {F G H : X → ℝ} (hFm : Measurable F) (hGm : Measurable G) (hHm : Measurable H)
    (hF01 : ∀ x, F x ∈ Icc (0 : ℝ) 1) (hG01 : ∀ x, G x ∈ Icc (0 : ℝ) 1)
    (hH01 : ∀ x, H x ∈ Icc (0 : ℝ) 1) :
    triplePairing X μ F G H ∈ Icc (0 : ℝ) 1 := by
  unfold triplePairing
  have hconv_nn : ∀ x, 0 ≤ ∫ y, F (x - y) * G y ∂μ := fun x =>
    integral_nonneg fun y => mul_nonneg (hF01 _).1 (hG01 _).1
  have hconv_le1 : ∀ x, ∫ y, F (x - y) * G y ∂μ ≤ 1 := fun x => by
    calc _ ≤ ∫ _ : X, (1 : ℝ) ∂μ := by
          refine integral_mono ?_ (integrable_const 1) fun y => by
            nlinarith [(hF01 (x - y)).1, (hF01 (x - y)).2, (hG01 y).1, (hG01 y).2]
          exact ⟨((hFm.comp (measurable_const.sub measurable_id)).mul hGm).aestronglyMeasurable,
            HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun y => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF01 (x - y)).1, abs_of_nonneg (hG01 y).1]
              nlinarith [(hF01 (x - y)).1, (hF01 (x - y)).2, (hG01 y).1, (hG01 y).2])⟩
      _ = 1 := by rw [integral_const, probReal_univ, one_smul]
  have hconv_m : Measurable fun x : X => ∫ y : X, F (x - y) * G y ∂μ :=
    (StronglyMeasurable.integral_prod_right'
      (f := fun q : X × X => F (q.1 - q.2) * G q.2)
      (((hFm.comp (measurable_fst.sub measurable_snd)).mul
        (hGm.comp measurable_snd)).stronglyMeasurable)).measurable
  refine ⟨integral_nonneg fun x => mul_nonneg (hconv_nn x) (hH01 x).1, ?_⟩
  calc _ ≤ ∫ _ : X, (1 : ℝ) ∂μ := by
        refine integral_mono ?_ (integrable_const 1) fun x => by
          nlinarith [hconv_nn x, hconv_le1 x, (hH01 x).1, (hH01 x).2]
        exact ⟨(hconv_m.mul hHm).aestronglyMeasurable,
          HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hconv_nn x), abs_of_nonneg (hH01 x).1]
            nlinarith [hconv_nn x, hconv_le1 x, (hH01 x).1, (hH01 x).2])⟩
    _ = 1 := by rw [integral_const, probReal_univ, one_smul]

/-- Helper for `eq2_tendsto_arcL`: convergence of `triplePairing` along the extracted subsequence
from `Circle1 × Circle1` to `CompactDual Γ × Circle1`. -/
private lemma triplePairing_tendsto_dual
    (Γ : AddSubgroup EventualInt) [Countable Γ]
    (μG : Measure (CompactDual Γ)) [μG.IsAddHaarMeasure] [IsProbabilityMeasure μG]
    (An Bn Cn : ℕ → Circle1 × Circle1 → ℝ)
    (hAm : ∀ n, Measurable (An n)) (hBm : ∀ n, Measurable (Bn n)) (hCm : ∀ n, Measurable (Cn n))
    (hA01 : ∀ n z, An n z ∈ Icc (0 : ℝ) 1) (hB01 : ∀ n z, Bn n z ∈ Icc (0 : ℝ) 1)
    (hC01 : ∀ n z, Cn n z ∈ Icc (0 : ℝ) 1)
    (hBl : ∀ n (l : ℤ), l ≠ 0 → ∀ S : Finset ℤ,
      ∑ k ∈ S, ‖charT2.coeff μT2 (fun z => (Bn n z : ℂ)) (k, l)‖ ^ 2 ≤ 1 / (Real.pi * (l : ℝ)) ^ 2)
    (hCl : ∀ n (l : ℤ), l ≠ 0 → ∀ S : Finset ℤ,
      ∑ k ∈ S, ‖charT2.coeff μT2 (fun z => (Cn n z : ℂ)) (k, l)‖ ^ 2 ≤ 1 / (Real.pi * (l : ℝ)) ^ 2)
    (rep : Γ → ℕ → ℤ)
    (hrep_ne : ∀ g₁ g₂ : Γ, g₁ ≠ g₂ → ∀ᶠ n in atTop, rep g₁ n ≠ rep g₂ n)
    (cA cB cC : Γ × ℤ → ℂ)
    (hlim_all : ∀ g : Γ, ∀ l : ℤ,
      Tendsto (fun n => charT2.coeff μT2 (fun z => (An n z : ℂ)) (rep g n, l)) atTop (𝓝 (cA (g, l))) ∧
      Tendsto (fun n => charT2.coeff μT2 (fun z => (Bn n z : ℂ)) (rep g n, l)) atTop (𝓝 (cB (g, l))) ∧
      Tendsto (fun n => charT2.coeff μT2 (fun z => (Cn n z : ℂ)) (rep g n, l)) atTop (𝓝 (cC (g, l))))
    (hF_ex : ∀ j : ℕ, 1 ≤ j → ∃ F : Finset Γ,
      (∀ᶠ n in atTop, ∀ k ∉ F.image (fun g => rep g n), ∀ l : ℤ,
        ‖charT2.coeff μT2 (fun z => (An n z : ℂ)) (k, l)‖ < 1 / (j : ℝ) ∧
        ‖charT2.coeff μT2 (fun z => (Bn n z : ℂ)) (k, l)‖ < 1 / (j : ℝ) ∧
        ‖charT2.coeff μT2 (fun z => (Cn n z : ℂ)) (k, l)‖ < 1 / (j : ℝ)) ∧
      (∀ g ∉ F, ∀ l : ℤ, ‖cA (g, l)‖ ≤ 1 / (j : ℝ)))
    {A_real B_real C_real : CompactDual Γ × Circle1 → ℝ}
    (hAr_m : Measurable A_real) (hBr_m : Measurable B_real) (hCr_m : Measurable C_real)
    (hAr_01 : ∀ x, A_real x ∈ Icc (0 : ℝ) 1) (hBr_01 : ∀ x, B_real x ∈ Icc (0 : ℝ) 1)
    (hCr_01 : ∀ x, C_real x ∈ Icc (0 : ℝ) 1)
    (hAr_coeff : ∀ p, (charDualProd Γ).coeff (μG.prod μT) (fun x => (A_real x : ℂ)) p = cA p)
    (hBr_coeff : ∀ p, (charDualProd Γ).coeff (μG.prod μT) (fun x => (B_real x : ℂ)) p = cB p)
    (hCr_coeff : ∀ p, (charDualProd Γ).coeff (μG.prod μT) (fun x => (C_real x : ℂ)) p = cC p) :
    Tendsto (fun n => triplePairing (Circle1 × Circle1) μT2 (An n) (Cn n) (Bn n))
      atTop (𝓝 (triplePairing (CompactDual Γ × Circle1) (μG.prod μT) A_real C_real B_real)) := by
  let G := CompactDual Γ
  let μX : Measure (G × Circle1) := μG.prod μT
  have : μX.IsAddHaarMeasure := by unfold μX; infer_instance
  have : IsProbabilityMeasure μX := by unfold μX; infer_instance
  have hL2_T2 (F : Circle1 × Circle1 → ℝ) (hFm : Measurable F) (hF01 : ∀ z, F z ∈ Icc (0 : ℝ) 1)
      (S : Finset (ℤ × ℤ)) :
      ∑ p ∈ S, ‖charT2.coeff μT2 (fun z => (F z : ℂ)) p‖ ^ 2 ≤ 1 := by
    let fC : Circle1 × Circle1 → ℂ := fun z => (F z : ℂ)
    have hfCm : Measurable fC := Complex.continuous_ofReal.measurable.comp hFm
    have hfC1 : ∀ z, ‖fC z‖ ≤ 1 := fun z => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hF01 z).1]; exact (hF01 z).2
    let fLp := CharSystem.toLp2 μT2 hfCm hfC1
    have hparseval := charT2.hasSum_sq_coeff μT2 fLp
    have hint_le : ∫ z, ‖fLp z‖ ^ 2 ∂μT2 ≤ 1 := by
      have hae : (fLp : Circle1 × Circle1 → ℂ) =ᵐ[μT2] fC :=
        (MemLp.of_bound (μ := μT2) hfCm.aestronglyMeasurable 1 (Eventually.of_forall hfC1)).coeFn_toLp
      calc ∫ z, ‖fLp z‖ ^ 2 ∂μT2 = ∫ z, ‖fC z‖ ^ 2 ∂μT2 := by
            refine integral_congr_ae ?_; filter_upwards [hae] with z hz; rw [hz]
        _ ≤ ∫ _ : Circle1 × Circle1, (1 : ℝ) ∂μT2 := by
            refine integral_mono ?_ (integrable_const 1) fun z => ?_
            · exact ⟨(hfCm.norm.pow_const 2).aestronglyMeasurable,
                HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun z => by
                  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
                  nlinarith [norm_nonneg (fC z), hfC1 z])⟩
            · nlinarith [norm_nonneg (fC z), hfC1 z]
        _ = 1 := by simp
    have hsum_le : ∑ p ∈ S, ‖charT2.coeff μT2 fLp p‖ ^ 2 ≤ ∫ z, ‖fLp z‖ ^ 2 ∂μT2 := by
      rw [← hparseval.tsum_eq]
      exact hparseval.summable.sum_le_tsum S (fun _ _ => sq_nonneg _)
    have hcoeff_eq : ∀ p, charT2.coeff μT2 fLp p = charT2.coeff μT2 fC p :=
      charT2.coeff_toLp2 μT2 hfCm hfC1
    simp_rw [hcoeff_eq] at hsum_le
    exact hsum_le.trans hint_le
  have hbd1_T2 (F : Circle1 × Circle1 → ℝ) (hFm : Measurable F) (hF01 : ∀ z, F z ∈ Icc (0 : ℝ) 1)
      (p : ℤ × ℤ) : ‖charT2.coeff μT2 (fun z => (F z : ℂ)) p‖ ≤ 1 := by
    have h := hL2_T2 F hFm hF01 {p}
    rw [Finset.sum_singleton] at h
    nlinarith [norm_nonneg (charT2.coeff μT2 (fun z => (F z : ℂ)) p)]
  have hL2_X (F : G × Circle1 → ℝ) (hFm : Measurable F) (hF01 : ∀ x, F x ∈ Icc (0 : ℝ) 1)
      (S : Finset (Γ × ℤ)) :
      ∑ p ∈ S, ‖(charDualProd Γ).coeff μX (fun x => (F x : ℂ)) p‖ ^ 2 ≤ 1 := by
    let fC : G × Circle1 → ℂ := fun x => (F x : ℂ)
    have hfCm : Measurable fC := Complex.continuous_ofReal.measurable.comp hFm
    have hfC1 : ∀ x, ‖fC x‖ ≤ 1 := fun x => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hF01 x).1]; exact (hF01 x).2
    let fLp := CharSystem.toLp2 μX hfCm hfC1
    have hparseval := (charDualProd Γ).hasSum_sq_coeff μX fLp
    have hint_le : ∫ x, ‖fLp x‖ ^ 2 ∂μX ≤ 1 := by
      have hae : (fLp : G × Circle1 → ℂ) =ᵐ[μX] fC :=
        (MemLp.of_bound (μ := μX) hfCm.aestronglyMeasurable 1 (Eventually.of_forall hfC1)).coeFn_toLp
      calc ∫ x, ‖fLp x‖ ^ 2 ∂μX = ∫ x, ‖fC x‖ ^ 2 ∂μX := by
            refine integral_congr_ae ?_; filter_upwards [hae] with x hx; rw [hx]
        _ ≤ ∫ _ : G × Circle1, (1 : ℝ) ∂μX := by
            refine integral_mono ?_ (integrable_const 1) fun x => ?_
            · exact ⟨(hfCm.norm.pow_const 2).aestronglyMeasurable,
                HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun x => by
                  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
                  nlinarith [norm_nonneg (fC x), hfC1 x])⟩
            · nlinarith [norm_nonneg (fC x), hfC1 x]
        _ = 1 := by rw [integral_const, probReal_univ, one_smul]
    have hsum_le : ∑ p ∈ S, ‖(charDualProd Γ).coeff μX fLp p‖ ^ 2 ≤ ∫ x, ‖fLp x‖ ^ 2 ∂μX := by
      rw [← hparseval.tsum_eq]
      exact hparseval.summable.sum_le_tsum S (fun _ _ => sq_nonneg _)
    have hcoeff_eq : ∀ p, (charDualProd Γ).coeff μX fLp p = (charDualProd Γ).coeff μX fC p :=
      (charDualProd Γ).coeff_toLp2 μX hfCm hfC1
    simp_rw [hcoeff_eq] at hsum_le
    exact hsum_le.trans hint_le
  have hcA1 : ∀ p, ‖cA p‖ ≤ 1 := fun p => by
    rw [← hAr_coeff p]
    have h := hL2_X A_real hAr_m hAr_01 {p}
    rw [Finset.sum_singleton] at h
    nlinarith [norm_nonneg ((charDualProd Γ).coeff μX (fun x => (A_real x : ℂ)) p)]
  have hcB2 : ∀ S : Finset (Γ × ℤ), ∑ p ∈ S, ‖cB p‖ ^ 2 ≤ 1 := fun S => by
    simp_rw [← hBr_coeff]; exact hL2_X B_real hBr_m hBr_01 S
  have hcC2 : ∀ S : Finset (Γ × ℤ), ∑ p ∈ S, ‖cC p‖ ^ 2 ≤ 1 := fun S => by
    simp_rw [← hCr_coeff]; exact hL2_X C_real hCr_m hCr_01 S
  have hslice_lim (Fn : ℕ → Circle1 × Circle1 → ℝ) (cF : Γ × ℤ → ℂ)
      (hlimF : ∀ g l, Tendsto (fun n => charT2.coeff μT2 (fun z => (Fn n z : ℂ)) (rep g n, l)) atTop (𝓝 (cF (g, l))))
      (hbdF : ∀ n (l : ℤ), l ≠ 0 → ∀ S : Finset ℤ,
        ∑ k ∈ S, ‖charT2.coeff μT2 (fun z => (Fn n z : ℂ)) (k, l)‖ ^ 2 ≤ 1 / (Real.pi * (l : ℝ)) ^ 2)
      (l : ℤ) (hl : l ≠ 0) (F : Finset Γ) :
      ∑ g ∈ F, ‖cF (g, l)‖ ^ 2 ≤ 1 / (Real.pi * (l : ℝ)) ^ 2 := by
    have hinj_ev : ∀ᶠ n in atTop, Set.InjOn (fun g : Γ => rep g n) (F : Set Γ) := by
      have hall : ∀ᶠ n in atTop, ∀ g₁ ∈ F, ∀ g₂ ∈ F, g₁ ≠ g₂ → rep g₁ n ≠ rep g₂ n := by
        rw [Filter.eventually_all_finset]; intro g₁ _
        rw [Filter.eventually_all_finset]; intro g₂ _
        by_cases h : g₁ = g₂
        · exact Eventually.of_forall fun _ hne => False.elim (hne h)
        · filter_upwards [hrep_ne g₁ g₂ h] with n hn _ using hn
      filter_upwards [hall] with n hn g₁ hg₁ g₂ hg₂ heq
      by_contra hne
      exact hn g₁ hg₁ g₂ hg₂ hne heq
    have hlim_sum : Tendsto (fun n => ∑ g ∈ F, ‖charT2.coeff μT2 (fun z => (Fn n z : ℂ)) (rep g n, l)‖ ^ 2)
        atTop (𝓝 (∑ g ∈ F, ‖cF (g, l)‖ ^ 2)) :=
      tendsto_finsetSum F fun g _ => ((hlimF g l).norm).pow 2
    refine le_of_tendsto hlim_sum ?_
    filter_upwards [hinj_ev] with n hinj
    rw [← Finset.sum_image (f := fun k => ‖charT2.coeff μT2 (fun z => (Fn n z : ℂ)) (k, l)‖ ^ 2) hinj]
    exact hbdF n l hl (F.image (fun g => rep g n))
  have hcBl : ∀ l : ℤ, l ≠ 0 → ∀ F : Finset Γ, ∑ g ∈ F, ‖cB (g, l)‖ ^ 2 ≤ 1 / (Real.pi * (l : ℝ)) ^ 2 :=
    hslice_lim Bn cB (fun g l => (hlim_all g l).2.1) hBl
  have hcCl : ∀ l : ℤ, l ≠ 0 → ∀ F : Finset Γ, ∑ g ∈ F, ‖cC (g, l)‖ ^ 2 ≤ 1 / (Real.pi * (l : ℝ)) ^ 2 :=
    hslice_lim Cn cC (fun g l => (hlim_all g l).2.2) hCl
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨j, hj_gt⟩ := exists_nat_gt (5 / ε)
  have hj1 : 1 ≤ j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    subst hj0
    have : (0 : ℝ) < 5 / ε := by positivity
    linarith
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have h5j : 5 / (j : ℝ) < ε := by
    rw [div_lt_iff₀ hj_pos]
    have := (div_lt_iff₀ hε).mp hj_gt
    linarith
  obtain ⟨Fj, hFj_ev, hFj_lim⟩ := hF_ex j hj1
  let E : Finset (Γ × ℤ) := Fj ×ˢ Finset.Icc (-(j : ℤ)) (j : ℤ)
  have hsum_lim : HasSum (fun p : Γ × ℤ => cA p * cC p * conj (cB p))
      ((triplePairing (G × Circle1) μX A_real C_real B_real : ℝ) : ℂ) := by
    have h := (charDualProd Γ).hasSum_triplePairing μX hAr_m hCr_m hBr_m hAr_01 hCr_01 hBr_01
    exact h.congr_fun fun p => by rw [hAr_coeff p, hBr_coeff p, hCr_coeff p]
  have htail_lim : ‖((triplePairing (G × Circle1) μX A_real C_real B_real : ℝ) : ℂ) -
      ∑ p ∈ E, cA p * cC p * conj (cB p)‖ ≤ 2 / (j : ℝ) :=
    norm_tsum_triple_sub_finset_le cA cB cC _ hsum_lim hcA1 hcB2 hcC2 hcBl hcCl hj1 Fj hFj_lim
  have hmain_lim : Tendsto
      (fun n => ∑ p ∈ E,
        charT2.coeff μT2 (fun z => (An n z : ℂ)) (rep p.1 n, p.2) *
        charT2.coeff μT2 (fun z => (Cn n z : ℂ)) (rep p.1 n, p.2) *
        conj (charT2.coeff μT2 (fun z => (Bn n z : ℂ)) (rep p.1 n, p.2)))
      atTop (𝓝 (∑ p ∈ E, cA p * cC p * conj (cB p))) :=
    tendsto_finsetSum E fun p _ =>
      (((hlim_all p.1 p.2).1.mul (hlim_all p.1 p.2).2.2).mul
        (Complex.continuous_conj.continuousAt.tendsto.comp (hlim_all p.1 p.2).2.1))
  have hmain_ev : ∀ᶠ n in atTop,
      ‖(∑ p ∈ E,
          charT2.coeff μT2 (fun z => (An n z : ℂ)) (rep p.1 n, p.2) *
          charT2.coeff μT2 (fun z => (Cn n z : ℂ)) (rep p.1 n, p.2) *
          conj (charT2.coeff μT2 (fun z => (Bn n z : ℂ)) (rep p.1 n, p.2))) -
        ∑ p ∈ E, cA p * cC p * conj (cB p)‖ < 1 / (j : ℝ) := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hmain_lim (1 / (j : ℝ)) (by positivity)
    exact Filter.eventually_atTop.mpr ⟨N, fun n hn => by simpa [dist_eq_norm] using hN n hn⟩
  have hinj_Fj : ∀ᶠ n in atTop, Set.InjOn (fun g : Γ => rep g n) (Fj : Set Γ) := by
    have hall : ∀ᶠ n in atTop, ∀ g₁ ∈ Fj, ∀ g₂ ∈ Fj, g₁ ≠ g₂ → rep g₁ n ≠ rep g₂ n := by
      rw [Filter.eventually_all_finset]; intro g₁ _
      rw [Filter.eventually_all_finset]; intro g₂ _
      by_cases h : g₁ = g₂
      · exact Eventually.of_forall fun _ hne => False.elim (hne h)
      · filter_upwards [hrep_ne g₁ g₂ h] with n hn _ using hn
    filter_upwards [hall] with n hn g₁ hg₁ g₂ hg₂ heq
    by_contra hne
    exact hn g₁ hg₁ g₂ hg₂ hne heq
  have hall_ev : ∀ᶠ n in atTop,
      dist (triplePairing (Circle1 × Circle1) μT2 (An n) (Cn n) (Bn n))
        (triplePairing (G × Circle1) μX A_real C_real B_real) < ε := by
    filter_upwards [hFj_ev, hmain_ev, hinj_Fj] with n hFj_n hmain_n hinj_n
    let cAn := charT2.coeff μT2 (fun z => (An n z : ℂ))
    let cBn := charT2.coeff μT2 (fun z => (Bn n z : ℂ))
    let cCn := charT2.coeff μT2 (fun z => (Cn n z : ℂ))
    have hsum_n : HasSum (fun p : ℤ × ℤ => cAn p * cCn p * conj (cBn p))
        ((triplePairing (Circle1 × Circle1) μT2 (An n) (Cn n) (Bn n) : ℝ) : ℂ) :=
      charT2.hasSum_triplePairing μT2 (hAm n) (hCm n) (hBm n) (hA01 n) (hC01 n) (hB01 n)
    have htail_n : ‖((triplePairing (Circle1 × Circle1) μT2 (An n) (Cn n) (Bn n) : ℝ) : ℂ) -
        ∑ q ∈ (Fj.image (fun g => rep g n)) ×ˢ Finset.Icc (-(j : ℤ)) (j : ℤ),
          cAn q * cCn q * conj (cBn q)‖ ≤ 2 / (j : ℝ) :=
      norm_tsum_triple_sub_finset_le cAn cBn cCn _ hsum_n
        (hbd1_T2 _ (hAm n) (hA01 n))
        (hL2_T2 _ (hBm n) (hB01 n))
        (hL2_T2 _ (hCm n) (hC01 n))
        (hBl n) (hCl n) hj1 (Fj.image (fun g => rep g n))
        (fun k hk l => (hFj_n k hk l).1.le)
    have himg_eq : (Fj.image (fun g => rep g n)) ×ˢ Finset.Icc (-(j : ℤ)) (j : ℤ) =
        E.image (fun p : Γ × ℤ => (rep p.1 n, p.2)) := by
      ext ⟨k, l⟩
      simp only [E, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨g, hg, rfl⟩, hl⟩
        exact ⟨(g, l), ⟨hg, hl⟩, rfl, rfl⟩
      · rintro ⟨⟨g, l'⟩, ⟨hg, hl'⟩, rfl, rfl⟩
        exact ⟨⟨g, hg, rfl⟩, hl'⟩
    have hinj_E : Set.InjOn (fun p : Γ × ℤ => (rep p.1 n, p.2)) (E : Set (Γ × ℤ)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      have h2 : p₁.2 = p₂.2 := congrArg (Prod.snd : ℤ × ℤ → ℤ) heq
      have h1 : p₁.1 = p₂.1 :=
        hinj_n (Finset.mem_product.mp hp₁).1 (Finset.mem_product.mp hp₂).1
          (congrArg (Prod.fst : ℤ × ℤ → ℤ) heq)
      exact Prod.ext h1 h2
    have hsum_eq : ∑ q ∈ (Fj.image (fun g => rep g n)) ×ˢ Finset.Icc (-(j : ℤ)) (j : ℤ),
          cAn q * cCn q * conj (cBn q) =
        ∑ p ∈ E, cAn (rep p.1 n, p.2) * cCn (rep p.1 n, p.2) * conj (cBn (rep p.1 n, p.2)) := by
      rw [himg_eq, Finset.sum_image (f := fun q => cAn q * cCn q * conj (cBn q)) hinj_E]
    rw [hsum_eq] at htail_n
    have hdistC : dist (triplePairing (Circle1 × Circle1) μT2 (An n) (Cn n) (Bn n))
        (triplePairing (G × Circle1) μX A_real C_real B_real) =
        ‖((triplePairing (Circle1 × Circle1) μT2 (An n) (Cn n) (Bn n) : ℝ) : ℂ) -
          ((triplePairing (G × Circle1) μX A_real C_real B_real : ℝ) : ℂ)‖ := by
      rw [Real.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hdistC]
    set Tn : ℂ := ((triplePairing (Circle1 × Circle1) μT2 (An n) (Cn n) (Bn n) : ℝ) : ℂ)
    set Tinf : ℂ := ((triplePairing (G × Circle1) μX A_real C_real B_real : ℝ) : ℂ)
    set Mn : ℂ := ∑ p ∈ E, cAn (rep p.1 n, p.2) * cCn (rep p.1 n, p.2) * conj (cBn (rep p.1 n, p.2))
    set Minf : ℂ := ∑ p ∈ E, cA p * cC p * conj (cB p)
    have htri : Tn - Tinf = (Tn - Mn) + (Mn - Minf) - (Tinf - Minf) := by ring
    rw [htri]
    have h1 := norm_sub_le ((Tn - Mn) + (Mn - Minf)) (Tinf - Minf)
    have h2 := norm_add_le (Tn - Mn) (Mn - Minf)
    have hsum5 : 2 / (j : ℝ) + 1 / (j : ℝ) + 2 / (j : ℝ) = 5 / (j : ℝ) := by ring
    linarith
  exact Filter.eventually_atTop.mp hall_ev

/-- Part I, Eq. (2) for `Graham.ArcOverlap.arcL`. -/
theorem eq2_tendsto_arcL (hCI : Graham.ArcOverlap.ChristIliopoulouThm1_5)
    (a_n b_n c_n : ℕ → ℝ → ℝ) (a b c L : ℝ)
    (ha_m : ∀ n, Measurable (a_n n)) (hb_m : ∀ n, Measurable (b_n n)) (hc_m : ∀ n, Measurable (c_n n))
    (ha01 : ∀ n u, a_n n u ∈ Set.Icc (0 : ℝ) 1)
    (hb01 : ∀ n u, b_n n u ∈ Set.Icc (0 : ℝ) 1)
    (hc01 : ∀ n u, c_n n u ∈ Set.Icc (0 : ℝ) 1)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (ha_lim : ∀ p q : ℝ, -(1 : ℝ) / 10 ≤ p → p ≤ q → q ≤ 1 / 10 →
      Filter.Tendsto (fun n => ∫ u in Set.Icc p q, a_n n u) Filter.atTop (nhds ((q - p) * a)))
    (hb_lim : ∀ p q : ℝ, -(1 : ℝ) / 10 ≤ p → p ≤ q → q ≤ 1 / 10 →
      Filter.Tendsto (fun n => ∫ u in Set.Icc p q, b_n n u) Filter.atTop (nhds ((q - p) * b)))
    (hc_lim : ∀ p q : ℝ, -(1 : ℝ) / 10 ≤ p → p ≤ q → q ≤ 1 / 10 →
      Filter.Tendsto (fun n => ∫ u in Set.Icc p q, c_n n u) Filter.atTop (nhds ((q - p) * c)))
    (hL : Filter.Tendsto (fun n => nuAvg (fun p =>
      Graham.ArcOverlap.arcL (a_n n p.1) (b_n n p.2) (c_n n (p.2 - p.1)))) Filter.atTop (nhds L)) :
    Graham.ArcOverlap.arcL a b c ≤ L := by
  let A_n : ℕ → Circle1 × Circle1 → ℝ := fun n => lift0 (a_n n)
  let B_n : ℕ → Circle1 × Circle1 → ℝ := fun n => lift1 (b_n n)
  let C_n : ℕ → Circle1 × Circle1 → ℝ := fun n => lift0 (c_n n)
  have hAm : ∀ n, Measurable (A_n n) := fun n => measurable_lift0 (ha_m n) (ha01 n)
  have hBm : ∀ n, Measurable (B_n n) := fun n => measurable_lift1 (hb_m n) (hb01 n)
  have hCm : ∀ n, Measurable (C_n n) := fun n => measurable_lift0 (hc_m n) (hc01 n)
  have hA01 : ∀ n z, A_n n z ∈ Icc (0 : ℝ) 1 := fun n z => lift0_mem_Icc _ z
  have hB01 : ∀ n z, B_n n z ∈ Icc (0 : ℝ) 1 := fun n z => lift1_mem_Icc _ z
  have hC01 : ∀ n z, C_n n z ∈ Icc (0 : ℝ) 1 := fun n z => lift0_mem_Icc _ z
  obtain ⟨φ, Γ, h1, hΓ_cnt, rep, cA, cB, cC, hφ_mono, hrep_ne, hrep_sub, hrep_constOne,
    hlim_all, hF_ex⟩ := extract_diagonal_compact_limit A_n B_n C_n hAm hBm hCm hA01 hB01 hC01
  let G := CompactDual Γ
  let K := DualKernel Γ h1
  let μG : Measure G := Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)
  have : μG.IsAddHaarMeasure := by unfold μG; infer_instance
  have : IsProbabilityMeasure μG := ⟨by
    change Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)
      ((⊤ : TopologicalSpace.PositiveCompacts G) : Set G) = 1
    exact Measure.addHaarMeasure_self⟩
  let μK : Measure K := Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)
  have : μK.IsAddHaarMeasure := by unfold μK; infer_instance
  have : IsProbabilityMeasure μK := ⟨by
    change Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)
      ((⊤ : TopologicalSpace.PositiveCompacts K) : Set K) = 1
    exact Measure.addHaarMeasure_self⟩
  let μX : Measure (G × Circle1) := μG.prod μT
  have : μX.IsAddHaarMeasure := by unfold μX; infer_instance
  have : IsProbabilityMeasure μX := by unfold μX; infer_instance
  let μKT : Measure (K × Circle1) := μK.prod μT
  have : μKT.IsAddHaarMeasure := by unfold μKT; infer_instance
  have : IsProbabilityMeasure μKT := by unfold μKT; infer_instance
  -- Step 1: Reconstruct `[0, 1]`-valued measurable `A_real, B_real, C_real` on `G × Circle1`.
  obtain ⟨A_real, hAr_m, hAr_01, hAr_coeff⟩ :=
    reconstruct_real_on_dual Γ μG (fun n => A_n (φ n)) (fun n => hAm (φ n)) (fun n => hA01 (φ n))
      rep hrep_ne hrep_sub cA (fun g l => (hlim_all g l).1)
  obtain ⟨B_real, hBr_m, hBr_01, hBr_coeff⟩ :=
    reconstruct_real_on_dual Γ μG (fun n => B_n (φ n)) (fun n => hBm (φ n)) (fun n => hB01 (φ n))
      rep hrep_ne hrep_sub cB (fun g l => (hlim_all g l).2.1)
  obtain ⟨C_real, hCr_m, hCr_01, hCr_coeff⟩ :=
    reconstruct_real_on_dual Γ μG (fun n => C_n (φ n)) (fun n => hCm (φ n)) (fun n => hC01 (φ n))
      rep hrep_ne hrep_sub cC (fun g l => (hlim_all g l).2.2)
  -- Step 2: Triple pairing convergence `triplePairing (T²) (A_{φ n}) (C_{φ n}) (B_{φ n}) → triplePairing (G × T) A_real C_real B_real`.
  have hL_triple : Tendsto (fun n => triplePairing (Circle1 × Circle1) μT2 (A_n (φ n)) (C_n (φ n)) (B_n (φ n)))
      atTop (𝓝 ((3 / 100 : ℝ) * L)) := by
    have h1 := (hL.comp hφ_mono.tendsto_atTop).const_mul (3 / 100 : ℝ)
    refine h1.congr fun n => ?_
    dsimp only [Function.comp_apply, nuAvg, A_n, B_n, C_n]
    rw [triplePairing_lifts (ha_m (φ n)) (hb_m (φ n)) (hc_m (φ n)) (ha01 (φ n)) (hb01 (φ n)) (hc01 (φ n))]
    ring
  have htriple_lim :
      Tendsto (fun n => triplePairing (Circle1 × Circle1) μT2 (A_n (φ n)) (C_n (φ n)) (B_n (φ n)))
        atTop (𝓝 (triplePairing (G × Circle1) μX A_real C_real B_real)) :=
    triplePairing_tendsto_dual Γ μG (fun n => A_n (φ n)) (fun n => B_n (φ n)) (fun n => C_n (φ n))
      (fun n => hAm (φ n)) (fun n => hBm (φ n)) (fun n => hCm (φ n))
      (fun n => hA01 (φ n)) (fun n => hB01 (φ n)) (fun n => hC01 (φ n))
      (fun n l hl S => sum_sq_coeff_lift1_le (hb_m (φ n)) (hb01 (φ n)) hl S)
      (fun n l hl S => sum_sq_coeff_lift0_le (hc_m (φ n)) (hc01 (φ n)) hl S)
      rep hrep_ne cA cB cC hlim_all hF_ex
      hAr_m hBr_m hCr_m hAr_01 hBr_01 hCr_01 hAr_coeff hBr_coeff hCr_coeff
  have hT_eq : triplePairing (G × Circle1) μX A_real C_real B_real = (3 / 100 : ℝ) * L :=
    tendsto_nhds_unique htriple_lim hL_triple
  -- Step 3: Haar fibre averaging + Christ–Iliopoulou Theorem 1.5 on `K × Circle1`.
  have : ConnectedSpace (K × Circle1) := connectedSpace_dualKernel_prod_circle Γ h1
  let α : G → ℝ := fun g => ∫ p : K × Circle1, A_real (g + p.1.1, p.2) ∂μKT
  let β : G → ℝ := fun g => ∫ p : K × Circle1, B_real (g + p.1.1, p.2) ∂μKT
  let γ : G → ℝ := fun g => ∫ p : K × Circle1, C_real (g + p.1.1, p.2) ∂μKT
  have hKsub : Measurable (Subtype.val : K → G) := continuous_subtype_val.measurable
  have hpt_CI : ∀ g₁ g₂ : G,
      arcL (α g₁) (β (g₁ + g₂)) (γ g₂) ≤
        triplePairing (K × Circle1) μKT
          (fun p => A_real (g₁ + p.1.1, p.2))
          (fun p => C_real (g₂ + p.1.1, p.2))
          (fun p => B_real (g₁ + g₂ + p.1.1, p.2)) := fun g₁ g₂ =>
    tripleCount_ge_arcL hCI μKT
      (hAr_m.comp ((measurable_const.add (hKsub.comp measurable_fst)).prodMk measurable_snd))
      (hBr_m.comp ((measurable_const.add (hKsub.comp measurable_fst)).prodMk measurable_snd))
      (hCr_m.comp ((measurable_const.add (hKsub.comp measurable_fst)).prodMk measurable_snd))
      (fun p => hAr_01 _) (fun p => hBr_01 _) (fun p => hCr_01 _)
  -- Step 4: Identify `α, β, γ` almost everywhere via Fourier coefficients at `(m • constOne, 0)`.
  have hcoeff_m_A : ∀ m : ℤ,
      (charDualProd Γ).coeff μX (fun x => (A_real x : ℂ)) (m • ⟨constOne, h1⟩, 0) =
        (a : ℂ) * ∫ u in intervalI, conj (fourier m (u : Circle1)) := by
    intro m
    rw [hAr_coeff]
    have hlim1 := (hlim_all (m • ⟨constOne, h1⟩) 0).1
    have hlim2 : Tendsto (fun n => charT2.coeff μT2 (fun z => (A_n (φ n) z : ℂ)) (m, 0))
        atTop (𝓝 ((a : ℂ) * ∫ u in intervalI, conj (fourier m (u : Circle1)))) := by
      have hrew : ∀ n, charT2.coeff μT2 (fun z => (A_n (φ n) z : ℂ)) (m, 0) =
          ∫ u in intervalI, conj (fourier m (u : Circle1)) * (a_n (φ n) u : ℂ) :=
        fun n => coeff_lift0_zero (ha_m (φ n)) (ha01 (φ n)) m
      simp_rw [hrew]
      exact weak_lim_continuous (fun n => ha_m (φ n)) (fun n => ha01 (φ n)) ha
        (fun p q hp hpq hq => (ha_lim p q hp hpq hq).comp hφ_mono.tendsto_atTop)
        (fun u : ℝ => conj (fourier m (u : Circle1)))
        (Complex.continuous_conj.comp ((fourier m).continuous.comp continuous_quot_mk))
    have heq_ev : (fun n => charT2.coeff μT2 (fun z => (A_n (φ n) z : ℂ)) (rep (m • ⟨constOne, h1⟩) n, 0))
        =ᶠ[atTop] fun n => charT2.coeff μT2 (fun z => (A_n (φ n) z : ℂ)) (m, 0) := by
      filter_upwards [hrep_constOne m] with n hn; rw [hn]
    exact tendsto_nhds_unique hlim1 (hlim2.congr' heq_ev.symm)
  have hcoeff_m_B : ∀ m : ℤ,
      (charDualProd Γ).coeff μX (fun x => (B_real x : ℂ)) (m • ⟨constOne, h1⟩, 0) =
        (b : ℂ) * ∫ u in intervalI, conj (fourier m (u : Circle1)) := by
    intro m
    rw [hBr_coeff]
    have hlim1 := (hlim_all (m • ⟨constOne, h1⟩) 0).2.1
    have hlim2 : Tendsto (fun n => charT2.coeff μT2 (fun z => (B_n (φ n) z : ℂ)) (m, 0))
        atTop (𝓝 ((b : ℂ) * ∫ u in intervalI, conj (fourier m (u : Circle1)))) := by
      have hrew : ∀ n, charT2.coeff μT2 (fun z => (B_n (φ n) z : ℂ)) (m, 0) =
          ∫ u in intervalI, conj (fourier m (u : Circle1)) * (b_n (φ n) u : ℂ) :=
        fun n => coeff_lift1_zero (hb_m (φ n)) (hb01 (φ n)) m
      simp_rw [hrew]
      exact weak_lim_continuous (fun n => hb_m (φ n)) (fun n => hb01 (φ n)) hb
        (fun p q hp hpq hq => (hb_lim p q hp hpq hq).comp hφ_mono.tendsto_atTop)
        (fun u : ℝ => conj (fourier m (u : Circle1)))
        (Complex.continuous_conj.comp ((fourier m).continuous.comp continuous_quot_mk))
    have heq_ev : (fun n => charT2.coeff μT2 (fun z => (B_n (φ n) z : ℂ)) (rep (m • ⟨constOne, h1⟩) n, 0))
        =ᶠ[atTop] fun n => charT2.coeff μT2 (fun z => (B_n (φ n) z : ℂ)) (m, 0) := by
      filter_upwards [hrep_constOne m] with n hn; rw [hn]
    exact tendsto_nhds_unique hlim1 (hlim2.congr' heq_ev.symm)
  have hcoeff_m_C : ∀ m : ℤ,
      (charDualProd Γ).coeff μX (fun x => (C_real x : ℂ)) (m • ⟨constOne, h1⟩, 0) =
        (c : ℂ) * ∫ u in intervalI, conj (fourier m (u : Circle1)) := by
    intro m
    rw [hCr_coeff]
    have hlim1 := (hlim_all (m • ⟨constOne, h1⟩) 0).2.2
    have hlim2 : Tendsto (fun n => charT2.coeff μT2 (fun z => (C_n (φ n) z : ℂ)) (m, 0))
        atTop (𝓝 ((c : ℂ) * ∫ u in intervalI, conj (fourier m (u : Circle1)))) := by
      have hrew : ∀ n, charT2.coeff μT2 (fun z => (C_n (φ n) z : ℂ)) (m, 0) =
          ∫ u in intervalI, conj (fourier m (u : Circle1)) * (c_n (φ n) u : ℂ) :=
        fun n => coeff_lift0_zero (hc_m (φ n)) (hc01 (φ n)) m
      simp_rw [hrew]
      exact weak_lim_continuous (fun n => hc_m (φ n)) (fun n => hc01 (φ n)) hc
        (fun p q hp hpq hq => (hc_lim p q hp hpq hq).comp hφ_mono.tendsto_atTop)
        (fun u : ℝ => conj (fourier m (u : Circle1)))
        (Complex.continuous_conj.comp ((fourier m).continuous.comp continuous_quot_mk))
    have heq_ev : (fun n => charT2.coeff μT2 (fun z => (C_n (φ n) z : ℂ)) (rep (m • ⟨constOne, h1⟩) n, 0))
        =ᶠ[atTop] fun n => charT2.coeff μT2 (fun z => (C_n (φ n) z : ℂ)) (m, 0) := by
      filter_upwards [hrep_constOne m] with n hn; rw [hn]
    exact tendsto_nhds_unique hlim1 (hlim2.congr' heq_ev.symm)
  have hα_ae : α =ᵐ[μG] fun g => if liftU (dualEvalConstOne Γ h1 g) ∈ intervalI then a else 0 :=
    fibreMean_ae_eq Γ h1 μG μK hAr_m hAr_01 ha hcoeff_m_A
  have hβ_ae : β =ᵐ[μG] fun g => if liftU (dualEvalConstOne Γ h1 g) ∈ intervalI then b else 0 :=
    fibreMean_ae_eq Γ h1 μG μK hBr_m hBr_01 hb hcoeff_m_B
  have hγ_ae : γ =ᵐ[μG] fun g => if liftU (dualEvalConstOne Γ h1 g) ∈ intervalI then c else 0 :=
    fibreMean_ae_eq Γ h1 μG μK hCr_m hCr_01 hc hcoeff_m_C
  -- Step 5: Integrate `hpt_CI` over `G × G` and substitute `hα_ae, hβ_ae, hγ_ae`.
  have hα_m : Measurable α :=
    (StronglyMeasurable.integral_prod_right'
      (f := fun q : G × (K × Circle1) => A_real (q.1 + q.2.1.1, q.2.2))
      ((hAr_m.comp ((measurable_fst.add (hKsub.comp (measurable_fst.comp measurable_snd))).prodMk
        (measurable_snd.comp measurable_snd))).stronglyMeasurable)).measurable
  have hβ_m : Measurable β :=
    (StronglyMeasurable.integral_prod_right'
      (f := fun q : G × (K × Circle1) => B_real (q.1 + q.2.1.1, q.2.2))
      ((hBr_m.comp ((measurable_fst.add (hKsub.comp (measurable_fst.comp measurable_snd))).prodMk
        (measurable_snd.comp measurable_snd))).stronglyMeasurable)).measurable
  have hγ_m : Measurable γ :=
    (StronglyMeasurable.integral_prod_right'
      (f := fun q : G × (K × Circle1) => C_real (q.1 + q.2.1.1, q.2.2))
      ((hCr_m.comp ((measurable_fst.add (hKsub.comp (measurable_fst.comp measurable_snd))).prodMk
        (measurable_snd.comp measurable_snd))).stronglyMeasurable)).measurable
  have hmean_01 (F : G × Circle1 → ℝ) (hFm : Measurable F) (hF01 : ∀ x, F x ∈ Icc (0 : ℝ) 1) (g : G) :
      (∫ p : K × Circle1, F (g + p.1.1, p.2) ∂μKT) ∈ Icc (0 : ℝ) 1 := by
    refine ⟨integral_nonneg fun p => (hF01 _).1, ?_⟩
    calc _ ≤ ∫ _ : K × Circle1, (1 : ℝ) ∂μKT := by
          refine integral_mono ?_ (integrable_const 1) fun p => (hF01 _).2
          exact ⟨(hFm.comp ((measurable_const.add (hKsub.comp measurable_fst)).prodMk measurable_snd)).aestronglyMeasurable,
            HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun p => by
              rw [Real.norm_eq_abs, abs_of_nonneg (hF01 _).1]; exact (hF01 _).2)⟩
      _ = 1 := by rw [integral_const, probReal_univ, one_smul]
  have hLHS_int : ∀ g₁ : G, Integrable (fun g₂ : G => arcL (α g₁) (β (g₁ + g₂)) (γ g₂)) μG := fun g₁ =>
    ⟨(measurable_arcL_comp measurable_const (hβ_m.comp (measurable_const.add measurable_id)) hγ_m).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun g₂ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Graham.ArcOverlap.arcL_nonneg
          (hmean_01 A_real hAr_m hAr_01 g₁) (hmean_01 B_real hBr_m hBr_01 (g₁ + g₂))
          (hmean_01 C_real hCr_m hCr_01 g₂))]
        exact arcL_le_one (hmean_01 A_real hAr_m hAr_01 g₁) (hmean_01 B_real hBr_m hBr_01 (g₁ + g₂))
          (hmean_01 C_real hCr_m hCr_01 g₂))⟩
  have hRHS_m : Measurable (fun q : G × G =>
      triplePairing (K × Circle1) μKT
        (fun p => A_real (q.1 + p.1.1, p.2))
        (fun p => C_real (q.2 + p.1.1, p.2))
        (fun p => B_real (q.1 + q.2 + p.1.1, p.2))) := by
    have hΦm : Measurable (fun r : (G × G) × ((K × Circle1) × (K × Circle1)) =>
        A_real (r.1.1 + (r.2.1.1 - r.2.2.1).1, r.2.1.2 - r.2.2.2) *
        C_real (r.1.2 + r.2.2.1.1, r.2.2.2) *
        B_real (r.1.1 + r.1.2 + r.2.1.1.1, r.2.1.2)) :=
      (((hAr_m.comp (((measurable_fst.comp measurable_fst).add
        (hKsub.comp ((measurable_fst.comp (measurable_fst.comp measurable_snd)).sub
          (measurable_fst.comp (measurable_snd.comp measurable_snd))))).prodMk
        ((measurable_snd.comp (measurable_fst.comp measurable_snd)).sub
          (measurable_snd.comp (measurable_snd.comp measurable_snd))))).mul
        (hCr_m.comp (((measurable_snd.comp measurable_fst).add
          (hKsub.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_snd))))).mul
        (hBr_m.comp ((((measurable_fst.comp measurable_fst).add (measurable_snd.comp measurable_fst)).add
          (hKsub.comp (measurable_fst.comp (measurable_fst.comp measurable_snd)))).prodMk
          (measurable_snd.comp (measurable_fst.comp measurable_snd)))))
    have hm_int : Measurable (fun q : G × G =>
        ∫ r : (K × Circle1) × (K × Circle1),
          A_real (q.1 + (r.1.1 - r.2.1).1, r.1.2 - r.2.2) *
          C_real (q.2 + r.2.1.1, r.2.2) *
          B_real (q.1 + q.2 + r.1.1.1, r.1.2) ∂(μKT.prod μKT)) :=
      (StronglyMeasurable.integral_prod_right' hΦm.stronglyMeasurable).measurable
    have heq : (fun q : G × G =>
        triplePairing (K × Circle1) μKT
          (fun p => A_real (q.1 + p.1.1, p.2))
          (fun p => C_real (q.2 + p.1.1, p.2))
          (fun p => B_real (q.1 + q.2 + p.1.1, p.2))) =
        fun q : G × G =>
          ∫ r : (K × Circle1) × (K × Circle1),
            A_real (q.1 + (r.1.1 - r.2.1).1, r.1.2 - r.2.2) *
            C_real (q.2 + r.2.1.1, r.2.2) *
            B_real (q.1 + q.2 + r.1.1.1, r.1.2) ∂(μKT.prod μKT) := by
      ext q
      have hint_r : Integrable (fun r : (K × Circle1) × (K × Circle1) =>
          A_real (q.1 + (r.1.1 - r.2.1).1, r.1.2 - r.2.2) *
          C_real (q.2 + r.2.1.1, r.2.2) *
          B_real (q.1 + q.2 + r.1.1.1, r.1.2)) (μKT.prod μKT) := by
        refine ⟨(hΦm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable,
          HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun r => ?_)⟩
        have h1 := hAr_01 (q.1 + (r.1.1 - r.2.1).1, r.1.2 - r.2.2)
        have h2 := hCr_01 (q.2 + r.2.1.1, r.2.2)
        have h3 := hBr_01 (q.1 + q.2 + r.1.1.1, r.1.2)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg h1.1 h2.1) h3.1)]
        have h12 : A_real (q.1 + (r.1.1 - r.2.1).1, r.1.2 - r.2.2) * C_real (q.2 + r.2.1.1, r.2.2) ≤ 1 := by
          nlinarith [h1.1, h1.2, h2.1, h2.2]
        nlinarith [mul_nonneg h1.1 h2.1, h3.1, h3.2]
      rw [MeasureTheory.integral_prod _ hint_r]
      unfold triplePairing
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only; rw [← integral_mul_const]; rfl
    rw [heq]; exact hm_int
  have hRHS_01 : ∀ g₁ g₂ : G,
      triplePairing (K × Circle1) μKT
        (fun p => A_real (g₁ + p.1.1, p.2))
        (fun p => C_real (g₂ + p.1.1, p.2))
        (fun p => B_real (g₁ + g₂ + p.1.1, p.2)) ∈ Icc (0 : ℝ) 1 := fun g₁ g₂ =>
    triplePairing_mem_Icc_of_mem_Icc μKT
      (hAr_m.comp ((measurable_const.add (hKsub.comp measurable_fst)).prodMk measurable_snd))
      (hCr_m.comp ((measurable_const.add (hKsub.comp measurable_fst)).prodMk measurable_snd))
      (hBr_m.comp ((measurable_const.add (hKsub.comp measurable_fst)).prodMk measurable_snd))
      (fun _ => hAr_01 _) (fun _ => hCr_01 _) (fun _ => hBr_01 _)
  have hineq_int :
      (∫ g₁ : G, ∫ g₂ : G, arcL (α g₁) (β (g₁ + g₂)) (γ g₂) ∂μG ∂μG) ≤
        triplePairing (G × Circle1) μX A_real C_real B_real := by
    rw [triplePairing_haar_fiber_avg Γ h1 μG μK hAr_m hBr_m hCr_m hAr_01 hBr_01 hCr_01]
    refine integral_mono ?_ ?_ fun g₁ => ?_
    · refine ⟨(StronglyMeasurable.integral_prod_right'
        (f := fun q : G × G => arcL (α q.1) (β (q.1 + q.2)) (γ q.2))
        ((measurable_arcL_comp (hα_m.comp measurable_fst)
          (hβ_m.comp (measurable_fst.add measurable_snd)) (hγ_m.comp measurable_snd)).stronglyMeasurable)).measurable.aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun g₁ => ?_)⟩
      have hnn : 0 ≤ ∫ g₂ : G, arcL (α g₁) (β (g₁ + g₂)) (γ g₂) ∂μG :=
        integral_nonneg fun g₂ => Graham.ArcOverlap.arcL_nonneg
          (hmean_01 A_real hAr_m hAr_01 g₁) (hmean_01 B_real hBr_m hBr_01 (g₁ + g₂))
          (hmean_01 C_real hCr_m hCr_01 g₂)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      calc _ ≤ ∫ _ : G, (1 : ℝ) ∂μG :=
            integral_mono (hLHS_int g₁) (integrable_const 1) fun g₂ =>
              arcL_le_one (hmean_01 A_real hAr_m hAr_01 g₁) (hmean_01 B_real hBr_m hBr_01 (g₁ + g₂))
                (hmean_01 C_real hCr_m hCr_01 g₂)
        _ = 1 := by rw [integral_const, probReal_univ, one_smul]
    · refine ⟨(StronglyMeasurable.integral_prod_right' hRHS_m.stronglyMeasurable).measurable.aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun g₁ => ?_)⟩
      have hnn : 0 ≤ ∫ g₂ : G, triplePairing (K × Circle1) μKT
          (fun p => A_real (g₁ + p.1.1, p.2)) (fun p => C_real (g₂ + p.1.1, p.2))
          (fun p => B_real (g₁ + g₂ + p.1.1, p.2)) ∂μG :=
        integral_nonneg fun g₂ => (hRHS_01 g₁ g₂).1
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      calc _ ≤ ∫ _ : G, (1 : ℝ) ∂μG := by
            refine integral_mono ?_ (integrable_const 1) fun g₂ => (hRHS_01 g₁ g₂).2
            exact ⟨(hRHS_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable,
              HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun g₂ => by
                rw [Real.norm_eq_abs, abs_of_nonneg (hRHS_01 g₁ g₂).1]; exact (hRHS_01 g₁ g₂).2)⟩
        _ = 1 := by rw [integral_const, probReal_univ, one_smul]
    · refine integral_mono (hLHS_int g₁) ?_ (hpt_CI g₁)
      exact ⟨(hRHS_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun g₂ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hRHS_01 g₁ g₂).1]; exact (hRHS_01 g₁ g₂).2)⟩
  -- Replace `α, β, γ` by their a.e. limits inside the iterated integral!
  have hae_iter :
      (∫ g₁ : G, ∫ g₂ : G, arcL (α g₁) (β (g₁ + g₂)) (γ g₂) ∂μG ∂μG) =
      ∫ g₁ : G, ∫ g₂ : G,
        arcL
          (if liftU (dualEvalConstOne Γ h1 g₁) ∈ intervalI then a else 0)
          (if liftU (dualEvalConstOne Γ h1 (g₁ + g₂)) ∈ intervalI then b else 0)
          (if liftU (dualEvalConstOne Γ h1 g₂) ∈ intervalI then c else 0) ∂μG ∂μG := by
    refine integral_congr_ae ?_
    filter_upwards [hα_ae] with g₁ hg₁
    have hβ_shift : (fun g₂ : G => β (g₁ + g₂)) =ᵐ[μG]
        fun g₂ => if liftU (dualEvalConstOne Γ h1 (g₁ + g₂)) ∈ intervalI then b else 0 := by
      have hmp : MeasurePreserving (fun g₂ : G => g₁ + g₂) μG μG :=
        MeasureTheory.measurePreserving_add_left μG g₁
      exact (hmp.quasiMeasurePreserving.ae_eq_comp hβ_ae).mono fun g₂ hg₂ => hg₂
    refine integral_congr_ae ?_
    filter_upwards [hβ_shift, hγ_ae] with g₂ hg₂ hγ₂
    rw [hg₁, hg₂, hγ₂]
  rw [hae_iter, integral_arcL_on_dual Γ h1 μG ha hb hc, hT_eq] at hineq_int
  linarith

/-! ### 7. Smooth Mollification Version `eq2_tendsto_smoothArcL` via Fatou's Lemma -/

/-- Any bounded real sequence in `[0, 1]` admits a strictly increasing subsequence converging
to its `Filter.liminf`. -/
private lemma exists_subseq_tendsto_liminf {u : ℕ → ℝ} (hu : ∀ n, u n ∈ Icc (0 : ℝ) 1) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (u ∘ ψ) atTop (𝓝 (Filter.liminf u atTop)) := by
  have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) atTop u :=
    ⟨1, fun a ha => by
      simp only [Filter.eventually_map] at ha
      obtain ⟨n, hn⟩ := ha.exists
      exact le_trans hn (hu n).2⟩
  have hbdd : Filter.IsBoundedUnder (· ≥ ·) atTop u :=
    ⟨0, by simp only [Filter.eventually_map]; exact Eventually.of_forall fun n => (hu n).1⟩
  set ℓ := Filter.liminf u atTop
  have hfreq : ∀ k : ℕ, ∀ m : ℕ, ∃ n > m, |u n - ℓ| < 1 / ((k : ℝ) + 1) := by
    intro k m
    have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hhi : ∀ᶠ n in atTop, ℓ - 1 / ((k : ℝ) + 1) < u n :=
      Filter.eventually_lt_of_lt_liminf (by linarith) hbdd
    have hlo : ∃ᶠ n in atTop, u n < ℓ + 1 / ((k : ℝ) + 1) :=
      Filter.frequently_lt_of_liminf_lt hcobdd (by linarith)
    have hgt_m : ∀ᶠ n in atTop, m < n := Filter.eventually_gt_atTop m
    have hcomb : ∃ᶠ n in atTop, m < n ∧ ℓ - 1 / ((k : ℝ) + 1) < u n ∧ u n < ℓ + 1 / ((k : ℝ) + 1) :=
      hlo.and_eventually (hgt_m.and hhi) |>.mono fun n ⟨h1, h2, h3⟩ => ⟨h2, h3, h1⟩
    obtain ⟨n, hn_gt, h1, h2⟩ := hcomb.exists
    exact ⟨n, hn_gt, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  let step : ℕ → ℕ := Nat.rec (hfreq 0 0).choose (fun k prev => (hfreq (k + 1) prev).choose)
  have hstep_gt : ∀ k : ℕ, step k < step (k + 1) := fun k => (hfreq (k + 1) (step k)).choose_spec.1
  have hstep_close : ∀ k : ℕ, |u (step k) - ℓ| < 1 / ((k : ℝ) + 1) := by
    intro k
    cases k with
    | zero => exact (hfreq 0 0).choose_spec.2
    | succ k => exact (hfreq (k + 1) (step k)).choose_spec.2
  refine ⟨step, strictMono_nat_of_lt_succ hstep_gt, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun k hk => ?_⟩
  rw [Function.comp_apply, Real.dist_eq]
  have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hlt : 1 / ((k : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ hpos]
    have hk' : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h1 : 1 < ε * (N : ℝ) := by have := (div_lt_iff₀ hε).mp hN; linarith
    nlinarith
  exact (hstep_close k).trans hlt

/-- Part I, Eq. (2) for the smooth mollification `Graham.TriangleMotion.smoothArcL ε`. -/
theorem eq2_tendsto_smoothArcL (hCI : Graham.ArcOverlap.ChristIliopoulouThm1_5)
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (a_n b_n c_n : ℕ → ℝ → ℝ) (a b c L : ℝ)
    (ha_m : ∀ n, Measurable (a_n n)) (hb_m : ∀ n, Measurable (b_n n)) (hc_m : ∀ n, Measurable (c_n n))
    (ha01 : ∀ n u, a_n n u ∈ Set.Icc (0 : ℝ) 1)
    (hb01 : ∀ n u, b_n n u ∈ Set.Icc (0 : ℝ) 1)
    (hc01 : ∀ n u, c_n n u ∈ Set.Icc (0 : ℝ) 1)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (ha_lim : ∀ p q : ℝ, -(1 : ℝ) / 10 ≤ p → p ≤ q → q ≤ 1 / 10 →
      Filter.Tendsto (fun n => ∫ u in Set.Icc p q, a_n n u) Filter.atTop (nhds ((q - p) * a)))
    (hb_lim : ∀ p q : ℝ, -(1 : ℝ) / 10 ≤ p → p ≤ q → q ≤ 1 / 10 →
      Filter.Tendsto (fun n => ∫ u in Set.Icc p q, b_n n u) Filter.atTop (nhds ((q - p) * b)))
    (hc_lim : ∀ p q : ℝ, -(1 : ℝ) / 10 ≤ p → p ≤ q → q ≤ 1 / 10 →
      Filter.Tendsto (fun n => ∫ u in Set.Icc p q, c_n n u) Filter.atTop (nhds ((q - p) * c)))
    (hL : Filter.Tendsto (fun n => nuAvg (fun p =>
      Graham.TriangleMotion.smoothArcL ε (a_n n p.1) (b_n n p.2) (c_n n (p.2 - p.1)))) Filter.atTop (nhds L)) :
    Graham.TriangleMotion.smoothArcL ε a b c ≤ L := by
  let Q : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 1)
  have hQm : MeasurableSet Q := measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
  let W : ℝ × ℝ × ℝ → ℝ := fun q => betaDensity q.1 * betaDensity q.2.1 * betaDensity q.2.2
  have hW_nn : ∀ q, 0 ≤ W q := fun q =>
    mul_nonneg (mul_nonneg (betaDensity_nonneg q.1) (betaDensity_nonneg q.2.1)) (betaDensity_nonneg q.2.2)
  have hW_cont : Continuous W :=
    ((betaDensity_continuous.comp continuous_fst).mul
      (betaDensity_continuous.comp (continuous_fst.comp continuous_snd))).mul
      (betaDensity_continuous.comp (continuous_snd.comp continuous_snd))
  have hmix (x u : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
      (1 - ε) * x + ε * u ∈ Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [hε.1, hε.2, hx.1, hu.1], by nlinarith [hε.1, hε.2, hx.2, hu.2]⟩
  -- For each `n` and `q = (s, t, z) ∈ Q`, define `F n q := nuAvg (arcL ((1-ε)a_n + ε s) ...)`.
  let F : ℕ → (ℝ × ℝ × ℝ) → ℝ := fun n q =>
    nuAvg (fun p => arcL ((1 - ε) * a_n n p.1 + ε * q.1)
      ((1 - ε) * b_n n p.2 + ε * q.2.1) ((1 - ε) * c_n n (p.2 - p.1) + ε * q.2.2))
  have hF_01 : ∀ n, ∀ q ∈ Q, F n q ∈ Icc (0 : ℝ) 1 := by
    intro n q hq
    dsimp only [F, nuAvg]
    have hpt01 : ∀ p : ℝ × ℝ,
        arcL ((1 - ε) * a_n n p.1 + ε * q.1)
          ((1 - ε) * b_n n p.2 + ε * q.2.1)
          ((1 - ε) * c_n n (p.2 - p.1) + ε * q.2.2) ∈ Icc (0 : ℝ) 1 := fun p =>
      ⟨Graham.ArcOverlap.arcL_nonneg (hmix _ _ (ha01 n p.1) hq.1)
        (hmix _ _ (hb01 n p.2) hq.2.1) (hmix _ _ (hc01 n (p.2 - p.1)) hq.2.2),
       arcL_le_one (hmix _ _ (ha01 n p.1) hq.1)
        (hmix _ _ (hb01 n p.2) hq.2.1) (hmix _ _ (hc01 n (p.2 - p.1)) hq.2.2)⟩
    constructor
    · exact mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_domainD fun p _ => (hpt01 p).1)
    · have hint : IntegrableOn (fun p : ℝ × ℝ =>
          arcL ((1 - ε) * a_n n p.1 + ε * q.1)
            ((1 - ε) * b_n n p.2 + ε * q.2.1)
            ((1 - ε) * c_n n (p.2 - p.1) + ε * q.2.2)) domainD := by
        have hm : Measurable (fun p : ℝ × ℝ =>
            arcL ((1 - ε) * a_n n p.1 + ε * q.1)
              ((1 - ε) * b_n n p.2 + ε * q.2.1)
              ((1 - ε) * c_n n (p.2 - p.1) + ε * q.2.2)) :=
          measurable_arcL_comp
            ((measurable_const.mul (ha_m n |>.comp measurable_fst)).add measurable_const)
            ((measurable_const.mul (hb_m n |>.comp measurable_snd)).add measurable_const)
            ((measurable_const.mul (hc_m n |>.comp (measurable_snd.sub measurable_fst))).add measurable_const)
        exact (integrableOn_const (C := (1 : ℝ)) (hs := volume_domainD_lt_top.ne)).mono'
          hm.aestronglyMeasurable (Eventually.of_forall fun p => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hpt01 p).1]; exact (hpt01 p).2)
      have hle : ∫ p in domainD,
          arcL ((1 - ε) * a_n n p.1 + ε * q.1)
            ((1 - ε) * b_n n p.2 + ε * q.2.1)
            ((1 - ε) * c_n n (p.2 - p.1) + ε * q.2.2) ≤ 3 / 100 := by
        calc _ ≤ ∫ _ in domainD, (1 : ℝ) :=
              setIntegral_mono_on hint (integrableOn_const (hs := volume_domainD_lt_top.ne))
                measurableSet_domainD fun p _ => (hpt01 p).2
          _ = 3 / 100 := by rw [setIntegral_const, smul_eq_mul, mul_one, volume_domainD]
      linarith
  -- Step 1: Pointwise liminf lower bound on `Q` via `eq2_tendsto_arcL`!
  have hpt_liminf : ∀ q ∈ Q,
      arcL ((1 - ε) * a + ε * q.1) ((1 - ε) * b + ε * q.2.1) ((1 - ε) * c + ε * q.2.2) ≤
        Filter.liminf (fun n => F n q) atTop := by
    intro q hq
    obtain ⟨ψ, hψ_mono, hψ_lim⟩ := exists_subseq_tendsto_liminf (fun n => hF_01 n q hq)
    have hweak_mix (fn : ℕ → ℝ → ℝ) (α s : ℝ) (hfm : ∀ n, Measurable (fn n))
        (hf01 : ∀ n u, fn n u ∈ Icc (0 : ℝ) 1)
        (hflim : ∀ p₁ p₂ : ℝ, -(1 : ℝ) / 10 ≤ p₁ → p₁ ≤ p₂ → p₂ ≤ 1 / 10 →
          Tendsto (fun n => ∫ u in Icc p₁ p₂, fn n u) atTop (𝓝 ((p₂ - p₁) * α))) :
        ∀ p₁ p₂ : ℝ, -(1 : ℝ) / 10 ≤ p₁ → p₁ ≤ p₂ → p₂ ≤ 1 / 10 →
          Tendsto (fun n => ∫ u in Icc p₁ p₂, ((1 - ε) * fn (ψ n) u + ε * s)) atTop
            (𝓝 ((p₂ - p₁) * ((1 - ε) * α + ε * s))) := by
      intro p₁ p₂ hp1 hp12 hp2
      have hvol : volume (Icc p₁ p₂) < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
      have hrew : ∀ n, ∫ u in Icc p₁ p₂, ((1 - ε) * fn (ψ n) u + ε * s) =
          (1 - ε) * (∫ u in Icc p₁ p₂, fn (ψ n) u) + (p₂ - p₁) * (ε * s) := fun n => by
        have hint_f : IntegrableOn (fn (ψ n)) (Icc p₁ p₂) :=
          (integrableOn_const (C := (1 : ℝ)) (hs := hvol.ne)).mono' (hfm (ψ n)).aestronglyMeasurable
            (Eventually.of_forall fun u => by
              rw [Real.norm_eq_abs, abs_of_nonneg (hf01 _ _).1]; exact (hf01 _ _).2)
        rw [integral_add (hint_f.const_mul _) (integrableOn_const (hs := hvol.ne)),
          integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hp12)]
      simp_rw [hrew]
      have h1 := ((hflim p₁ p₂ hp1 hp12 hp2).comp hψ_mono.tendsto_atTop).const_mul (1 - ε)
      have h2 := h1.add (tendsto_const_nhds (x := (p₂ - p₁) * (ε * s)))
      have hrew2 : (1 - ε) * ((p₂ - p₁) * α) + (p₂ - p₁) * (ε * s) =
          (p₂ - p₁) * ((1 - ε) * α + ε * s) := by ring
      rw [hrew2] at h2
      exact h2
    exact eq2_tendsto_arcL hCI
      (fun n u => (1 - ε) * a_n (ψ n) u + ε * q.1)
      (fun n u => (1 - ε) * b_n (ψ n) u + ε * q.2.1)
      (fun n u => (1 - ε) * c_n (ψ n) u + ε * q.2.2)
      ((1 - ε) * a + ε * q.1) ((1 - ε) * b + ε * q.2.1) ((1 - ε) * c + ε * q.2.2)
      (Filter.liminf (fun n => F n q) atTop)
      (fun n => (measurable_const.mul (ha_m (ψ n))).add measurable_const)
      (fun n => (measurable_const.mul (hb_m (ψ n))).add measurable_const)
      (fun n => (measurable_const.mul (hc_m (ψ n))).add measurable_const)
      (fun n u => hmix _ _ (ha01 (ψ n) u) hq.1)
      (fun n u => hmix _ _ (hb01 (ψ n) u) hq.2.1)
      (fun n u => hmix _ _ (hc01 (ψ n) u) hq.2.2)
      (hmix a q.1 ha hq.1) (hmix b q.2.1 hb hq.2.1) (hmix c q.2.2 hc hq.2.2)
      (hweak_mix a_n a q.1 ha_m ha01 ha_lim)
      (hweak_mix b_n b q.2.1 hb_m hb01 hb_lim)
      (hweak_mix c_n c q.2.2 hc_m hc01 hc_lim)
      hψ_lim
  -- Step 2: Express `smoothArcL ε x y z` as a 3D set integral over `Q` against `W`.
  have hsmooth_eq_Q : ∀ x y z : ℝ,
      smoothArcL ε x y z =
        ∫ q in Q, arcL ((1 - ε) * x + ε * q.1) ((1 - ε) * y + ε * q.2.1) ((1 - ε) * z + ε * q.2.2) * W q := by
    intro x y z
    let φ : ℝ × ℝ × ℝ → ℝ := fun q =>
      arcL ((1 - ε) * x + ε * q.1) ((1 - ε) * y + ε * q.2.1) ((1 - ε) * z + ε * q.2.2) * W q
    have hφ_cont : Continuous φ :=
      (arcL_continuous.comp
        ((continuous_const.add (continuous_const.mul continuous_fst)).prodMk
          ((continuous_const.add (continuous_const.mul (continuous_fst.comp continuous_snd))).prodMk
            (continuous_const.add (continuous_const.mul (continuous_snd.comp continuous_snd)))))).mul hW_cont
    have hQ_comp : IsCompact Q := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hφ_int : IntegrableOn φ Q := hφ_cont.continuousOn.integrableOn_compact hQ_comp
    have hQ_prod : (volume.restrict Q : Measure (ℝ × ℝ × ℝ)) =
        (volume.restrict (Icc (0 : ℝ) 1)).prod
          ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
      rw [Measure.volume_eq_prod, Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict]
    rw [hQ_prod, MeasureTheory.integral_prod φ (by rwa [← hQ_prod])]
    have hinner1 : ∀ s : ℝ,
        (∫ r : ℝ × ℝ, φ (s, r) ∂((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1)))) =
        (∫ t in (0 : ℝ)..1,
          (∫ u in (0 : ℝ)..1,
            arcL ((1 - ε) * x + ε * s) ((1 - ε) * y + ε * t) ((1 - ε) * z + ε * u) * betaDensity u) *
            betaDensity t) * betaDensity s := by
      intro s
      have hint_s : Integrable (fun r : ℝ × ℝ => φ (s, r))
          ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact (hφ_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)
      rw [MeasureTheory.integral_prod _ hint_s]
      have hinner2 : ∀ t : ℝ,
          (∫ u in Icc (0 : ℝ) 1, φ (s, t, u)) =
            (∫ u in (0 : ℝ)..1,
              arcL ((1 - ε) * x + ε * s) ((1 - ε) * y + ε * t) ((1 - ε) * z + ε * u) * betaDensity u) *
              betaDensity t * betaDensity s := by
        intro t
        have hrew : (fun u : ℝ => φ (s, t, u)) = fun u =>
            (arcL ((1 - ε) * x + ε * s) ((1 - ε) * y + ε * t) ((1 - ε) * z + ε * u) * betaDensity u) *
              (betaDensity t * betaDensity s) := by
          ext u; dsimp only [φ, W]; ring
        rw [hrew, integral_mul_const, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
          ← intervalIntegral.integral_of_le zero_le_one]
        ring
      simp_rw [hinner2, integral_mul_const, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
        ← intervalIntegral.integral_of_le zero_le_one]
    simp_rw [hinner1, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le zero_le_one]
    rfl
  -- Step 3: Fubini for each `n`: `∫ q in Q, F n q * W q = nuAvg (smoothArcL ε (a_n n) ...)`.
  have hFubini_n : ∀ n : ℕ,
      (∫ q in Q, F n q * W q) =
        nuAvg (fun p => smoothArcL ε (a_n n p.1) (b_n n p.2) (c_n n (p.2 - p.1))) := by
    intro n
    let Ψ : (ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ := fun r =>
      arcL ((1 - ε) * a_n n r.1.1 + ε * r.2.1)
        ((1 - ε) * b_n n r.1.2 + ε * r.2.2.1)
        ((1 - ε) * c_n n (r.1.2 - r.1.1) + ε * r.2.2.2) * W r.2
    have hΨ_m : Measurable Ψ :=
      (measurable_arcL_comp
        ((measurable_const.mul (ha_m n |>.comp (measurable_fst.comp measurable_fst))).add
          (measurable_const.mul (measurable_fst.comp measurable_snd)))
        ((measurable_const.mul (hb_m n |>.comp (measurable_snd.comp measurable_fst))).add
          (measurable_const.mul (measurable_fst.comp (measurable_snd.comp measurable_snd))))
        ((measurable_const.mul (hc_m n |>.comp ((measurable_snd.comp measurable_fst).sub
          (measurable_fst.comp measurable_fst)))).add
          (measurable_const.mul (measurable_snd.comp (measurable_snd.comp measurable_snd))))).mul
        (hW_cont.measurable.comp measurable_snd)
    have hW_bd : ∃ C : ℝ, ∀ q ∈ Q, W q ≤ C := by
      obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn
        hW_cont.continuousOn
      exact ⟨C, fun q hq => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC q hq)⟩
    obtain ⟨CW, hCW⟩ := hW_bd
    have hQ_vol : volume Q < ⊤ := by
      have : IsCompact Q := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
      exact this.measure_lt_top
    have : IsFiniteMeasure (volume.restrict domainD) := ⟨by rw [Measure.restrict_apply_univ]; exact volume_domainD_lt_top⟩
    have : IsFiniteMeasure (volume.restrict Q) := ⟨by rw [Measure.restrict_apply_univ]; exact hQ_vol⟩
    have hΨ_int : Integrable Ψ ((volume.restrict domainD).prod (volume.restrict Q)) := by
      refine ⟨hΨ_m.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := max 0 CW) ?_⟩
      have hae_Q : ∀ᵐ q ∂(volume.restrict Q), q ∈ Q := ae_restrict_mem hQm
      have hae_prod : ∀ᵐ r ∂((volume.restrict domainD).prod (volume.restrict Q)), r.2 ∈ Q :=
        Measure.quasiMeasurePreserving_snd.ae hae_Q
      filter_upwards [hae_prod] with r hr
      dsimp only [Ψ]
      have hnn := Graham.ArcOverlap.arcL_nonneg (hmix _ _ (ha01 n r.1.1) hr.1)
        (hmix _ _ (hb01 n r.1.2) hr.2.1) (hmix _ _ (hc01 n (r.1.2 - r.1.1)) hr.2.2)
      have hle1 := arcL_le_one (hmix _ _ (ha01 n r.1.1) hr.1)
        (hmix _ _ (hb01 n r.1.2) hr.2.1) (hmix _ _ (hc01 n (r.1.2 - r.1.1)) hr.2.2)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn (hW_nn r.2))]
      calc _ ≤ 1 * W r.2 := mul_le_mul_of_nonneg_right hle1 (hW_nn r.2)
        _ = W r.2 := one_mul _
        _ ≤ CW := hCW r.2 hr
        _ ≤ max 0 CW := le_max_right _ _
    dsimp only [F, nuAvg]
    have hpull : (fun q : ℝ × ℝ × ℝ =>
        ((100 / 3 : ℝ) * ∫ p in domainD,
          arcL ((1 - ε) * a_n n p.1 + ε * q.1) ((1 - ε) * b_n n p.2 + ε * q.2.1)
            ((1 - ε) * c_n n (p.2 - p.1) + ε * q.2.2)) * W q) =
        fun q => (100 / 3 : ℝ) * ∫ p in domainD, Ψ (p, q) := by
      ext q
      rw [mul_assoc, ← integral_mul_const]
    rw [hpull, integral_const_mul, ← MeasureTheory.integral_integral_swap hΨ_int]
    congr 1
    refine setIntegral_congr_fun measurableSet_domainD fun p _ => ?_
    exact (hsmooth_eq_Q (a_n n p.1) (b_n n p.2) (c_n n (p.2 - p.1))).symm
  -- Step 4: Apply Fatou's lemma (`lintegral_liminf_le`) on `(Q, volume.restrict Q)`.
  have hF_meas : ∀ n : ℕ, Measurable (fun q : ℝ × ℝ × ℝ => F n q * W q) := by
    intro n
    have hmΨ : Measurable (fun r : (ℝ × ℝ × ℝ) × (ℝ × ℝ) =>
        arcL ((1 - ε) * a_n n r.2.1 + ε * r.1.1)
          ((1 - ε) * b_n n r.2.2 + ε * r.1.2.1)
          ((1 - ε) * c_n n (r.2.2 - r.2.1) + ε * r.1.2.2)) :=
      measurable_arcL_comp
        ((measurable_const.mul (ha_m n |>.comp (measurable_fst.comp measurable_snd))).add
          (measurable_const.mul (measurable_fst.comp measurable_fst)))
        ((measurable_const.mul (hb_m n |>.comp (measurable_snd.comp measurable_snd))).add
          (measurable_const.mul (measurable_fst.comp (measurable_snd.comp measurable_fst))))
        ((measurable_const.mul (hc_m n |>.comp ((measurable_snd.comp measurable_snd).sub
          (measurable_fst.comp measurable_snd)))).add
          (measurable_const.mul (measurable_snd.comp (measurable_snd.comp measurable_fst))))
    have : IsFiniteMeasure (volume.restrict domainD) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact volume_domainD_lt_top⟩
    have hmF : Measurable (F n) :=
      measurable_const.mul (StronglyMeasurable.integral_prod_right' hmΨ.stronglyMeasurable).measurable
    exact hmF.mul hW_cont.measurable
  have hFatou :
      ∫⁻ q in Q, ENNReal.ofReal
        (arcL ((1 - ε) * a + ε * q.1) ((1 - ε) * b + ε * q.2.1) ((1 - ε) * c + ε * q.2.2) * W q) ≤
      Filter.liminf (fun n => ∫⁻ q in Q, ENNReal.ofReal (F n q * W q)) atTop := by
    have hpt_enn : ∀ q ∈ Q,
        ENNReal.ofReal
          (arcL ((1 - ε) * a + ε * q.1) ((1 - ε) * b + ε * q.2.1) ((1 - ε) * c + ε * q.2.2) * W q) ≤
        Filter.liminf (fun n => ENNReal.ofReal (F n q * W q)) atTop := by
      intro q hq
      have h1 : arcL ((1 - ε) * a + ε * q.1) ((1 - ε) * b + ε * q.2.1) ((1 - ε) * c + ε * q.2.2) * W q ≤
          Filter.liminf (fun n => F n q) atTop * W q :=
        mul_le_mul_of_nonneg_right (hpt_liminf q hq) (hW_nn q)
      have hlim_ofReal : ENNReal.ofReal (Filter.liminf (fun n => F n q) atTop * W q) ≤
          Filter.liminf (fun n => ENNReal.ofReal (F n q * W q)) atTop := by
        refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
        have hr_ne : r ≠ ⊤ := ne_top_of_lt hr
        have hpos_rhs : 0 < Filter.liminf (fun n => F n q) atTop * W q := by
          by_contra hle0
          have h0 : ENNReal.ofReal (Filter.liminf (fun n => F n q) atTop * W q) = 0 :=
            ENNReal.ofReal_of_nonpos (not_lt.mp hle0)
          rw [h0] at hr; exact not_lt_zero hr
        have hlt_real : r.toReal < Filter.liminf (fun n => F n q) atTop * W q := by
          have hr' : ENNReal.ofReal r.toReal = r := ENNReal.ofReal_toReal hr_ne
          rw [← hr'] at hr
          exact (ENNReal.ofReal_lt_ofReal_iff hpos_rhs).mp hr
        have hW_pos : 0 < W q := by
          by_contra hle0
          have hW0 : W q = 0 := le_antisymm (not_lt.mp hle0) (hW_nn q)
          rw [hW0, mul_zero] at hpos_rhs
          exact lt_irrefl 0 hpos_rhs
        have hlt_div : r.toReal / W q < Filter.liminf (fun n => F n q) atTop :=
          (div_lt_iff₀ hW_pos).mpr hlt_real
        have hbdd : Filter.IsBoundedUnder (· ≥ ·) atTop (fun n => F n q) :=
          ⟨0, by simp only [Filter.eventually_map]; exact Eventually.of_forall fun n => (hF_01 n q hq).1⟩
        have hev : ∀ᶠ n in atTop, r.toReal / W q < F n q :=
          Filter.eventually_lt_of_lt_liminf hlt_div hbdd
        refine Filter.le_liminf_of_le ⟨⊤, by simp⟩ ?_
        filter_upwards [hev] with n hn
        have hmul : r.toReal < F n q * W q := (div_lt_iff₀ hW_pos).mp hn
        rw [← ENNReal.ofReal_toReal hr_ne]
        exact ENNReal.ofReal_le_ofReal hmul.le
      exact (ENNReal.ofReal_le_ofReal h1).trans hlim_ofReal
    calc ∫⁻ q in Q, ENNReal.ofReal
          (arcL ((1 - ε) * a + ε * q.1) ((1 - ε) * b + ε * q.2.1) ((1 - ε) * c + ε * q.2.2) * W q)
        ≤ ∫⁻ q in Q, Filter.liminf (fun n => ENNReal.ofReal (F n q * W q)) atTop := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem hQm] with q hq
          exact hpt_enn q hq
      _ ≤ Filter.liminf (fun n => ∫⁻ q in Q, ENNReal.ofReal (F n q * W q)) atTop :=
          MeasureTheory.lintegral_liminf_le fun n => (hF_meas n).ennreal_ofReal
  -- Convert both sides of `hFatou` back to `ℝ`!
  have hLHS_enn :
      ∫⁻ q in Q, ENNReal.ofReal
        (arcL ((1 - ε) * a + ε * q.1) ((1 - ε) * b + ε * q.2.1) ((1 - ε) * c + ε * q.2.2) * W q) =
      ENNReal.ofReal (smoothArcL ε a b c) := by
    rw [hsmooth_eq_Q a b c]
    have hcont_φ : Continuous (fun q : ℝ × ℝ × ℝ =>
        arcL ((1 - ε) * a + ε * q.1) ((1 - ε) * b + ε * q.2.1) ((1 - ε) * c + ε * q.2.2) * W q) :=
      (arcL_continuous.comp
        ((continuous_const.add (continuous_const.mul continuous_fst)).prodMk
          ((continuous_const.add (continuous_const.mul (continuous_fst.comp continuous_snd))).prodMk
            (continuous_const.add (continuous_const.mul (continuous_snd.comp continuous_snd)))))).mul hW_cont
    have hint_φ : IntegrableOn (fun q : ℝ × ℝ × ℝ =>
        arcL ((1 - ε) * a + ε * q.1) ((1 - ε) * b + ε * q.2.1) ((1 - ε) * c + ε * q.2.2) * W q) Q :=
      hcont_φ.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
    have hnn_φ : ∀ᵐ q ∂(volume.restrict Q),
        0 ≤ arcL ((1 - ε) * a + ε * q.1) ((1 - ε) * b + ε * q.2.1) ((1 - ε) * c + ε * q.2.2) * W q := by
      filter_upwards [ae_restrict_mem hQm] with q hq
      exact mul_nonneg (Graham.ArcOverlap.arcL_nonneg (hmix a q.1 ha hq.1)
        (hmix b q.2.1 hb hq.2.1) (hmix c q.2.2 hc hq.2.2)) (hW_nn q)
    exact (ofReal_integral_eq_lintegral_ofReal hint_φ hnn_φ).symm
  have hRHS_enn : ∀ n : ℕ,
      (∫⁻ q in Q, ENNReal.ofReal (F n q * W q)) =
      ENNReal.ofReal (nuAvg (fun p => smoothArcL ε (a_n n p.1) (b_n n p.2) (c_n n (p.2 - p.1)))) := by
    intro n
    rw [← hFubini_n n]
    have hQ_comp : IsCompact Q := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    obtain ⟨CW, hCW⟩ := hQ_comp.exists_bound_of_continuousOn hW_cont.continuousOn
    have hint_FW : IntegrableOn (fun q => F n q * W q) Q := by
      have : IsFiniteMeasure (volume.restrict Q) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hQ_comp.measure_lt_top⟩
      refine ⟨(hF_meas n).aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := max 0 CW) ?_⟩
      filter_upwards [ae_restrict_mem hQm] with q hq
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hF_01 n q hq).1 (hW_nn q))]
      calc F n q * W q ≤ 1 * W q := mul_le_mul_of_nonneg_right (hF_01 n q hq).2 (hW_nn q)
        _ = W q := one_mul _
        _ ≤ |W q| := le_abs_self _
        _ ≤ CW := by simpa [Real.norm_eq_abs] using hCW q hq
        _ ≤ max 0 CW := le_max_right _ _
    have hnn_FW : ∀ᵐ q ∂(volume.restrict Q), 0 ≤ F n q * W q := by
      filter_upwards [ae_restrict_mem hQm] with q hq
      exact mul_nonneg (hF_01 n q hq).1 (hW_nn q)
    exact (ofReal_integral_eq_lintegral_ofReal hint_FW hnn_FW).symm
  rw [hLHS_enn] at hFatou
  simp_rw [hRHS_enn] at hFatou
  have hlim_enn : Filter.liminf
      (fun n => ENNReal.ofReal (nuAvg (fun p => smoothArcL ε (a_n n p.1) (b_n n p.2) (c_n n (p.2 - p.1))))) atTop =
      ENNReal.ofReal L :=
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hL).liminf_eq
  rw [hlim_enn] at hFatou
  have hL_nn : 0 ≤ L := by
    refine ge_of_tendsto' hL fun n => ?_
    dsimp only [nuAvg]
    exact mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_domainD fun p _ =>
      smoothArcL_nonneg hε (ha01 n p.1) (hb01 n p.2) (hc01 n (p.2 - p.1)))
  exact (ENNReal.ofReal_le_ofReal_iff hL_nn).mp hFatou

#print axioms volume_domainD
#print axioms eq2_tendsto_arcL
#print axioms eq2_tendsto_smoothArcL

end Graham.CompactFourierLimit
