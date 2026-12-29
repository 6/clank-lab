import Ratios

/- Faithful formalization of the geometric shape classes Δ^(q) (q = 1, 2, 3 and general q ≥ 1)
   and the q-monotone best approximation error E_n^(q)(f) from:
   K. A. Kopotun, D. Leviatan, A. Prymak, and I. A. Shevchuk,
   "Uniform and Pointwise Shape Preserving Approximation by Algebraic Polynomials",
   Surveys in Approximation Theory 6 (2011), 24–74 (arXiv:1109.0968v1), Section 4, p. 31,
   and Section 10, p. 53 (Open Problems 7 and 9).

   We prove that for f ∈ C^q[-1, 1] (and hence for every polynomial and every smooth witness),
   f ∈ Δ^(q) ↔ Shape q f, that the survey constrained error conDelta q n f equals con q n f,
   and we restate the main theorems (Problems 7, 9, and the simultaneous lower bound)
   directly in terms of the survey's geometric definitions. -/

noncomputable section
open Set Filter
open scoped Topology
namespace KLPS

/-- KLPS 2011, Section 4, p. 31:
    `Δ^(1) = { f ∈ C[-1, 1] : f is nondecreasing on [-1, 1] }`. -/
def Delta1 (f : Fn) : Prop :=
  ContinuousOn f I ∧ MonotoneOn f I

/-- KLPS 2011, Section 4, p. 31:
    `Δ^(2) = { f ∈ C[-1, 1] : f is convex on [-1, 1] }`. -/
def Delta2 (f : Fn) : Prop :=
  ContinuousOn f I ∧ ConvexOn ℝ I f

/-- KLPS 2011, Section 4, p. 31:
    `Δ^(3) = { f ∈ C[-1, 1] ∩ C^1(-1, 1) : f' is convex on (-1, 1) }`. -/
def Delta3 (f : Fn) : Prop :=
  ContinuousOn f I ∧ ContDiffOn ℝ 1 f (Ioo (-1 : ℝ) 1) ∧
    ConvexOn ℝ (Ioo (-1 : ℝ) 1) (deriv f)

/-- KLPS 2011, Section 4, p. 31: geometric shape class `Δ^(q)` for `q ≥ 1`.
    - `q = 1`: `Delta1` (continuous and nondecreasing on `[-1, 1]`).
    - `q = 2`: `Delta2` (continuous and convex on `[-1, 1]`).
    - `q = 3`: `Delta3` (`C[-1, 1] ∩ C^1(-1, 1)` with `f'` convex on `(-1, 1)`).
    - `q ≥ 4`: `C[-1, 1] ∩ C^(q-2)(-1, 1)` with `f^(q-2)` convex on `(-1, 1)`. -/
def Delta : ℕ → Fn → Prop
  | 0 => fun _ => True
  | 1 => Delta1
  | 2 => Delta2
  | 3 => Delta3
  | q + 4 => fun f =>
      ContinuousOn f I ∧ ContDiffOn ℝ (↑(q + 2 : ℕ)) f (Ioo (-1 : ℝ) 1) ∧
        ConvexOn ℝ (Ioo (-1 : ℝ) 1) (iteratedDeriv (q + 2) f)

/-- KLPS 2011, Section 4, p. 31:
    `E_n^(q)(f) = inf_{P ∈ P_n ∩ Δ^(q)} ‖f - P‖_{C[-1, 1]}`. -/
def conDelta (q n : ℕ) (f : Fn) : ℝ :=
  sInf (bounds n (Delta q) f)

private abbrev J_open : Set ℝ := Ioo (-1 : ℝ) 1

private lemma step_eq (f : Fn) (j : ℕ) :
    EqOn (D (j + 1) f) (deriv (D j f)) J_open := by
  intro x hx
  rw [D, iteratedDerivWithin_succ, derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
  rfl

private lemma eqOn_D_iteratedDeriv (f : Fn) (j : ℕ) :
    EqOn (D j f) (iteratedDeriv j f) J_open := by
  induction j with
  | zero =>
    intro x _
    simp [D]
  | succ j ih =>
    intro x hx
    rw [step_eq f j hx, iteratedDeriv_succ]
    exact (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) ih).deriv_eq

private lemma sign_closed {g : Fn} (hc : ContinuousOn g I)
    (h : ∀ x ∈ J_open, 0 ≤ g x) : ∀ x ∈ I, 0 ≤ g x := by
  intro x hx
  have hx' : x ∈ closure J_open := by
    rw [show closure J_open = I from closure_Ioo (by norm_num)]
    exact hx
  have : (𝓝[J_open] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx'
  exact ge_of_tendsto ((hc x hx).mono Ioo_subset_Icc_self)
    (by filter_upwards [self_mem_nhdsWithin] with y hy using h y hy)

private lemma jet_diff {f : Fn} {q j : ℕ} (hf : ContDiffOn ℝ q f I) (hj : j < q) :
    DifferentiableOn ℝ (D j f) I :=
  hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast hj)
    (uniqueDiffOn_Icc (by norm_num))

private lemma jet_cont {f : Fn} {q j : ℕ} (hf : ContDiffOn ℝ q f I) (hj : j ≤ q) :
    ContinuousOn (D j f) I :=
  hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hj)
    (uniqueDiffOn_Icc (by norm_num))

private lemma mono_jet {f : Fn} {j : ℕ} (hf : ContDiffOn ℝ (↑(j + 1 : ℕ)) f I)
    (h : Shape (j + 1) f) : MonotoneOn (D j f) I := by
  have hd := jet_diff hf (by omega : j < j + 1)
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hd.continuousOn
    (hd.mono interior_subset)
  rw [interior_Icc]
  intro x hx
  rw [← step_eq f j hx]
  exact h x (Ioo_subset_Icc_self hx)

private lemma sign_of_mono {f : Fn} {j : ℕ} (hf : ContDiffOn ℝ (↑(j + 1 : ℕ)) f I)
    (h : MonotoneOn (D j f) J_open) : Shape (j + 1) f := by
  apply sign_closed (jet_cont hf le_rfl)
  intro x hx
  rw [step_eq f j hx, ← derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hx)]
  exact h.derivWithin_nonneg

private lemma convex_jet_Icc {f : Fn} {j : ℕ} (hf : ContDiffOn ℝ (↑(j + 2 : ℕ)) f I)
    (h : Shape (j + 2) f) : ConvexOn ℝ I (D j f) := by
  have hd := jet_diff hf (by omega : j < j + 2)
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _) hd.continuousOn
    (hd.mono interior_subset)
  rw [interior_Icc]
  exact ((mono_jet hf h).mono Ioo_subset_Icc_self).congr (step_eq f j)

private lemma sign_of_convex_open {f : Fn} {j : ℕ} (hf : ContDiffOn ℝ (↑(j + 2 : ℕ)) f I)
    (h : ConvexOn ℝ J_open (D j f)) : Shape (j + 2) f := by
  have hd := (jet_diff hf (by omega : j < j + 2)).mono (show J_open ⊆ I from Ioo_subset_Icc_self)
  apply sign_of_mono hf
  exact (h.monotoneOn_deriv (fun x hx =>
    hd.differentiableAt (isOpen_Ioo.mem_nhds hx))).congr (step_eq f j).symm

/-- For `f ∈ C^1[-1, 1]`, `f` is nondecreasing on `[-1, 1]` iff `f' ≥ 0` on `[-1, 1]`. -/
theorem monotoneOn_iff_shape1 {f : Fn} (hf : ContDiffOn ℝ 1 f I) :
    MonotoneOn f I ↔ Shape 1 f := by
  have hf' : ContDiffOn ℝ (↑(0 + 1 : ℕ)) f I := by simpa using hf
  constructor
  · intro h
    apply sign_of_mono hf'
    simpa [D] using h.mono (show J_open ⊆ I from Ioo_subset_Icc_self)
  · intro h
    simpa [D] using mono_jet hf' h

/-- For `f ∈ C^1[-1, 1]`, `f ∈ Δ^(1)` iff `Shape 1 f`. -/
theorem delta1_iff_shape {f : Fn} (hf : ContDiffOn ℝ 1 f I) :
    Delta1 f ↔ Shape 1 f := by
  constructor
  · intro h
    exact (monotoneOn_iff_shape1 hf).mp h.2
  · intro h
    exact ⟨hf.continuousOn, (monotoneOn_iff_shape1 hf).mpr h⟩

/-- For `f ∈ C^2[-1, 1]`, `f` is convex on `[-1, 1]` iff `f'' ≥ 0` on `[-1, 1]`. -/
theorem convexOn_iff_shape2 {f : Fn} (hf : ContDiffOn ℝ 2 f I) :
    ConvexOn ℝ I f ↔ Shape 2 f := by
  have hf' : ContDiffOn ℝ (↑(0 + 2 : ℕ)) f I := by norm_num; exact hf
  constructor
  · intro h
    apply sign_of_convex_open hf'
    simpa [D] using h.subset Ioo_subset_Icc_self (convex_Ioo _ _)
  · intro h
    simpa [D] using convex_jet_Icc hf' h

/-- For `f ∈ C^2[-1, 1]`, `f ∈ Δ^(2)` iff `Shape 2 f`. -/
theorem delta2_iff_shape {f : Fn} (hf : ContDiffOn ℝ 2 f I) :
    Delta2 f ↔ Shape 2 f := by
  constructor
  · intro h
    exact (convexOn_iff_shape2 hf).mp h.2
  · intro h
    exact ⟨hf.continuousOn, (convexOn_iff_shape2 hf).mpr h⟩

/-- For `f ∈ C^3[-1, 1]`, `f'` is convex on `(-1, 1)` iff `f''' ≥ 0` on `[-1, 1]`. -/
theorem convexOn_deriv_iff_shape3 {f : Fn} (hf : ContDiffOn ℝ 3 f I) :
    ConvexOn ℝ (Ioo (-1 : ℝ) 1) (deriv f) ↔ Shape 3 f := by
  have hf' : ContDiffOn ℝ (↑(1 + 2 : ℕ)) f I := by norm_num; exact hf
  have he : EqOn (D 1 f) (deriv f) J_open := by
    simpa [iteratedDeriv_one] using eqOn_D_iteratedDeriv f 1
  constructor
  · intro h
    exact sign_of_convex_open hf' (h.congr he.symm)
  · intro h
    exact ((convex_jet_Icc hf' h).subset Ioo_subset_Icc_self (convex_Ioo _ _)).congr he

/-- For `f ∈ C^3[-1, 1]`, convexity of the one-sided derivative `derivWithin f I` on the
    closed interval `[-1, 1]` is also equivalent to `Shape 3 f`. -/
theorem convexOn_derivWithin_Icc_iff_shape3 {f : Fn} (hf : ContDiffOn ℝ 3 f I) :
    ConvexOn ℝ I (derivWithin f I) ↔ Shape 3 f := by
  have hf' : ContDiffOn ℝ (↑(1 + 2 : ℕ)) f I := by norm_num; exact hf
  have h1 : D 1 f = derivWithin f I := by simp [D, iteratedDerivWithin_succ]
  constructor
  · intro h
    apply sign_of_convex_open hf'
    rw [h1]
    exact h.subset Ioo_subset_Icc_self (convex_Ioo _ _)
  · intro h
    rw [← h1]
    exact convex_jet_Icc hf' h

/-- For `f ∈ C^3[-1, 1]`, `f ∈ Δ^(3)` iff `Shape 3 f`. -/
theorem delta3_iff_shape {f : Fn} (hf : ContDiffOn ℝ 3 f I) :
    Delta3 f ↔ Shape 3 f := by
  constructor
  · intro h
    exact (convexOn_deriv_iff_shape3 hf).mp h.2.2
  · intro h
    exact ⟨hf.continuousOn, (hf.of_le (by norm_num)).mono Ioo_subset_Icc_self,
      (convexOn_deriv_iff_shape3 hf).mpr h⟩

/-- For every `q ≥ 1` and `f ∈ C^q[-1, 1]`, the KLPS Section 4 geometric class `Δ^(q)`
    coincides with `Shape q f` (`f^(q) ≥ 0` on `[-1, 1]`, with one-sided derivatives at `±1`). -/
theorem delta_iff_shape {q : ℕ} (hq : 0 < q) {f : Fn} (hf : ContDiffOn ℝ q f I) :
    Delta q f ↔ Shape q f := by
  match q with
  | 0 => exact absurd hq (Nat.lt_irrefl 0)
  | 1 => exact delta1_iff_shape (by simpa using hf)
  | 2 => exact delta2_iff_shape (by simpa using hf)
  | 3 => exact delta3_iff_shape (by simpa using hf)
  | m + 4 =>
    have hf' : ContDiffOn ℝ (↑((m + 2) + 2 : ℕ)) f I := by
      rwa [show ((m + 2) + 2 : ℕ) = m + 4 by omega]
    have he := eqOn_D_iteratedDeriv f (m + 2)
    constructor
    · intro h
      exact sign_of_convex_open hf' (h.2.2.congr he.symm)
    · intro h
      refine ⟨hf.continuousOn, ?_, ?_⟩
      · exact (hf.of_le (Nat.cast_le.mpr (by omega))).mono Ioo_subset_Icc_self
      · exact ((convex_jet_Icc hf' h).subset Ioo_subset_Icc_self (convex_Ioo _ _)).congr he

/-- Every algebraic polynomial is smooth, so `p ∈ Δ^(q) ↔ Shape q p` for all `q ≥ 1`. -/
theorem poly_delta_iff_shape {q : ℕ} (hq : 0 < q) (p : Poly) :
    Delta q (val p) ↔ Shape q (val p) :=
  delta_iff_shape hq ((global_val p).of_le (by simp)).contDiffOn

/-- The survey constrained best approximation error `E_n^(q)(f)` using `Δ^(q)` equals `con q n f`
    for every `q ≥ 1`, every `n`, and every function `f`. -/
theorem conDelta_eq_con {q : ℕ} (hq : 0 < q) (n : ℕ) (f : Fn) :
    conDelta q n f = con q n f := by
  unfold conDelta con bounds
  congr 1
  ext b
  constructor
  · rintro ⟨p, hp, hd, hn⟩
    exact ⟨p, hp, (poly_delta_iff_shape hq p).mp hd, hn⟩
  · rintro ⟨p, hp, hs, hn⟩
    exact ⟨p, hp, (poly_delta_iff_shape hq p).mpr hs, hn⟩

/-- Simultaneous lower bound restated with the KLPS Section 4 geometric class `Δ^(q)`
    and constrained error `E_n^(q)` (`conDelta`). -/
theorem simultaneous_survey (q : ℕ) (hq : 0 < q) :
    ∃ f : Fn, Smooth f ∧ Delta q f ∧ ∃ B : ℕ → ℝ, (∀ r, 0 < B r) ∧
      ∀ k : ℕ, ∃ n : ℕ, k + q < n ∧ ∀ r ∈ Finset.Icc 1 k,
        (n : ℝ)^q * free r n f < B r * ((n : ℝ)^r * conDelta q n f) := by
  obtain ⟨f, hf, hs, B, hB, h⟩ := simultaneous q
  refine ⟨f, hf, (delta_iff_shape hq (hf q)).mpr hs, B, hB, ?_⟩
  intro k
  obtain ⟨n, hn, hnr⟩ := h k
  refine ⟨n, hn, fun r hr => ?_⟩
  rw [conDelta_eq_con hq n f]
  exact hnr r hr

/-- KLPS 2011, Section 10, p. 53, Open Problem 9 restated directly with the survey's geometric
    shape class `Δ^(q)` and constrained approximation error `conDelta q n f` (valid for all `q ≥ 1`,
    in particular `q = 1, 2, 3`). -/
theorem problem9_ratio_survey (q : ℕ) (hq : 0 < q) :
    ∃ f : Fn, Smooth f ∧ Delta q f ∧ (∀ r n, r < n → 0 < free r n f) ∧
      ∀ r : ℕ, q ≤ r → ∀ (c : ℝ) (N : ℕ),
        ∃ n : ℕ, max r N < n ∧ c < (n : ℝ)^r * conDelta q n f / free r n f := by
  obtain ⟨f, hf, hs, hd, h⟩ := problem9_ratio q hq
  refine ⟨f, hf, (delta_iff_shape hq (hf q)).mpr hs, hd, ?_⟩
  intro r hr c N
  obtain ⟨n, hn, hlt⟩ := h r hr c N
  refine ⟨n, hn, ?_⟩
  rw [conDelta_eq_con hq n f]
  exact hlt

/-- KLPS 2011, Section 10, p. 53, Open Problem 7 restated directly with the survey's geometric
    shape class `Δ^(q)` and constrained approximation error `conDelta q n f` (valid for all `q ≥ 1`
    and `r ≥ q + 1`, in particular `q = 1, 2, 3`). -/
theorem problem7_survey {q r : ℕ} (hq : 0 < q) (hr : q + 1 ≤ r) :
    ¬ ∃ c : ℝ, ∀ f : Fn, ContDiffOn ℝ r f I → Delta q f → ∀ n : ℕ, r < n →
      conDelta q n f ≤ c * ((n : ℝ)^r)⁻¹ * free r n f := by
  rintro ⟨c, hc⟩
  apply problem7 hq hr
  refine ⟨c, fun f hf hs n hn => ?_⟩
  have hfq : ContDiffOn ℝ q f I := hf.of_le (Nat.cast_le.mpr (by omega))
  have hd : Delta q f := (delta_iff_shape hq hfq).mpr hs
  simpa [conDelta_eq_con hq n f] using hc f hf hd n hn

/-- Open Problem 9 for monotone functions (`q = 1`, `Δ^(1)`). -/
theorem problem9_monotone :
    ∃ f : Fn, Smooth f ∧ Delta1 f ∧ (∀ r n, r < n → 0 < free r n f) ∧
      ∀ r : ℕ, 1 ≤ r → ∀ (c : ℝ) (N : ℕ),
        ∃ n : ℕ, max r N < n ∧ c < (n : ℝ)^r * conDelta 1 n f / free r n f :=
  problem9_ratio_survey 1 (by decide)

/-- Open Problem 9 for convex functions (`q = 2`, `Δ^(2)`). -/
theorem problem9_convex :
    ∃ f : Fn, Smooth f ∧ Delta2 f ∧ (∀ r n, r < n → 0 < free r n f) ∧
      ∀ r : ℕ, 2 ≤ r → ∀ (c : ℝ) (N : ℕ),
        ∃ n : ℕ, max r N < n ∧ c < (n : ℝ)^r * conDelta 2 n f / free r n f :=
  problem9_ratio_survey 2 (by decide)

/-- Open Problem 9 for 3-monotone functions (`q = 3`, `Δ^(3)`: convex derivative on `(-1, 1)`). -/
theorem problem9_convex_deriv :
    ∃ f : Fn, Smooth f ∧ Delta3 f ∧ (∀ r n, r < n → 0 < free r n f) ∧
      ∀ r : ℕ, 3 ≤ r → ∀ (c : ℝ) (N : ℕ),
        ∃ n : ℕ, max r N < n ∧ c < (n : ℝ)^r * conDelta 3 n f / free r n f :=
  problem9_ratio_survey 3 (by decide)

/-- Open Problem 7 for monotone functions (`q = 1`, `Δ^(1)`). -/
theorem problem7_monotone {r : ℕ} (hr : 2 ≤ r) :
    ¬ ∃ c : ℝ, ∀ f : Fn, ContDiffOn ℝ r f I → Delta1 f → ∀ n : ℕ, r < n →
      conDelta 1 n f ≤ c * ((n : ℝ)^r)⁻¹ * free r n f :=
  problem7_survey (q := 1) (by decide) hr

/-- Open Problem 7 for convex functions (`q = 2`, `Δ^(2)`). -/
theorem problem7_convex {r : ℕ} (hr : 3 ≤ r) :
    ¬ ∃ c : ℝ, ∀ f : Fn, ContDiffOn ℝ r f I → Delta2 f → ∀ n : ℕ, r < n →
      conDelta 2 n f ≤ c * ((n : ℝ)^r)⁻¹ * free r n f :=
  problem7_survey (q := 2) (by decide) hr

/-- Open Problem 7 for 3-monotone functions (`q = 3`, `Δ^(3)`: convex derivative on `(-1, 1)`). -/
theorem problem7_convex_deriv {r : ℕ} (hr : 4 ≤ r) :
    ¬ ∃ c : ℝ, ∀ f : Fn, ContDiffOn ℝ r f I → Delta3 f → ∀ n : ℕ, r < n →
      conDelta 3 n f ≤ c * ((n : ℝ)^r)⁻¹ * free r n f :=
  problem7_survey (q := 3) (by decide) hr

end KLPS

#print axioms KLPS.monotoneOn_iff_shape1
#print axioms KLPS.convexOn_iff_shape2
#print axioms KLPS.convexOn_deriv_iff_shape3
#print axioms KLPS.convexOn_derivWithin_Icc_iff_shape3
#print axioms KLPS.delta1_iff_shape
#print axioms KLPS.delta2_iff_shape
#print axioms KLPS.delta3_iff_shape
#print axioms KLPS.delta_iff_shape
#print axioms KLPS.conDelta_eq_con
#print axioms KLPS.simultaneous_survey
#print axioms KLPS.problem9_ratio_survey
#print axioms KLPS.problem7_survey
#print axioms KLPS.problem9_monotone
#print axioms KLPS.problem9_convex
#print axioms KLPS.problem9_convex_deriv
#print axioms KLPS.problem7_monotone
#print axioms KLPS.problem7_convex
#print axioms KLPS.problem7_convex_deriv
