import Mathlib

/-! # A local extension across the boundary, from one-sided derivatives

Let the derivatives of `φ` of order at most `n ≤ 3` have limits from inside `Ω` at the boundary points near `x`, and let a `Cⁿ`
chart straighten the boundary near `x`. Then `φ` is the restriction of a `Cⁿ` function near `x` (`exists_extension`).
In the chart the extension is the finite reflection `Σ c_j f(y₁, -λ_j y₂)` of Hestenes and Seeley, with four terms. -/

open Set Filter Topology Complex Metric

namespace CriticalAngle

/-- The upper half of the disc of radius `ρ`. -/
def Bp (ρ : ℝ) : Set ℂ := ball 0 ρ ∩ {y | 0 < y.im}

theorem isOpen_Bp (ρ : ℝ) : IsOpen (Bp ρ) := isOpen_ball.inter (isOpen_lt continuous_const continuous_im)

theorem mem_closure_Bp {ρ : ℝ} {y : ℂ} (hy : y ∈ ball (0 : ℂ) ρ) (h : 0 ≤ y.im) : y ∈ closure (Bp ρ) := by
  have hc : Tendsto (fun t : ℝ => y + t * I) (𝓝[>] 0) (𝓝 y) := by
    have : Continuous fun t : ℝ => y + t * I := by fun_prop
    simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  refine mem_closure_of_tendsto hc ?_
  filter_upwards [hc.eventually (isOpen_ball.mem_nhds hy), self_mem_nhdsWithin] with t h1 h2
  refine ⟨h1, ?_⟩
  have h2' : 0 < t := h2
  simp only [mem_ofPred_eq, add_im, mul_im, ofReal_re, I_im, ofReal_im, I_re]
  linarith

section Up
variable {ρ : ℝ} {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Continuous in the half disc, with limits at the points of the diameter. -/
def Up0 (ρ : ℝ) (f : ℂ → F) : Prop :=
  ContinuousOn f (Bp ρ) ∧ ∀ y ∈ ball (0 : ℂ) ρ, y.im = 0 → ∃ l, Tendsto f (𝓝[Bp ρ] y) (𝓝 l)

/-- `Cⁿ` in the half disc, and the derivatives of order at most `n` have limits at the points of the diameter. -/
def Up (ρ : ℝ) : ℕ → (ℂ → F) → Prop
  | 0, f => Up0 ρ f
  | n + 1, f => Up0 ρ f ∧ DifferentiableOn ℝ f (Bp ρ) ∧ ∀ v : ℂ, Up ρ n fun y => fderiv ℝ f y v

theorem Up.zero {n : ℕ} {f : ℂ → F} (h : Up ρ n f) : Up0 ρ f := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem Up.pred {n : ℕ} : ∀ {f : ℂ → F}, Up ρ (n + 1) f → Up ρ n f := by
  induction n with
  | zero => exact fun h => h.1
  | succ n ih => exact fun h => ⟨h.1, h.2.1, fun v => ih (h.2.2 v)⟩

omit [NormedSpace ℝ F] in
theorem Up0.congr {f g : ℂ → F} (h : Up0 ρ f) (e : EqOn g f (Bp ρ)) : Up0 ρ g := by
  refine ⟨h.1.congr e, fun y hy h0 => ?_⟩
  obtain ⟨l, hl⟩ := h.2 y hy h0
  exact ⟨l, hl.congr' (by filter_upwards [self_mem_nhdsWithin] with z hz using (e hz).symm)⟩

theorem Up.congr {n : ℕ} : ∀ {f g : ℂ → F}, Up ρ n f → EqOn g f (Bp ρ) → Up ρ n g := by
  induction n with
  | zero => exact fun h e => Up0.congr h e
  | succ n ih =>
    refine fun {f g} h e => ⟨h.1.congr e, h.2.1.congr e, fun v => ih (h.2.2 v) fun y hy => ?_⟩
    have : g =ᶠ[𝓝 y] f := by filter_upwards [(isOpen_Bp ρ).mem_nhds hy] with z hz using e hz
    simp only [this.fderiv_eq]

omit [NormedSpace ℝ F] in
theorem Up0.add {f g : ℂ → F} (h : Up0 ρ f) (h' : Up0 ρ g) : Up0 ρ fun y => f y + g y := by
  refine ⟨h.1.add h'.1, fun y hy h0 => ?_⟩
  obtain ⟨l, hl⟩ := h.2 y hy h0
  obtain ⟨l', hl'⟩ := h'.2 y hy h0
  exact ⟨l + l', hl.add hl'⟩

theorem Up.add {n : ℕ} : ∀ {f g : ℂ → F}, Up ρ n f → Up ρ n g → Up ρ n fun y => f y + g y := by
  induction n with
  | zero => exact fun h h' => Up0.add h h'
  | succ n ih =>
    refine fun {f g} h h' => ⟨h.1.add h'.1, h.2.1.add h'.2.1, fun v =>
      (ih (h.2.2 v) (h'.2.2 v)).congr fun y hy => ?_⟩
    have ho := (isOpen_Bp ρ).mem_nhds hy
    change fderiv ℝ (fun y => f y + g y) y v = _
    rw [fderiv_fun_add (h.2.1.differentiableAt ho) (h'.2.1.differentiableAt ho)]; rfl

theorem Up0.bilin (b : E →L[ℝ] F →L[ℝ] G) {f : ℂ → E} {a : ℂ → F} (h : Up0 ρ f)
    (ha : ContinuousOn a (ball 0 ρ)) : Up0 ρ fun y => b (f y) (a y) := by
  have hb : Continuous fun p : E × F => b p.1 p.2 := b.isBoundedBilinearMap.continuous
  refine ⟨hb.comp_continuousOn (h.1.prodMk (ha.mono inter_subset_left)), fun y hy h0 => ?_⟩
  obtain ⟨l, hl⟩ := h.2 y hy h0
  exact ⟨b l (a y), (hb.tendsto (l, a y)).comp
    (hl.prodMk_nhds ((ha.continuousAt (isOpen_ball.mem_nhds hy)).tendsto.mono_left nhdsWithin_le_nhds))⟩

/-- Products with functions that are `Cⁿ` on the whole disc. -/
theorem Up.bilin (b : E →L[ℝ] F →L[ℝ] G) {n : ℕ} : ∀ {f : ℂ → E} {a : ℂ → F}, Up ρ n f →
    ContDiffOn ℝ n a (ball 0 ρ) → Up ρ n fun y => b (f y) (a y) := by
  induction n with
  | zero => exact fun h ha => Up0.bilin b h ha.continuousOn
  | succ n ih =>
    intro f a h ha
    have hd : DifferentiableOn ℝ a (ball 0 ρ) := ha.differentiableOn (by simp)
    have key : ∀ y ∈ Bp ρ, HasFDerivAt (fun y => b (f y) (a y))
        (b.precompR ℂ (f y) (fderiv ℝ a y) + b.precompL ℂ (fderiv ℝ f y) (a y)) y := fun y hy =>
      b.hasFDerivAt_of_bilinear (h.2.1.differentiableAt ((isOpen_Bp ρ).mem_nhds hy)).hasFDerivAt
        (hd.differentiableAt (isOpen_ball.mem_nhds hy.1)).hasFDerivAt
    refine ⟨h.1.bilin b ha.continuousOn, fun y hy => (key y hy).differentiableAt.differentiableWithinAt,
      fun v => ?_⟩
    have hav : ContDiffOn ℝ n (fun y => fderiv ℝ a y v) (ball 0 ρ) :=
      (ha.fderiv_of_isOpen isOpen_ball (by simp)).clm_apply contDiffOn_const
    refine ((ih h.pred hav).add (ih (h.2.2 v) (ha.of_le (by exact_mod_cast n.le_succ)))).congr
      fun y hy => ?_
    simp only [(key y hy).fderiv]
    rfl

/-- `w` is `Cⁿ` in `Ω`, and its derivatives of order at most `n` have limits from inside `Ω` at the points of `Z`. -/
def Lims (Ω Z : Set ℂ) : ℕ → ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F], (ℂ → F) → Prop
  | 0, _, _, _, w => ContinuousOn w Ω ∧ ∀ z ∈ Z, ∃ l, Tendsto w (𝓝[Ω] z) (𝓝 l)
  | n + 1, _, _, _, w => (ContinuousOn w Ω ∧ ∀ z ∈ Z, ∃ l, Tendsto w (𝓝[Ω] z) (𝓝 l)) ∧
      DifferentiableOn ℝ w Ω ∧ Lims Ω Z n (fderiv ℝ w)

theorem Lims.zero {Ω Z : Set ℂ} {n : ℕ} {w : ℂ → F} (h : Lims Ω Z n w) :
    ContinuousOn w Ω ∧ ∀ z ∈ Z, ∃ l, Tendsto w (𝓝[Ω] z) (𝓝 l) := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem Lims.pred {Ω Z : Set ℂ} {n : ℕ} : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {w : ℂ → F},
    Lims Ω Z (n + 1) w → Lims Ω Z n w := by
  induction n with
  | zero => intro _ _ _ _ h; exact h.1
  | succ n ih => intro _ _ _ _ h; exact ⟨h.1, h.2.1, ih h.2.2⟩

/-- The potential in the chart. -/
theorem up_comp {Ω Z : Set ℂ} (hΩ : IsOpen Ω) {Φ : ℂ → ℂ} (h1 : MapsTo Φ (Bp ρ) Ω)
    (h2 : ∀ y ∈ ball (0 : ℂ) ρ, y.im = 0 → Φ y ∈ Z) {n : ℕ} :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {w : ℂ → F}, Lims Ω Z n w →
      ContDiffOn ℝ n Φ (ball 0 ρ) → Up ρ n fun y => w (Φ y) := by
  have base : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {w : ℂ → F}, ContinuousOn Φ (ball 0 ρ) →
      (ContinuousOn w Ω ∧ ∀ z ∈ Z, ∃ l, Tendsto w (𝓝[Ω] z) (𝓝 l)) → Up0 ρ fun y => w (Φ y) := by
    intro F _ _ w hc h
    refine ⟨h.1.comp (hc.mono inter_subset_left) h1, fun y hy h0 => ?_⟩
    obtain ⟨l, hl⟩ := h.2 _ (h2 y hy h0)
    refine ⟨l, hl.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)⟩
    · exact (hc.continuousAt (isOpen_ball.mem_nhds hy)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz using h1 hz
  induction n with
  | zero => intro F _ _ w h hΦ; exact base hΦ.continuousOn h
  | succ n ih =>
    intro F _ _ w h hΦ
    have hd : DifferentiableOn ℝ Φ (ball 0 ρ) := hΦ.differentiableOn (by simp)
    have key : ∀ y ∈ Bp ρ, HasFDerivAt (fun y => w (Φ y)) ((fderiv ℝ w (Φ y)).comp (fderiv ℝ Φ y)) y :=
      fun y hy => (h.2.1.differentiableAt (hΩ.mem_nhds (h1 hy))).hasFDerivAt.comp y
        (hd.differentiableAt (isOpen_ball.mem_nhds hy.1)).hasFDerivAt
    refine ⟨base hΦ.continuousOn h.1, fun y hy => (key y hy).differentiableAt.differentiableWithinAt,
      fun v => ?_⟩
    have h3 := ih h.2.2 (hΦ.of_le (by exact_mod_cast n.le_succ))
    have h4 : ContDiffOn ℝ n (fun y => fderiv ℝ Φ y v) (ball 0 ρ) :=
      (hΦ.fderiv_of_isOpen isOpen_ball (by simp)).clm_apply contDiffOn_const
    refine (h3.bilin (ContinuousLinearMap.id ℝ (ℂ →L[ℝ] F)) h4).congr fun y hy => ?_
    simp only [(key y hy).fderiv]
    rfl

end Up

/-! ## The reflection -/

/-- `(y₁, y₂) ↦ (y₁, -l y₂)`. -/
noncomputable def rr (l : ℝ) : ℂ →L[ℝ] ℂ := reCLM.smulRight (1 : ℂ) + (-l) • imCLM.smulRight I

theorem rr_re (l : ℝ) (y : ℂ) : (rr l y).re = y.re := by simp [rr]
theorem rr_im (l : ℝ) (y : ℂ) : (rr l y).im = -(l * y.im) := by simp [rr]

noncomputable def lam (j : Fin 4) : ℝ := ![1, 1 / 2, 1 / 3, 1 / 4] j

theorem lam_pos (j : Fin 4) : 0 < lam j := by fin_cases j <;> norm_num [lam]
theorem lam_le (j : Fin 4) : lam j ≤ 1 := by fin_cases j <;> norm_num [lam]

/-- The coefficients have moments 1 up to order `n`. -/
def Mom (n : ℕ) (c : Fin 4 → ℝ) : Prop := ∀ m ≤ n, ∑ j, c j * (-lam j) ^ m = 1

theorem mom_three : Mom 3 ![-10, 160, -405, 256] := by
  intro m hm
  interval_cases m <;> simp [Fin.sum_univ_four, lam] <;> norm_num

theorem Mom.sum {n : ℕ} {c : Fin 4 → ℝ} (h : Mom n c) : ∑ j, c j = 1 := by simpa using h 0 (Nat.zero_le _)

/-- Coefficients for the derivative in `y₂`. -/
noncomputable def dc (c : Fin 4 → ℝ) (j : Fin 4) : ℝ := c j * -lam j

theorem Mom.dc {n : ℕ} {c : Fin 4 → ℝ} (h : Mom (n + 1) c) : Mom n (dc c) := by
  intro m hm
  rw [← h (m + 1) (by omega)]
  exact Finset.sum_congr rfl fun j _ => by rw [CriticalAngle.dc, pow_succ]; ring

theorem Mom.mono {n m : ℕ} {c : Fin 4 → ℝ} (h : Mom n c) (hm : m ≤ n) : Mom m c :=
  fun k hk => h k (hk.trans hm)

variable {ρ : ℝ}

theorem rr_mem (j : Fin 4) {y : ℂ} (hy : y ∈ ball (0 : ℂ) ρ) : rr (lam j) y ∈ ball (0 : ℂ) ρ := by
  rw [mem_ball_zero_iff] at hy ⊢
  refine lt_of_le_of_lt ?_ hy
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm, normSq_apply,
    normSq_apply, rr_re, rr_im]
  have h1 := lam_pos j
  have h2 := lam_le j
  have h3 : lam j * lam j ≤ 1 := by nlinarith
  nlinarith [mul_self_nonneg y.im]

theorem rr_mem_Bp (j : Fin 4) {y : ℂ} (hy : y ∈ ball (0 : ℂ) ρ) (h : y.im < 0) : rr (lam j) y ∈ Bp ρ := by
  refine ⟨rr_mem j hy, ?_⟩
  change 0 < (rr (lam j) y).im
  rw [rr_im]; nlinarith [lam_pos j]

theorem rr_real (l : ℝ) {y : ℂ} (h : y.im = 0) : rr l y = y :=
  Complex.ext (rr_re l y) (by rw [rr_im, h, mul_zero, neg_zero])

/-- The boundary values are added. -/
noncomputable def bar (ρ : ℝ) (f : ℂ → ℝ) : ℂ → ℝ := extendFrom (Bp ρ) f

theorem bar_eq {f : ℂ → ℝ} (h : Up0 ρ f) {y : ℂ} (hy : y ∈ Bp ρ) : bar ρ f y = f y :=
  extendFrom_extends h.1 y hy

theorem bar_cont {f : ℂ → ℝ} (h : Up0 ρ f) : ContinuousOn (bar ρ f) (ball 0 ρ ∩ {y | 0 ≤ y.im}) := by
  refine continuousOn_extendFrom (fun y hy => mem_closure_Bp hy.1 hy.2) fun y hy => ?_
  rcases (show 0 ≤ y.im from hy.2).eq_or_lt with h0 | h0
  · exact h.2 y hy.1 h0.symm
  · exact ⟨f y, h.1 y ⟨hy.1, h0⟩⟩

/-- **The extension.** -/
noncomputable def Ext (ρ : ℝ) (c : Fin 4 → ℝ) (f : ℂ → ℝ) (y : ℂ) : ℝ :=
  open Classical in if 0 ≤ y.im then bar ρ f y else ∑ j, c j * bar ρ f (rr (lam j) y)

theorem Ext_upper {c : Fin 4 → ℝ} {f : ℂ → ℝ} {y : ℂ} (h : 0 ≤ y.im) : Ext ρ c f y = bar ρ f y := by
  simp [Ext, h]

theorem Ext_lower {c : Fin 4 → ℝ} (hc : ∑ j, c j = 1) {f : ℂ → ℝ} {y : ℂ} (h : y.im ≤ 0) :
    Ext ρ c f y = ∑ j, c j * bar ρ f (rr (lam j) y) := by
  rcases h.eq_or_lt with h0 | h0
  · rw [Ext_upper h0.ge]
    simp only [rr_real _ h0]
    rw [← Finset.sum_mul, hc, one_mul]
  · simp [Ext, not_le.2 h0]

theorem Ext_cont {c : Fin 4 → ℝ} (hc : ∑ j, c j = 1) {f : ℂ → ℝ} (h : Up0 ρ f) :
    ContinuousOn (Ext ρ c f) (ball 0 ρ) := by
  have h1 : ContinuousOn (Ext ρ c f) (ball 0 ρ ∩ {y | 0 ≤ y.im}) :=
    (bar_cont h).congr fun y hy => Ext_upper hy.2
  have h2 : ContinuousOn (Ext ρ c f) (ball 0 ρ ∩ {y | y.im ≤ 0}) := by
    refine ContinuousOn.congr (f := fun y => ∑ j, c j * bar ρ f (rr (lam j) y)) ?_
      fun y hy => Ext_lower hc hy.2
    refine continuousOn_finsetSum _ fun j _ => continuousOn_const.mul
      ((bar_cont h).comp (rr (lam j)).continuous.continuousOn fun y hy => ⟨rr_mem j hy.1, ?_⟩)
    have h3 : y.im ≤ 0 := hy.2
    change 0 ≤ (rr (lam j) y).im
    rw [rr_im]; nlinarith [lam_pos j]
  intro y hy
  have e : ball (0 : ℂ) ρ = (ball 0 ρ ∩ {y | 0 ≤ y.im}) ∪ (ball 0 ρ ∩ {y | y.im ≤ 0}) := by
    ext z; simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
    have := le_total 0 z.im; tauto
  have c1 : IsClosed {y : ℂ | 0 ≤ y.im} := isClosed_le continuous_const continuous_im
  have c2 : IsClosed {y : ℂ | y.im ≤ 0} := isClosed_le continuous_im continuous_const
  rw [e]
  refine ContinuousWithinAt.union ?_ ?_
  · by_cases h0 : 0 ≤ y.im
    · exact h1 y ⟨hy, h0⟩
    · exact continuousWithinAt_of_notMem_closure fun h' =>
        h0 (closure_minimal inter_subset_right c1 h')
  · by_cases h0 : y.im ≤ 0
    · exact h2 y ⟨hy, h0⟩
    · exact continuousWithinAt_of_notMem_closure fun h' =>
        h0 (closure_minimal inter_subset_right c2 h')

/-- The derivative of the extension. -/
noncomputable def dExt (ρ : ℝ) (c : Fin 4 → ℝ) (f : ℂ → ℝ) (y : ℂ) : ℂ →L[ℝ] ℝ :=
  Ext ρ c (fun z => fderiv ℝ f z 1) y • reCLM + Ext ρ (dc c) (fun z => fderiv ℝ f z I) y • imCLM

theorem fderiv_split (T : ℂ →L[ℝ] ℝ) : T = T 1 • reCLM + T I • imCLM := by
  ext v
  have h : v = v.re • (1 : ℂ) + v.im • I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [h, map_add, map_smul, map_smul]
  simp only [_root_.add_apply, _root_.smul_apply, reCLM_apply, imCLM_apply, smul_eq_mul]
  ring

theorem Ext_deriv_off {c : Fin 4 → ℝ} (hc : Mom 1 c) {f : ℂ → ℝ} (h : Up ρ 1 f) {y : ℂ}
    (hy : y ∈ ball (0 : ℂ) ρ) (h0 : y.im ≠ 0) : HasFDerivAt (Ext ρ c f) (dExt ρ c f y) y := by
  have hB := isOpen_ball.mem_nhds hy
  have hdf : ∀ z ∈ Bp ρ, HasFDerivAt (bar ρ f) (fderiv ℝ f z) z := fun z hz => by
    refine ((h.2.1.differentiableAt ((isOpen_Bp ρ).mem_nhds hz)).hasFDerivAt).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Bp ρ).mem_nhds hz] with a ha using bar_eq h.1 ha
  rcases lt_or_gt_of_ne h0 with hl | hu
  · have h1 : HasFDerivAt (fun y => ∑ j, c j * bar ρ f (rr (lam j) y))
        (∑ j, c j • (fderiv ℝ f (rr (lam j) y)).comp (rr (lam j))) y :=
      HasFDerivAt.fun_sum fun j _ => ((hdf _ (rr_mem_Bp j hy hl)).comp y (rr (lam j)).hasFDerivAt).const_mul (c j)
    have h2 := h1.congr_of_eventuallyEq (f₁ := Ext ρ c f) (by
      filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds hl] with z hz
      exact Ext_lower hc.sum (le_of_lt hz))
    refine h2.congr_fderiv ?_
    rw [dExt, Ext_lower hc.sum hl.le, Ext_lower hc.dc.sum hl.le]
    ext v
    simp only [FunLike.coe_sum, Finset.sum_apply, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, reCLM_apply, imCLM_apply, smul_eq_mul, Finset.sum_mul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hm := rr_mem_Bp j hy hl
    rw [bar_eq (h.2.2 1) hm, bar_eq (h.2.2 I) hm]
    conv_lhs => rw [fderiv_split (fderiv ℝ f (rr (lam j) y))]
    simp only [_root_.add_apply, _root_.smul_apply, reCLM_apply, imCLM_apply, smul_eq_mul, rr_re, rr_im, dc]
    ring
  · have hm : y ∈ Bp ρ := ⟨hy, hu⟩
    have h2 := (hdf y hm).congr_of_eventuallyEq (f₁ := Ext ρ c f) (by
      filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds hu] with z hz
      exact Ext_upper (le_of_lt hz))
    refine h2.congr_fderiv ?_
    rw [dExt, Ext_upper hu.le, Ext_upper hu.le, bar_eq (h.2.2 1) hm, bar_eq (h.2.2 I) hm]
    exact fderiv_split _

theorem dExt_cont {c : Fin 4 → ℝ} (hc : Mom 1 c) {f : ℂ → ℝ} (h : Up ρ 1 f) :
    ContinuousOn (dExt ρ c f) (ball 0 ρ) :=
  ((Ext_cont hc.sum (h.2.2 1)).smul continuousOn_const).add
    ((Ext_cont hc.dc.sum (h.2.2 I)).smul continuousOn_const)

/-- The extension is differentiable, across the diameter too. -/
theorem Ext_deriv {c : Fin 4 → ℝ} (hc : Mom 1 c) {f : ℂ → ℝ} (h : Up ρ 1 f) {y : ℂ}
    (hy : y ∈ ball (0 : ℂ) ρ) : HasFDerivAt (Ext ρ c f) (dExt ρ c f y) y := by
  by_cases h0 : y.im = 0
  swap
  · exact Ext_deriv_off hc h hy h0
  obtain ⟨r, hr, hrB⟩ := Metric.isOpen_iff.1 isOpen_ball y hy
  have hsub : closedBall y (r / 2) ⊆ ball 0 ρ :=
    (closedBall_subset_ball (by linarith)).trans hrB
  have side : ∀ s : Set ℂ, IsOpen s → Convex ℝ s → s ⊆ ball y (r / 2) → (∀ z ∈ s, z.im ≠ 0) →
      HasFDerivWithinAt (Ext ρ c f) (dExt ρ c f y) (closure s) y := by
    intro s so sc sb si
    have hs : ∀ z ∈ s, z ∈ ball (0 : ℂ) ρ := fun z hz => hsub (ball_subset_closedBall (sb hz))
    refine hasFDerivWithinAt_closure_of_tendsto_fderiv
      (fun z hz => (Ext_deriv_off hc h (hs z hz) (si z hz)).differentiableAt.differentiableWithinAt) sc so
      (fun z hz => ?_) ?_
    · have hz' : z ∈ ball (0 : ℂ) ρ :=
        hsub (closure_minimal (sb.trans ball_subset_closedBall) isClosed_closedBall hz)
      exact ((Ext_cont hc.sum h.1).continuousAt (isOpen_ball.mem_nhds hz')).continuousWithinAt
    · refine (((dExt_cont hc h).continuousAt (isOpen_ball.mem_nhds hy)).tendsto.mono_left
        nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact ((Ext_deriv_off hc h (hs z hz) (si z hz)).fderiv).symm
  have c1 : Convex ℝ {z : ℂ | 0 < z.im} := (convex_Ioi (0 : ℝ)).linear_preimage imCLM.toLinearMap
  have c2 : Convex ℝ {z : ℂ | z.im < 0} := (convex_Iio (0 : ℝ)).linear_preimage imCLM.toLinearMap
  have o1 : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have o2 : IsOpen {z : ℂ | z.im < 0} := isOpen_lt continuous_im continuous_const
  have s1 := side (ball y (r / 2) ∩ {z | 0 < z.im}) (isOpen_ball.inter o1) ((convex_ball _ _).inter c1)
    inter_subset_left fun z hz => (show 0 < z.im from hz.2).ne'
  have s2 := side (ball y (r / 2) ∩ {z | z.im < 0}) (isOpen_ball.inter o2) ((convex_ball _ _).inter c2)
    inter_subset_left fun z hz => (show z.im < 0 from hz.2).ne
  refine (s1.union s2).hasFDerivAt ?_
  filter_upwards [ball_mem_nhds y (half_pos hr)] with z hz
  rcases lt_trichotomy z.im 0 with hz0 | hz0 | hz0
  · exact Or.inr (subset_closure ⟨hz, hz0⟩)
  · refine Or.inl ?_
    have hct : Tendsto (fun t : ℝ => z + t * I) (𝓝[>] 0) (𝓝 z) := by
      have : Continuous fun t : ℝ => z + t * I := by fun_prop
      simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    refine mem_closure_of_tendsto hct ?_
    filter_upwards [hct.eventually (isOpen_ball.mem_nhds hz), self_mem_nhdsWithin] with t h1 h2
    refine ⟨h1, ?_⟩
    have h2' : 0 < t := h2
    simp only [mem_ofPred_eq, add_im, mul_im, ofReal_re, I_im, ofReal_im, I_re]
    linarith
  · exact Or.inl (subset_closure ⟨hz, hz0⟩)

/-- **The extension is `Cⁿ`.** -/
theorem Ext_smooth {n : ℕ} : ∀ {c : Fin 4 → ℝ} {f : ℂ → ℝ}, Mom n c → Up ρ n f →
    ContDiffOn ℝ n (Ext ρ c f) (ball 0 ρ) := by
  induction n with
  | zero => intro c f hc h; exact_mod_cast contDiffOn_zero.2 (Ext_cont hc.sum h)
  | succ n ih =>
    intro c f hc h
    have h1 : Up ρ 1 f := ⟨h.1, h.2.1, fun v => (h.2.2 v).zero⟩
    have hd := fun y (hy : y ∈ ball (0 : ℂ) ρ) => Ext_deriv (hc.mono (by omega)) h1 hy
    push_cast
    refine (contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball).2
      ⟨fun y hy => (hd y hy).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    refine ContDiffOn.congr (f := dExt ρ c f) ?_ fun y hy => (hd y hy).fderiv
    exact ((ih (hc.mono n.le_succ) (h.2.2 1)).smul contDiffOn_const).add
      ((ih hc.dc (h.2.2 I)).smul contDiffOn_const)

/-- **Local extension across a boundary with a `Cⁿ` chart**, `n ≤ 3`: `Φ` maps the half disc into `Ω` and the diameter to
points where the derivatives of `φ` have limits; `Ψ` is its inverse near `x`. -/
theorem exists_extension {n : ℕ} (hn : n ≤ 3) {φ : ℂ → ℝ} {Ω Z : Set ℂ} (hΩ : IsOpen Ω) (hφ : Lims Ω Z n φ)
    {Φ Ψ : ℂ → ℂ} {x : ℂ} (hρ : 0 < ρ) (hΦ : ContDiffOn ℝ n Φ (ball 0 ρ)) (h1 : MapsTo Φ (Bp ρ) Ω)
    (h2 : ∀ y ∈ ball (0 : ℂ) ρ, y.im = 0 → Φ y ∈ Z) (hΨ : ContDiffAt ℝ n Ψ x) (hx : Ψ x = 0)
    (hinv : ∀ᶠ y in 𝓝[Ω] x, 0 < (Ψ y).im ∧ Φ (Ψ y) = y) :
    ∃ g : ℂ → ℝ, ContDiffAt ℝ n g x ∧ ∀ᶠ y in 𝓝[Ω] x, φ y = g y := by
  have hU := up_comp hΩ h1 h2 hφ hΦ
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ
  have hE := (Ext_smooth (mom_three.mono hn) hU).contDiffAt (isOpen_ball.mem_nhds h0)
  refine ⟨fun y => Ext ρ ![-10, 160, -405, 256] (fun y => φ (Φ y)) (Ψ y),
    ContDiffAt.comp (g := Ext ρ ![-10, 160, -405, 256] fun y => φ (Φ y)) x (by rwa [hx]) hΨ, ?_⟩
  have hb : ∀ᶠ y in 𝓝[Ω] x, Ψ y ∈ ball (0 : ℂ) ρ :=
    (hΨ.continuousAt.eventually (by rw [hx]; exact isOpen_ball.mem_nhds h0)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hinv, hb] with y ⟨h3, h4⟩ h5
  rw [Ext_upper h3.le, bar_eq hU.zero ⟨h5, h3⟩, h4]

end CriticalAngle
