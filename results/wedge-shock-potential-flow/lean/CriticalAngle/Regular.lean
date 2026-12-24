import CriticalAngle.Uniform
import CriticalAngle.Extend

/-! # `ϕ` near a boundary point is the restriction of a smooth function

`Admissible.smooth` gives limits of the derivatives from inside `Ω`. With charts for the wedge, the axis and the shock this
gives local extensions: `C³` at the two straight walls, `C²` at the shock, which is only `C²` itself. -/

open Set Filter Topology Complex

namespace CriticalAngle

open WedgeShock hiding dot
open DetachedShock

variable {D : Data} {θ : ℝ} {R : Admissible D θ} {F : Flow} {g : ℝ → ℝ}

theorem S_add_T (hθ : θ ∈ Ioo D.θd (Real.pi / 2)) (y : ℂ) :
    dot (wedgeNormal θ) y + dot (wedgeDir θ) y * Real.tan θ = y.im / Real.cos θ := by
  have hc := cos_pos_of hθ
  rw [dot_nor, dot_dir, Real.tan_eq_sin_div_cos]
  field_simp
  linear_combination y.im * Real.sin_sq_add_cos_sq θ

/-- The boundary points up to which `ϕ` is `C³`, and the points of `Ω`. -/
def good (R : Admissible D θ) : Set ℂ := {x | x ∈ closure R.Ω ∧ x ∉ R.Γsonic ∧ x ≠ R.P₂ ∧ x ≠ 0}

theorem continuousOn_fderiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : ℂ → E} {Ω : Set ℂ}
    (ho : IsOpen Ω) (h : ContDiffOn ℝ 1 w Ω) : ContinuousOn (fderiv ℝ w) Ω :=
  h.continuousOn_fderiv_of_isOpen ho le_rfl

theorem lims (R : Admissible D θ) : Lims R.Ω (good R) 3 R.φ := by
  have ho := R.isOpen
  have h1 : ContDiffOn ℝ 2 (fderiv ℝ R.φ) R.Ω := R.contDiff₃.fderiv_of_isOpen ho (by norm_num)
  have h2 : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ R.φ)) R.Ω := h1.fderiv_of_isOpen ho (by norm_num)
  have h3 := continuousOn_fderiv ho h2
  have hcd : Continuous dotL := by
    change Continuous fun p : ℂ => p.re • reCLM + p.im • imCLM
    fun_prop
  refine ⟨⟨R.contDiff₃.continuousOn, fun z hz => ⟨_, ((R.φ_cont z hz.1).mono subset_closure).tendsto⟩⟩,
    R.contDiff₃.differentiableOn (by norm_num), ⟨h1.continuousOn, fun z hz => ⟨dotL (R.V z), ?_⟩⟩,
    h1.differentiableOn (by norm_num), ⟨h2.continuousOn, fun z hz => (R.smooth z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2).1⟩,
    h2.differentiableOn (by norm_num), h3,
    fun z hz => (R.smooth z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2).2⟩
  refine ((hcd.tendsto _).comp ((R.V_cont z hz.1).mono subset_closure).tendsto).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy using ((R.hasDeriv y hy).fderiv).symm

/-- Equality in `Ω` near `x` extends to the closure. -/
theorem eq_closure {k : ℂ → ℝ} {n : ℕ} {x : ℂ} (hk : ContDiffAt ℝ n k x)
    (h : ∀ᶠ y in 𝓝[R.Ω] x, R.φ y = k y) : ∀ᶠ y in 𝓝[closure R.Ω] x, R.φ y = k y := by
  obtain ⟨U, hU, hUx, hUe⟩ := mem_nhdsWithin.1 h
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hUx),
    mem_nhdsWithin_of_mem_nhds (hk.eventually (by simp))] with y h1 h2 h3
  have : (𝓝[R.Ω] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h1
  refine tendsto_nhds_unique (((R.φ_cont y h1).mono subset_closure).tendsto) (l := 𝓝[R.Ω] y)
    ((h3.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds h2)] with z h4 h5
  exact (hUe ⟨h5, h4⟩).symm

theorem lims_mono {Ω Z : Set ℂ} {φ : ℂ → ℝ} {n m : ℕ} (hnm : n ≤ m) (h : Lims Ω Z m φ) : Lims Ω Z n φ := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact ih h.pred

/-- The extension in a chart `Φ` with inverse `Ψ`. -/
theorem chart_ext {n : ℕ} (hn : n ≤ 3) {x : ℂ} (hx : x ∈ good R) {Φ Ψ : ℂ → ℂ} (hΦ : ContDiffAt ℝ n Φ 0)
    (h0 : Φ 0 = x) (hin : ∀ᶠ y in 𝓝 (0 : ℂ), 0 < y.im → Φ y ∈ R.Ω) (hΨ : ContDiffAt ℝ n Ψ x) (hΨ0 : Ψ x = 0)
    (hinv : ∀ᶠ y in 𝓝[R.Ω] x, 0 < (Ψ y).im ∧ Φ (Ψ y) = y) :
    ∃ k : ℂ → ℝ, ContDiffAt ℝ n k x ∧ ∀ᶠ y in 𝓝[closure R.Ω] x, R.φ y = k y := by
  have hopen : IsOpen {y : ℂ | y ∉ R.Γsonic ∧ y ≠ R.P₂ ∧ y ≠ 0} :=
    R.sonic_closed.isOpen_compl.inter (isOpen_ne.inter isOpen_ne)
  have hev := (hΦ.eventually (by simp)).and (hin.and
    (hΦ.continuousAt.eventually (by rw [h0]; exact hopen.mem_nhds hx.2)))
  obtain ⟨ρ, hρ, H⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hC : ContDiffOn ℝ n Φ (Metric.ball 0 ρ) := fun y hy => (H y hy).1.contDiffWithinAt
  have h1 : MapsTo Φ (Bp ρ) R.Ω := fun y hy => (H y hy.1).2.1 hy.2
  obtain ⟨k, hk, he⟩ := exists_extension hn R.isOpen (lims_mono hn (lims R)) hρ hC h1 (fun y hy hy0 => by
    refine ⟨?_, (H y hy).2.2⟩
    have := ((hC.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hy)).continuousWithinAt
      (s := Bp ρ)).mem_closure_image (mem_closure_Bp hy hy0.ge)
    exact closure_mono (image_subset_iff.2 h1) this) hΨ hΨ0 hinv
  exact ⟨k, hk, eq_closure hk he⟩

theorem pt_self (θ : ℝ) (z : ℂ) : pt θ (dot (wedgeDir θ) z) (dot (wedgeNormal θ) z) = z := by
  rw [dot_dir, dot_nor]
  apply Complex.ext
  · simp only [pt]; linear_combination z.re * Real.sin_sq_add_cos_sq θ
  · simp only [pt]; linear_combination z.im * Real.sin_sq_add_cos_sq θ

theorem contDiff_dot (n : ℕ) (a : ℂ) : ContDiff ℝ n (dot a) := by
  have : dot a = dotL a := by ext1 y; rw [dotL_apply]
  rw [this]; exact (dotL a).contDiff

/-- `(u, v) ↦ u + i v`. -/
theorem contDiffAt_mk {n : ℕ} {u v : ℂ → ℝ} {x : ℂ} (hu : ContDiffAt ℝ n u x) (hv : ContDiffAt ℝ n v x) :
    ContDiffAt ℝ n (fun y => (⟨u y, v y⟩ : ℂ)) x := by
  have h : (fun y => (⟨u y, v y⟩ : ℂ)) = fun y => u y • (1 : ℂ) + v y • I := by
    ext1 y; apply Complex.ext <;> simp
  rw [h]; exact (hu.smul contDiffAt_const).add (hv.smul contDiffAt_const)

theorem contDiffAt_pt {n : ℕ} {u v : ℂ → ℝ} {x : ℂ} (hu : ContDiffAt ℝ n u x) (hv : ContDiffAt ℝ n v x) :
    ContDiffAt ℝ n (fun y => pt θ (u y) (v y)) x :=
  contDiffAt_mk ((hu.mul contDiffAt_const).sub (hv.mul contDiffAt_const))
    ((hu.mul contDiffAt_const).add (hv.mul contDiffAt_const))

theorem contDiff_re (n : ℕ) : ContDiff ℝ n fun y : ℂ => y.re := reCLM.contDiff
theorem contDiff_im (n : ℕ) : ContDiff ℝ n fun y : ℂ => y.im := imCLM.contDiff

/-- At the open wedge side. -/
theorem smooth_wedge (hg : Shape R F g) {x : ℂ} (hx : x ∈ good R) (hS : dot (wedgeNormal θ) x = 0)
    (h0 : 0 < dot (wedgeDir θ) x) (h1 : dot (wedgeDir θ) x < T₁ R) (hθ : θ ∈ Ioo D.θd (Real.pi / 2)) :
    ∃ k : ℂ → ℝ, ContDiffAt ℝ 3 k x ∧ ∀ᶠ y in 𝓝[closure R.Ω] x, R.φ y = k y := by
  set a := dot (wedgeDir θ) x with ha
  have h2 := T₂_neg hθ R
  have hga : 0 < g a := (le_max_left _ _).trans_lt (hg.above a ⟨h2.trans h0, h1⟩)
  have cT : Continuous fun y : ℂ => a + y.re := by fun_prop
  refine chart_ext (n := 3) le_rfl hx (Φ := fun y => pt θ (a + y.re) y.im)
    (Ψ := fun z => ⟨dot (wedgeDir θ) z - a, dot (wedgeNormal θ) z⟩)
    (contDiffAt_pt (contDiffAt_const.add (contDiff_re 3).contDiffAt) (contDiff_im 3).contDiffAt) ?_ ?_
    (contDiffAt_mk ((contDiff_dot 3 _).contDiffAt.sub contDiffAt_const) (contDiff_dot 3 _).contDiffAt) ?_ ?_
  · simp only [zero_re, zero_im, add_zero]
    rw [← hS, ha]; exact pt_self θ x
  · have e1 := (cT.continuousAt (x := (0 : ℂ))).eventually_const_lt (u := 0) (by simpa using h0)
    have e2 := (cT.continuousAt (x := (0 : ℂ))).eventually_lt_const (u := T₁ R) (by simpa using h1)
    have e3 := (continuous_im.continuousAt (x := (0 : ℂ))).eventually_lt
      (hg.smooth.continuous.comp cT).continuousAt (by simpa using hga)
    filter_upwards [e1, e2, e3] with y f1 f2 f3 f4
    rw [hg.Om _ (by rw [dir_pt]; exact ⟨h2.trans f1, f2⟩), dir_pt, nor_pt]
    have : 0 ≤ (a + y.re) * Real.tan θ :=
      mul_nonneg f1.le (Real.tan_nonneg_of_nonneg_of_le_pi_div_two (pos_of_mem hθ).le hθ.2.le)
    exact ⟨max_lt f4 (by linarith), f3⟩
  · simp only [← ha, hS, sub_self]; rfl
  · filter_upwards [self_mem_nhdsWithin] with z hz
    refine ⟨(R.subset_Lam hz).2, ?_⟩
    simp only [add_sub_cancel]
    exact pt_self θ z

/-- At the open axis segment. -/
theorem smooth_axis (hg : Shape R F g) {x : ℂ} (hx : x ∈ good R) (hi : x.im = 0) (h1 : R.P₂.re < x.re)
    (h2 : x.re < 0) (hT : dot (wedgeDir θ) x < T₁ R) (hθ : θ ∈ Ioo D.θd (Real.pi / 2)) :
    ∃ k : ℂ → ℝ, ContDiffAt ℝ 3 k x ∧ ∀ᶠ y in 𝓝[closure R.Ω] x, R.φ y = k y := by
  have hc := cos_pos_of hθ
  have hs := sin_pos_of hθ
  have hTx : dot (wedgeDir θ) x = x.re * Real.cos θ := by rw [dot_dir, hi]; ring
  have hSx : dot (wedgeNormal θ) x = -(x.re * Real.sin θ) := by rw [dot_nor, hi]; ring
  have hT2 : T₂ R < dot (wedgeDir θ) x := by
    rw [hTx, T₂_eq]; exact mul_lt_mul_of_pos_right h1 hc
  have hab : dot (wedgeNormal θ) x < g (dot (wedgeDir θ) x) := by
    have h3 := (le_max_right _ _).trans_lt (hg.above _ ⟨hT2, hT⟩)
    have h4 := S_add_T hθ x
    rw [hi, zero_div] at h4
    linarith
  have hS0 : 0 < dot (wedgeNormal θ) x := by rw [hSx]; nlinarith
  have cT : Continuous fun y : ℂ => dot (wedgeDir θ) (x + y) :=
    (contDiff_dot 0 _).continuous.comp (continuous_const.add continuous_id)
  have cS : Continuous fun y : ℂ => dot (wedgeNormal θ) (x + y) :=
    (contDiff_dot 0 _).continuous.comp (continuous_const.add continuous_id)
  refine chart_ext (n := 3) le_rfl hx (Φ := fun y => x + y) (Ψ := fun z => z - x)
    (contDiffAt_const.add contDiffAt_id) (add_zero x) ?_ (contDiffAt_id.sub contDiffAt_const) (sub_self x) ?_
  · have e1 := (cT.continuousAt (x := (0 : ℂ))).eventually_const_lt (by simpa using hT2)
    have e2 := (cT.continuousAt (x := (0 : ℂ))).eventually_lt_const (by simpa using hT)
    have e3 := (cS.continuousAt (x := (0 : ℂ))).eventually_const_lt (by simpa using hS0)
    have e4 := (cS.continuousAt (x := (0 : ℂ))).eventually_lt
      (hg.smooth.continuous.comp cT).continuousAt (by simpa using hab)
    filter_upwards [e1, e2, e3, e4] with y f1 f2 f3 f4 f5
    refine (hg.Om _ ⟨f1, f2⟩).2 ⟨max_lt f3 ?_, f4⟩
    have h6 := S_add_T hθ (x + y)
    have h7 : 0 < (x + y).im / Real.cos θ := div_pos (by rw [add_im, hi, zero_add]; exact f5) hc
    linarith
  · filter_upwards [self_mem_nhdsWithin] with z hz
    refine ⟨?_, by ring⟩
    rw [sub_im, hi, sub_zero]; exact (R.subset_Lam hz).1

/-- **The shock is a `C²` graph over the wedge too**: clause (i) gives a `C²` graph in some frame, Corollary 8.2.14 a
`C¹` graph over the wedge direction. -/
theorem graph_C2 (hg : Shape R F g) {x : ℂ} (hx : x ∈ R.Γshock) : ContDiffAt ℝ 2 g (dot (wedgeDir θ) x) := by
  obtain ⟨e, r, G, he, hr, hG, H⟩ := R.shock_C2 x hx
  set a := dot (wedgeDir θ) x with ha
  obtain ⟨hT, hS⟩ := (hg.mem x).1 hx
  set α := dot e (wedgeDir θ) with hα
  set β := dot e (wedgeNormal θ) with hβ
  have hsc := Real.sin_sq_add_cos_sq θ
  rw [normSq_apply] at he
  have hαβ : α ^ 2 + β ^ 2 = 1 := by
    simp only [hα, hβ, dot, wedgeDir, wedgeNormal]
    linear_combination (e.re ^ 2 + e.im ^ 2) * hsc + he
  have e1 : ∀ T S, dot e (pt θ T S) = α * T + β * S := fun T S => by
    simp only [hα, hβ, dot, wedgeDir, wedgeNormal, pt]; ring
  have e2 : ∀ T S, dot (-I * e) (pt θ T S) = β * T - α * S := fun T S => by
    simp only [hα, hβ, dot, wedgeDir, wedgeNormal, pt, mul_re, mul_im, neg_re, neg_im, I_re, I_im]; ring
  have hgd : ∀ t, HasDerivAt g (deriv g t) t := fun t => (hg.smooth.differentiable (by norm_num) t).hasDerivAt
  have hGd : ∀ t, HasDerivAt G (deriv G t) t := fun t => (hG.differentiable (by norm_num) t).hasDerivAt
  -- the equation of the shock along the graph
  have hcp : Continuous fun T => pt θ T (g T) := by
    have hgc := hg.smooth.continuous
    have h : (fun T => pt θ T (g T)) = fun T => ((T * Real.cos θ - g T * Real.sin θ : ℝ) : ℂ) +
        ((T * Real.sin θ + g T * Real.cos θ : ℝ) : ℂ) * I := by
      ext1 T; exact (mk_eq_add_mul_I _ _)
    rw [h]; fun_prop
  have hxp : pt θ a (g a) = x := by rw [← hS]; exact pt_self θ x
  have hev : ∀ᶠ T in 𝓝 a, α * T + β * g T = G (β * T - α * g T) := by
    have h0 : Tendsto (fun T => pt θ T (g T)) (𝓝 a) (𝓝 x) := hxp ▸ hcp.tendsto a
    have h1 := h0.eventually (Metric.ball_mem_nhds x hr)
    filter_upwards [h1, Ioo_mem_nhds hT.1 hT.2] with T h2 h3
    have h4 : pt θ T (g T) ∈ R.Γshock := (hg.mem _).2 (by rw [dir_pt, nor_pt]; exact ⟨h3, rfl⟩)
    have h5 := (H _ h2).1 h4
    rwa [e1, e2] at h5
  -- its derivative
  have hder : ∀ᶠ T in 𝓝 a, α + β * deriv g T = deriv G (β * T - α * g T) * (β - α * deriv g T) := by
    filter_upwards [hev.eventually_nhds] with T h1
    have d1 : HasDerivAt (fun T => α * T + β * g T) (α * 1 + β * deriv g T) T :=
      ((hasDerivAt_id T).const_mul α).add ((hgd T).const_mul β)
    have d2 : HasDerivAt (fun T => β * T - α * g T) (β * 1 - α * deriv g T) T :=
      ((hasDerivAt_id T).const_mul β).sub ((hgd T).const_mul α)
    have d3 := (hGd (β * T - α * g T)).comp T d2
    have := (d1.congr_of_eventuallyEq (h1.mono fun _ h => h.symm)).unique d3
    simpa using this
  have hne : ∀ s d : ℝ, α + β * d = s * (β - α * d) → β + α * s ≠ 0 := by
    intro s d h hz
    have h1 : β * s = α := by linear_combination d * hz - h
    have h2 : β * (1 + s ^ 2) = 0 := by linear_combination hz + s * h1
    have h3 : β = 0 := (mul_eq_zero.1 h2).resolve_right (by positivity)
    rw [h3, zero_mul] at h1
    rw [h3, ← h1] at hαβ; norm_num at hαβ
  have hform : deriv g =ᶠ[𝓝 a] fun T =>
      (deriv G (β * T - α * g T) * β - α) / (β + α * deriv G (β * T - α * g T)) := by
    filter_upwards [hder] with T h
    rw [eq_div_iff (hne _ _ h)]; linear_combination h
  have hg1 : ContDiffAt ℝ 1 g a := hg.smooth.contDiffAt
  have hG1 : ContDiff ℝ 1 (deriv G) := ((contDiff_succ_iff_deriv (n := 1)).1 (by
    rw [one_add_one_eq_two]; exact hG)).2.2
  have hs : ContDiffAt ℝ 1 (fun T => deriv G (β * T - α * g T)) a :=
    ContDiffAt.comp (g := deriv G) a hG1.contDiffAt
      ((contDiffAt_const.mul contDiffAt_id).sub (contDiffAt_const.mul hg1))
  have hd1 : ContDiffAt ℝ 1 (deriv g) a := by
    refine ContDiffAt.congr_of_eventuallyEq ?_ hform
    exact ((hs.mul contDiffAt_const).sub contDiffAt_const).div (contDiffAt_const.add (contDiffAt_const.mul hs))
      (hne _ _ hder.self_of_nhds)
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num, contDiffAt_succ_iff_hasFDerivAt (n := 1)]
  exact ⟨fun t => (1 : ℝ →L[ℝ] ℝ).smulRight (deriv g t), ⟨univ, univ_mem, fun t _ => (hgd t).hasFDerivAt⟩,
    contDiffAt_const.smulRight hd1⟩

/-- At the open shock. -/
theorem smooth_shock (hg : Shape R F g) {x : ℂ} (hx : x ∈ good R) (hs : x ∈ R.Γshock) :
    ∃ k : ℂ → ℝ, ContDiffAt ℝ 2 k x ∧ ∀ᶠ y in 𝓝[closure R.Ω] x, R.φ y = k y := by
  have hg2 := graph_C2 hg hs
  obtain ⟨hT, hS⟩ := (hg.mem x).1 hs
  set a := dot (wedgeDir θ) x with ha
  have cT : Continuous fun y : ℂ => a + y.re := by fun_prop
  have hgΦ : ContDiffAt ℝ 2 (fun y : ℂ => g (a + y.re)) 0 :=
    ContDiffAt.comp (g := g) (0 : ℂ) (by simpa using hg2) (contDiffAt_const.add (contDiff_re 2).contDiffAt)
  have hgΨ : ContDiffAt ℝ 2 (fun z : ℂ => g (dot (wedgeDir θ) z)) x :=
    ContDiffAt.comp (g := g) x hg2 (contDiff_dot 2 _).contDiffAt
  have cTx := (contDiff_dot 0 (wedgeDir θ)).continuous
  refine chart_ext (n := 2) (by norm_num) hx (Φ := fun y => pt θ (a + y.re) (g (a + y.re) - y.im))
    (Ψ := fun z => ⟨dot (wedgeDir θ) z - a, g (dot (wedgeDir θ) z) - dot (wedgeNormal θ) z⟩)
    (contDiffAt_pt (contDiffAt_const.add (contDiff_re 2).contDiffAt) (hgΦ.sub (contDiff_im 2).contDiffAt)) ?_ ?_
    (contDiffAt_mk ((contDiff_dot 2 _).contDiffAt.sub contDiffAt_const)
      (hgΨ.sub (contDiff_dot 2 _).contDiffAt)) ?_ ?_
  · simp only [zero_re, zero_im, add_zero, sub_zero]
    rw [← hS]; exact pt_self θ x
  · have e1 := (cT.continuousAt (x := (0 : ℂ))).eventually_const_lt (by simpa using hT.1)
    have e2 := (cT.continuousAt (x := (0 : ℂ))).eventually_lt_const (by simpa using hT.2)
    have cL : Continuous fun y : ℂ => max 0 (-((a + y.re) * Real.tan θ)) := by fun_prop
    have cR : Continuous fun y : ℂ => g (a + y.re) - y.im :=
      (hg.smooth.continuous.comp cT).sub continuous_im
    have e3 := (cL.continuousAt (x := (0 : ℂ))).eventually_lt cR.continuousAt (by simpa using hg.above a hT)
    filter_upwards [e1, e2, e3] with y f1 f2 f3 f4
    rw [hg.Om _ (by rw [dir_pt]; exact ⟨f1, f2⟩), dir_pt, nor_pt]
    exact ⟨f3, by linarith⟩
  · simp only [← ha, hS, sub_self]; rfl
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (cTx.continuousAt.eventually_const_lt hT.1),
      mem_nhdsWithin_of_mem_nhds (cTx.continuousAt.eventually_lt_const hT.2)] with z hz h1 h2
    refine ⟨sub_pos.2 ((hg.Om z ⟨h1, h2⟩).1 hz).2, ?_⟩
    simp only [add_sub_cancel, sub_sub_cancel]
    exact pt_self θ z

/-- **`ϕ` is the restriction of a `C³` function** near every point of the closure of `Ω` with `T < T(P₁)`, away from
`Γsonic`, `P₂`, `P₃` and the shock. -/
theorem smooth_near (hθ : θ ∈ Ioo D.θd (Real.pi / 2)) (hg : Shape R F g) {x : ℂ} (hx : x ∈ closure R.Ω)
    (h1 : x ∉ R.Γsonic) (h2 : x ≠ R.P₂) (h3 : x ≠ 0) (h4 : x ∉ R.Γshock) (hT : dot (wedgeDir θ) x < T₁ R) :
    ∃ k : ℂ → ℝ, ContDiffAt ℝ 3 k x ∧ ∀ᶠ y in 𝓝[closure R.Ω] x, R.φ y = k y := by
  have hgood : x ∈ good R := ⟨hx, h1, h2, h3⟩
  by_cases hO : x ∈ R.Ω
  · exact ⟨R.φ, R.contDiff₃.contDiffAt (R.isOpen.mem_nhds hO), Eventually.of_forall fun _ => rfl⟩
  have hf : x ∈ frontier R.Ω := ⟨hx, by rwa [R.isOpen.interior_eq]⟩
  rw [R.frontier_eq] at hf
  rcases hf with ((hf | hf) | ⟨a, b, ha, hb, hab, rfl⟩) | ⟨a, b, ha, hb, hab, rfl⟩
  · exact absurd hf h4
  · exact absurd hf h1
  · have e : a • (0 : ℂ) + b • (R.T₄ * wedgeDir θ : ℂ) = pt θ (b * R.T₄) 0 := by
      apply Complex.ext <;> simp [pt, wedgeDir, mul_assoc]
    rw [e] at hgood hT h3 ⊢
    refine smooth_wedge hg hgood (nor_pt _ _ _) ?_ hT hθ
    rw [dir_pt]
    refine mul_pos (hb.lt_of_ne fun h => h3 ?_) R.T₄_pos
    rw [← h]; apply Complex.ext <;> simp [pt]
  · have e : a • R.P₂ + b • (0 : ℂ) = ((a * R.P₂.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [R.P₂_im]
    rw [e] at hgood hT h3 h2 ⊢
    have hP := R.P₂_re
    have ha0 : 0 < a := ha.lt_of_ne fun h => h3 (by rw [← h]; simp)
    have ha1 : a < 1 := lt_of_le_of_ne (by linarith) fun h => h2 (by
      apply Complex.ext <;> simp [h, R.P₂_im])
    refine smooth_axis hg hgood (ofReal_im _) ?_ ?_ hT hθ
    · rw [ofReal_re]; nlinarith
    · rw [ofReal_re]; nlinarith

end CriticalAngle
