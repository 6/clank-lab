import WedgeShock.Region
import WedgeShock.Weak

/-! # The geometry of the blow-up (Steps 1 and 2): no PDE

A sequence of flow regions, points `x n` in the closed upper half with `x n → P₃`, and scales
`R n` = distance from `x n` to the complement of the region. The limit domain is the set `Dom` of
points `y` such that `x n + R n y'` lies in the region for all large `n` and all `y'` near `y`.
Along a subsequence the component of `Dom` containing the unit ball is bounded somewhere by a
Lipschitz graph, the limit of the rescaled shocks, or by an open piece of a wedge side. -/

open Set Filter Topology Complex

namespace WedgeShock

/-- Unit vector along the upper wedge side. -/
noncomputable def tauV (θ : ℝ) : ℂ := ⟨Real.cos θ, Real.sin θ⟩
/-- Unit normal of the upper wedge side, into the fluid. -/
noncomputable def nuV (θ : ℝ) : ℂ := ⟨-Real.sin θ, Real.cos θ⟩

theorem isFrame_upper (θ : ℝ) : IsFrame θ (tauV θ) (nuV θ) := Or.inl ⟨rfl, rfl⟩

theorem coordT_eq {θ : ℝ} {x : ℂ} (hx : 0 ≤ x.im) : coordT θ x = dot x (tauV θ) := by
  simp [coordT, dot, tauV, abs_of_nonneg hx]

theorem coordS_eq {θ : ℝ} {x : ℂ} (hx : 0 ≤ x.im) : coordS θ x = dot x (nuV θ) := by
  simp [coordS, dot, nuV, abs_of_nonneg hx]

theorem im_eq (θ : ℝ) (x : ℂ) :
    x.im = dot x (tauV θ) * Real.sin θ + dot x (nuV θ) * Real.cos θ := by
  simp only [dot, tauV, nuV]
  linear_combination (-x.im) * Real.sin_sq_add_cos_sq θ

theorem dot_add_mul (a y w : ℂ) (r : ℝ) : dot (a + r * y) w = dot a w + r * dot y w := by
  simp only [dot, add_re, add_im, re_ofReal_mul, im_ofReal_mul]; ring

theorem abs_dot_le {w : ℂ} (hw : dot w w = 1) (y : ℂ) : |dot y w| ≤ ‖y‖ := by
  apply abs_le_of_sq_le_sq _ (norm_nonneg y)
  rw [Complex.sq_norm, normSq_apply]
  simp only [dot] at hw ⊢
  nlinarith [sq_nonneg (y.re * w.im - y.im * w.re)]

theorem abs_dot_tau (θ : ℝ) (y : ℂ) : |dot y (tauV θ)| ≤ ‖y‖ :=
  abs_dot_le (isFrame_upper θ).facts.1 y

theorem abs_dot_nu (θ : ℝ) (y : ℂ) : |dot y (nuV θ)| ≤ ‖y‖ :=
  abs_dot_le (isFrame_upper θ).facts.2.1 y

theorem dot_frame (θ t s : ℝ) : dot (t * tauV θ + s * nuV θ) (tauV θ) = t ∧
    dot (t * tauV θ + s * nuV θ) (nuV θ) = s := by
  have h := Real.sin_sq_add_cos_sq θ
  constructor <;> simp only [dot, tauV, nuV, add_re, add_im, re_ofReal_mul, im_ofReal_mul]
  · linear_combination t * h
  · linear_combination s * h

theorem frame_decomp (θ : ℝ) (y : ℂ) :
    y = (dot y (tauV θ) : ℝ) * tauV θ + (dot y (nuV θ) : ℝ) * nuV θ := by
  have h := Real.sin_sq_add_cos_sq θ
  apply Complex.ext <;> simp only [dot, tauV, nuV, add_re, add_im, re_ofReal_mul, im_ofReal_mul]
  · linear_combination (-y.re) * h
  · linear_combination (-y.im) * h

theorem norm_sq_frame (θ : ℝ) (y : ℂ) :
    ‖y‖ ^ 2 = dot y (tauV θ) ^ 2 + dot y (nuV θ) ^ 2 := by
  have h := Real.sin_sq_add_cos_sq θ
  rw [Complex.sq_norm, normSq_apply]
  simp only [dot, tauV, nuV]
  linear_combination (-(y.re * y.re + y.im * y.im)) * h

theorem continuous_dot : Continuous fun p : ℂ × ℂ => dot p.1 p.2 := by unfold dot; fun_prop

theorem continuous_tauV : Continuous tauV := by
  have : tauV = fun θ : ℝ => (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I := by
    funext θ; apply Complex.ext <;> simp only [tauV, add_re, add_im, re_ofReal_mul, im_ofReal_mul,
      ofReal_re, ofReal_im, I_re, I_im] <;> ring
  rw [this]; fun_prop

theorem continuous_nuV : Continuous nuV := by
  have : nuV = fun θ : ℝ => (-Real.sin θ : ℝ) + (Real.cos θ : ℂ) * I := by
    funext θ; apply Complex.ext <;> simp only [nuV, add_re, add_im, re_ofReal_mul, im_ofReal_mul,
      ofReal_re, ofReal_im, I_re, I_im] <;> ring
  rw [this]; fun_prop

/-- Distance from `x` to the complement of the flow region. -/
noncomputable def clearance (F : Flow) (x : ℂ) : ℝ := Metric.infDist x (region F)ᶜ

/-- `-T(P₂)`. -/
noncomputable def footT (F : Flow) : ℝ := F.foot * Real.cos F.θ

/-- The data of a blow-up at points of the closed upper half: the flows `F n`, the points `x n`,
and globally Lipschitz functions `g n` that agree with the shock graphs over `[T(P₂), δ)`. -/
structure Zoom (θ δ : ℝ) (K : NNReal) (F : ℕ → Flow) (g : ℕ → ℝ → ℝ) (x : ℕ → ℂ) : Prop where
  θ_pos : 0 < θ
  θ_lt : θ < Real.pi / 2
  δ_pos : 0 < δ
  angle_pos : ∀ n, 0 < (F n).θ
  angle_lt : ∀ n, (F n).θ < Real.pi / 2
  angle : Tendsto (fun n => (F n).θ) atTop (𝓝 θ)
  foot_pos : ∀ n, 0 < (F n).foot
  graph : ∀ n, GraphAt δ (F n)
  lip : ∀ n, LipschitzWith K (g n)
  eq : ∀ n, ∀ T ∈ Ico (-footT (F n)) δ, g n T = (F n).f T
  foot_val : ∀ n, g n (-footT (F n)) = (F n).foot * Real.sin (F n).θ
  mem : ∀ n, x n ∈ region (F n)
  im : ∀ n, 0 ≤ (x n).im
  small : ∀ n, ‖x n‖ < δ / 4
  tendsto : Tendsto x atTop (𝓝 0)

/-- The rescaled point `x n + R n y`. -/
noncomputable def zoomPt (F : ℕ → Flow) (x : ℕ → ℂ) (n : ℕ) (y : ℂ) : ℂ :=
  x n + (clearance (F n) (x n) : ℝ) * y

/-- Rescaled height of `x n` above the wedge line. -/
noncomputable def hS (F : ℕ → Flow) (x : ℕ → ℂ) (n : ℕ) : ℝ :=
  dot (x n) (nuV (F n).θ) / clearance (F n) (x n)

/-- Rescaled position of `x n` along the wedge line. -/
noncomputable def hT (F : ℕ → Flow) (x : ℕ → ℂ) (n : ℕ) : ℝ :=
  dot (x n) (tauV (F n).θ) / clearance (F n) (x n)

/-- Rescaled distance, along the wedge line, from `P₂` to `x n`. -/
noncomputable def hA (F : ℕ → Flow) (x : ℕ → ℂ) (n : ℕ) : ℝ :=
  (dot (x n) (tauV (F n).θ) + footT (F n)) / clearance (F n) (x n)

/-- The rescaled shock graph. -/
noncomputable def hG (F : ℕ → Flow) (g : ℕ → ℝ → ℝ) (x : ℕ → ℂ) (n : ℕ) (t : ℝ) : ℝ :=
  (g n (dot (x n) (tauV (F n).θ) + clearance (F n) (x n) * t) - dot (x n) (nuV (F n).θ)) /
    clearance (F n) (x n)

namespace Zoom

variable {θ δ : ℝ} {K : NNReal} {F : ℕ → Flow} {g : ℕ → ℝ → ℝ} {x : ℕ → ℂ}

theorem comp (h : Zoom θ δ K F g x) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Zoom θ δ K (F ∘ k) (g ∘ k) (x ∘ k) where
  θ_pos := h.θ_pos
  θ_lt := h.θ_lt
  δ_pos := h.δ_pos
  angle_pos _ := h.angle_pos _
  angle_lt _ := h.angle_lt _
  angle := h.angle.comp hk
  foot_pos _ := h.foot_pos _
  graph _ := h.graph _
  lip _ := h.lip _
  eq _ := h.eq _
  foot_val _ := h.foot_val _
  mem _ := h.mem _
  im _ := h.im _
  small _ := h.small _
  tendsto := h.tendsto.comp hk

theorem cos_pos (h : Zoom θ δ K F g x) (n : ℕ) : 0 < Real.cos (F n).θ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [h.angle_pos n, Real.pi_pos], h.angle_lt n⟩

theorem sin_pos (h : Zoom θ δ K F g x) (n : ℕ) : 0 < Real.sin (F n).θ :=
  Real.sin_pos_of_pos_of_lt_pi (h.angle_pos n) (by linarith [h.angle_lt n, Real.pi_pos])

theorem footT_pos (h : Zoom θ δ K F g x) (n : ℕ) : 0 < footT (F n) :=
  mul_pos (h.foot_pos n) (h.cos_pos n)

/-- Membership in the region in terms of the extended graph. -/
theorem mem_region (h : Zoom θ δ K F g x) (n : ℕ) {z : ℂ} (hz : coordT (F n).θ z < δ) :
    z ∈ region (F n) ↔ 0 < coordS (F n).θ z ∧ -footT (F n) < coordT (F n).θ z ∧
      coordS (F n).θ z < g n (coordT (F n).θ z) := by
  constructor
  · rintro ⟨a, b, c⟩
    exact ⟨a, b, by rwa [h.eq n _ ⟨le_of_lt b, hz⟩]⟩
  · rintro ⟨a, b, c⟩
    exact ⟨a, b, by rwa [h.eq n _ ⟨le_of_lt b, hz⟩] at c⟩

theorem abs_coordT_le (θ : ℝ) (z : ℂ) : |coordT θ z| ≤ ‖z‖ := by
  have h := abs_dot_tau θ ⟨z.re, |z.im|⟩
  have e : ‖(⟨z.re, |z.im|⟩ : ℂ)‖ = ‖z‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      normSq_apply, normSq_apply]
    simp
  rw [e] at h
  simpa [coordT, dot, tauV] using h

theorem region_mem_nhds (h : Zoom θ δ K F g x) (n : ℕ) {z : ℂ} (hz : z ∈ region (F n))
    (hzδ : ‖z‖ < δ) : region (F n) ∈ 𝓝 z := by
  have hzT : coordT (F n).θ z < δ := (le_abs_self _).trans_lt ((abs_coordT_le _ z).trans_lt hzδ)
  have cT : Continuous (coordT (F n).θ) := by unfold coordT; fun_prop
  have cS : Continuous (coordS (F n).θ) := by unfold coordS; fun_prop
  obtain ⟨a, b, c⟩ := (h.mem_region n hzT).1 hz
  filter_upwards [cT.continuousAt.eventually (gt_mem_nhds hzT),
    cS.continuousAt.eventually (lt_mem_nhds a), cT.continuousAt.eventually (lt_mem_nhds b),
    (cS.continuousAt).eventually_lt (((h.lip n).continuous.comp cT).continuousAt) c]
    with w h1 h2 h3 h4
  exact (h.mem_region n h1).2 ⟨h2, h3, h4⟩

theorem zero_notMem (F : Flow) : (0 : ℂ) ∈ (region F)ᶜ := fun h => by
  have := h.1; simp [coordS] at this

theorem clearance_pos (h : Zoom θ δ K F g x) (n : ℕ) : 0 < clearance (F n) (x n) := by
  rw [clearance]
  refine lt_of_le_of_ne Metric.infDist_nonneg fun h0 => ?_
  have h1 := (Metric.mem_closure_iff_infDist_zero ⟨0, zero_notMem (F n)⟩).2 h0.symm
  rw [closure_compl] at h1
  exact h1 (mem_interior_iff_mem_nhds.2
    (h.region_mem_nhds n (h.mem n) ((h.small n).trans (by linarith [h.δ_pos]))))

theorem clearance_le (F : Flow) (z : ℂ) : clearance F z ≤ ‖z‖ := by
  have := Metric.infDist_le_dist_of_mem (x := z) (zero_notMem F)
  rwa [dist_zero_right] at this

theorem mem_of_dist_lt {F : Flow} {z w : ℂ} (h : dist z w < clearance F z) : w ∈ region F := by
  by_contra hw
  exact absurd (Metric.infDist_le_dist_of_mem (x := z) (show w ∈ (region F)ᶜ from hw)) (not_le.2 h)

theorem clearance_tendsto (h : Zoom θ δ K F g x) :
    Tendsto (fun n => clearance (F n) (x n)) atTop (𝓝 0) :=
  squeeze_zero (fun n => (h.clearance_pos n).le) (fun n => clearance_le _ _)
    (by simpa using h.tendsto.norm)

theorem dot_zoomPt (F : ℕ → Flow) (x : ℕ → ℂ) (n : ℕ) (y w : ℂ) :
    dot (zoomPt F x n y) w = dot (x n) w + clearance (F n) (x n) * dot y w := dot_add_mul _ _ _ _

theorem mem_zoom_of_norm_lt (h : Zoom θ δ K F g x) (n : ℕ) {y : ℂ} (hy : ‖y‖ < 1) :
    zoomPt F x n y ∈ region (F n) := by
  apply mem_of_dist_lt (z := x n)
  rw [zoomPt, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (h.clearance_pos n)]
  exact mul_lt_of_lt_one_right (h.clearance_pos n) hy

theorem coord_zoomS (h : Zoom θ δ K F g x) (n : ℕ) (y : ℂ) : dot (zoomPt F x n y) (nuV (F n).θ) =
    clearance (F n) (x n) * (hS F x n + dot y (nuV (F n).θ)) := by
  have := (h.clearance_pos n).ne'
  rw [dot_zoomPt, hS]; field_simp

theorem coord_zoomT (h : Zoom θ δ K F g x) (n : ℕ) (y : ℂ) : dot (zoomPt F x n y) (tauV (F n).θ) =
    clearance (F n) (x n) * (hT F x n + dot y (tauV (F n).θ)) := by
  have := (h.clearance_pos n).ne'
  rw [dot_zoomPt, hT]; field_simp

theorem coord_zoomA (h : Zoom θ δ K F g x) (n : ℕ) (y : ℂ) :
    dot (zoomPt F x n y) (tauV (F n).θ) + footT (F n) =
    clearance (F n) (x n) * (hA F x n + dot y (tauV (F n).θ)) := by
  have := (h.clearance_pos n).ne'
  rw [dot_zoomPt, hA]; field_simp; ring

theorem coord_zoomG (h : Zoom θ δ K F g x) (n : ℕ) (y : ℂ) :
    g n (dot (zoomPt F x n y) (tauV (F n).θ)) - dot (zoomPt F x n y) (nuV (F n).θ) =
    clearance (F n) (x n) * (hG F g x n (dot y (tauV (F n).θ)) - dot y (nuV (F n).θ)) := by
  have := (h.clearance_pos n).ne'
  rw [dot_zoomPt, dot_zoomPt, hG]; field_simp; ring

/-- A rescaled point of the upper half lies in the flow region when it is above the wedge line,
to the right of `P₂` and below the graph. -/
theorem zoom_mem (h : Zoom θ δ K F g x) (n : ℕ) {y : ℂ} (hδ : ‖zoomPt F x n y‖ < δ)
    (him : 0 ≤ (zoomPt F x n y).im) (h1 : 0 < hS F x n + dot y (nuV (F n).θ))
    (h2 : 0 < hA F x n + dot y (tauV (F n).θ))
    (h3 : dot y (nuV (F n).θ) < hG F g x n (dot y (tauV (F n).θ))) :
    zoomPt F x n y ∈ region (F n) := by
  have hR := h.clearance_pos n
  have hT : coordT (F n).θ (zoomPt F x n y) < δ :=
    (le_abs_self _).trans_lt ((abs_coordT_le _ _).trans_lt hδ)
  rw [h.mem_region n hT, coordS_eq him, coordT_eq him]
  have a := h.coord_zoomS n y
  have b := h.coord_zoomA n y
  have c := h.coord_zoomG n y
  have a' := mul_pos hR h1
  have b' := mul_pos hR h2
  have c' := mul_pos hR (sub_pos.2 h3)
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Above the graph, a rescaled point is outside the flow region. -/
theorem zoom_notMem (h : Zoom θ δ K F g x) (n : ℕ) {y : ℂ} (hδ : ‖zoomPt F x n y‖ < δ)
    (him : 0 ≤ (zoomPt F x n y).im)
    (h3 : hG F g x n (dot y (tauV (F n).θ)) < dot y (nuV (F n).θ)) :
    zoomPt F x n y ∉ region (F n) := by
  have hT : coordT (F n).θ (zoomPt F x n y) < δ :=
    (le_abs_self _).trans_lt ((abs_coordT_le _ _).trans_lt hδ)
  rw [h.mem_region n hT, coordS_eq him, coordT_eq him]
  rintro ⟨-, -, hc⟩
  have c := h.coord_zoomG n y
  have := mul_neg_of_pos_of_neg (h.clearance_pos n) (sub_neg.2 h3)
  linarith

theorem lip_hG (h : Zoom θ δ K F g x) (n : ℕ) : LipschitzWith K (hG F g x n) := by
  have hR := h.clearance_pos n
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  have h1 := (h.lip n).dist_le_mul (dot (x n) (tauV (F n).θ) + clearance (F n) (x n) * s)
    (dot (x n) (tauV (F n).θ) + clearance (F n) (x n) * t)
  rw [Real.dist_eq, Real.dist_eq, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos hR] at h1
  rw [Real.dist_eq, Real.dist_eq, hG, hG, ← sub_div, sub_sub_sub_cancel_right, abs_div,
    abs_of_pos hR, div_le_iff₀ hR]
  linarith

theorem hS_pos (h : Zoom θ δ K F g x) (n : ℕ) : 0 < hS F x n := by
  have := (h.mem n).1
  rw [coordS_eq (h.im n)] at this
  exact div_pos this (h.clearance_pos n)

theorem xT_lt (h : Zoom θ δ K F g x) (n : ℕ) : |dot (x n) (tauV (F n).θ)| < δ / 4 :=
  (abs_dot_tau _ _).trans_lt (h.small n)

/-- The shock is at distance at least `1` above the centre. -/
theorem one_le_hG (h : Zoom θ δ K F g x) (n : ℕ) : 1 ≤ hG F g x n 0 := by
  have hR := h.clearance_pos n
  have hx := (h.mem_region n (z := x n) (by
    rw [coordT_eq (h.im n)]; linarith [(abs_lt.1 (h.xT_lt n)).2, h.δ_pos])).1 (h.mem n)
  rw [coordS_eq (h.im n), coordT_eq (h.im n)] at hx
  obtain ⟨h1, h2, h3⟩ := hx
  set d := g n (dot (x n) (tauV (F n).θ)) - dot (x n) (nuV (F n).θ) with hd
  have hdpos : 0 < d := by linarith
  have e : hG F g x n 0 = d / clearance (F n) (x n) := by rw [hG, mul_zero, add_zero]
  rw [e, one_le_div hR]
  by_contra hcon
  push Not at hcon
  have hz : x n + (d : ℝ) * nuV (F n).θ ∈ region (F n) := by
    apply mem_of_dist_lt (z := x n)
    have hν : ‖nuV (F n).θ‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_frame (F n).θ]
      have := (isFrame_upper (F n).θ).facts
      rw [this.2.1, this.2.2.2.1]; norm_num
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, hν, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hdpos]
    exact hcon
  have him : 0 ≤ (x n + (d : ℝ) * nuV (F n).θ).im := by
    simp only [add_im, im_ofReal_mul, nuV]
    exact add_nonneg (h.im n) (mul_nonneg hdpos.le (h.cos_pos n).le)
  have f := (isFrame_upper (F n).θ).facts
  have eT : dot (x n + (d : ℝ) * nuV (F n).θ) (tauV (F n).θ) = dot (x n) (tauV (F n).θ) := by
    rw [dot_add_mul, f.2.2.2.1, mul_zero, add_zero]
  have eS : dot (x n + (d : ℝ) * nuV (F n).θ) (nuV (F n).θ) = dot (x n) (nuV (F n).θ) + d := by
    rw [dot_add_mul, f.2.1, mul_one]
  have := ((h.mem_region n (by
    rw [coordT_eq him, eT]; linarith [(abs_lt.1 (h.xT_lt n)).2, h.δ_pos])).1 hz).2.2
  rw [coordS_eq him, coordT_eq him, eT, eS] at this
  linarith

theorem hA_pos (h : Zoom θ δ K F g x) (n : ℕ) : 0 < hA F x n := by
  have := (h.mem n).2.1
  rw [coordT_eq (h.im n)] at this
  exact div_pos (by unfold footT; linarith) (h.clearance_pos n)

/-- `P₂` stays away: its rescaled distance controls the rescaled height of the shock. -/
theorem hG_le_hA (h : Zoom θ δ K F g x) (n : ℕ) :
    hG F g x n 0 ≤ (K + Real.tan (F n).θ) * hA F x n := by
  have hR := h.clearance_pos n
  have hc := h.cos_pos n
  have h1 := (le_abs_self _).trans ((h.lip n).dist_le_mul (dot (x n) (tauV (F n).θ))
    (-footT (F n)))
  have hA' := (h.mem n).2.1
  rw [coordT_eq (h.im n)] at hA'
  rw [Real.dist_eq, h.foot_val n, sub_neg_eq_add, abs_of_pos (by unfold footT; linarith)] at h1
  -- the centre is above the axis
  have h2 : -(dot (x n) (tauV (F n).θ) * Real.tan (F n).θ) ≤ dot (x n) (nuV (F n).θ) := by
    have him := h.im n
    rw [im_eq (F n).θ (x n)] at him
    rw [Real.tan_eq_sin_div_cos, ← mul_div_assoc, ← neg_div, div_le_iff₀ hc]
    linarith
  have h3 : (F n).foot * Real.sin (F n).θ = footT (F n) * Real.tan (F n).θ := by
    rw [footT, Real.tan_eq_sin_div_cos]; field_simp
  rw [hG, hA, mul_zero, add_zero, ← mul_div_assoc]
  gcongr
  rw [h3] at h1
  nlinarith

/-- When the shock and `P₂` are far away in the rescaled picture, the wedge is at distance `1`. -/
theorem wedge_near (h : Zoom θ δ K F g x) (n : ℕ) (h1 : 2 * (K + 1) ≤ hG F g x n 0)
    (h2 : 2 ≤ hA F x n) : hS F x n ≤ 1 ∧ -1 ≤ hT F x n := by
  have hR := h.clearance_pos n
  have hRx := clearance_le (F n) (x n)
  set R := clearance (F n) (x n) with hRdef
  have key : ∀ r, R < r → r < 2 * R → dot (x n) (nuV (F n).θ) ≤ r ∧
      -r ≤ dot (x n) (tauV (F n).θ) := by
    intro r hr hr2
    obtain ⟨z, hz, hzr⟩ := (Metric.infDist_lt_iff ⟨0, zero_notMem (F n)⟩).1 hr
    set z' : ℂ := ⟨z.re, |z.im|⟩ with hz'
    have him : 0 ≤ z'.im := abs_nonneg _
    have hfold : ‖z' - x n‖ ≤ ‖z - x n‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        normSq_apply, normSq_apply]
      simp only [hz', sub_re, sub_im]
      nlinarith [abs_mul_abs_self z.im, le_abs_self z.im, h.im n,
        mul_nonneg (h.im n) (sub_nonneg.2 (le_abs_self z.im))]
    have hd : ‖z' - x n‖ < r := by
      refine hfold.trans_lt ?_
      rwa [dist_comm, dist_eq_norm] at hzr
    have eT : coordT (F n).θ z = dot z' (tauV (F n).θ) := by simp [coordT, dot, tauV, hz']
    have eS : coordS (F n).θ z = dot z' (nuV (F n).θ) := by simp [coordS, dot, nuV, hz']
    have hsub : ∀ w, dot (z' - x n) w = dot z' w - dot (x n) w := fun w => by
      simp only [dot, sub_re, sub_im]; ring
    have bT := abs_le.1 ((abs_dot_tau (F n).θ (z' - x n)).trans hd.le)
    have bS := abs_le.1 ((abs_dot_nu (F n).θ (z' - x n)).trans hd.le)
    rw [hsub] at bT bS
    have hxT := abs_lt.1 (h.xT_lt n)
    have hxs := h.small n
    have hTδ : coordT (F n).θ z < δ := by rw [eT]; linarith
    have hz2 : ¬ (0 < coordS (F n).θ z ∧ -footT (F n) < coordT (F n).θ z ∧
      coordS (F n).θ z < g n (coordT (F n).θ z)) := fun hh => hz ((h.mem_region n hTδ).2 hh)
    have hSle : dot z' (nuV (F n).θ) ≤ 0 := by
      by_contra hpos
      push Not at hpos
      apply hz2
      rw [eS, eT]
      refine ⟨hpos, ?_, ?_⟩
      · rw [hA, le_div_iff₀ hR] at h2
        linarith
      · rw [hG, mul_zero, add_zero, le_div_iff₀ hR] at h1
        have hl := (h.lip n).dist_le_mul (dot (x n) (tauV (F n).θ)) (dot z' (tauV (F n).θ))
        rw [Real.dist_eq, Real.dist_eq] at hl
        have h3 := (le_abs_self _).trans hl
        have h4 : |dot (x n) (tauV (F n).θ) - dot z' (tauV (F n).θ)| ≤ r :=
          abs_le.2 ⟨by linarith, by linarith⟩
        have h5 : (K : ℝ) * |dot (x n) (tauV (F n).θ) - dot z' (tauV (F n).θ)| ≤ K * r := by gcongr
        have h6 : (K + 1 : ℝ) * r ≤ (K + 1) * (2 * R) := by gcongr
        nlinarith
    have hTge : 0 ≤ dot z' (tauV (F n).θ) := by
      rw [im_eq (F n).θ z'] at him
      by_contra hneg
      push Not at hneg
      nlinarith [mul_neg_of_neg_of_pos hneg (h.sin_pos n), mul_nonneg (neg_nonneg.2 hSle)
        (h.cos_pos n).le]
    exact ⟨by linarith, by linarith⟩
  have key2 : dot (x n) (nuV (F n).θ) ≤ R ∧ -dot (x n) (tauV (F n).θ) ≤ R := by
    constructor <;> refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
    · rcases lt_or_ge r (2 * R) with h' | h'
      · exact (key r hr h').1
      · exact (key (3 / 2 * R) (by linarith) (by linarith)).1.trans (by linarith)
    · rcases lt_or_ge r (2 * R) with h' | h'
      · linarith [(key r hr h').2]
      · linarith [(key (3 / 2 * R) (by linarith) (by linarith)).2]
  rw [hS, hT, div_le_iff₀ hR, le_div_iff₀ hR]
  exact ⟨by linarith [key2.1], by linarith [key2.2]⟩

/-! ### The limit domain -/

/-- Points near which the rescaled regions contain a fixed ball for all large `n`. -/
def Dom (F : ℕ → Flow) (x : ℕ → ℂ) : Set ℂ :=
  {y | ∀ᶠ z : ℕ × ℂ in atTop ×ˢ 𝓝 y, zoomPt F x z.1 z.2 ∈ region (F z.1)}

theorem isOpen_Dom (F : ℕ → Flow) (x : ℕ → ℂ) : IsOpen (Dom F x) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.1 hy
  filter_upwards [eventually_eventually_nhds.2 hb] with y' hy'
  exact eventually_prod_iff.2 ⟨pa, ha, pb, hy', hab⟩

theorem Dom_eventually {y : ℂ} (hy : y ∈ Dom F x) :
    ∀ᶠ n in atTop, zoomPt F x n y ∈ region (F n) := by
  obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.1 hy
  exact ha.mono fun n hn => hab hn hb.self_of_nhds

/-- A uniform ball around each point of the limit domain. -/
theorem Dom_ball {y : ℂ} (hy : y ∈ Dom F x) : ∃ r > 0, ∀ᶠ n in atTop,
    ∀ w ∈ Metric.ball y r, zoomPt F x n w ∈ region (F n) := by
  obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.1 hy
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hb
  exact ⟨r, hr, ha.mono fun n hn w hw => hab hn (hball w hw)⟩

theorem ball_subset_Dom (h : Zoom θ δ K F g x) : Metric.ball (0 : ℂ) 1 ⊆ Dom F x := by
  intro y hy
  have h1 : ∀ᶠ w in 𝓝 y, ‖w‖ < 1 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with w hw using by simpa using hw
  exact eventually_prod_iff.2 ⟨fun _ => True, Eventually.of_forall fun _ => trivial, _, h1,
    fun {n} _ {w} hw => h.mem_zoom_of_norm_lt n hw⟩

/-- The limit domain of the blow-up: the component that contains the unit ball. -/
def Comp (F : ℕ → Flow) (x : ℕ → ℂ) : Set ℂ := connectedComponentIn (Dom F x) 0

theorem zero_mem_Dom (h : Zoom θ δ K F g x) : (0 : ℂ) ∈ Dom F x :=
  h.ball_subset_Dom (Metric.mem_ball_self one_pos)

theorem Comp_subset (F : ℕ → Flow) (x : ℕ → ℂ) : Comp F x ⊆ Dom F x :=
  connectedComponentIn_subset _ _

theorem isOpen_Comp (F : ℕ → Flow) (x : ℕ → ℂ) : IsOpen (Comp F x) :=
  (isOpen_Dom F x).connectedComponentIn

theorem zero_mem_Comp (h : Zoom θ δ K F g x) : (0 : ℂ) ∈ Comp F x :=
  mem_connectedComponentIn h.zero_mem_Dom

theorem isConnected_Comp (h : Zoom θ δ K F g x) : IsConnected (Comp F x) :=
  ⟨⟨0, h.zero_mem_Comp⟩, isPreconnected_connectedComponentIn⟩

theorem ball_subset_Comp (h : Zoom θ δ K F g x) : Metric.ball (0 : ℂ) 1 ⊆ Comp F x :=
  (convex_ball (0 : ℂ) 1).isPreconnected.subset_connectedComponentIn
    (Metric.mem_ball_self one_pos) h.ball_subset_Dom

theorem subset_Comp {P : Set ℂ} (hP : IsPreconnected P) (hPD : P ⊆ Dom F x) {y : ℂ} (hyP : y ∈ P)
    (hy : y ∈ Comp F x) : P ⊆ Comp F x := by
  rw [Comp, connectedComponentIn_eq hy]
  exact hP.subset_connectedComponentIn hyP hPD

/-! ### Convergence of the coordinates -/

theorem tendsto_zoomPt (h : Zoom θ δ K F g x) (y : ℂ) :
    Tendsto (fun z : ℕ × ℂ => zoomPt F x z.1 z.2) (atTop ×ˢ 𝓝 y) (𝓝 0) := by
  have h1 : Tendsto (fun z : ℕ × ℂ => ((clearance (F z.1) (x z.1) : ℝ) : ℂ)) (atTop ×ˢ 𝓝 y)
      (𝓝 ((0 : ℝ) : ℂ)) :=
    (continuous_ofReal.tendsto 0).comp (h.clearance_tendsto.comp tendsto_fst)
  have := (h.tendsto.comp (tendsto_fst (g := 𝓝 y))).add (h1.mul (tendsto_snd (f := atTop)))
  simpa [zoomPt, Function.comp_def] using this

theorem zoom_small (h : Zoom θ δ K F g x) (y : ℂ) :
    ∀ᶠ z : ℕ × ℂ in atTop ×ˢ 𝓝 y, ‖zoomPt F x z.1 z.2‖ < δ := by
  filter_upwards [(h.tendsto_zoomPt y).eventually (Metric.ball_mem_nhds 0 h.δ_pos)] with z hz
  simpa using hz

theorem tendsto_dotT (h : Zoom θ δ K F g x) (y : ℂ) :
    Tendsto (fun z : ℕ × ℂ => dot z.2 (tauV (F z.1).θ)) (atTop ×ˢ 𝓝 y) (𝓝 (dot y (tauV θ))) :=
  (continuous_dot.tendsto (y, tauV θ)).comp
    (tendsto_snd.prodMk_nhds (((continuous_tauV.tendsto θ).comp h.angle).comp tendsto_fst))

theorem tendsto_dotS (h : Zoom θ δ K F g x) (y : ℂ) :
    Tendsto (fun z : ℕ × ℂ => dot z.2 (nuV (F z.1).θ)) (atTop ×ˢ 𝓝 y) (𝓝 (dot y (nuV θ))) :=
  (continuous_dot.tendsto (y, nuV θ)).comp
    (tendsto_snd.prodMk_nhds (((continuous_nuV.tendsto θ).comp h.angle).comp tendsto_fst))

/-- Restriction of a joint eventual statement to a fixed point. -/
theorem at_point {p : ℕ × ℂ → Prop} {y : ℂ} (h : ∀ᶠ z in atTop ×ˢ 𝓝 y, p z) :
    ∀ᶠ n in atTop, p (n, y) := by
  obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.1 h
  exact ha.mono fun n hn => hab hn hb.self_of_nhds

theorem im_zoom (h : Zoom θ δ K F g x) (n : ℕ) (y : ℂ) : (zoomPt F x n y).im =
    clearance (F n) (x n) * ((hT F x n + dot y (tauV (F n).θ)) * Real.sin (F n).θ +
      (hS F x n + dot y (nuV (F n).θ)) * Real.cos (F n).θ) := by
  rw [im_eq (F n).θ, h.coord_zoomS, h.coord_zoomT]; ring

theorem im_zoom_nonneg_of_im (h : Zoom θ δ K F g x) (n : ℕ) {y : ℂ} (hy : 0 ≤ y.im) :
    0 ≤ (zoomPt F x n y).im := by
  simp only [zoomPt, add_im, im_ofReal_mul]
  exact add_nonneg (h.im n) (mul_nonneg (h.clearance_pos n).le hy)

theorem pos_of_angle (h : Zoom θ δ K F g x) : 0 < Real.sin θ ∧ 0 < Real.cos θ :=
  ⟨Real.sin_pos_of_pos_of_lt_pi h.θ_pos (by linarith [h.θ_lt, Real.pi_pos]),
    Real.cos_pos_of_mem_Ioo ⟨by linarith [h.θ_pos, Real.pi_pos], h.θ_lt⟩⟩

/-- `HasShock F g x H`: the rescaled shocks converge to the graph of `H`, and a piece of it
bounds the component of the unit ball. -/
structure HasShock (θ : ℝ) (F : ℕ → Flow) (x : ℕ → ℂ) (H : ℝ → ℝ) (O : Set ℂ) : Prop where
  cont : Continuous H
  isOpen : IsOpen O
  mem : ((0 : ℝ) * tauV θ + H 0 * nuV θ : ℂ) ∈ O
  below : ∀ y ∈ O, dot y (nuV θ) < H (dot y (tauV θ)) → y ∈ Comp F x
  above : ∀ y ∈ O, H (dot y (tauV θ)) < dot y (nuV θ) →
    ∀ᶠ n in atTop, zoomPt F x n y ∉ region (F n) ∧ 0 < coordS (F n).θ (zoomPt F x n y)
  on : ∀ y ∈ O, dot y (nuV θ) = H (dot y (tauV θ)) → ∃ w : ℕ → ℂ, Tendsto w atTop (𝓝 y) ∧
    ∀ᶠ n in atTop, 0 < (zoomPt F x n (w n)).im ∧ 0 < coordS (F n).θ (zoomPt F x n (w n)) ∧
      -footT (F n) < coordT (F n).θ (zoomPt F x n (w n)) ∧
      coordS (F n).θ (zoomPt F x n (w n)) = (F n).f (coordT (F n).θ (zoomPt F x n (w n)))

/-- An open piece of the upper wedge side bounds the component of the unit ball. -/
structure HasWedge (θ : ℝ) (F : ℕ → Flow) (x : ℕ → ℂ) (p : ℂ) (O : Set ℂ) : Prop where
  isOpen : IsOpen O
  mem : p ∈ O
  above : ∀ y ∈ O, 0 < dot (y - p) (nuV θ) → y ∈ Comp F x
  below : ∀ y ∈ O, dot (y - p) (nuV θ) < 0 →
    ∀ᶠ n in atTop, coordS (F n).θ (zoomPt F x n y) < 0

end Zoom

end WedgeShock
