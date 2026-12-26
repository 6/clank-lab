import Scottish110.Slab
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The scalar functions of the singular plug, and its planar system
`u' = -2 u z g'(u² + z²)`, `z' = g(u² + z²) + 2 u² g'(u² + z²)`. -/

set_option linter.unusedSimpArgs false

open scoped ContDiff
open Real Set Filter Topology

namespace Scottish110

/-- `ζ` near `0` and `1` from `1` on. -/
noncomputable def gg (x : ℝ) : ℝ := x + smoothTransition (2 * x - 1) * (1 - x)

lemma st_smooth : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff

lemma gg_smooth : ContDiff ℝ ∞ gg := by
  unfold gg
  have := st_smooth
  exact contDiff_id.add ((this.comp (by fun_prop)).mul (by fun_prop))

lemma dgg_smooth : ContDiff ℝ ∞ (deriv gg) := (contDiff_infty_iff_deriv.1 gg_smooth).2

lemma gg_lo {x : ℝ} (h : x ≤ 1 / 2) : gg x = x := by
  rw [gg, smoothTransition.zero_of_nonpos (by linarith)]; ring

lemma gg_hi {x : ℝ} (h : 1 ≤ x) : gg x = 1 := by
  rw [gg, smoothTransition.one_of_one_le (by linarith)]; ring

lemma gg_le_one (x : ℝ) : gg x ≤ 1 := by
  rcases le_total 1 x with h | h
  · exact (gg_hi h).le
  · have := smoothTransition.le_one (2 * x - 1)
    unfold gg; nlinarith

lemma gg_mono : Monotone gg := by
  intro x y h
  rcases le_total 1 y with h1 | h1
  · rw [gg_hi h1]; exact gg_le_one x
  · have a := smoothTransition.monotone (show 2 * x - 1 ≤ 2 * y - 1 by linarith)
    have b := smoothTransition.le_one (2 * y - 1)
    unfold gg; nlinarith

lemma gg_pos {x : ℝ} (h : 0 < x) : 0 < gg x := by
  have := smoothTransition.nonneg (2 * x - 1)
  rcases le_total 1 x with h1 | h1
  · rw [gg_hi h1]; exact one_pos
  · unfold gg; nlinarith

lemma dgg_nonneg (x : ℝ) : 0 ≤ deriv gg x := gg_mono.deriv_nonneg

lemma dgg_hi {x : ℝ} (h : 1 ≤ x) : deriv gg x = 0 :=
  IsLocalMax.deriv_eq_zero (Eventually.of_forall fun y => by rw [gg_hi h]; exact gg_le_one y)

lemma dgg_lo {x : ℝ} (h : x < 1 / 2) : deriv gg x = 1 := by
  have : gg =ᶠ[𝓝 x] id := by
    filter_upwards [gt_mem_nhds h] with y hy using gg_lo hy.le
  rw [this.deriv_eq]; simp

/-- The identity near `[-1, 1]`, constant beyond `±2`. -/
noncomputable def mm (z : ℝ) : ℝ :=
  z + (2 - z) * smoothTransition (z - 1) - (2 + z) * smoothTransition (-z - 1)

lemma mm_smooth : ContDiff ℝ ∞ mm := by
  unfold mm
  have := st_smooth
  exact (contDiff_id.add ((by fun_prop : ContDiff ℝ ∞ fun z : ℝ => 2 - z).mul
    (this.comp (by fun_prop)))).sub
    ((by fun_prop : ContDiff ℝ ∞ fun z : ℝ => 2 + z).mul (this.comp (by fun_prop)))

lemma dmm_smooth : ContDiff ℝ ∞ (deriv mm) := (contDiff_infty_iff_deriv.1 mm_smooth).2

lemma mm_mid {z : ℝ} (h1 : -1 ≤ z) (h2 : z ≤ 1) : mm z = z := by
  rw [mm, smoothTransition.zero_of_nonpos (by linarith),
    smoothTransition.zero_of_nonpos (by linarith)]; ring

lemma mm_hi {z : ℝ} (h : 2 ≤ z) : mm z = 2 := by
  rw [mm, smoothTransition.one_of_one_le (by linarith),
    smoothTransition.zero_of_nonpos (by linarith)]; ring

lemma mm_lo {z : ℝ} (h : z ≤ -2) : mm z = -2 := by
  rw [mm, smoothTransition.zero_of_nonpos (by linarith),
    smoothTransition.one_of_one_le (by linarith)]; ring

lemma dmm_out {z : ℝ} (h : 2 < |z|) : deriv mm z = 0 := by
  rcases lt_abs.1 h with h | h
  · have : mm =ᶠ[𝓝 z] fun _ => 2 := by
      filter_upwards [lt_mem_nhds h] with y hy using mm_hi hy.le
    rw [this.deriv_eq]; simp
  · have : mm =ᶠ[𝓝 z] fun _ => -2 := by
      filter_upwards [gt_mem_nhds (show z < -2 by linarith)] with y hy using mm_lo hy.le
    rw [this.deriv_eq]; simp

lemma dmm_mid {z : ℝ} (h1 : -1 < z) (h2 : z < 1) : deriv mm z = 1 := by
  have : mm =ᶠ[𝓝 z] id := by
    filter_upwards [lt_mem_nhds h1, gt_mem_nhds h2] with y a b using mm_mid a.le b.le
  rw [this.deriv_eq]; simp

lemma mm_eq_zero {z : ℝ} (h : mm z = 0) : z = 0 := by
  rcases lt_trichotomy z 0 with h0 | h0 | h0
  · exfalso
    have h1 : smoothTransition (z - 1) = 0 := smoothTransition.zero_of_nonpos (by linarith)
    have h2 := smoothTransition.nonneg (-z - 1)
    rw [mm, h1] at h
    rcases le_total z (-2) with h3 | h3
    · have := mm_lo h3; rw [mm, h1] at this; linarith
    · nlinarith
  · exact h0
  · exfalso
    have h1 : smoothTransition (-z - 1) = 0 := smoothTransition.zero_of_nonpos (by linarith)
    have h2 := smoothTransition.nonneg (z - 1)
    rw [mm, h1] at h
    rcases le_total 2 z with h3 | h3
    · have := mm_hi h3; rw [mm, h1] at this; linarith
    · nlinarith

/-- Vertical speed. -/
noncomputable def zv (u z : ℝ) : ℝ := gg (u ^ 2 + z ^ 2) + 2 * u ^ 2 * deriv gg (u ^ 2 + z ^ 2)
/-- Speed of `u`. -/
noncomputable def uv (u z : ℝ) : ℝ := -(2 * u * z * deriv gg (u ^ 2 + z ^ 2))
/-- Derivative of `arctan (m z / u)` along the planar system. -/
noncomputable def we (u z : ℝ) : ℝ :=
  (deriv mm z * u * zv u z - mm z * uv u z) / (u ^ 2 + mm z ^ 2)
/-- Extra swirl, positive at the critical point. -/
noncomputable def bb (u z : ℝ) : ℝ := 1 - smoothTransition (2 * (u ^ 2 + z ^ 2))
/-- Cutoff in `u`. -/
noncomputable def beta (u : ℝ) : ℝ := 1 - smoothTransition (u - 1) - smoothTransition (-u - 1)

lemma zv_smooth : ContDiff ℝ ∞ fun p : ℝ × ℝ => zv p.1 p.2 := by
  unfold zv; have := gg_smooth; have := dgg_smooth; fun_prop
lemma uv_smooth : ContDiff ℝ ∞ fun p : ℝ × ℝ => uv p.1 p.2 := by
  unfold uv; have := dgg_smooth; fun_prop
lemma bb_smooth : ContDiff ℝ ∞ fun p : ℝ × ℝ => bb p.1 p.2 := by
  unfold bb; have := st_smooth; fun_prop
lemma beta_smooth : ContDiff ℝ ∞ beta := by
  unfold beta; have := st_smooth; fun_prop

lemma we_smooth : ContDiff ℝ ∞ fun p : ℝ × ℝ => we p.1 p.2 := by
  rw [contDiff_iff_contDiffAt]
  intro p
  have h1 := zv_smooth
  have h2 := uv_smooth
  have h3 := mm_smooth
  have h4 := dmm_smooth
  by_cases h : p.1 ^ 2 + mm p.2 ^ 2 = 0
  · have hp1 : p.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg (mm p.2)]
    have hp2 : p.2 = 0 := mm_eq_zero (by nlinarith [sq_nonneg p.1, sq_nonneg (mm p.2)])
    have : (fun p : ℝ × ℝ => we p.1 p.2) =ᶠ[𝓝 p] fun p => 3 * p.1 := by
      have c : Continuous fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2 := by fun_prop
      have := c.continuousAt.eventually_lt (continuousAt_const (y := (1 / 2 : ℝ)))
        (show p.1 ^ 2 + p.2 ^ 2 < 1 / 2 by rw [hp1, hp2]; norm_num)
      filter_upwards [this] with q hq
      have q1 : -1 < q.2 := by nlinarith [sq_nonneg q.1]
      have q2 : q.2 < 1 := by nlinarith [sq_nonneg q.1]
      rw [we, zv, uv, dmm_mid q1 q2, mm_mid q1.le q2.le, dgg_lo hq, gg_lo hq.le]
      by_cases h0 : q.1 ^ 2 + q.2 ^ 2 = 0
      · have : q.1 = 0 := by nlinarith [sq_nonneg q.1, sq_nonneg q.2]
        rw [this]; simp
      · field_simp; ring
    exact (by fun_prop : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => 3 * p.1) p).congr_of_eventuallyEq this
  · unfold we
    exact ContDiffAt.div (by fun_prop) (by fun_prop) h

lemma zv_nonneg (u z : ℝ) : gg (u ^ 2 + z ^ 2) ≤ zv u z := by
  have := dgg_nonneg (u ^ 2 + z ^ 2)
  unfold zv; nlinarith [sq_nonneg u, mul_nonneg (sq_nonneg u) this]

lemma gg_nn (u z : ℝ) : 0 ≤ gg (u ^ 2 + z ^ 2) := by
  have : gg 0 = 0 := gg_lo (by norm_num)
  rw [← this]; exact gg_mono (by positivity)

lemma zv_hi {u z : ℝ} (h : 1 ≤ u ^ 2 + z ^ 2) : zv u z = 1 := by
  rw [zv, gg_hi h, dgg_hi h]; ring
lemma uv_hi {u z : ℝ} (h : 1 ≤ u ^ 2 + z ^ 2) : uv u z = 0 := by rw [uv, dgg_hi h]; ring

lemma we_out {u z : ℝ} (h : 2 < |z|) : we u z = 0 := by
  have : 1 ≤ u ^ 2 + z ^ 2 := by nlinarith [sq_abs z, sq_nonneg u, abs_nonneg z]
  rw [we, dmm_out h, uv_hi this]; simp

lemma bb_out {u z : ℝ} (h : 1 ≤ u ^ 2 + z ^ 2) : bb u z = 0 := by
  rw [bb, smoothTransition.one_of_one_le (by linarith)]; ring

lemma beta_mid {u : ℝ} (h : |u| ≤ 1) : beta u = 1 := by
  have := abs_le.1 h
  rw [beta, smoothTransition.zero_of_nonpos (by linarith),
    smoothTransition.zero_of_nonpos (by linarith)]; ring

lemma beta_hi {u : ℝ} (h : 2 ≤ u) : beta u = 0 := by
  rw [beta, smoothTransition.one_of_one_le (by linarith),
    smoothTransition.zero_of_nonpos (by linarith)]; ring

/-- The planar system, with the integral of `bb` as third coordinate. -/
noncomputable def Pi3 (w : P) : P := (uv w.1 w.2.1, zv w.1 w.2.1, bb w.1 w.2.1)

lemma comp3 {f : ℝ → ℝ → ℝ} (h : ContDiff ℝ ∞ fun p : ℝ × ℝ => f p.1 p.2) :
    ContDiff ℝ ∞ fun w : P => f w.1 w.2.1 := by
  have c : ContDiff ℝ ∞ fun w : P => ((w.1, w.2.1) : ℝ × ℝ) := by fun_prop
  exact h.comp c

lemma Pi3_smooth : ContDiff ℝ ∞ Pi3 := by
  have a : ContDiff ℝ ∞ fun w : P => uv w.1 w.2.1 := comp3 uv_smooth
  have b : ContDiff ℝ ∞ fun w : P => zv w.1 w.2.1 := comp3 zv_smooth
  have c : ContDiff ℝ ∞ fun w : P => bb w.1 w.2.1 := comp3 bb_smooth
  exact a.prodMk (b.prodMk c)

/-- An orbit of the planar system. -/
structure Planar (u z : ℝ → ℝ) : Prop where
  du : ∀ t, HasDerivAt u (uv (u t) (z t)) t
  dz : ∀ t, HasDerivAt z (zv (u t) (z t)) t

namespace Planar
variable {u z : ℝ → ℝ} (h : Planar u z)
include h

lemma psi (s t : ℝ) : u s * gg (u s ^ 2 + z s ^ 2) = u t * gg (u t ^ 2 + z t ^ 2) := by
  refine is_const_of_deriv_eq_zero (f := fun t => u t * gg (u t ^ 2 + z t ^ 2)) ?_ ?_ s t
  · intro t
    have a := (h.du t).differentiableAt
    have b := (h.dz t).differentiableAt
    have c : Differentiable ℝ gg := gg_smooth.differentiable (by simp)
    fun_prop
  · intro t
    have c : HasDerivAt gg (deriv gg (u t ^ 2 + z t ^ 2)) (u t ^ 2 + z t ^ 2) :=
      ((gg_smooth.differentiable (by simp)) _).hasDerivAt
    have e := ((h.du t).fun_pow 2).fun_add ((h.dz t).fun_pow 2)
    have c1 := HasDerivAt.comp t c e
    have c2 := (h.du t).fun_mul c1
    simp only [Function.comp] at c2
    rw [c2.deriv, uv, zv]
    push_cast; ring

lemma mono : Monotone z := by
  refine monotone_of_deriv_nonneg (fun t => (h.dz t).differentiableAt) fun t => ?_
  rw [(h.dz t).deriv]; exact (gg_nn _ _).trans (zv_nonneg _ _)

lemma zero_iff (s t : ℝ) (hs : u s = 0) : u t = 0 := by
  have := h.psi s t
  rw [hs, zero_mul] at this
  rcases mul_eq_zero.1 this.symm with h1 | h1
  · exact h1
  · by_contra h2
    have : 0 < u t ^ 2 := by positivity
    exact (gg_pos (by nlinarith [sq_nonneg (z t)] : 0 < u t ^ 2 + z t ^ 2)).ne' h1

/-- On the critical level the critical point is not crossed. -/
lemma trapped {t₀ : ℝ} (h0 : u t₀ = 0) (h1 : z t₀ ≤ 0) : ∀ t ≥ t₀, z t ≤ 0 := by
  intro t ht
  by_contra hc; push Not at hc
  have cz : Continuous z := continuous_iff_continuousAt.2 fun t => (h.dz t).continuousAt
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc ht cz.continuousOn (show (0 : ℝ) ∈ _ from ⟨h1, hc.le⟩)
  have us := h.zero_iff t₀ s h0
  have key := sol_unique (V := fun w : P => (uv w.1 w.2.1, zv w.1 w.2.1, 0))
    ((comp3 uv_smooth).prodMk ((comp3 zv_smooth).prodMk contDiff_const))
    (f := fun t => (u t, z t, 0)) (g := fun _ => (0, 0, 0)) (a := s) (b := t)
    (fun r _ => (hasDerivAt_mk (γ := fun t => ((u t, z t, 0) : P)) (v := (_, _, 0)) (h.du r) (h.dz r)
      (hasDerivAt_const _ _)).continuousAt.continuousWithinAt) continuousOn_const
    (fun r _ => hasDerivAt_mk (γ := fun t => ((u t, z t, 0) : P)) (v := (_, _, 0)) (h.du r) (h.dz r)
      (hasDerivAt_const _ _))
    (fun r _ => by
      have : ((uv 0 0, zv 0 0, 0) : P) = 0 := by
        simp [uv, zv, gg_lo]
      simp only [this]; exact hasDerivAt_const _ _)
    (by simp only [us, hs0])
  have := key ⟨hs.2, le_rfl⟩
  simp only [Prod.mk.injEq] at this
  linarith [this.2.1]

/-- With a lower bound on `gg` the orbit reaches every height. -/
lemma exits {t₀ c H : ℝ} (hc : 0 < c) (hg : ∀ t ≥ t₀, c ≤ gg (u t ^ 2 + z t ^ 2))
    (hH : z t₀ ≤ H) : ∃ t₁ ≥ t₀, z t₁ = H := by
  have cz : Continuous z := continuous_iff_continuousAt.2 fun t => (h.dz t).continuousAt
  set t₂ := t₀ + (H - z t₀) / c with ht
  have h2 : t₀ ≤ t₂ := by have := div_nonneg (sub_nonneg.2 hH) hc.le; linarith
  have h3 : H ≤ z t₂ := by
    have := (convex_Icc t₀ t₂).mul_sub_le_image_sub_of_le_deriv (f := z) (C := c)
      cz.continuousOn (fun t _ => (h.dz t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        rw [(h.dz t).deriv]; exact (hg t ht.1.le).trans (zv_nonneg _ _))
      t₀ ⟨le_rfl, h2⟩ t₂ ⟨h2, le_rfl⟩ h2
    rw [ht, add_sub_cancel_left, mul_div_cancel₀ _ hc.ne'] at this
    rw [ht]; linarith
  obtain ⟨t₁, a, b⟩ := intermediate_value_Icc h2 cz.continuousOn (show H ∈ _ from ⟨hH, h3⟩)
  exact ⟨t₁, a.1, b⟩

lemma lower {t₀ : ℝ} (h0 : u t₀ ≠ 0) : ∃ c > 0, ∀ t, c ≤ gg (u t ^ 2 + z t ^ 2) := by
  have p0 : 0 < u t₀ ^ 2 := by positivity
  have g0 := gg_pos (by nlinarith [sq_nonneg (z t₀)] : 0 < u t₀ ^ 2 + z t₀ ^ 2)
  set q := |u t₀| * gg (u t₀ ^ 2 + z t₀ ^ 2) with hq
  have hq0 : 0 < q := mul_pos (abs_pos.2 h0) g0
  refine ⟨q / (q + 1), by positivity, fun t => ?_⟩
  have h1 : |u t| * gg (u t ^ 2 + z t ^ 2) = q := by
    have := congrArg abs (h.psi t t₀)
    rwa [abs_mul, abs_mul, abs_of_nonneg (gg_nn _ _), abs_of_nonneg (gg_nn _ _)] at this
  have h2 := gg_nn (u t) (z t)
  rw [div_le_iff₀ (by positivity)]
  rcases le_total 1 |u t| with h3 | h3
  · have : 1 ≤ u t ^ 2 + z t ^ 2 := by nlinarith [sq_abs (u t), sq_nonneg (z t)]
    rw [gg_hi this]; linarith
  · nlinarith

/-- The cutoff is constant along orbits. -/
lemma beta_eq (s t : ℝ) : beta (u s) = beta (u t) := by
  have key : ∀ s, 1 ≤ |u s| → ∀ t, u t = u s := by
    intro s hs t
    have h1 : 1 ≤ u s ^ 2 + z s ^ 2 := by nlinarith [sq_abs (u s), sq_nonneg (z s)]
    have h2 := h.psi s t
    rw [gg_hi h1, mul_one] at h2
    have h3 : 1 ≤ |u t| := by
      have := congrArg abs h2
      rw [abs_mul, abs_of_nonneg (gg_nn _ _)] at this
      nlinarith [gg_le_one (u t ^ 2 + z t ^ 2), abs_nonneg (u t)]
    rw [gg_hi (by nlinarith [sq_abs (u t), sq_nonneg (z t)]), mul_one] at h2
    exact h2.symm
  rcases le_total 1 |u s| with h1 | h1
  · rw [key s h1 t]
  · rcases le_total 1 |u t| with h2 | h2
    · rw [key t h2 s]
    · rw [beta_mid h1, beta_mid h2]

lemma const_of_one_le {s : ℝ} (hs : 1 ≤ |u s|) (t : ℝ) : u t = u s := by
  have h1 : 1 ≤ u s ^ 2 + z s ^ 2 := by nlinarith [sq_abs (u s), sq_nonneg (z s)]
  have h2 := h.psi s t
  rw [gg_hi h1, mul_one] at h2
  have h3 : 1 ≤ |u t| := by
    have := congrArg abs h2
    rw [abs_mul, abs_of_nonneg (gg_nn _ _)] at this
    nlinarith [gg_le_one (u t ^ 2 + z t ^ 2), abs_nonneg (u t)]
  rw [gg_hi (by nlinarith [sq_abs (u t), sq_nonneg (z t)]), mul_one] at h2
  exact h2.symm

lemma darctan (t : ℝ) (h0 : u t ≠ 0) :
    HasDerivAt (fun t => arctan (mm (z t) / u t)) (we (u t) (z t)) t := by
  have c : HasDerivAt mm (deriv mm (z t)) (z t) :=
    ((mm_smooth.differentiable (by simp)) _).hasDerivAt
  have := (((c.comp t (h.dz t)).fun_div (h.du t) h0)).arctan
  refine this.congr_deriv ?_
  have h2 : u t ^ 2 + mm (z t) ^ 2 ≠ 0 := by positivity
  simp only [Function.comp, we]
  field_simp

end Planar

/-- `I` is the integral of `bb` over a passage at level `u` from height `-3` to `3`. -/
def Pass (u I : ℝ) : Prop := ∃ T, ∃ p : ℝ → P, 0 ≤ T ∧
  (∀ t ∈ Icc 0 T, HasDerivAt p (Pi3 (p t)) t) ∧ p 0 = (u, -3, 0) ∧ (p T).2.1 = 3 ∧ (p T).2.2 = I

lemma Pass.unique_aux {u I J : ℝ} {T S : ℝ} {p q : ℝ → P} (hT : 0 ≤ T) (hTS : T ≤ S)
    (p1 : ∀ t ∈ Icc 0 T, HasDerivAt p (Pi3 (p t)) t) (p2 : p 0 = (u, -3, 0))
    (p3 : (p T).2.1 = 3) (p4 : (p T).2.2 = I)
    (q1 : ∀ t ∈ Icc 0 S, HasDerivAt q (Pi3 (q t)) t) (q2 : q 0 = (u, -3, 0))
    (q3 : (q S).2.1 = 3) (q4 : (q S).2.2 = J) : I = J := by
  have e := sol_unique Pi3_smooth (fun t ht => (p1 t ht).continuousAt.continuousWithinAt)
    (fun t ht => (q1 t ⟨ht.1, ht.2.trans hTS⟩).continuousAt.continuousWithinAt)
    (fun t ht => p1 t (Ico_subset_Icc_self ht))
    (fun t ht => q1 t ⟨ht.1, ht.2.le.trans hTS⟩) (p2.trans q2.symm)
  have eT := e ⟨hT, le_rfl⟩
  have dq : ∀ t ∈ Icc T S, HasDerivAt (fun t => (q t).2.1) (zv (q t).1 (q t).2.1) t :=
    fun t ht => (hasDerivAt_comps (q1 t ⟨hT.trans ht.1, ht.2⟩)).2.1
  have hm : MonotoneOn (fun t => (q t).2.1) (Icc T S) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (dq t ht).continuousAt.continuousWithinAt)
      (fun t ht => (dq t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    rw [(dq t (interior_subset ht)).deriv]; exact (gg_nn _ _).trans (zv_nonneg _ _)
  have h3 := (convex_Icc T S).mul_sub_le_image_sub_of_le_deriv (f := fun t => (q t).2.1) (C := 1)
    (fun t ht => (dq t ht).continuousAt.continuousWithinAt)
    (fun t ht => (dq t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      have ht' := interior_subset ht
      have := hm ⟨le_rfl, hTS⟩ ht' ht'.1
      simp only at this
      rw [← eT, p3] at this
      rw [(dq t ht').deriv, zv_hi (by nlinarith [sq_nonneg (q t).1])])
    T ⟨le_rfl, hTS⟩ S ⟨hTS, le_rfl⟩ hTS
  rw [← eT, p3, q3] at h3
  have : T = S := by linarith
  subst this
  rw [← p4, ← q4, eT]

lemma Pass.unique {u I J : ℝ} (h1 : Pass u I) (h2 : Pass u J) : I = J := by
  obtain ⟨T, p, a0, a1, a2, a3, a4⟩ := h1
  obtain ⟨S, q, b0, b1, b2, b3, b4⟩ := h2
  rcases le_total T S with h | h
  · exact unique_aux a0 h a1 a2 a3 a4 b1 b2 b3 b4
  · exact (unique_aux b0 h b1 b2 b3 b4 a1 a2 a3 a4).symm

end Scottish110
