import Mathlib

/-! # Even reflection of a `C³` function across the real axis

If `∂₂g = 0` on the axis then `y ↦ g (y.re + i|y.im|)` is `C²`, with Lipschitz second derivative. -/

open Set Filter Topology Complex

namespace CriticalAngle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `A` in the closed upper half plane and `B` below. -/
noncomputable def glue (A B : ℂ → E) (y : ℂ) : E := open Classical in if 0 ≤ y.im then A y else B y

theorem glue_of_nonneg {A B : ℂ → E} {y : ℂ} (h : 0 ≤ y.im) : glue A B y = A y := if_pos h

theorem glue_of_nonpos {A B : ℂ → E} {y : ℂ} (h : y.im ≤ 0) (h0 : y.im = 0 → A y = B y) :
    glue A B y = B y := by
  unfold glue
  split_ifs with h1
  · exact h0 (le_antisymm h h1)
  · rfl

theorem hasFDerivAt_glue {A B : ℂ → E} {DA DB : ℂ → ℂ →L[ℝ] E} {s : Set ℂ} (hs : IsOpen s)
    (hA : ∀ y ∈ s, HasFDerivAt A (DA y) y) (hB : ∀ y ∈ s, HasFDerivAt B (DB y) y)
    (h0 : ∀ y ∈ s, y.im = 0 → A y = B y) (h1 : ∀ y ∈ s, y.im = 0 → DA y = DB y)
    {y : ℂ} (hy : y ∈ s) : HasFDerivAt (glue A B) (glue DA DB y) y := by
  rcases lt_trichotomy y.im 0 with h | h | h
  · rw [glue_of_nonpos h.le fun h' => absurd h' h.ne]
    refine (hB y hy).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds h] with z hz
    exact glue_of_nonpos (le_of_lt hz) fun h' => absurd h' (ne_of_lt hz)
  · rw [glue_of_nonneg h.ge]
    have hu : HasFDerivWithinAt (glue A B) (DA y) ({z | 0 ≤ z.im} ∩ s) y :=
      (hA y hy).hasFDerivWithinAt.congr (fun z hz => glue_of_nonneg hz.1) (glue_of_nonneg h.ge)
    have hl : HasFDerivWithinAt (glue A B) (DA y) ({z | z.im ≤ 0} ∩ s) y := by
      rw [h1 y hy h]
      exact (hB y hy).hasFDerivWithinAt.congr (fun z hz => glue_of_nonpos hz.1 (h0 z hz.2))
        (glue_of_nonpos h.le (h0 y hy))
    have := hu.union hl
    rw [← union_inter_distrib_right,
      show {z : ℂ | 0 ≤ z.im} ∪ {z | z.im ≤ 0} = univ from
        eq_univ_of_forall fun z => le_total 0 z.im, univ_inter] at this
    exact this.hasFDerivAt (hs.mem_nhds hy)
  · rw [glue_of_nonneg h.le]
    refine (hA y hy).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds h] with z hz
    exact glue_of_nonneg (le_of_lt hz)

theorem lipschitzOn_glue {A B : ℂ → E} {K : NNReal} {s : Set ℂ} (hs : Convex ℝ s)
    (hA : LipschitzOnWith K A s) (hB : LipschitzOnWith K B s)
    (h0 : ∀ y ∈ s, y.im = 0 → A y = B y) : LipschitzOnWith K (glue A B) s := by
  have key : ∀ x ∈ s, ∀ y ∈ s, 0 ≤ x.im → y.im < 0 →
      dist (glue A B x) (glue A B y) ≤ K * dist x y := by
    intro x hx y hy hx0 hy0
    obtain ⟨z, hz, hz0⟩ : ∃ z ∈ segment ℝ x y, z.im = 0 := by
      have hd : 0 < x.im - y.im := by linarith
      refine ⟨AffineMap.lineMap x y (x.im / (x.im - y.im)), ?_, ?_⟩
      · rw [segment_eq_image_lineMap]
        exact ⟨_, ⟨by positivity, (div_le_one hd).2 (by linarith)⟩, rfl⟩
      · rw [AffineMap.lineMap_apply]
        simp only [vsub_eq_sub, vadd_eq_add, add_im, smul_im, sub_im, smul_eq_mul]
        field_simp; ring
    have hzs := hs.segment_subset hx hy hz
    rw [glue_of_nonneg hx0, glue_of_nonpos hy0.le fun h => absurd h hy0.ne]
    calc dist (A x) (B y) ≤ dist (A x) (A z) + dist (B z) (B y) := by
          rw [← h0 z hzs hz0]; exact dist_triangle _ _ _
      _ ≤ K * dist x z + K * dist z y :=
          add_le_add (hA.dist_le_mul _ hx _ hzs) (hB.dist_le_mul _ hzs _ hy)
      _ = K * dist x y := by rw [← mul_add, dist_add_dist_of_mem_segment hz]
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rcases le_or_gt 0 x.im with h1 | h1 <;> rcases le_or_gt 0 y.im with h2 | h2
  · rw [glue_of_nonneg h1, glue_of_nonneg h2]; exact hA.dist_le_mul _ hx _ hy
  · exact key x hx y hy h1 h2
  · rw [dist_comm, dist_comm x]; exact key y hy x hx h2 h1
  · rw [glue_of_nonpos h1.le fun h => absurd h h1.ne, glue_of_nonpos h2.le fun h => absurd h h2.ne]
    exact hB.dist_le_mul _ hx _ hy

/-- The conclusion wanted near a point: `C²`, with locally Lipschitz second derivative. -/
def Reg (f : ℂ → ℝ) (x : ℂ) : Prop :=
  ContDiffAt ℝ 2 f x ∧ ∃ K : NNReal, ∃ U ∈ 𝓝 x, LipschitzOnWith K (fderiv ℝ (fderiv ℝ f)) U

theorem Reg.congr {f g : ℂ → ℝ} {x : ℂ} (h : Reg g x) (he : f =ᶠ[𝓝 x] g) : Reg f x := by
  obtain ⟨h1, K, U, hU, h2⟩ := h
  have he2 : fderiv ℝ (fderiv ℝ f) =ᶠ[𝓝 x] fderiv ℝ (fderiv ℝ g) := he.fderiv.fderiv
  refine ⟨h1.congr_of_eventuallyEq he, K, U ∩ {y | _}, inter_mem hU he2, fun a ha b hb => ?_⟩
  rw [show fderiv ℝ (fderiv ℝ f) a = _ from ha.2, show fderiv ℝ (fderiv ℝ f) b = _ from hb.2]
  exact h2 ha.1 hb.1

theorem snd_lip {g : ℂ → ℝ} {x : ℂ} (h : ContDiffAt ℝ 3 g x) :
    ∃ K : NNReal, ∃ U ∈ 𝓝 x, LipschitzOnWith K (fderiv ℝ (fderiv ℝ g)) U := by
  have h1 : ContDiffAt ℝ 2 (fderiv ℝ g) x := h.fderiv_right (by norm_num)
  have h2 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ g)) x := h1.fderiv_right (by norm_num)
  exact h2.exists_lipschitzOnWith

theorem Reg.of_c3 {g : ℂ → ℝ} {x : ℂ} (h : ContDiffAt ℝ 3 g x) : Reg g x :=
  ⟨h.of_le (by norm_num), snd_lip h⟩

theorem clm_ext {f g : ℂ →L[ℝ] E} (h1 : f 1 = g 1) (h2 : f I = g I) : f = g := by
  ext z
  have hz : z = z.re • (1 : ℂ) + z.im • I := by apply Complex.ext <;> simp
  rw [hz, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h1, h2]

/-- Complex conjugation as a real linear map. -/
noncomputable def cj : ℂ →L[ℝ] ℂ := (conjCLE : ℂ →L[ℝ] ℂ)

theorem cj_apply (z : ℂ) : cj z = (starRingEnd ℂ) z := rfl
theorem cj_one : cj 1 = 1 := by simp [cj_apply]
theorem cj_I : cj I = -I := by simp [cj_apply]
theorem cj_axis {y : ℂ} (h : y.im = 0) : cj y = y := by
  rw [cj_apply]; exact conj_eq_iff_im.2 h

/-- **Even reflection.** -/
theorem reg_reflect {g : ℂ → ℝ} {a : ℂ} (ha : a.im = 0) (hg : ContDiffAt ℝ 3 g a)
    (h0 : ∀ᶠ y in 𝓝 a, y.im = 0 → fderiv ℝ g y I = 0) :
    Reg (glue g fun y => g (cj y)) a ∧
      HasFDerivAt (glue g fun y => g (cj y)) (fderiv ℝ g a) a := by
  have hca : cj a = a := cj_axis ha
  have hgc : ContDiffAt ℝ 3 (fun y => g (cj y)) a :=
    ContDiffAt.comp a (by rw [hca]; exact hg) cj.contDiff.contDiffAt
  obtain ⟨K₁, U₁, hU₁, hL₁⟩ := snd_lip hg
  obtain ⟨K₂, U₂, hU₂, hL₂⟩ := snd_lip hgc
  have hev := hg.eventually (by simp)
  have hevc := hgc.eventually (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem (inter_mem hU₁ hU₂) (inter_mem (inter_mem hev hevc) h0))
  set s := Metric.ball a r with hs
  have hso : IsOpen s := Metric.isOpen_ball
  have hG : ∀ y ∈ s, ContDiffAt ℝ 3 g y := fun y hy => (hball hy).2.1.1
  have hGc : ∀ y ∈ s, ContDiffAt ℝ 3 (fun y => g (cj y)) y := fun y hy => (hball hy).2.1.2
  have hz : ∀ y ∈ s, y.im = 0 → fderiv ℝ g y I = 0 := fun y hy => (hball hy).2.2
  have d1 : ∀ {f : ℂ → ℝ} {y}, ContDiffAt ℝ 3 f y → HasFDerivAt f (fderiv ℝ f y) y :=
    fun h => (h.differentiableAt (by norm_num)).hasFDerivAt
  have d2 : ∀ {f : ℂ → ℝ} {y}, ContDiffAt ℝ 3 f y →
      HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) y := fun h =>
    ((h.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  -- first derivatives of the reflected function
  have e1 : ∀ y ∈ s, y.im = 0 → fderiv ℝ (fun y => g (cj y)) y = (fderiv ℝ g y).comp cj := by
    intro y hy hy0
    have : HasFDerivAt g (fderiv ℝ g y) (cj y) := by rw [cj_axis hy0]; exact d1 (hG y hy)
    exact (this.comp y cj.hasFDerivAt).fderiv
  have a1 : ∀ y ∈ s, y.im = 0 → fderiv ℝ g y = fderiv ℝ (fun y => g (cj y)) y := by
    intro y hy hy0
    rw [e1 y hy hy0]
    refine clm_ext ?_ ?_
    · rw [ContinuousLinearMap.comp_apply, cj_one]
    · rw [ContinuousLinearMap.comp_apply, cj_I, map_neg, hz y hy hy0, neg_zero]
  -- second derivatives
  have hcjs : ∀ y ∈ s, cj y ∈ s := by
    intro y hy
    rw [hs, Metric.mem_ball, ← hca, cj_apply, cj_apply, Complex.dist_conj_conj]; exact hy
  have e2 : ∀ y ∈ s, y.im = 0 → ∀ v w, fderiv ℝ (fderiv ℝ fun y => g (cj y)) y v w
      = fderiv ℝ (fderiv ℝ g) y (cj v) (cj w) := by
    intro y hy hy0 v w
    have hloc : (fderiv ℝ fun y => g (cj y)) =ᶠ[𝓝 y] fun z => (fderiv ℝ g (cj z)).comp cj := by
      filter_upwards [hso.mem_nhds hy] with z hz'
      exact ((d1 (hG _ (hcjs z hz'))).comp z cj.hasFDerivAt).fderiv
    have h3 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) y) (cj y) := by
      rw [cj_axis hy0]; exact d2 (hG y hy)
    have h4 := (h3.comp y cj.hasFDerivAt).clm_comp (hasFDerivAt_const cj y)
    rw [hloc.fderiv_eq]
    rw [show (fun z => (fderiv ℝ g (cj z)).comp cj)
      = fun z => ((fderiv ℝ g ∘ cj) z).comp cj from rfl, h4.fderiv]
    simp
  have mixed : ∀ y ∈ s, y.im = 0 → fderiv ℝ (fderiv ℝ g) y 1 I = 0 := by
    intro y hy hy0
    have h3 : HasDerivAt (fun t : ℝ => fderiv ℝ g (y + t) I)
        (fderiv ℝ (fderiv ℝ g) y 1 I) 0 := by
      have h5 : HasDerivAt (fun t : ℝ => y + (t : ℂ)) 1 0 := by
        simpa using (ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add y
      have h6 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) y) (y + ((0 : ℝ) : ℂ)) := by
        simpa using d2 (hG y hy)
      have h7 := h6.comp_hasDerivAt (0 : ℝ) h5
      simpa using h7.clm_apply (hasDerivAt_const (0 : ℝ) I)
    have h4 : (fun t : ℝ => fderiv ℝ g (y + t) I) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
      have hc : ContinuousAt (fun t : ℝ => y + (t : ℂ)) 0 := by fun_prop
      have : ∀ᶠ t : ℝ in 𝓝 0, y + (t : ℂ) ∈ s :=
        hc.preimage_mem_nhds (by simpa using hso.mem_nhds hy)
      filter_upwards [this] with t ht
      exact hz _ ht (by simp [hy0])
    exact h3.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h4)
  have a2 : ∀ y ∈ s, y.im = 0 →
      fderiv ℝ (fderiv ℝ g) y = fderiv ℝ (fderiv ℝ fun y => g (cj y)) y := by
    intro y hy hy0
    have hsym : IsSymmSndFDerivAt ℝ g y := (hG y hy).isSymmSndFDerivAt (by simp; norm_num)
    have m1 := mixed y hy hy0
    have m2 : fderiv ℝ (fderiv ℝ g) y I 1 = 0 := by rw [hsym.eq]; exact m1
    refine clm_ext (clm_ext ?_ ?_) (clm_ext ?_ ?_) <;> rw [e2 y hy hy0] <;>
      simp [cj_one, cj_I, m1, m2]
  have D1 : ∀ y ∈ s, HasFDerivAt (glue g fun y => g (cj y))
      (glue (fderiv ℝ g) (fderiv ℝ fun y => g (cj y)) y) y := fun y hy =>
    hasFDerivAt_glue hso (fun z hz => d1 (hG z hz)) (fun z hz => d1 (hGc z hz))
      (fun z _ hz0 => by rw [cj_axis hz0]) a1 hy
  have D2 : ∀ y ∈ s, HasFDerivAt (glue (fderiv ℝ g) (fderiv ℝ fun y => g (cj y)))
      (glue (fderiv ℝ (fderiv ℝ g)) (fderiv ℝ (fderiv ℝ fun y => g (cj y))) y) y := fun y hy =>
    hasFDerivAt_glue hso (fun z hz => d2 (hG z hz)) (fun z hz => d2 (hGc z hz)) a1 a2 hy
  have L : LipschitzOnWith (max K₁ K₂)
      (glue (fderiv ℝ (fderiv ℝ g)) (fderiv ℝ (fderiv ℝ fun y => g (cj y)))) s :=
    lipschitzOn_glue (convex_ball a r)
      ((hL₁.mono fun y hy => (hball hy).1.1).weaken (le_max_left _ _))
      ((hL₂.mono fun y hy => (hball hy).1.2).weaken (le_max_right _ _)) a2
  have hsa : s ∈ 𝓝 a := Metric.ball_mem_nhds a hr
  have f1 : ∀ y ∈ s, fderiv ℝ (glue g fun y => g (cj y)) y
      = glue (fderiv ℝ g) (fderiv ℝ fun y => g (cj y)) y := fun y hy => (D1 y hy).fderiv
  have f2 : ∀ y ∈ s, fderiv ℝ (fderiv ℝ (glue g fun y => g (cj y))) y
      = glue (fderiv ℝ (fderiv ℝ g)) (fderiv ℝ (fderiv ℝ fun y => g (cj y))) y := by
    intro y hy
    rw [Filter.EventuallyEq.fderiv_eq (eventuallyEq_of_mem (hso.mem_nhds hy) f1), (D2 y hy).fderiv]
  refine ⟨⟨?_, max K₁ K₂, s, hsa, fun x hx y hy => ?_⟩, ?_⟩
  · rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num, contDiffAt_succ_iff_hasFDerivAt (n := 1)]
    refine ⟨_, ⟨s, hsa, D1⟩, ?_⟩
    rw [show ((1 : ℕ) : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
      contDiffAt_succ_iff_hasFDerivAt (n := 0)]
    exact ⟨_, ⟨s, hsa, D2⟩, contDiffAt_zero.2 ⟨s, hsa, L.continuousOn⟩⟩
  · rw [f2 x hx, f2 y hy]; exact L hx hy
  · have := D1 a (mem_of_mem_nhds hsa)
    rwa [glue_of_nonneg ha.ge] at this

end CriticalAngle
