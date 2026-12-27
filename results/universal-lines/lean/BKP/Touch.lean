import BKP.Basic
import BKP.CoreAux

/-! The tangent at the left end of a pair, and hyperplanes through a tangent. -/

open Set

open Matrix Filter Topology

namespace BKP

/-- Touching at a smooth left end puts the tangent in the hyperplane. -/
theorem touch {l r : ℝ} {a v : ℝ → V4} (hv : ContinuousOn v (Ioo l r))
    (h4 : FourIndep (Ioo l r) v) (hstar : Star (Ioo l r) a v) {s u : ℝ}
    (hs : s ∈ Ioo l r) (hu : u ∈ Ioo l r) (hsu : s < u) {k : V4} (hk : SmoothAt v s k) :
    phi a v s u k = 0 := by
  set φ := det4L (a u - a s) (v s) (v u) with hφdef
  have hφs : φ (v s) = 0 := det4_rep24 _ _ _
  have hpos : ∀ x ∈ Ioo l r, x ≠ s → x < u → 0 ≤ φ (unitDir v s x) := by
    intro x hx hxs hxu
    rw [map_unitDir φ hφs]
    exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      ((hstar s hs u hu x hx hsu hxs (ne_of_lt hxu)).1 hxu).le
  have hφc : Continuous φ := φ.continuous_of_finiteDimensional
  have hR : 0 ≤ φ k := by
    refine ge_of_tendsto ((hφc.tendsto k).comp hk.1) ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min hsu hs.2)] with x hx
    exact hpos x ⟨hs.1.trans hx.1, hx.2.trans_le (min_le_right _ _)⟩ (ne_of_gt hx.1)
      (hx.2.trans_le (min_le_left _ _))
  have hL : 0 ≤ φ (-k) := by
    refine ge_of_tendsto ((hφc.tendsto (-k)).comp hk.2) ?_
    filter_upwards [Ioo_mem_nhdsLT hs.1] with x hx
    exact hpos x ⟨hx.1, hx.2.trans hs.2⟩ (ne_of_lt hx.2) (hx.2.trans hsu)
  rw [map_neg] at hL
  show φ k = 0
  linarith

/-- A hyperplane through the tangent at a smooth point is not crossed there. -/
theorem no_cross {l r : ℝ} {v : ℝ → V4} (hv : ContinuousOn v (Ioo l r))
    (h4 : FourIndep (Ioo l r) v) {s u : ℝ} (hs : s ∈ Ioo l r) (hu : u ∈ Ioo l r)
    (hsu : u ≠ s) {k : V4} (hk : SmoothAt v s k)
    (hind : LinearIndependent ℝ ![v u, v s, k]) (φ : V4 →ₗ[ℝ] ℝ)
    (h1 : φ (v s) = 0) (h2 : φ (v u) = 0) (h3 : φ k = 0) :
    ¬ ∃ δ > 0, (∀ x ∈ Ioo (s - δ) s, 0 < φ (v x)) ∧ (∀ x ∈ Ioo s (s + δ), φ (v x) < 0) := by
  rintro ⟨δ, hδ, hL, hR⟩
  -- a functional `ψ` with `ψ (v u) = ψ (v s) = 0` and `ψ k = -1`
  have hnot : k ∉ Submodule.span ℝ {v u, v s} := by
    have := hind.notMem_span_image (s := ({0, 1} : Set (Fin 3))) (x := 2) (by decide)
    simpa [Set.image_insert_eq, Set.image_singleton] using this
  obtain ⟨ψ0, hψ0k, hψ0p⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  have hψ0 : ∀ y ∈ ({v u, v s} : Set V4), ψ0 y = 0 := by
    intro y hy
    have : ψ0 y ∈ (Submodule.span ℝ {v u, v s}).map ψ0 :=
      Submodule.mem_map_of_mem (Submodule.subset_span hy)
    rw [hψ0p] at this
    simpa using this
  set ψ : V4 →ₗ[ℝ] ℝ := (-(ψ0 k)⁻¹) • ψ0 with hψdef
  have hψk : ψ k = -1 := by
    simp only [hψdef, LinearMap.smul_apply, smul_eq_mul, neg_mul, inv_mul_cancel₀ hψ0k]
  have hψu : ψ (v u) = 0 := by simp [hψdef, hψ0 (v u) (by simp)]
  have hψs : ψ (v s) = 0 := by simp [hψdef, hψ0 (v s) (by simp)]
  -- the radius `δ₀`
  have hus : 0 < |u - s| := abs_pos.mpr (sub_ne_zero.mpr hsu)
  set δ₀ := min (min (δ / 2) (|u - s| / 2)) (min ((s - l) / 2) ((r - s) / 2)) with hδ₀
  have hsl : 0 < s - l := sub_pos.mpr hs.1
  have hsr : 0 < r - s := sub_pos.mpr hs.2
  have hδ₀pos : 0 < δ₀ := lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith)
    (by linarith))
  have hδ₀δ : δ₀ < δ := by
    have : δ₀ ≤ δ / 2 := by rw [hδ₀]; exact (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hδ₀u : δ₀ < |u - s| := by
    have : δ₀ ≤ |u - s| / 2 := by rw [hδ₀]; exact (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hδ₀l : l < s - δ₀ := by
    have : δ₀ ≤ (s - l) / 2 := by rw [hδ₀]; exact (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hδ₀r : s + δ₀ < r := by
    have : δ₀ ≤ (r - s) / 2 := by rw [hδ₀]; exact (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hIcc : Icc (s - δ₀) (s + δ₀) ⊆ Ioo l r := fun x hx =>
    ⟨hδ₀l.trans_le hx.1, hx.2.trans_lt hδ₀r⟩
  -- the perturbation `χ = φ + η ψ`
  set A := φ (v (s - δ₀)) with hA
  set B := φ (v (s + δ₀)) with hB
  have hApos : 0 < A := hL _ ⟨by linarith, by linarith⟩
  have hBneg : B < 0 := hR _ ⟨by linarith, by linarith⟩
  set ψ₁ := ψ (v (s - δ₀))
  set ψ₂ := ψ (v (s + δ₀))
  set M := 1 + |ψ₁| + |ψ₂| with hM
  have hMpos : 0 < M := by positivity
  set m := min A (-B) with hm
  have hmpos : 0 < m := lt_min hApos (by linarith)
  set η := -(m / (2 * M)) with hη
  have hηneg : η < 0 := by
    have : 0 < m / (2 * M) := by positivity
    linarith
  set χ : V4 →ₗ[ℝ] ℝ := φ + η • ψ with hχ
  have hχapp : ∀ y, χ y = φ y + η * ψ y := fun y => rfl
  have hχL : 0 < χ (v (s - δ₀)) := by
    rw [hχapp]
    have h1' : m * ψ₁ / (2 * M) < m / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [le_abs_self ψ₁, abs_nonneg ψ₂]
    have : η * ψ₁ = -(m * ψ₁ / (2 * M)) := by rw [hη]; ring
    have hmA : m ≤ A := min_le_left _ _
    change 0 < A + η * ψ₁
    linarith
  have hχR : χ (v (s + δ₀)) < 0 := by
    rw [hχapp]
    have h1' : -(m * ψ₂) / (2 * M) < m / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [neg_abs_le ψ₂, abs_nonneg ψ₁]
    have : η * ψ₂ = -(m * ψ₂) / (2 * M) := by rw [hη]; ring
    have hmB : m ≤ -B := min_le_right _ _
    change B + η * ψ₂ < 0
    linarith
  have hχs : χ (v s) = 0 := by rw [hχapp, h1, hψs]; ring
  have hχu : χ (v u) = 0 := by rw [hχapp, h2, hψu]; ring
  have hχk : χ k = -η := by rw [hχapp, h3, hψk]; ring
  have hχc : Continuous χ := χ.continuous_of_finiteDimensional
  -- just left of `s`, `χ (v ·) < 0`
  obtain ⟨rm, hrm1, hrm2⟩ : ∃ x, χ (unitDir v s x) < 0 ∧ x ∈ Ioo (s - δ₀) s := by
    have hlim := (hχc.tendsto (-k)).comp hk.2
    have hneg : χ (-k) < 0 := by rw [map_neg, hχk]; linarith
    exact ((hlim.eventually (gt_mem_nhds hneg)).and
      (Ioo_mem_nhdsLT (show s - δ₀ < s by linarith))).exists
  have hrm : χ (v rm) < 0 := neg_of_map_unitDir hχs hrm1
  -- just right of `s`, `χ (v ·) > 0`
  obtain ⟨rp, hrp1, hrp2⟩ : ∃ x, 0 < χ (unitDir v s x) ∧ x ∈ Ioo s (s + δ₀) := by
    have hlim := (hχc.tendsto k).comp hk.1
    have hpos : 0 < χ k := by rw [hχk]; linarith
    exact ((hlim.eventually (lt_mem_nhds hpos)).and
      (Ioo_mem_nhdsGT (show s < s + δ₀ by linarith))).exists
  have hrp : 0 < χ (v rp) := pos_of_map_unitDir hχs hrp1
  -- intermediate values
  have hcont : ContinuousOn (fun x => χ (v x)) (Icc (s - δ₀) (s + δ₀)) :=
    hχc.comp_continuousOn (hv.mono hIcc)
  obtain ⟨r₁, hr₁, hr₁z⟩ := intermediate_value_Icc' hrm2.1.le
    (hcont.mono (Icc_subset_Icc le_rfl (by linarith [hrm2.2]))) ⟨hrm.le, hχL.le⟩
  obtain ⟨r₂, hr₂, hr₂z⟩ := intermediate_value_Icc' hrp2.2.le
    (hcont.mono (Icc_subset_Icc (by linarith [hrp2.1]) le_rfl)) ⟨hχR.le, hrp.le⟩
  have hr₁I : r₁ ∈ Ioo l r := hIcc ⟨hr₁.1, by linarith [hr₁.2, hrm2.2]⟩
  have hr₂I : r₂ ∈ Ioo l r := hIcc ⟨by linarith [hr₂.1, hrp2.1], hr₂.2⟩
  have hr₁s : r₁ < s := hr₁.2.trans_lt hrm2.2
  have hr₂s : s < r₂ := hrp2.1.trans_le hr₂.1
  have hur₁ : u ≠ r₁ := by
    rintro rfl
    have : |u - s| ≤ δ₀ := abs_le.mpr ⟨by linarith [hr₁.1], by linarith⟩
    linarith
  have hur₂ : u ≠ r₂ := by
    rintro rfl
    have : |u - s| ≤ δ₀ := abs_le.mpr ⟨by linarith, by linarith [hr₂.2]⟩
    linarith
  have hd := h4 u hu r₁ hr₁I s hs r₂ hr₂I hur₁ hsu hur₂ (ne_of_lt hr₁s)
    (ne_of_lt (hr₁s.trans hr₂s)) (ne_of_lt hr₂s)
  have := functional_zero hd χ hχu hr₁z hχs hr₂z k
  rw [hχk] at this
  linarith

end BKP
