import BKP.DensityAux
import BKP.Planar

/-! Charts for `BKP/Density.lean`: projecting the direction curve from a
center to plane curves satisfying the hypothesis of `planar_countable`. -/

open Matrix Filter Topology Set

namespace BKP

theorem exists_sign {E : Type*} [TopologicalSpace E] {T : Set E} (hT : IsPreconnected T)
    {f : E → ℝ} (hf : ContinuousOn f T) (h0 : ∀ x ∈ T, f x ≠ 0) :
    ∃ σ : ℝ, σ ≠ 0 ∧ ∀ x ∈ T, 0 < σ * f x := by
  by_cases h : ∃ x ∈ T, 0 < f x
  · obtain ⟨x, hx, hfx⟩ := h
    refine ⟨1, one_ne_zero, fun y hy => ?_⟩
    rw [one_mul]
    by_contra hneg
    have hlt : f y < 0 := lt_of_le_of_ne (not_lt.1 hneg) (h0 y hy)
    obtain ⟨z, hz, hfz⟩ := hT.intermediate_value hy hx hf ⟨hlt.le, hfx.le⟩
    exact h0 z hz hfz
  · push Not at h
    exact ⟨-1, by norm_num, fun y hy => by
      have := lt_of_le_of_ne (h y hy) (h0 y hy); linarith⟩

theorem continuous_det4 :
    Continuous (fun q : V4 × V4 × V4 × V4 => det4 q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  simp only [dens_det4_eq]
  fun_prop

theorem convex_T (α β : ℝ) :
    Convex ℝ {p : ℝ × ℝ × ℝ | α < p.1 ∧ p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧ p.2.2 < β} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hx hy ⊢
  rcases ha.eq_or_lt with rfl | ha'
  · simp only [zero_add] at hab; subst hab; simpa using hy
  rcases hb.eq_or_lt with rfl | hb'
  · simp only [add_zero] at hab; subst hab; simpa using hx
  have eα : α = a * α + b * α := by rw [← add_mul, hab, one_mul]
  have eβ : β = a * β + b * β := by rw [← add_mul, hab, one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [mul_lt_mul_of_pos_left hx.1 ha', mul_lt_mul_of_pos_left hy.1 hb',
    mul_lt_mul_of_pos_left hx.2.1 ha', mul_lt_mul_of_pos_left hy.2.1 hb',
    mul_lt_mul_of_pos_left hx.2.2.1 ha', mul_lt_mul_of_pos_left hy.2.2.1 hb',
    mul_lt_mul_of_pos_left hx.2.2.2 ha', mul_lt_mul_of_pos_left hy.2.2.2 hb']


/-- The tangent-transfer map of a chart in plane coordinates. -/
noncomputable def Fmap (φf φh φg w : V4) (y : V4) : Fin 2 → ℝ :=
  ![φf ⬝ᵥ y - φg ⬝ᵥ y / (φg ⬝ᵥ w) * (φf ⬝ᵥ w), φh ⬝ᵥ y - φg ⬝ᵥ y / (φg ⬝ᵥ w) * (φh ⬝ᵥ w)]

/-- The `3 × 3` determinant of the values of three functionals at `y₁, y₂, y₃`. -/
def fhg3 (φf φh φg y₁ y₂ y₃ : V4) : ℝ :=
  (φf ⬝ᵥ y₁) * ((φh ⬝ᵥ y₂) * (φg ⬝ᵥ y₃) - (φh ⬝ᵥ y₃) * (φg ⬝ᵥ y₂))
    - (φf ⬝ᵥ y₂) * ((φh ⬝ᵥ y₁) * (φg ⬝ᵥ y₃) - (φh ⬝ᵥ y₃) * (φg ⬝ᵥ y₁))
    + (φf ⬝ᵥ y₃) * ((φh ⬝ᵥ y₁) * (φg ⬝ᵥ y₂) - (φh ⬝ᵥ y₂) * (φg ⬝ᵥ y₁))

/-- The plane curve of a chart. -/
noncomputable def Xc (φf φh φg : V4) (v : ℝ → V4) (t : ℝ) : Fin 2 → ℝ :=
  ![φf ⬝ᵥ v t / (φg ⬝ᵥ v t), φh ⬝ᵥ v t / (φg ⬝ᵥ v t)]

theorem continuous_Fmap (φf φh φg w : V4) : Continuous (Fmap φf φh φg w) := by
  unfold Fmap
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

theorem Fmap_neg (φf φh φg w a : V4) : Fmap φf φh φg w (-a) = -Fmap φf φh φg w a := by
  ext i; fin_cases i <;> simp [Fmap, dotProduct_neg] <;> ring

theorem Fmap_smul (φf φh φg w a : V4) (c : ℝ) :
    Fmap φf φh φg w (c • a) = c • Fmap φf φh φg w a := by
  ext i; fin_cases i <;> simp [Fmap, dotProduct_smul] <;> ring

theorem Fmap_sub_smul_self (φf φh φg w a : V4) (c : ℝ) (hw : φg ⬝ᵥ w ≠ 0) :
    Fmap φf φh φg w (a - c • w) = Fmap φf φh φg w a := by
  ext i; fin_cases i <;> simp [Fmap, dotProduct_sub, dotProduct_smul] <;> field_simp <;> ring

theorem det2_Fmap (φf φh φg w a b : V4) (hw : φg ⬝ᵥ w ≠ 0) :
    dens_det2 (Fmap φf φh φg w a) (Fmap φf φh φg w b) = fhg3 φf φh φg a b w / (φg ⬝ᵥ w) := by
  simp [dens_det2, Fmap, fhg3]
  field_simp
  ring

theorem orient_Xc (φf φh φg : V4) (v : ℝ → V4) (r₁ r₂ r₃ : ℝ) (h₁ : φg ⬝ᵥ v r₁ ≠ 0)
    (h₂ : φg ⬝ᵥ v r₂ ≠ 0) (h₃ : φg ⬝ᵥ v r₃ ≠ 0) :
    orient (Xc φf φh φg v r₁) (Xc φf φh φg v r₂) (Xc φf φh φg v r₃) =
      fhg3 φf φh φg (v r₁) (v r₂) (v r₃) / ((φg ⬝ᵥ v r₁) * (φg ⬝ᵥ v r₂) * (φg ⬝ᵥ v r₃)) := by
  simp [orient, Xc, fhg3]
  field_simp
  ring

theorem Xc_sub (φf φh φg : V4) (v : ℝ → V4) (r s : ℝ) (hr : φg ⬝ᵥ v r ≠ 0)
    (hs : φg ⬝ᵥ v s ≠ 0) :
    Xc φf φh φg v r - Xc φf φh φg v s = (φg ⬝ᵥ v r)⁻¹ • Fmap φf φh φg (v s) (v r) := by
  ext i; fin_cases i <;> simp [Xc, Fmap] <;> field_simp


theorem det4_mulVec (M : Matrix (Fin 4) (Fin 4) ℝ) (a b c d : V4) :
    det4 (M *ᵥ a) (M *ᵥ b) (M *ᵥ c) (M *ᵥ d) = M.det * det4 a b c d := by
  unfold det4
  rw [← Matrix.det_mul]
  congr 1
  ext i j
  fin_cases j <;> simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem det4_e012 (y : V4) :
    det4 (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1) y = y 3 := by
  simp [dens_det4_eq]

theorem det4_e0 (p q r : V4) : det4 (Pi.single 0 1) p q r =
    p 1 * (q 2 * r 3 - q 3 * r 2) - q 1 * (p 2 * r 3 - p 3 * r 2) + r 1 * (p 2 * q 3 - p 3 * q 2) := by
  simp [dens_det4_eq]

theorem det4_zero_left (b c d : V4) : det4 0 b c d = 0 := by
  simp [dens_det4_eq]

theorem det4_smul_left_dup (μ : ℝ) (b c d : V4) : det4 (μ • b) b c d = 0 := by
  simp [dens_det4_eq]; ring

theorem exists_two_ne {l r : ℝ} (hlr : l < r) (x y : ℝ) :
    ∃ a ∈ Ioo l r, ∃ b ∈ Ioo l r, a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ a ≠ b := by
  obtain ⟨a, ha, ha'⟩ := (Ioo_infinite hlr).exists_notMem_finset {x, y}
  obtain ⟨b, hb, hb'⟩ := (Ioo_infinite hlr).exists_notMem_finset {x, y, a}
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha' hb'
  exact ⟨a, ha, b, hb, ha'.1, ha'.2, hb'.1, hb'.2.1, fun h => hb'.2.2 h.symm⟩

theorem dens_v_ne_zero {l r : ℝ} {v : ℝ → V4} (h4 : FourIndep (Ioo l r) v) {s : ℝ}
    (hs : s ∈ Ioo l r) : v s ≠ 0 := by
  have hlr : l < r := hs.1.trans hs.2
  obtain ⟨t, ht, hts⟩ := (Ioo_infinite hlr).exists_notMem_finset {s}
  simp only [Finset.mem_singleton] at hts
  obtain ⟨a, ha, b, hb, has, hat, hbs, hbt, hab⟩ := exists_two_ne hlr s t
  intro h0
  apply h4 s hs t ht a ha b hb (Ne.symm hts) (Ne.symm has) (Ne.symm hbs) (Ne.symm hat)
    (Ne.symm hbt) hab
  rw [h0, det4_zero_left]

theorem dens_proj_ne_zero {l r : ℝ} {v : ℝ → V4} (h4 : FourIndep (Ioo l r) v) {s t : ℝ}
    (hs : s ∈ Ioo l r) (ht : t ∈ Ioo l r) (hst : t ≠ s) : proj v s t ≠ 0 := by
  have hlr : l < r := hs.1.trans hs.2
  obtain ⟨a, ha, b, hb, has, hat, hbs, hbt, hab⟩ := exists_two_ne hlr s t
  intro h0
  have hvt : v t = ((v t ⬝ᵥ v s) / (v s ⬝ᵥ v s)) • v s := by
    rw [proj, sub_eq_zero] at h0; exact h0
  apply h4 t ht s hs a ha b hb hst (Ne.symm hat) (Ne.symm hbt) (Ne.symm has) (Ne.symm hbs) hab
  rw [hvt, det4_smul_left_dup]

theorem proj_dot_self_pos {v : ℝ → V4} {s t : ℝ} (h : proj v s t ≠ 0) :
    0 < proj v s t ⬝ᵥ proj v s t :=
  lt_of_le_of_ne (dot_self_nonneg _) fun h0 => h (dotProduct_self_eq_zero.1 h0.symm)

theorem proj_eq_smul_unitDir {v : ℝ → V4} {s t : ℝ} (h : proj v s t ≠ 0) :
    proj v s t = Real.sqrt (proj v s t ⬝ᵥ proj v s t) • unitDir v s t := by
  rw [unitDir, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 (proj_dot_self_pos h)).ne', one_smul]

theorem unitDir_mem {v : ℝ → V4} {s t : ℝ} (hs : v s ≠ 0) (h : proj v s t ≠ 0) :
    unitDir v s t ⬝ᵥ unitDir v s t = 1 ∧ unitDir v s t ⬝ᵥ v s = 0 := by
  have hp := proj_dot_self_pos h
  have hss : v s ⬝ᵥ v s ≠ 0 := fun h0 => hs (dotProduct_self_eq_zero.1 h0)
  constructor
  · rw [unitDir, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← mul_inv, Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  · have h0 : proj v s t ⬝ᵥ v s = 0 := by
      rw [proj, sub_dotProduct, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hss, sub_self]
    rw [unitDir, smul_dotProduct, h0, smul_zero]


/-- One chart: projecting from the center `v c` to an affine plane gives
a plane curve on `Ioo α β` satisfying the hypothesis of `planar_countable`; off a countable set
its planar tangents are the images of the one-sided limits of `unitDir v s` under a linear map
`F` whose `2 × 2` minors are `κ · det4 (v c) a b (v s)`. -/
theorem chart {l r : ℝ} {v : ℝ → V4} (hv : ContinuousOn v (Ioo l r))
    (h4 : FourIndep (Ioo l r) v) {α β : ℝ} (hJ : Ioo α β ⊆ Ioo l r) {c a₁ a₂ a₃ : ℝ}
    (hc : c ∈ Ioo l r) (h₁ : a₁ ∈ Ioo l r) (h₂ : a₂ ∈ Ioo l r) (h₃ : a₃ ∈ Ioo l r)
    (d01 : c ≠ a₁) (d02 : c ≠ a₂) (d03 : c ≠ a₃) (d12 : a₁ ≠ a₂) (d13 : a₁ ≠ a₃)
    (d23 : a₂ ≠ a₃) (hcJ : c ∉ Ioo α β) (h₁J : a₁ ∉ Ioo α β) (h₂J : a₂ ∉ Ioo α β) :
    ∃ C : Set ℝ, C.Countable ∧ ∀ s ∈ Ioo α β, ∃ F : V4 → Fin 2 → ℝ, Continuous F ∧
      (∀ a, F (-a) = -F a) ∧ (∃ κ ≠ 0, ∀ a b, dens_det2 (F a) (F b) = κ * det4 (v c) a b (v s)) ∧
      (s ∉ C → ∃ K, Tendsto (fun t => unit2 (F (unitDir v s t))) (𝓝[>] s) (𝓝 K) ∧
        Tendsto (fun t => unit2 (F (unitDir v s t))) (𝓝[<] s) (𝓝 (-K))) := by
  obtain ⟨M, hMdet, hM0, hM1, hM2⟩ : ∃ M : Matrix (Fin 4) (Fin 4) ℝ, M.det ≠ 0 ∧
      M *ᵥ v c = Pi.single 0 1 ∧ M *ᵥ v a₁ = Pi.single 1 1 ∧ M *ᵥ v a₂ = Pi.single 2 1 := by
    set B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => ![v c, v a₁, v a₂, v a₃] j i
    have hB : B.det ≠ 0 := h4 c hc a₁ h₁ a₂ h₂ a₃ h₃ d01 d02 d03 d12 d13 d23
    have hMB : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.2 hB)
    have hMdet : B⁻¹.det ≠ 0 := by
      have := congrArg Matrix.det hMB
      rw [Matrix.det_mul, Matrix.det_one] at this
      exact left_ne_zero_of_mul_eq_one this
    have hMcol : ∀ j, B⁻¹ *ᵥ (![v c, v a₁, v a₂, v a₃] j) = Pi.single j 1 := by
      intro j
      have : B *ᵥ Pi.single j 1 = ![v c, v a₁, v a₂, v a₃] j := by
        rw [Matrix.mulVec_single_one]; ext i; rfl
      rw [← this, Matrix.mulVec_mulVec, hMB, Matrix.one_mulVec]
    exact ⟨B⁻¹, hMdet, hMcol 0, hMcol 1, hMcol 2⟩
  have hvJ := hv.mono hJ
  have hd : ∀ φ : V4, ContinuousOn (fun t => φ ⬝ᵥ v t) (Ioo α β) := fun φ =>
    (continuous_const.dotProduct continuous_id).comp_continuousOn hvJ
  -- the chart functional
  have hx3 : ∀ t, M 3 ⬝ᵥ v t = M.det * det4 (v c) (v a₁) (v a₂) (v t) := by
    intro t; rw [← det4_mulVec, hM0, hM1, hM2, det4_e012]; rfl
  have hx3ne : ∀ t ∈ Ioo α β, M 3 ⬝ᵥ v t ≠ 0 := by
    intro t ht
    rw [hx3]
    refine mul_ne_zero hMdet (h4 c hc a₁ h₁ a₂ h₂ t (hJ ht) d01 d02 ?_ d12 ?_ ?_)
    · rintro rfl; exact hcJ ht
    · rintro rfl; exact h₁J ht
    · rintro rfl; exact h₂J ht
  obtain ⟨ε, hε, hεpos⟩ := exists_sign isPreconnected_Ioo (hd (M 3)) hx3ne
  -- the orientation sign
  set T := {p : ℝ × ℝ × ℝ | α < p.1 ∧ p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧ p.2.2 < β} with hT
  have hT1 : MapsTo (fun p : ℝ × ℝ × ℝ => p.1) T (Ioo α β) := fun p hp =>
    ⟨hp.1, hp.2.1.trans (hp.2.2.1.trans hp.2.2.2)⟩
  have hT2 : MapsTo (fun p : ℝ × ℝ × ℝ => p.2.1) T (Ioo α β) := fun p hp =>
    ⟨hp.1.trans hp.2.1, hp.2.2.1.trans hp.2.2.2⟩
  have hT3 : MapsTo (fun p : ℝ × ℝ × ℝ => p.2.2) T (Ioo α β) := fun p hp =>
    ⟨hp.1.trans (hp.2.1.trans hp.2.2.1), hp.2.2.2⟩
  have hcontT : ContinuousOn
      (fun p : ℝ × ℝ × ℝ => ε * M.det * det4 (v c) (v p.1) (v p.2.1) (v p.2.2)) T := by
    refine continuousOn_const.mul (continuous_det4.comp_continuousOn
      (f := fun p : ℝ × ℝ × ℝ => (v c, v p.1, v p.2.1, v p.2.2)) ?_)
    refine continuousOn_const.prodMk (ContinuousOn.prodMk ?_ (ContinuousOn.prodMk ?_ ?_))
    · exact hvJ.comp continuous_fst.continuousOn hT1
    · exact hvJ.comp (continuous_fst.comp continuous_snd).continuousOn hT2
    · exact hvJ.comp (continuous_snd.comp continuous_snd).continuousOn hT3
  have hneT : ∀ p ∈ T, ε * M.det * det4 (v c) (v p.1) (v p.2.1) (v p.2.2) ≠ 0 := by
    intro p hp
    refine mul_ne_zero (mul_ne_zero hε hMdet) (h4 c hc p.1 (hJ (hT1 hp)) p.2.1 (hJ (hT2 hp))
      p.2.2 (hJ (hT3 hp)) ?_ ?_ ?_ hp.2.1.ne (hp.2.1.trans hp.2.2.1).ne hp.2.2.1.ne)
    · intro h; exact hcJ (h ▸ hT1 hp)
    · intro h; exact hcJ (h ▸ hT2 hp)
    · intro h; exact hcJ (h ▸ hT3 hp)
  obtain ⟨σ, hσ, hσpos⟩ := exists_sign (convex_T α β).isPreconnected hcontT hneT
  -- the plane curve
  set φf : V4 := σ • M 1
  set φh : V4 := M 2
  set φg : V4 := ε • M 3
  have hfhg : ∀ y₁ y₂ y₃, fhg3 φf φh φg y₁ y₂ y₃ = σ * ε * M.det * det4 (v c) y₁ y₂ y₃ := by
    intro y₁ y₂ y₃
    rw [mul_assoc (σ * ε), ← det4_mulVec, hM0, det4_e0]
    simp only [fhg3, φf, φh, φg, smul_dotProduct, smul_eq_mul, Matrix.mulVec]
    ring
  have hg : ∀ t ∈ Ioo α β, 0 < φg ⬝ᵥ v t := fun t ht => by
    simpa [φg, smul_dotProduct] using hεpos t ht
  set X := Xc φf φh φg v
  have hXc : ContinuousOn X (Ioo α β) := by
    refine continuousOn_pi.2 fun i => ?_
    fin_cases i
    · exact (hd φf).div (hd φg) fun t ht => (hg t ht).ne'
    · exact (hd φh).div (hd φg) fun t ht => (hg t ht).ne'
  have hO : ∀ r₁ ∈ Ioo α β, ∀ r₂ ∈ Ioo α β, ∀ r₃ ∈ Ioo α β, r₁ < r₂ → r₂ < r₃ →
      0 < orient (X r₁) (X r₂) (X r₃) := by
    intro r₁ hr₁ r₂ hr₂ r₃ hr₃ h12 h23
    rw [orient_Xc _ _ _ _ _ _ _ (hg _ hr₁).ne' (hg _ hr₂).ne' (hg _ hr₃).ne', hfhg]
    have := hσpos (r₁, r₂, r₃) ⟨hr₁.1, h12, h23, hr₃.2⟩
    refine div_pos ?_ (mul_pos (mul_pos (hg _ hr₁) (hg _ hr₂)) (hg _ hr₃))
    simp only at this
    linarith [show σ * (ε * M.det * det4 (v c) (v r₁) (v r₂) (v r₃)) =
      σ * ε * M.det * det4 (v c) (v r₁) (v r₂) (v r₃) by ring]
  refine ⟨_, planar_countable hXc hO, fun s hs => ⟨Fmap φf φh φg (v s), continuous_Fmap _ _ _ _,
    Fmap_neg _ _ _ _, ⟨σ * ε * M.det / (φg ⬝ᵥ v s),
      div_ne_zero (mul_ne_zero (mul_ne_zero hσ hε) hMdet) (hg s hs).ne', fun a b => ?_⟩,
    fun hsC => ?_⟩⟩
  · rw [det2_Fmap _ _ _ _ _ _ (hg s hs).ne', hfhg]; ring
  obtain ⟨K, hKR, hKL⟩ : ∃ K, PlanarSmoothAt X s K := by
    by_contra h; exact hsC ⟨hs, h⟩
  have heq : ∀ᶠ t in 𝓝[≠] s,
      unit2 (X t - X s) = unit2 (Fmap φf φh φg (v s) (unitDir v s t)) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioo_mem_nhds hs.1 hs.2)]
      with t hts htJ
    have hp := dens_proj_ne_zero h4 (hJ hs) (hJ htJ) hts
    have e1 : Fmap φf φh φg (v s) (v t) = Fmap φf φh φg (v s) (proj v s t) := by
      rw [proj, Fmap_sub_smul_self _ _ _ _ _ _ (hg s hs).ne']
    rw [Xc_sub _ _ _ v t s (hg t htJ).ne' (hg s hs).ne', e1, proj_eq_smul_unitDir hp, Fmap_smul,
      smul_smul, unit2_smul_of_pos (mul_pos (inv_pos.2 (hg t htJ))
        (Real.sqrt_pos.2 (proj_dot_self_pos hp)))]
  exact ⟨K, hKR.congr' (nhdsWithin_mono _ (fun x hx => ne_of_gt hx) heq),
    hKL.congr' (nhdsWithin_mono _ (fun x hx => ne_of_lt hx) heq)⟩

end BKP
