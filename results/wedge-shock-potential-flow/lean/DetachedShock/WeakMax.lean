import DetachedShock.Reflection
import DetachedShock.Calculus

/-! # The comparison function and the weak minimum principle

`u = ϕ - ϕ_q`, `ϕ_q = -|ξ|²/2 + q · ξ + ϕ₁(0)`, with `q` along the wedge. The minimum of `u` over the
closure of `Ω` is attained on the boundary without the relative interior of the wedge. Instead of the strong
maximum principle and Hopf's lemma, `u` is perturbed by `-ε (n · ξ + |ξ|²/2)`, `n` the normal of the
wedge: that makes the equation and the slip condition strict at once. -/

open Set Filter Topology Complex

namespace DetachedShock
namespace FlowCore

variable {D : Data} {θ : ℝ} (F : FlowCore D θ)

/-- The comparison function `ϕ - ϕ_q`. -/
noncomputable def cmp (q x : ℂ) : ℝ :=
  F.φ x + normSq x / 2 - dot q x - D.φ₁ 0

/-- The boundary without the relative interior of the wedge. -/
def rest : Set ℂ := insert F.P₁ (insert F.P₂ F.Γshock) ∪ F.Γsonic ∪ segment ℝ F.P₂ 0

theorem hasDeriv_sq (x : ℂ) : HasFDerivAt (fun y : ℂ => normSq y / 2) (dotL x) x := by
  have h1 := (reCLM.hasFDerivAt (x := x)).pow 2
  have h2 := (imCLM.hasFDerivAt (x := x)).pow 2
  have h3 := (h1.add h2).const_mul (1 / 2 : ℝ)
  refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_fderiv ?_
  · simp [normSq_apply]; ring
  · refine ContinuousLinearMap.ext fun e => ?_
    simp [dot]; ring

theorem hasDeriv_cmp (q : ℂ) {x : ℂ} (hx : x ∈ F.Ω) :
    HasFDerivAt (F.cmp q) (dotL (F.V x + x - q)) x := by
  have h := (((F.hasDeriv x hx).add (hasDeriv_sq x)).sub (dotL q).hasFDerivAt).sub_const (D.φ₁ 0)
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq ?_
  · refine ContinuousLinearMap.ext fun e => ?_
    simp [dot]; ring
  · exact Eventually.of_forall fun y => by simp [cmp]

theorem continuousOn_cmp (q : ℂ) : ContinuousOn (F.cmp q) (closure F.Ω) := by
  have h1 : Continuous fun x : ℂ => normSq x / 2 := continuous_normSq.div_const 2
  have h2 : Continuous fun x : ℂ => dot q x := by unfold dot; fun_prop
  exact ((F.φ_cont.add h1.continuousOn).sub h2.continuousOn).sub continuousOn_const

theorem isCompact_closure : IsCompact (closure F.Ω) := F.bounded.isCompact_closure

theorem shock_image : insert F.P₁ (insert F.P₂ F.Γshock) = F.σ '' Icc 0 1 := by
  rw [F.σ_image, ← F.σ_zero, ← F.σ_one, ← image_insert_eq, ← image_insert_eq]
  congr 1
  rw [← Ioc_insert_left zero_le_one, ← Ioo_insert_right zero_lt_one]

theorem isClosed_segment (a b : ℂ) : IsClosed (segment ℝ a b) := by
  rw [segment_eq_image_lineMap]
  exact (isCompact_Icc.image (by fun_prop)).isClosed

theorem isCompact_shock : IsCompact (insert F.P₁ (insert F.P₂ F.Γshock)) := by
  rw [F.shock_image]; exact isCompact_Icc.image_of_continuousOn F.σ_cont

theorem isClosed_rest : IsClosed F.rest :=
  (F.isCompact_shock.isClosed.union F.sonic_closed).union (isClosed_segment _ _)

theorem frontier_subset : frontier F.Ω ⊆ closure F.Ω := frontier_subset_closure

theorem shock_closure {x : ℂ} (hx : x ∈ F.Γshock) : x ∈ closure F.Ω :=
  F.frontier_subset (by rw [F.frontier_eq]; exact Or.inl (Or.inl (Or.inl hx)))

theorem sonic_closure {x : ℂ} (hx : x ∈ F.Γsonic) : x ∈ closure F.Ω :=
  F.frontier_subset (by rw [F.frontier_eq]; exact Or.inl (Or.inl (Or.inr hx)))

theorem wedge_closure {x : ℂ} (hx : x ∈ segment ℝ 0 (F.T₄ * wedgeDir θ : ℂ)) :
    x ∈ closure F.Ω :=
  F.frontier_subset (by rw [F.frontier_eq]; exact Or.inl (Or.inr hx))

theorem sym_closure {x : ℂ} (hx : x ∈ segment ℝ F.P₂ 0) : x ∈ closure F.Ω :=
  F.frontier_subset (by rw [F.frontier_eq]; exact Or.inr hx)

theorem P₂_closure : F.P₂ ∈ closure F.Ω := F.sym_closure (left_mem_segment _ _ _)

theorem rest_subset : F.rest ⊆ closure F.Ω := by
  rintro x (((rfl | rfl | h) | h) | h)
  · exact F.sonic_closure F.P₁_mem
  · exact F.P₂_closure
  · exact F.shock_closure h
  · exact F.sonic_closure h
  · exact F.sym_closure h

theorem isCompact_rest : IsCompact F.rest :=
  F.isCompact_closure.of_isClosed_subset F.isClosed_rest F.rest_subset

theorem P₂_mem_rest : F.P₂ ∈ F.rest := Or.inr (left_mem_segment _ _ _)

/-- A point of the closed wedge segment is `T (cos θ, sin θ)`, `0 ≤ T ≤ T₄`. -/
theorem mem_wedge {x : ℂ} (hx : x ∈ segment ℝ 0 (F.T₄ * wedgeDir θ : ℂ)) :
    ∃ t ∈ Icc (0 : ℝ) 1, x = (t * F.T₄ : ℝ) * wedgeDir θ := by
  rw [segment_eq_image] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  exact ⟨t, ht, by simp [mul_assoc]⟩

theorem dot_normal_dir (θ t : ℝ) : dot (wedgeNormal θ) (t * wedgeDir θ) = 0 := by
  simp [dot, wedgeNormal, wedgeDir]; ring

theorem normSq_wedgeNormal (θ : ℝ) : normSq (wedgeNormal θ) = 1 := by
  rw [normSq_apply]; simp only [wedgeNormal]
  linear_combination Real.sin_sq_add_cos_sq θ

/-- At a wedge point outside `rest` the wedge normal points into `Ω`. -/
theorem wedge_direction {x : ℂ} (hx : x ∈ segment ℝ 0 (F.T₄ * wedgeDir θ : ℂ))
    (hr : x ∉ F.rest) : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • wedgeNormal θ ∈ F.Ω := by
  have hx0 : dot (wedgeNormal θ) x = 0 := by
    obtain ⟨t, -, rfl⟩ := F.mem_wedge hx
    exact dot_normal_dir _ _
  refine normal_into F.isOpen (normSq_wedgeNormal θ) (F.wedge_closure hx)
    (fun y hy => by rw [hx0]; exact (F.subset_Lam hy).2) ?_
  filter_upwards [F.isClosed_rest.isOpen_compl.mem_nhds hr] with y hy hyf
  rw [F.frontier_eq] at hyf
  rcases hyf with ((h | h) | h) | h
  · exact absurd (Or.inl (Or.inl (Or.inr (Or.inr h)))) hy
  · exact absurd (Or.inl (Or.inr h)) hy
  · obtain ⟨t, -, rfl⟩ := F.mem_wedge h
    rw [hx0]; exact dot_normal_dir _ _
  · exact absurd (Or.inr h) hy

/-- **Interior points.** `u - ε (n · ξ + |ξ|²/2)` has no local minimum in `Ω`. -/
theorem no_interior_min (q n : ℂ) {ε : ℝ} (hε : 0 < ε) {x : ℂ} (hx : x ∈ F.Ω)
    (hmin : IsLocalMin (fun y => F.cmp q y - ε * (dot n y + normSq y / 2)) x) : False := by
  set H := fderiv ℝ (fderiv ℝ F.φ) x with hH
  -- nonnegative second differences in every direction
  have hdir : ∀ e : ℂ, ε * normSq e ≤ H e e + normSq e := by
    intro e
    have hcont : Tendsto (fun t : ℝ => x + t • e) (𝓝 0) (𝓝 x) := by
      have : Continuous fun t : ℝ => x + t • e := by fun_prop
      simpa using this.tendsto 0
    have h := second_deriv_nonneg (e := e) (F.contDiff x hx)
      ((1 - ε) * dot x e - dot q e - ε * dot n e) ((1 - ε) * (normSq e / 2)) (by
        filter_upwards [hcont.eventually hmin] with t ht
        simp only [cmp, normSq_apply, dot, add_re, add_im, real_smul, re_ofReal_mul,
          im_ofReal_mul, zero_smul, add_zero] at ht ⊢
        ring_nf at ht ⊢
        linarith)
    rw [← hH] at h
    linarith
  set p := F.V x
  set c := D.cSq (normSq p) (F.φ x)
  have hsymm : H 1 I = H I 1 :=
    ((F.contDiff x hx).isSymmSndFDerivAt (by simp)).eq 1 I
  have hexp : ∀ a b : ℝ, H ⟨a, b⟩ ⟨a, b⟩
      = a ^ 2 * H 1 1 + 2 * (a * b) * H 1 I + b ^ 2 * H I I := by
    intro a b
    have : (⟨a, b⟩ : ℂ) = a • (1 : ℂ) + b • I := by
      apply Complex.ext <;> simp
    rw [this]
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply,
      smul_eq_mul, ← hsymm]
    ring
  have he := F.equation x hx
  have hell := F.elliptic x (subset_closure hx) (fun h => by
    have : x ∈ frontier F.Ω := by rw [F.frontier_eq]; exact Or.inl (Or.inl (Or.inr h))
    rw [F.isOpen.frontier_eq] at this
    exact this.2 hx)
  have h1 := hdir 1
  have h2 := hdir I
  have h3 := hdir ⟨-p.im, p.re⟩
  rw [hexp] at h3
  rw [map_one] at h1
  rw [normSq_I] at h2
  simp only [normSq_apply] at h3
  change normSq p < c at hell
  change (c - p.re ^ 2) * (H 1 1 + 1) - 2 * (p.re * p.im) * H 1 I
    + (c - p.im ^ 2) * (H I I + 1) = 0 at he
  have hc : p.re ^ 2 + p.im ^ 2 < c := by rw [normSq_apply] at hell; nlinarith
  have hpp : 0 ≤ ε * (p.re ^ 2 + p.im ^ 2) := by positivity
  have key : 0 < (c - (p.re ^ 2 + p.im ^ 2)) * ((H 1 1 + 1) + (H I I + 1)) :=
    mul_pos (by linarith) (by linarith)
  nlinarith

/-- **Weak minimum principle.** The minimum of `u` over the closure of `Ω` is attained on `rest`. -/
theorem exists_min_rest {q : ℂ} (hq : dot q (wedgeNormal θ) = 0) :
    ∃ y ∈ F.rest, ∀ x ∈ closure F.Ω, F.cmp q y ≤ F.cmp q x := by
  obtain ⟨y, hy, hymin⟩ := F.isCompact_rest.exists_isMinOn ⟨_, F.P₂_mem_rest⟩
    ((F.continuousOn_cmp q).mono F.rest_subset)
  refine ⟨y, hy, fun x hx => ?_⟩
  set h : ℂ → ℝ := fun y => dot (wedgeNormal θ) y + normSq y / 2 with hh
  have hhd : ∀ z, HasFDerivAt h (dotL (wedgeNormal θ + z)) z := by
    intro z
    have := (dotL (wedgeNormal θ)).hasFDerivAt (x := z) |>.add (hasDeriv_sq z)
    refine (this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_fderiv ?_
    · simp [hh]
    · refine ContinuousLinearMap.ext fun e => ?_
      simp [dot]; ring
  have hhc : Continuous h := continuous_iff_continuousAt.2 fun z => (hhd z).continuousAt
  obtain ⟨M, hM⟩ := F.isCompact_closure.exists_bound_of_continuousOn hhc.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x hx)
  have key : ∀ ε > 0, F.cmp q y ≤ F.cmp q x + 2 * M * ε := by
    intro ε hε
    obtain ⟨z, hz, hzmin⟩ := F.isCompact_closure.exists_isMinOn ⟨x, hx⟩
      ((F.continuousOn_cmp q).sub (hhc.continuousOn.const_smul ε))
    have hzr : z ∈ F.rest := by
      by_contra hzr
      by_cases hzO : z ∈ F.Ω
      · refine F.no_interior_min q (wedgeNormal θ) hε hzO ?_
        have := (hzmin.on_subset subset_closure).isLocalMin (F.isOpen.mem_nhds hzO)
        exact this
      · have hzf : z ∈ frontier F.Ω := by rw [F.isOpen.frontier_eq]; exact ⟨hz, hzO⟩
        rw [F.frontier_eq] at hzf
        rcases hzf with ((h1 | h1) | h1) | h1
        · exact hzr (Or.inl (Or.inl (Or.inr (Or.inr h1))))
        · exact hzr (Or.inl (Or.inr h1))
        · have hcone := F.wedge_direction h1 hzr
          have h2 := dir_nonneg (W := fun y => F.V y + y - q - (ε : ℂ) * (wedgeNormal θ + y))
            ((F.continuousOn_cmp q).sub (hhc.continuousOn.const_smul ε))
            (fun y hy => ((F.hasDeriv_cmp q hy).sub ((hhd y).const_smul ε)).congr_fderiv
              (ContinuousLinearMap.ext fun e => by simp [dot]; ring))
            (by have := F.V_cont; fun_prop) hz hcone (fun y hy => hzmin hy)
          have hVz : dot (F.V z) (wedgeNormal θ) = 0 := by
            refine F.slip_wedge z ?_
            rw [← insert_endpoints_openSegment] at h1
            rcases h1 with rfl | rfl | h1
            · exact absurd (Or.inr (right_mem_segment _ _ _)) hzr
            · exfalso
              exact hzr (Or.inl (Or.inr F.P₄_mem))
            · exact h1
          have hz0 : dot (wedgeNormal θ) z = 0 := by
            obtain ⟨t, -, rfl⟩ := F.mem_wedge h1
            exact dot_normal_dir _ _
          have hnn := normSq_wedgeNormal θ
          rw [normSq_apply] at hnn
          simp only [dot, add_re, add_im, sub_re, sub_im, re_ofReal_mul, im_ofReal_mul]
            at h2 hVz hz0 hq
          nlinarith
        · exact hzr (Or.inr h1)
    have h1 : F.cmp q y ≤ F.cmp q z := hymin hzr
    have h2 : F.cmp q z - ε * h z ≤ F.cmp q x - ε * h x := hzmin hx
    have h3 := abs_le.1 (hM x hx)
    have h4 := abs_le.1 (hM z hz)
    nlinarith
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have h5 := key (δ / (2 * M + 1)) (by positivity)
  have h6 : 2 * M * (δ / (2 * M + 1)) ≤ δ := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  linarith

end FlowCore
end DetachedShock
