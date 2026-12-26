import CommonDisk.Family
open Real Set Filter Topology

/-- Uniform margin, stable under small changes of the two radii. -/
lemma core {α : ℝ} (h0 : 0 < α) (h1 : α < 1/2) :
    ∃ a b δ ε m : ℝ, 0 < ε ∧ ε < a ∧ a + ε < 1 ∧ 1 < b - ε ∧ 0 < δ ∧ δ < α ∧ m < α*π ∧
      (α-δ)*π ≤ m ∧
      ∀ a' b' : ℝ, |a'-a| < ε → |b'-b| < ε → ∀ x y : ℝ, 0 ≤ x → cos (π*α) ≤ x + y →
        (α-δ) * arccos ((x*a'^2+y)/a') + (1-α+δ) * arccos ((x*b'^2+y)/b') ≤ m := by
  have hp := pi_pos
  obtain ⟨a, b, ha0, ha1, hb1, haκ, hPQ, hx⟩ := params h0 h1
  have hfam := @family_lt α a b h0 h1 ha0 ha1 hb1 haκ hPQ hx
  have hκ0 : 0 < cos (π*α) := by linarith [cos_gt_chord h0 h1]
  set κ := cos (π*α) with hκ
  clear_value κ
  have hb0 : 0 < b := by linarith
  have hb2 : 0 < b^2-1 := by nlinarith
  have ha2 : 0 < 1-a^2 := by nlinarith
  have hκb : κ < b := by linarith
  set x0 := (b-κ)/(b^2-1) with hx0
  set x1 := (a+κ)/(1-a^2) with hx1
  have h01 : x0 < x1 := by
    rw [hx0, hx1, div_lt_div_iff₀ hb2 ha2]
    have e : α * (1-a^2) * b = (1-α) * (b^2-1) * a := by
      have := hPQ; field_simp at this; linarith
    have h2 := mul_lt_mul_of_pos_right hx hb2
    have : α * b * ((b-κ)*(1-a^2)) < α * b * ((a+κ)*(b^2-1)) := by
      have e2 : α * b * ((b-κ)*(1-a^2)) = (1-α)*a*(b-κ)*(b^2-1) := by
        linear_combination (b-κ) * e
      rw [e2]; linarith
    exact lt_of_mul_lt_mul_left this (by positivity)
  have hx00 : 0 < x0 := div_pos (by linarith) hb2
  obtain ⟨X, hX0, hX1⟩ := exists_between h01
  have hXp : 0 < X := hx00.trans hX0
  let F : ℝ × ℝ → ℝ → ℝ × ℝ := fun p x => ((κ + x*(p.1^2-1))/p.1, (κ + x*(p.2^2-1))/p.2)
  let G : ℝ → ℝ × ℝ → ℝ → ℝ := fun δ p x =>
    (α-δ) * arccos (F p x).1 + (1-α+δ) * arccos (F p x).2
  have hlt : ∀ x ∈ Icc 0 X, G 0 (a,b) x < α*π := by
    intro x hxI
    have eA : (κ + x*(a^2-1))/a = (κ - x*(1-a^2))/a := by ring
    simp only [G, F, sub_zero, add_zero, eA]
    by_cases hB : (κ + x*(b^2-1))/b ≤ 1
    · exact hfam hxI.1 hB
    · push Not at hB
      rw [arccos_of_one_le hB.le, mul_zero, add_zero]
      refine mul_lt_mul_of_pos_left (lt_of_le_of_ne (arccos_le_pi _) fun h => ?_) h0
      rw [arccos_eq_pi, div_le_iff₀ ha0] at h
      have : x < x1 := hxI.2.trans_lt hX1
      rw [hx1, lt_div_iff₀ ha2] at this
      linarith
  have hGc : ∀ δ x, ContinuousAt (fun z : (ℝ×ℝ)×ℝ => G δ z.1 z.2) ((a,b),x) := by
    intro δ x
    have c1 : ContinuousAt (fun z : (ℝ×ℝ)×ℝ => (κ + z.2*(z.1.1^2-1))/z.1.1) ((a,b),x) :=
      ContinuousAt.div (by fun_prop) (by fun_prop) ha0.ne'
    have c2 : ContinuousAt (fun z : (ℝ×ℝ)×ℝ => (κ + z.2*(z.1.2^2-1))/z.1.2) ((a,b),x) :=
      ContinuousAt.div (by fun_prop) (by fun_prop) hb0.ne'
    exact (continuousAt_const.mul (continuous_arccos.continuousAt.comp c1)).add
      (continuousAt_const.mul (continuous_arccos.continuousAt.comp c2))
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hXp.le)
    (f := G 0 (a,b)) (fun x _ => ((hGc 0 x).comp (f := fun x : ℝ => (((a,b),x) : (ℝ×ℝ)×ℝ))
      (by fun_prop)).continuousWithinAt)
  set m0 := G 0 (a,b) z with hm0
  have hm0' : m0 < α*π := hlt z hz
  clear_value m0
  set d := α*π - m0 with hd
  have hd0 : 0 < d := by linarith
  set δ := min (α/2) (d/(4*π)) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by positivity)
  have hδα : δ < α := (min_le_left _ _).trans_lt (by linarith)
  have hδd : δ*π ≤ d/4 := by
    have : δ ≤ d/(4*π) := min_le_right _ _
    calc δ*π ≤ d/(4*π)*π := by gcongr
      _ = d/4 := by field_simp
  clear_value δ
  have hG1 : ∀ x ∈ Icc 0 X, G δ (a,b) x < m0 + d/2 := by
    intro x hxI
    have k1 : G 0 (a,b) x ≤ m0 := by rw [hm0]; exact hmax hxI
    have k2 : G δ (a,b) x = G 0 (a,b) x
      - δ * arccos (F (a,b) x).1 + δ * arccos (F (a,b) x).2 := by simp only [G]; ring
    have k3 := mul_nonneg hδ0.le (arccos_nonneg (F (a,b) x).1)
    have k4 := mul_le_mul_of_nonneg_left (arccos_le_pi (F (a,b) x).2) hδ0.le
    linarith
  have ev1 : ∀ᶠ p : ℝ×ℝ in 𝓝 (a,b), ∀ x ∈ Icc 0 X, G δ p x < m0 + d/2 :=
    isCompact_Icc.eventually_forall_of_forall_eventually
      (fun x hxI => (hGc δ x).eventually_lt continuousAt_const (hG1 x hxI))
  have ev2 : ∀ᶠ p : ℝ×ℝ in 𝓝 (a,b), p.2 < X*(p.2^2-1) + κ := by
    have : b < X*(b^2-1)+κ := by
      rw [hx0, div_lt_iff₀ hb2] at hX0; linarith
    exact ContinuousAt.eventually_lt (f := fun p : ℝ×ℝ => p.2)
      (g := fun p : ℝ×ℝ => X*(p.2^2-1)+κ) (by fun_prop) (by fun_prop) this
  obtain ⟨ε1, hε1, hball⟩ := Metric.eventually_nhds_iff.1 (ev1.and ev2)
  set ε := min ε1 (min (a/2) (min ((1-a)/2) ((b-1)/2))) with hε
  have l1 : ε ≤ ε1 := min_le_left _ _
  have l2 : ε ≤ a/2 := (min_le_right _ _).trans (min_le_left _ _)
  have l3 : ε ≤ (1-a)/2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have l4 : ε ≤ (b-1)/2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε0 : 0 < ε :=
    lt_min hε1 (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  clear_value ε
  refine ⟨a, b, δ, ε, max (m0+d/2) ((α-δ)*π), hε0, by linarith, by linarith, by linarith, hδ0,
    hδα, max_lt (by linarith) (by nlinarith), le_max_right _ _, ?_⟩
  intro a' b' ha' hb' x y hx' hxy
  have hd' : dist (a',b') (a,b) < ε1 := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt (ha'.trans_le l1) (hb'.trans_le l1)
  obtain ⟨q1, q2⟩ := hball hd'
  simp only at q2
  have ha'0 : 0 < a' := by have := abs_lt.1 ha'; linarith
  have hb'1 : 1 < b' := by have := abs_lt.1 hb'; linarith
  have hb'0 : 0 < b' := by linarith
  have cA : arccos ((x*a'^2+y)/a') ≤ arccos (F (a',b') x).1 :=
    antitone_arccos (by simp only [F]; exact div_le_div_of_nonneg_right (by linarith) ha'0.le)
  have cB : arccos ((x*b'^2+y)/b') ≤ arccos (F (a',b') x).2 :=
    antitone_arccos (by simp only [F]; exact div_le_div_of_nonneg_right (by linarith) hb'0.le)
  have p1 : 0 ≤ α-δ := by linarith
  have p2 : 0 ≤ 1-α+δ := by linarith
  by_cases hxX : x ≤ X
  · refine le_trans ?_ (le_max_left _ _)
    have := q1 x ⟨hx', hxX⟩
    simp only [G] at this
    have := mul_le_mul_of_nonneg_left cA p1
    have := mul_le_mul_of_nonneg_left cB p2
    linarith
  · refine le_trans ?_ (le_max_right _ _)
    push Not at hxX
    have : 1 ≤ (F (a',b') x).2 := by
      simp only [F]; rw [le_div_iff₀ hb'0]
      have : X*(b'^2-1) ≤ x*(b'^2-1) := by gcongr; nlinarith
      linarith
    have z1 : arccos ((x*b'^2+y)/b') = 0 :=
      le_antisymm (cB.trans (arccos_of_one_le this).le) (arccos_nonneg _)
    rw [z1, mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_left (arccos_le_pi _) p1
