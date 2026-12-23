import Gasull.Sol

/-! A family of solutions on one turn, continuous in start and parameter together. -/

open Set Filter Topology Real Metric
open scoped NNReal

namespace Gasull

/-- Clamp to `[-R, R]`. -/
noncomputable def cl (R μ : ℝ) : ℝ := max (-R) (min R μ)

theorem cl_abs {R : ℝ} (hR : 0 ≤ R) (μ : ℝ) : |cl R μ| ≤ R :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
theorem cl_eq {R μ : ℝ} (h : |μ| ≤ R) : cl R μ = μ := by
  have := abs_le.1 h
  rw [cl, min_eq_right this.2, max_eq_right this.1]
theorem cl_sub (R μ ν : ℝ) : |cl R μ - cl R ν| ≤ |μ - ν| := by
  have h1 := abs_max_sub_max_le_abs (min R μ) (min R ν) (-R)
  have h2 := abs_min_sub_min_le_max R μ R ν
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at h2
  unfold cl
  rw [max_comm (-R), max_comm (-R)]
  exact h1.trans h2

theorem exp_neg_sub {x y c : ℝ} (hx : c ≤ x) (hy : c ≤ y) :
    |exp (-x) - exp (-y)| ≤ exp (-c)*|x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun x : ℝ => exp (-x)) (s := Ici c)
    (C := exp (-c)) (fun z _ => by fun_prop) (fun z hz => by
      have : HasDerivAt (fun x : ℝ => exp (-x)) (-exp (-z)) z := by
        simpa using (hasDerivAt_neg z).exp
      rw [this.deriv, norm_neg, norm_eq_abs, abs_exp]
      exact exp_le_exp.2 (neg_le_neg hz)) (convex_Ici c) hy hx
  simpa [norm_eq_abs] using h

/-- Right side in logarithmic form, clamped below and in the parameter. -/
noncomputable def lfld (a0 a1 : ℝ) (M0 M1 C0 C1 c : ℝ → ℝ) (t y μ : ℝ) : ℝ :=
  -(a0 + μ*a1) - (M0 t + μ*M1 t)*exp (-max y (c t)) - (C0 t + μ*C1 t)*exp (-max y (c t))^2

theorem mul_bound {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) : |x*y| ≤ A*B := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem lfld_lip {B R E e e' ν ν' δ ε a1 m0 m1 k0 k1 : ℝ}
    (h1 : |a1| ≤ B) (h2 : |m0| ≤ B) (h3 : |m1| ≤ B) (h4 : |k0| ≤ B) (h5 : |k1| ≤ B)
    (hν : |ν| ≤ R) (he : |e| ≤ E) (he' : |e'| ≤ E) (hδ : |ν - ν'| ≤ δ) (hε : |e - e'| ≤ ε) (a0 : ℝ) :
    |(-(a0 + ν*a1) - (m0 + ν*m1)*e - (k0 + ν*k1)*e^2)
      - (-(a0 + ν'*a1) - (m0 + ν'*m1)*e' - (k0 + ν'*k1)*e'^2)|
      ≤ δ*B*(1 + E + E^2) + ε*B*(1 + R)*(1 + 2*E) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans h1
  have hE : 0 ≤ E := (abs_nonneg _).trans he
  have hR : 0 ≤ R := (abs_nonneg _).trans hν
  have hd0 : 0 ≤ δ := (abs_nonneg _).trans hδ
  have he0 : 0 ≤ ε := (abs_nonneg _).trans hε
  have e0 : (-(a0 + ν*a1) - (m0 + ν*m1)*e - (k0 + ν*k1)*e^2)
      - (-(a0 + ν'*a1) - (m0 + ν'*m1)*e' - (k0 + ν'*k1)*e'^2)
      = -((ν - ν')*(a1 + m1*e' + k1*e'^2) + (e - e')*((m0 + ν*m1) + (k0 + ν*k1)*(e + e'))) := by ring
  rw [e0, abs_neg]
  have s1 : |a1 + m1*e' + k1*e'^2| ≤ B + B*E + B*E^2 := by
    have i1 := mul_bound h3 he'
    have i2 : |e'^2| ≤ E^2 := by rw [abs_pow]; gcongr
    have i3 := mul_bound h5 i2
    exact (abs_add_three _ _ _).trans (by linarith)
  have s2 : ∀ x y, |x| ≤ B → |y| ≤ B → |x + ν*y| ≤ B + R*B := fun x y hx hy =>
    (abs_add_le _ _).trans (add_le_add hx (mul_bound hν hy))
  have s3 : |(m0 + ν*m1) + (k0 + ν*k1)*(e + e')| ≤ (B + R*B) + (B + R*B)*(E + E) :=
    (abs_add_le _ _).trans (add_le_add (s2 _ _ h2 h3)
      (mul_bound (s2 _ _ h4 h5) ((abs_add_le _ _).trans (add_le_add he he'))))
  refine (abs_add_le _ _).trans ((add_le_add (mul_bound hδ s1) (mul_bound hε s3)).trans ?_)
  apply le_of_eq; ring

theorem flow {a0 a1 : ℝ} {M0 M1 C0 C1 c : ℝ → ℝ} (cM0 : Continuous M0) (cM1 : Continuous M1)
    (cC0 : Continuous C0) (cC1 : Continuous C1) (cc : Continuous c) (R : ℝ≥0) :
    ∃ Y : (ℝ × ℝ) × ℝ → ℝ, ContinuousOn Y (closedBall 0 R ×ˢ Icc 0 (2*π)) ∧
      ∀ p ∈ closedBall (0:ℝ × ℝ) R, Y (p, 0) = p.1 ∧ ∀ t ∈ Icc 0 (2*π),
        HasDerivWithinAt (fun t => Y (p, t)) (lfld a0 a1 M0 M1 C0 C1 c t (Y (p, t)) p.2)
          (Icc 0 (2*π)) t := by
  have h2 := two_pi_pos'
  have hne : (Icc 0 (2*π)).Nonempty := ⟨0, le_rfl, h2.le⟩
  obtain ⟨B0, hB0⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 (2*π)) cM0.continuousOn
  obtain ⟨B1, hB1⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 (2*π)) cM1.continuousOn
  obtain ⟨B2, hB2⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 (2*π)) cC0.continuousOn
  obtain ⟨B3, hB3⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 (2*π)) cC1.continuousOn
  obtain ⟨B4, hB4⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 (2*π)) cc.continuousOn
  have h0 : (0:ℝ) ∈ Icc 0 (2*π) := ⟨le_rfl, h2.le⟩
  have p0 := (norm_nonneg _).trans (hB0 0 h0); have p1 := (norm_nonneg _).trans (hB1 0 h0)
  have p2 := (norm_nonneg _).trans (hB2 0 h0); have p3 := (norm_nonneg _).trans (hB3 0 h0)
  have q0 := abs_nonneg a0; have q1 := abs_nonneg a1
  obtain ⟨B, hB⟩ : ∃ B, B = |a0| + |a1| + B0 + B1 + B2 + B3 := ⟨_, rfl⟩
  have hBpos : 0 ≤ B := by rw [hB]; positivity
  obtain ⟨E, hE⟩ : ∃ E, E = exp (B4) := ⟨_, rfl⟩
  have hEpos : 0 < E := hE ▸ exp_pos _
  have bc : ∀ t ∈ Icc 0 (2*π), ∀ y, -B4 ≤ max y (c t) := fun t ht y => by
    have := (abs_le.1 (hB4 t ht)).1; exact this.trans (le_max_right _ _)
  have be : ∀ t ∈ Icc 0 (2*π), ∀ y, |exp (-max y (c t))| ≤ E := fun t ht y => by
    rw [abs_exp, hE]; exact exp_le_exp.2 (by linarith [bc t ht y])
  let f : ℝ → ℝ × ℝ → ℝ × ℝ := fun t p => (lfld a0 a1 M0 M1 C0 C1 c t p.1 (cl R p.2), 0)
  let L : ℝ≥0 := ⟨(B + R*B)*(1 + E + E^2), by positivity⟩
  let K : ℝ≥0 := ⟨B*(1 + E + E^2) + E*B*(1 + R)*(1 + 2*E), by positivity⟩
  let T : ℝ≥0 := ⟨2*π, h2.le⟩
  have hf : IsPicardLindelof f (⟨0, h0⟩ : Icc 0 (2*π)) (0:ℝ × ℝ) (R + L*T) R L K := by
    refine ⟨fun t ht => ?_, fun p _ => ?_, fun t ht p _ => ?_, ?_⟩
    · refine LipschitzOnWith.of_dist_le_mul fun p _ q _ => ?_
      rw [dist_eq_norm, dist_eq_norm, Prod.norm_def, Prod.norm_def]
      simp only [f, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, norm_eq_abs]
      set D := max |p.1 - q.1| |p.2 - q.2|
      have d1 : |p.1 - q.1| ≤ D := le_max_left _ _
      have d2 : |p.2 - q.2| ≤ D := le_max_right _ _
      have hD : 0 ≤ D := (abs_nonneg _).trans d1
      have e1 : |exp (-max p.1 (c t)) - exp (-max q.1 (c t))| ≤ E*D := by
        have i1 := exp_neg_sub (bc t ht p.1) (bc t ht q.1)
        rw [neg_neg, ← hE] at i1
        exact i1.trans (mul_le_mul_of_nonneg_left
          ((abs_max_sub_max_le_abs _ _ _).trans d1) hEpos.le)
      have m1 : |a1| ≤ B := by rw [hB]; linarith
      have m2 : |M0 t| ≤ B := (hB0 t ht).trans (by rw [hB]; linarith)
      have m3 : |M1 t| ≤ B := (hB1 t ht).trans (by rw [hB]; linarith)
      have m4 : |C0 t| ≤ B := (hB2 t ht).trans (by rw [hB]; linarith)
      have m5 : |C1 t| ≤ B := (hB3 t ht).trans (by rw [hB]; linarith)
      have i := lfld_lip m1 m2 m3 m4 m5 (cl_abs R.coe_nonneg p.2) (be t ht p.1) (be t ht q.1)
        ((cl_sub R p.2 q.2).trans d2) e1 a0
      rw [max_eq_left (abs_nonneg _)]
      refine i.trans (le_of_eq ?_)
      show _ = (B*(1 + E + E^2) + E*B*(1 + R)*(1 + 2*E))*D
      ring
    · simp only [f, lfld]; fun_prop
    · rw [Prod.norm_def]
      simp only [f, norm_zero, norm_eq_abs]
      rw [max_eq_left (abs_nonneg _)]
      have m0 : |a0| ≤ B := by rw [hB]; linarith
      have m1 : |a1| ≤ B := by rw [hB]; linarith
      have m2 : |M0 t| ≤ B := (hB0 t ht).trans (by rw [hB]; linarith)
      have m3 : |M1 t| ≤ B := (hB1 t ht).trans (by rw [hB]; linarith)
      have m4 : |C0 t| ≤ B := (hB2 t ht).trans (by rw [hB]; linarith)
      have m5 : |C1 t| ≤ B := (hB3 t ht).trans (by rw [hB]; linarith)
      have hν := cl_abs R.coe_nonneg p.2
      have s2 : ∀ x y, |x| ≤ B → |y| ≤ B → |x + cl R p.2*y| ≤ B + R*B := fun x y hx hy =>
        (abs_add_le _ _).trans (add_le_add hx (mul_bound hν hy))
      have he := be t ht p.1
      have he2 : |exp (-max p.1 (c t))^2| ≤ E^2 := by rw [abs_pow]; gcongr
      unfold lfld
      have i1 := s2 _ _ m0 m1
      have i2 := mul_bound (s2 _ _ m2 m3) he
      have i3 := mul_bound (s2 _ _ m4 m5) he2
      show _ ≤ (B + R*B)*(1 + E + E^2)
      calc _ ≤ |-(a0 + cl R p.2*a1) - (M0 t + cl R p.2*M1 t)*exp (-max p.1 (c t))|
            + |(C0 t + cl R p.2*C1 t)*exp (-max p.1 (c t))^2| := abs_sub _ _
        _ ≤ |-(a0 + cl R p.2*a1)| + |(M0 t + cl R p.2*M1 t)*exp (-max p.1 (c t))|
            + |(C0 t + cl R p.2*C1 t)*exp (-max p.1 (c t))^2| := by gcongr; exact abs_sub _ _
        _ ≤ _ := by rw [abs_neg]; linarith
    · have hT : (T:ℝ) = 2*π := rfl
      rw [NNReal.coe_add, NNReal.coe_mul, hT]
      simp [max_eq_left h2.le]
  obtain ⟨α, hα, cα⟩ := hf.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  refine ⟨fun q => (α q).1, continuous_fst.comp_continuousOn cα, fun p hp => ?_⟩
  obtain ⟨i0, id⟩ := hα p hp
  have i0 : α (p, 0) = p := i0
  have d1 : ∀ t ∈ Icc 0 (2*π), HasDerivWithinAt (fun t => (α (p, t)).1)
      (f t (α (p, t))).1 (Icc 0 (2*π)) t := fun t ht => by
    simpa using (id t ht).hasFDerivWithinAt.fst.hasDerivWithinAt
  have d2 : ∀ t ∈ Icc 0 (2*π), HasDerivWithinAt (fun t => (α (p, t)).2)
      0 (Icc 0 (2*π)) t := fun t ht => by
    simpa [f] using (id t ht).hasFDerivWithinAt.snd.hasDerivWithinAt
  have snd : ∀ t ∈ Icc 0 (2*π), (α (p, t)).2 = p.2 := by
    have := constant_of_has_deriv_right_zero (f := fun t => (α (p, t)).2)
      (fun t ht => (d2 t ht).continuousWithinAt)
      fun t ht => (d2 t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
    intro t ht
    rw [this t ht, i0]
  refine ⟨by simp only [i0], fun t ht => ?_⟩
  have h3 := d1 t ht
  simp only [f] at h3
  rw [snd t ht, cl_eq] at h3
  · exact h3
  · have := mem_closedBall_zero_iff.1 hp
    exact (norm_snd_le p).trans this

end Gasull
