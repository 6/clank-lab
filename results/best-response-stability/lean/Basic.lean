import Setup

open Set Filter Topology MeasureTheory

namespace HofbauerBR
variable {g : Payoffs} {R Q : Fin 3 → ℝ → ℝ}

/-- Exchanging nothing: every single cumulative time grows by at most elapsed time. -/
lemma Play.R_le (h : Play g R Q) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (i : Fin 3) :
    R i s ≤ R i t ∧ R i t ≤ R i s + (t - s) := by
  have ht := hs.trans hst
  have m := fun i => h.R_mono i (mem_Ici.2 hs) (mem_Ici.2 ht) hst
  have := h.R_sum s hs; have := h.R_sum t ht
  have := m 0; have := m 1; have := m 2
  refine ⟨m i, ?_⟩
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

lemma Play.Q_le (h : Play g R Q) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (i : Fin 3) :
    Q i s ≤ Q i t ∧ Q i t ≤ Q i s + (t - s) := by
  have ht := hs.trans hst
  have m := fun i => h.Q_mono i (mem_Ici.2 hs) (mem_Ici.2 ht) hst
  have := h.Q_sum s hs; have := h.Q_sum t ht
  have := m 0; have := m 1; have := m 2
  refine ⟨m i, ?_⟩
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

lemma lip_of_le {f : ℝ → ℝ}
    (H : ∀ s t, 0 ≤ s → s ≤ t → f s ≤ f t ∧ f t ≤ f s + (t - s)) :
    LipschitzOnWith 1 f (Ici 0) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_le]
  rcases le_total x y with hxy | hxy
  · have := H x y hx hxy
    rw [abs_of_nonpos (by linarith)]; constructor <;> linarith
  · have := H y x hy hxy
    rw [abs_of_nonneg (by linarith)]; constructor <;> linarith

lemma Play.R_lip (h : Play g R Q) (i) : LipschitzOnWith 1 (R i) (Ici 0) :=
  lip_of_le fun _ _ hs hst => h.R_le hs hst i
lemma Play.Q_lip (h : Play g R Q) (i) : LipschitzOnWith 1 (Q i) (Ici 0) :=
  lip_of_le fun _ _ hs hst => h.Q_le hs hst i
lemma Play.R_cont (h : Play g R Q) (i) : ContinuousOn (R i) (Ici 0) := (h.R_lip i).continuousOn
lemma Play.Q_cont (h : Play g R Q) (i) : ContinuousOn (Q i) (Ici 0) := (h.Q_lip i).continuousOn

lemma Play.U_cont (h : Play g R Q) (i) : ContinuousOn (U g Q i) (Ici 0) := by
  have := h.Q_cont 0; have := h.Q_cont 1; have := h.Q_cont 2
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    [show ContinuousOn (fun t => g.a * Q 0 t + g.α * Q 1 t + g.β * Q 2 t) _;
     show ContinuousOn (fun t => g.L * Q 1 t) _; show ContinuousOn (fun t => 210 * Q 2 t) _] <;>
    fun_prop
lemma Play.V_cont (h : Play g R Q) (i) : ContinuousOn (V g R i) (Ici 0) := by
  have := h.R_cont 0; have := h.R_cont 1; have := h.R_cont 2
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    [show ContinuousOn (fun t => g.C * R 2 t) _;
     show ContinuousOn (fun t => g.e * R 0 t) _;
     show ContinuousOn (fun t => g.f * R 0 t + 5 * R 1 t) _] <;>
    fun_prop

/-- A function vanishing at `t` has derivative zero there, except on a null set of `t`. -/
lemma ae_deriv_zero (f : ℝ → ℝ) : ∀ᵐ t, ∀ f', HasDerivAt f f' t → f t = 0 → f' = 0 := by
  have hc : {t | f t = 0 ∧ ∃ f', f' ≠ 0 ∧ HasDerivAt f f' t}.Countable := by
    set S := {t | f t = 0 ∧ ∃ f', f' ≠ 0 ∧ HasDerivAt f f' t}
    have : DiscreteTopology S := by
      rw [discreteTopology_subtype_iff]
      rintro t ⟨ht, f', hf', hd⟩
      have := hd.eventually_ne (c := 0) hf'
      rw [inf_principal_eq_bot]
      filter_upwards [this] with z hz hzS
      exact hz hzS.1
    exact Set.countable_coe_iff.1 (TopologicalSpace.separableSpace_iff_countable.1 inferInstance)
  filter_upwards [hc.ae_notMem volume] with t ht f' hd h0
  by_contra hne
  exact ht ⟨h0, f', hne, hd⟩

lemma hasDerivAt_max' {f g : ℝ → ℝ} {f' g' t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t)
    (he : f t = g t → f' = g') :
    HasDerivAt (fun s => max (f s) (g s)) (if g t ≤ f t then f' else g') t := by
  rcases lt_trichotomy (f t) (g t) with h | h | h
  · rw [ite_eq_right (not_le.2 h)]
    refine hg.congr_of_eventuallyEq ?_
    filter_upwards [hf.continuousAt.eventually_lt hg.continuousAt h] with s hs
    exact max_eq_right hs.le
  · rw [ite_eq_left h.ge]
    have e := he h
    subst e
    rw [hasDerivAt_iff_isLittleO] at *
    refine (Asymptotics.IsLittleO.of_bound fun c hc => ?_)
    filter_upwards [hf.bound hc, hg.bound hc] with s h1 h2
    simp only [h, max_self] at *
    rcases max_cases (f s) (g s) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> rw [h3] <;> assumption
  · rw [ite_eq_left h.le]
    refine hf.congr_of_eventuallyEq ?_
    filter_upwards [hg.continuousAt.eventually_lt hf.continuousAt h] with s hs
    exact max_eq_left hs.le

/-- An absolutely continuous function whose derivative is at most `c` a.e. grows at rate `≤ c`. -/
lemma growth_le {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hf : AbsolutelyContinuousOnInterval f a b)
    (hd : ∀ᵐ t, t ∈ Ioo a b → ∃ f' ≤ c, HasDerivAt f f' t) : f b ≤ f a + c * (b - a) := by
  have h1 := hf.integral_deriv_eq_sub
  have h2 : ∫ t in a..b, deriv f t ≤ ∫ _ in a..b, c := by
    refine intervalIntegral.integral_mono_ae_restrict hab hf.intervalIntegrable_deriv (by simp) ?_
    rw [← restrict_Ioo_eq_restrict_Icc]
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hd] with t ht hm
    obtain ⟨f', hle, hd⟩ := ht hm
    rwa [hd.deriv]
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  linarith

end HofbauerBR
