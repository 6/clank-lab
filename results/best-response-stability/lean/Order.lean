import Decrease

open Set Filter Topology MeasureTheory

namespace HofbauerBR
variable {g : Payoffs} {R Q : Fin 3 → ℝ → ℝ}

lemma stuck {f : ℝ → ℝ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hl : ∀ s t, 0 ≤ s → s ≤ t → f s ≤ f t ∧ f t ≤ f s + (t - s))
    (hc : ∀ a b, s < a → a ≤ b → b < t → f a = f b) : f s = f t := by
  rcases hst.eq_or_lt with rfl | hlt
  · rfl
  refine le_antisymm (hl s t hs hst).1 (le_of_forall_pos_le_add fun ε hε => ?_)
  set e := min (ε / 2) ((t - s) / 2) with he
  have e1 : e ≤ ε / 2 := min_le_left _ _
  have e2 : e ≤ (t - s) / 2 := min_le_right _ _
  have e0 : 0 < e := lt_min (by linarith) (by linarith)
  have := hc (s + e) (t - e) (by linarith) (by linarith) (by linarith)
  have := (hl s (s + e) hs (by linarith)).2
  have := (hl (t - e) t (by linarith) (by linarith)).2
  linarith

/-- An action beaten throughout an open interval is not used in it. -/
lemma Play.R_stuck (h : Play g R Q) {i : Fin 3} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (H : ∀ τ ∈ Ioo s t, ∃ j, U g Q i τ < U g Q j τ) : R i s = R i t :=
  stuck hs hst (fun _ _ a b => h.R_le a b i) fun a b ha hab hb =>
    h.R_comp i a b (hs.trans ha.le) hab fun τ hτ => H τ ⟨ha.trans_le hτ.1, hτ.2.trans_lt hb⟩
lemma Play.Q_stuck (h : Play g R Q) {i : Fin 3} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (H : ∀ τ ∈ Ioo s t, ∃ j, V g R i τ < V g R j τ) : Q i s = Q i t :=
  stuck hs hst (fun _ _ a b => h.Q_le a b i) fun a b ha hab hb =>
    h.Q_comp i a b (hs.trans ha.le) hab fun τ hτ => H τ ⟨ha.trans_le hτ.1, hτ.2.trans_lt hb⟩

/-- The last time before `t` at which a continuous function is nonpositive. -/
lemma last_nonpos {f : ℝ → ℝ} {a t : ℝ} (hat : a ≤ t) (hf : ContinuousOn f (Icc a t))
    (ha : f a ≤ 0) (ht : 0 < f t) : ∃ τ ∈ Ico a t, f τ = 0 ∧ ∀ s ∈ Ioc τ t, 0 < f s := by
  have hK : IsCompact {s ∈ Icc a t | f s ≤ 0} := by
    refine isCompact_Icc.of_isClosed_subset ?_ (sep_subset _ _)
    exact hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  obtain ⟨τ, ⟨hτ, h0⟩, hmax⟩ := hK.exists_isGreatest ⟨a, left_mem_Icc.2 hat, ha⟩
  have hlt : τ < t := lt_of_le_of_ne hτ.2 (by rintro rfl; linarith)
  have hpos : ∀ s ∈ Ioc τ t, 0 < f s := fun s hs => by
    by_contra hc
    exact absurd (hmax ⟨⟨hτ.1.trans hs.1.le, hs.2⟩, not_lt.1 hc⟩) (not_le.2 hs.1)
  refine ⟨τ, ⟨hτ.1, hlt⟩, le_antisymm h0 ?_, hpos⟩
  have hc : ContinuousWithinAt f (Ioc τ t) τ :=
    (hf τ hτ).mono fun s hs => ⟨hτ.1.trans hs.1.le, hs.2⟩
  have : (𝓝[Ioc τ t] τ).NeBot := left_nhdsWithin_Ioc_neBot hlt
  exact ge_of_tendsto hc (eventually_mem_nhdsWithin.mono fun s hs => (hpos s hs).le)

lemma Play.U_sub (h : Play g R Q) (i j) {a b : ℝ} (ha : 0 ≤ a) :
    ContinuousOn (fun s => U g Q i s - U g Q j s) (Icc a b) :=
  ((h.U_cont i).sub (h.U_cont j)).mono fun _ hs => ha.trans hs.1
lemma Play.V_sub (h : Play g R Q) (i j) {a b : ℝ} (ha : 0 ≤ a) :
    ContinuousOn (fun s => V g R i s - V g R j s) (Icc a b) :=
  ((h.V_cont i).sub (h.V_cont j)).mono fun _ hs => ha.trans hs.1

/-- First comparison. -/
lemma Play.order1 [Near g] (h : Play g R Q) {t : ℝ} (ht : 0 ≤ t) (hu : U g Q 0 t < U g Q 2 t) :
    V g R 1 t ≤ V g R 2 t := by
  by_contra hv; push Not at hv
  obtain ⟨τ, hτ, h0, hp⟩ := last_nonpos ht (h.U_sub 2 0 le_rfl)
    (by simp [h.Q_zero]) (sub_pos.2 hu)
  have k : ∀ s ∈ Icc τ t, V g R 2 s < V g R 1 s := fun s hs => by
    have e := h.R_stuck (i := 0) (hτ.1.trans hs.1) hs.2
      fun σ hσ => ⟨2, sub_pos.1 (hp σ ⟨hs.1.trans_lt hσ.1, hσ.2.le⟩)⟩
    have := (h.R_le (hτ.1.trans hs.1) hs.2 1).1
    simp only [V1, V2] at *; rw [e]; linarith
  have e := h.Q_stuck (i := 2) hτ.1 hτ.2.le fun σ hσ => ⟨1, k σ ⟨hσ.1.le, hσ.2.le⟩⟩
  have := (h.Q_le hτ.1 hτ.2.le 0).1; have := (h.Q_le hτ.1 hτ.2.le 1).1
  bd g (Q 0 t - Q 0 τ); bd g (Q 1 t - Q 1 τ)
  simp only [U0, U2] at *; rw [e] at h0; linarith

/-- Second comparison. -/
lemma Play.order2 [Near g] (h : Play g R Q) {t : ℝ} (ht : 0 ≤ t) (hu : U g Q 2 t < U g Q 1 t) :
    V g R 0 t ≤ V g R 1 t := by
  by_contra hv; push Not at hv
  obtain ⟨τ, hτ, h0, hp⟩ := last_nonpos ht (h.U_sub 1 2 le_rfl)
    (by simp [h.Q_zero]) (sub_pos.2 hu)
  have k : ∀ s ∈ Icc τ t, V g R 1 s < V g R 0 s := fun s hs => by
    have e := h.R_stuck (i := 2) (hτ.1.trans hs.1) hs.2
      fun σ hσ => ⟨1, sub_pos.1 (hp σ ⟨hs.1.trans_lt hσ.1, hσ.2.le⟩)⟩
    have := (h.R_le (hτ.1.trans hs.1) hs.2 0).1
    bd g (R 0 t - R 0 s)
    simp only [V1, V0] at *; rw [e]; linarith
  have e := h.Q_stuck (i := 1) hτ.1 hτ.2.le fun σ hσ => ⟨0, k σ ⟨hσ.1.le, hσ.2.le⟩⟩
  have := (h.Q_le hτ.1 hτ.2.le 2).1
  simp only [U1, U2] at *; rw [e] at h0; linarith

/-- A crossing: `v1` overtakes `v2` at `τ` while `u1 ≤ u2 ≤ u0`. -/
structure Crossing (g : Payoffs) (R Q : Fin 3 → ℝ → ℝ) (τ : ℝ) : Prop where
  nonneg : 0 ≤ τ
  tie : V g R 1 τ = V g R 2 τ
  u12 : U g Q 1 τ ≤ U g Q 2 τ
  u20 : U g Q 2 τ ≤ U g Q 0 τ
  after : ∃ δ > 0, ∀ s ∈ Ioo τ (τ + δ), V g R 2 s < V g R 1 s

/-- Where `v1 > v2`, trace back to the time `v1` overtook `v2`. -/
lemma Play.run [Near g] (h : Play g R Q) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (h0 : V g R 1 a ≤ V g R 2 a)
    (hv : V g R 2 t < V g R 1 t) : ∃ τ ∈ Ico a t, V g R 1 τ = V g R 2 τ ∧ U g Q 2 τ ≤ U g Q 0 τ ∧
      U g Q 1 τ - U g Q 2 τ ≤ U g Q 1 t - U g Q 2 t ∧ ∀ s ∈ Ioc τ t, V g R 2 s < V g R 1 s := by
  obtain ⟨τ, hτ, e, hp⟩ := last_nonpos hat (h.V_sub 1 2 ha) (sub_nonpos.2 h0) (sub_pos.2 hv)
  have hτ0 := ha.trans hτ.1
  have hp' : ∀ s ∈ Ioc τ t, V g R 2 s < V g R 1 s := fun s hs => sub_pos.1 (hp s hs)
  refine ⟨τ, hτ, sub_eq_zero.1 e, ?_, ?_, hp'⟩
  · have : (𝓝[Ioc τ t] τ).NeBot := left_nhdsWithin_Ioc_neBot hτ.2
    have m : ∀ i, Tendsto (U g Q i) (𝓝[Ioc τ t] τ) (𝓝 (U g Q i τ)) := fun i =>
      ((h.U_cont i) τ hτ0).mono fun s hs => hτ0.trans hs.1.le
    refine le_of_tendsto_of_tendsto (m 2) (m 0) (eventually_mem_nhdsWithin.mono fun s hs => ?_)
    by_contra hc
    exact absurd (h.order1 (hτ0.trans hs.1.le) (not_le.1 hc)) (not_le.2 (hp' s hs))
  · have := h.Q_stuck (i := 2) hτ0 hτ.2.le fun σ hσ => ⟨1, hp' σ ⟨hσ.1, hσ.2.le⟩⟩
    have := (h.Q_le hτ0 hτ.2.le 1).1
    bd g (Q 1 t - Q 1 τ)
    simp only [U1, U2]; linarith

/-- At a crossing with `v0 ≤ v1`, row 0 is strictly ahead of row 1. -/
lemma Play.lead [Near g] (h : Play g R Q) {a : ℝ} (hc : Crossing g R Q a) (hv0 : V g R 0 a ≤ V g R 1 a) :
    U g Q 1 a < U g Q 0 a := by
  obtain ⟨ha, e4, e1, e2, δ, hδ, hv⟩ := hc
  by_contra hcon
  have e3 := not_lt.1 hcon
  have hm : a + δ / 2 ∈ Ioo a (a + δ) := ⟨by linarith, by linarith⟩
  have ht : a ≤ a + δ / 2 := hm.1.le
  -- column 2 is out, so row 2 is out, so column 1 is strictly best, so row 1 is
  have q2 : ∀ s ∈ Icc a (a + δ / 2), Q 2 a = Q 2 s := fun s hs =>
    h.Q_stuck ha hs.1 fun σ hσ => ⟨1, hv σ ⟨hσ.1, by linarith [hσ.2, hs.2]⟩⟩
  have r2 : ∀ s ∈ Icc a (a + δ / 2), R 2 a = R 2 s := fun s hs =>
    h.R_stuck ha hs.1 fun σ hσ => ⟨0, by
      have hσ' : σ ∈ Icc a (a + δ / 2) := ⟨hσ.1.le, hσ.2.le.trans hs.2⟩
      have := q2 σ hσ'; have := h.Q_sum a ha; have := h.Q_sum σ (ha.trans hσ.1.le)
      have := (h.Q_le ha hσ.1.le 0).1; have := (h.Q_le ha hσ.1.le 1).1
      have := hσ.1
      bd g (Q 0 σ - Q 0 a); bd g (Q 1 σ - Q 1 a)
      simp only [U0, U2] at *; rw [← q2 σ hσ']; linarith⟩
  have q0 : ∀ s ∈ Icc a (a + δ / 2), Q 0 a = Q 0 s := fun s hs =>
    h.Q_stuck ha hs.1 fun σ hσ => ⟨1, by
      have hσ' : σ ∈ Icc a (a + δ / 2) := ⟨hσ.1.le, hσ.2.le.trans hs.2⟩
      have := r2 σ hσ'; have := hv σ ⟨hσ.1, by linarith [hσ'.2]⟩
      have := (h.R_le ha hσ.1.le 1).1
      have := (h.R_le ha hσ.1.le 0).1
      bd g (R 0 σ - R 0 a)
      simp only [V0, V1, V2] at *; rw [← r2 σ hσ']; linarith⟩
  have r0 := h.R_stuck (i := 0) ha ht fun σ hσ => ⟨1, by
      have hσ' : σ ∈ Icc a (a + δ / 2) := ⟨hσ.1.le, hσ.2.le⟩
      have := q2 σ hσ'; have := q0 σ hσ'
      have := h.Q_sum a ha; have := h.Q_sum σ (ha.trans hσ.1.le)
      have := hσ.1
      bd g (Q 1 σ - Q 1 a)
      simp only [U0, U1, U2] at *; rw [← q2 σ hσ', ← q0 σ hσ']; linarith⟩
  have k := hv _ hm; have := (h.R_le ha ht 1).1
  simp only [V1, V2] at *; rw [← r0] at k; linarith

/-- From a tied state `v1` cannot pull ahead of `v2` at once. -/
lemma Play.not_crossing_of_tied [Near g] (h : Play g R Q) {a : ℝ} (hT : Tied g R Q a) : ¬ Crossing g R Q a :=
  fun hc => (h.lead hc hT.2.2.1.le).ne hT.1.symm

end HofbauerBR
