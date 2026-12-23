import Core

open Set Filter Topology MeasureTheory
open scoped Matrix

namespace HofbauerBR

/-- `Play` with initial scores `a`, `b`. -/
structure OPlay (g : Payoffs) (a b : Fin 3 → ℝ) (R Q : Fin 3 → ℝ → ℝ) : Prop where
  R_zero : ∀ i, R i 0 = 0
  Q_zero : ∀ i, Q i 0 = 0
  R_mono : ∀ i, MonotoneOn (R i) (Ici 0)
  Q_mono : ∀ i, MonotoneOn (Q i) (Ici 0)
  R_sum : ∀ t, 0 ≤ t → R 0 t + R 1 t + R 2 t = t
  Q_sum : ∀ t, 0 ≤ t → Q 0 t + Q 1 t + Q 2 t = t
  R_comp : ∀ i s t, 0 ≤ s → s ≤ t →
    (∀ τ ∈ Icc s t, ∃ j, U g Q i τ + a i < U g Q j τ + a j) → R i s = R i t
  Q_comp : ∀ i s t, 0 ≤ s → s ≤ t →
    (∀ τ ∈ Icc s t, ∃ j, V g R i τ + b i < V g R j τ + b j) → Q i s = Q i t

/-- One player's half of `Play`, enough for increments. -/
lemma incr {f : Fin 3 → ℝ → ℝ} (hm : ∀ i, MonotoneOn (f i) (Ici 0))
    (hs : ∀ t, 0 ≤ t → f 0 t + f 1 t + f 2 t = t) {s t : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t) (i : Fin 3) :
    f i s ≤ f i t ∧ f i t ≤ f i s + (t - s) := by
  have ht := h0.trans hst
  have m := fun i => hm i (mem_Ici.2 h0) (mem_Ici.2 ht) hst
  have := hs s h0; have := hs t ht
  have := m 0; have := m 1; have := m 2
  refine ⟨m i, ?_⟩
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

lemma incr_abs {f : Fin 3 → ℝ → ℝ} (hm : ∀ i, MonotoneOn (f i) (Ici 0))
    (hs : ∀ t, 0 ≤ t → f 0 t + f 1 t + f 2 t = t) {s t : ℝ} (h0 : 0 ≤ s) (ht : 0 ≤ t) (i : Fin 3) :
    |f i s - f i t| ≤ |s - t| := by
  rcases le_total s t with h | h
  · obtain ⟨a, b⟩ := incr hm hs h0 h i
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · obtain ⟨a, b⟩ := incr hm hs ht h i
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

lemma U_abs (g : Payoffs) [Near g] {f : Fin 3 → ℝ → ℝ} (hm : ∀ i, MonotoneOn (f i) (Ici 0))
    (hs : ∀ t, 0 ≤ t → f 0 t + f 1 t + f 2 t = t) {s t : ℝ} (h0 : 0 ≤ s) (ht : 0 ≤ t) (i : Fin 3) :
    |U g f i s - U g f i t| ≤ 1450 * |s - t| := by
  have a := fun i => abs_le.1 (incr_abs hm hs h0 ht i)
  obtain ⟨a0, a0'⟩ := a 0; obtain ⟨a1, a1'⟩ := a 1; obtain ⟨a2, a2'⟩ := a 2
  have := abs_nonneg (s - t)
  obtain ⟨pa, α0, L0, β0, e0, f0, C0, l0, ef, mb⟩ := Near.pos g
  have n := fun {c : ℝ} (hc : 0 < c) {u v : ℝ} (h1 : u ≤ v) => mul_le_mul_of_nonneg_left h1 hc.le
  have b1 := n pa a0; have b2 := n pa a0'; have b3 := n α0 a1; have b4 := n α0 a1'
  have b5 := n β0 a2; have b6 := n β0 a2'; have b7 := n L0 a1; have b8 := n L0 a1'
  bd g |s - t|
  rw [abs_le]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, U0, U1, U2] <;>
    constructor <;> linarith
lemma V_abs (g : Payoffs) [Near g] {f : Fin 3 → ℝ → ℝ} (hm : ∀ i, MonotoneOn (f i) (Ici 0))
    (hs : ∀ t, 0 ≤ t → f 0 t + f 1 t + f 2 t = t) {s t : ℝ} (h0 : 0 ≤ s) (ht : 0 ≤ t) (i : Fin 3) :
    |V g f i s - V g f i t| ≤ 1450 * |s - t| := by
  have a := fun i => abs_le.1 (incr_abs hm hs h0 ht i)
  obtain ⟨a0, a0'⟩ := a 0; obtain ⟨a1, a1'⟩ := a 1; obtain ⟨a2, a2'⟩ := a 2
  have := abs_nonneg (s - t)
  obtain ⟨pa, α0, L0, β0, e0, f0, C0, l0, ef, mb⟩ := Near.pos g
  have n := fun {c : ℝ} (hc : 0 < c) {u v : ℝ} (h1 : u ≤ v) => mul_le_mul_of_nonneg_left h1 hc.le
  have b1 := n C0 a2; have b2 := n C0 a2'; have b3 := n e0 a0; have b4 := n e0 a0'
  have b5 := n f0 a0; have b6 := n f0 a0'
  bd g |s - t|
  rw [abs_le]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, V0, V1, V2] <;>
    constructor <;> linarith

/-- A function constant near every point of an interval is constant on it. -/
lemma const_of_local {f : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (H : ∀ τ ∈ Icc s t, ∃ δ > 0, ∀ σ ∈ Icc s t, |σ - τ| < δ → f σ = f τ) : f s = f t := by
  rcases hst.eq_or_lt with rfl | hlt
  · rfl
  have hd : ∀ τ ∈ Icc s t, HasDerivWithinAt f 0 (Icc s t) τ := fun τ hτ => by
    obtain ⟨δ, hδ, hc⟩ := H τ hτ
    refine (hasDerivWithinAt_const τ _ (f τ)).congr_of_eventuallyEq ?_ rfl
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds τ hδ)]
      with σ h1 h2
    exact hc σ h1 h2
  exact (constant_of_derivWithin_zero (fun τ hτ => (hd τ hτ).differentiableWithinAt)
    (fun τ hτ => (hd τ ⟨hτ.1, hτ.2.le⟩).derivWithin (uniqueDiffOn_Icc hlt τ ⟨hτ.1, hτ.2.le⟩)) t
      (right_mem_Icc.2 hst)).symm

/-- Complementarity passes to the limit (one player). `w n` are the scores, `F n` the
times of use. -/
lemma comp_limit {𝓤 : Filter ℕ} [𝓤.NeBot] {w : ℕ → Fin 3 → ℝ → ℝ} {w' : Fin 3 → ℝ → ℝ}
    {o : ℕ → Fin 3 → ℝ} {F : ℕ → ℝ → ℝ} {F' : ℝ → ℝ} {i : Fin 3}
    (hw : ∀ n k s t, 0 ≤ s → 0 ≤ t → |w n k s - w n k t| ≤ 1450 * |s - t|)
    (hlw : ∀ k t, 0 ≤ t → Tendsto (fun n => w n k t) 𝓤 (𝓝 (w' k t)))
    (hF : ∀ t, 0 ≤ t → Tendsto (fun n => F n t) 𝓤 (𝓝 (F' t)))
    (ho : ∀ j, Tendsto (fun n => o n i - o n j) 𝓤 (𝓝 0))
    (hc : ∀ n s t, 0 ≤ s → s ≤ t →
      (∀ τ ∈ Icc s t, ∃ j, w n i τ + o n i < w n j τ + o n j) → F n s = F n t)
    {s t : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t) (H : ∀ τ ∈ Icc s t, ∃ j, w' i τ < w' j τ) :
    F' s = F' t := by
  refine const_of_local hst fun τ hτ => ?_
  obtain ⟨j, hj⟩ := H τ hτ
  have hτ0 := h0.trans hτ.1
  set m := w' j τ - w' i τ with hm
  have mp : 0 < m := sub_pos.2 hj
  have ev : ∀ᶠ n in 𝓤, m / 2 < (w n j τ - w n i τ) - (o n i - o n j) := by
    have := ((hlw j τ hτ0).sub (hlw i τ hτ0)).sub (ho j)
    exact this.eventually (lt_mem_nhds (by linarith))
  refine ⟨m / 6000, by linarith, fun σ hσ hd => ?_⟩
  have hσ0 := h0.trans hσ.1
  refine tendsto_nhds_unique (hF σ hσ0) ((hF τ hτ0).congr' ?_)
  filter_upwards [ev] with n hn
  have strict : ∀ x, 0 ≤ x → |x - τ| < m / 6000 → ∃ j, w n i x + o n i < w n j x + o n j :=
    fun x hx hd => ⟨j, by
      have a := abs_le.1 (hw n i x τ hx hτ0); have b := abs_le.1 (hw n j x τ hx hτ0)
      linarith [a.2, b.1]⟩
  rcases le_total σ τ with h | h
  · refine (hc n σ τ hσ0 h fun x hx => strict x (hσ0.trans hx.1) ?_).symm
    rw [abs_of_nonpos (by linarith [hx.2])]; rw [abs_of_nonpos (by linarith)] at hd; linarith [hx.1]
  · refine hc n τ σ hτ0 h fun x hx => strict x (hτ0.trans hx.1) ?_
    rw [abs_of_nonneg (by linarith [hx.1])]; rw [abs_of_nonneg (by linarith)] at hd; linarith [hx.2]

/-- Limits exist along an ultrafilter. -/
lemma limits_exist (𝓤 : Ultrafilter ℕ) {F : ℕ → Fin 3 → ℝ → ℝ}
    (hb : ∀ n i t, 0 ≤ t → F n i t ∈ Icc 0 t) : ∃ F' : Fin 3 → ℝ → ℝ,
    ∀ i t, 0 ≤ t → Tendsto (fun n => F n i t) 𝓤 (𝓝 (F' i t)) := by
  have : ∀ (i : Fin 3) (t : ℝ), ∃ l, 0 ≤ t → Tendsto (fun n => F n i t) 𝓤 (𝓝 l) := fun i t => by
    by_cases ht : 0 ≤ t
    · have hK : IsCompact (Icc 0 t) := isCompact_Icc
      have ev : ∀ᶠ n in (𝓤 : Filter ℕ), F n i t ∈ Icc 0 t := .of_forall fun n => hb n i t ht
      obtain ⟨l, -, hl⟩ := hK.ultrafilter_le_nhds (𝓤.map fun n => F n i t) (le_principal_iff.2 ev)
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose F' hF' using this
  exact ⟨F', hF'⟩

/-- **Closure.** A limit of offset plays with vanishing score offsets is a `Play`, hence tied. -/
theorem limit_play {g : Payoffs} [Near g] (𝓤 : Ultrafilter ℕ) {R Q : ℕ → Fin 3 → ℝ → ℝ} {a b : ℕ → Fin 3 → ℝ}
    (h : ∀ n, OPlay g (a n) (b n) (R n) (Q n))
    (ha : ∀ i j, Tendsto (fun n => a n i - a n j) 𝓤 (𝓝 0))
    (hb : ∀ i j, Tendsto (fun n => b n i - b n j) 𝓤 (𝓝 0)) :
    ∃ R' Q', Play g R' Q' ∧ (∀ i t, 0 ≤ t → Tendsto (fun n => R n i t) 𝓤 (𝓝 (R' i t))) ∧
      ∀ i t, 0 ≤ t → Tendsto (fun n => Q n i t) 𝓤 (𝓝 (Q' i t)) := by
  have bR : ∀ n i t, 0 ≤ t → R n i t ∈ Icc 0 t := fun n i t ht => by
    have := incr (h n).R_mono (h n).R_sum le_rfl ht i
    rw [(h n).R_zero] at this; constructor <;> linarith
  have bQ : ∀ n i t, 0 ≤ t → Q n i t ∈ Icc 0 t := fun n i t ht => by
    have := incr (h n).Q_mono (h n).Q_sum le_rfl ht i
    rw [(h n).Q_zero] at this; constructor <;> linarith
  obtain ⟨R', hR⟩ := limits_exist 𝓤 bR
  obtain ⟨Q', hQ⟩ := limits_exist 𝓤 bQ
  have hU : ∀ k t, 0 ≤ t → Tendsto (fun n => U g (Q n) k t) 𝓤 (𝓝 (U g Q' k t)) := fun k t ht => by
    fin_cases k
    · exact (((hQ 0 t ht).const_mul g.a).add ((hQ 1 t ht).const_mul g.α)).add
        ((hQ 2 t ht).const_mul g.β)
    · exact (hQ 1 t ht).const_mul g.L
    · exact (hQ 2 t ht).const_mul 210
  have hV : ∀ k t, 0 ≤ t → Tendsto (fun n => V g (R n) k t) 𝓤 (𝓝 (V g R' k t)) := fun k t ht => by
    fin_cases k
    · exact (hR 2 t ht).const_mul g.C
    · exact (hR 0 t ht).const_mul g.e
    · exact ((hR 0 t ht).const_mul g.f).add ((hR 1 t ht).const_mul 5)
  refine ⟨R', Q', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hR, hQ⟩
  · exact fun i => tendsto_nhds_unique (hR i 0 le_rfl) (by simp [(h _).R_zero])
  · exact fun i => tendsto_nhds_unique (hQ i 0 le_rfl) (by simp [(h _).Q_zero])
  · exact fun i s hs t ht hst => le_of_tendsto_of_tendsto' (hR i s hs) (hR i t ht)
      fun n => (h n).R_mono i hs ht hst
  · exact fun i s hs t ht hst => le_of_tendsto_of_tendsto' (hQ i s hs) (hQ i t ht)
      fun n => (h n).Q_mono i hs ht hst
  · exact fun t ht => tendsto_nhds_unique (((hR 0 t ht).add (hR 1 t ht)).add (hR 2 t ht))
      (tendsto_const_nhds.congr fun n => ((h n).R_sum t ht).symm)
  · exact fun t ht => tendsto_nhds_unique (((hQ 0 t ht).add (hQ 1 t ht)).add (hQ 2 t ht))
      (tendsto_const_nhds.congr fun n => ((h n).Q_sum t ht).symm)
  · exact fun i s t h0 hst H => comp_limit (w := fun n => U g (Q n)) (o := a)
      (fun n k s t hs ht => U_abs g (h n).Q_mono (h n).Q_sum hs ht k) hU (hR i) (ha i)
      (fun n => (h n).R_comp i) h0 hst H
  · exact fun i s t h0 hst H => comp_limit (w := fun n => V g (R n)) (o := b)
      (fun n k s t hs ht => V_abs g (h n).R_mono (h n).R_sum hs ht k) hV (hQ i) (hb i)
      (fun n => (h n).Q_comp i) h0 hst H

end HofbauerBR
