import Order

open Set Filter Topology MeasureTheory

namespace HofbauerBR
variable {g : Payoffs} {R Q : Fin 3 → ℝ → ℝ}

/-- Second decreasing function, used where `u1 > u2`. -/
noncomputable def G (g : Payoffs) (R Q : Fin 3 → ℝ → ℝ) (t : ℝ) : ℝ :=
  (U g Q 1 t - U g Q 2 t) + 281 * max (V g R 1 t - V g R 2 t) 0 + 27 * max (V g R 2 t - V g R 1 t) 0
  + 5 * max (U g Q 0 t - U g Q 1 t) 0

theorem certificate2 {x0 x1 x2 y0 y1 y2 r0 r1 r2 q0 q1 q2 u0 u1 v0 v1 v2 : ℝ}
    (h12 : x2 < x1) (h2 : y0 ≤ y1)
    (hr0 : 0 ≤ r0) (hr1 : 0 ≤ r1) (hq0 : 0 ≤ q0) (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2)
    (r_sum : r0 + r1 + r2 = 1) (q_sum : q0 + q1 + q2 = 1)
    (hu0 : 70 * q0 + 35 * q1 + 128 * q2 - 1 / 1000 ≤ u0)
    (hu0' : u0 ≤ 70 * q0 + 35 * q1 + 128 * q2 + 1 / 1000)
    (hu1 : (1400 - 1 / 1000) * q1 ≤ u1) (hu1' : u1 ≤ (1400 + 1 / 1000) * q1)
    (_hv0 : (150 - 1 / 1000) * r2 ≤ v0) (hv0' : v0 ≤ (150 + 1 / 1000) * r2)
    (hv1 : (480 - 1 / 1000) * r0 ≤ v1) (hv1' : v1 ≤ (480 + 1 / 1000) * r0)
    (hv2 : (464 - 1 / 1000) * r0 + 5 * r1 ≤ v2) (hv2' : v2 ≤ (464 + 1 / 1000) * r0 + 5 * r1)
    (u01 : x0 = x1 → u0 = u1) (v01 : y0 = y1 → v0 = v1) (v12 : y1 = y2 → v1 = v2)
    (z01 : x0 < x1 → r0 = 0) (z10 : x1 < x0 → r1 = 0) (z21 : x2 < x1 → r2 = 0)
    (w01 : y0 < y1 → q0 = 0) (w02 : y0 < y2 → q0 = 0)
    (w12 : y1 < y2 → q1 = 0) (w21 : y2 < y1 → q2 = 0) :
    (u1 - 210 * q2)
      + 281 * (if 0 ≤ y1 - y2 then v1 - v2 else 0)
      + 27 * (if 0 ≤ y2 - y1 then v2 - v1 else 0)
      + 5 * (if 0 ≤ x0 - x1 then u0 - u1 else 0) ≤ -1 := by
  grind

theorem G_deriv [Near g] {t : ℝ} {r q : Fin 3 → ℝ} (H : Rates g R Q t r q)
    (h12 : U g Q 2 t < U g Q 1 t) (h2 : V g R 0 t ≤ V g R 1 t) :
    ∃ l ≤ (-1 : ℝ), HasDerivAt (G g R Q) l t := by
  have a0 := dU0 g H.dQ; have a1 := dU1 g H.dQ; have a2 := dU2 g H.dQ
  have b1 := dV1 g H.dR; have b2 := dV2 g H.dR
  have z := hasDerivAt_const t (0:ℝ)
  have m1 := hasDerivAt_max' (b1.sub b2) z (fun e => sub_eq_zero.2 (H.v12 (sub_eq_zero.1 e)))
  have m2 := hasDerivAt_max' (b2.sub b1) z
    (fun e => sub_eq_zero.2 (H.v12 (sub_eq_zero.1 e).symm).symm)
  have m3 := hasDerivAt_max' (a0.sub a1) z (fun e => sub_eq_zero.2 (H.u01 (sub_eq_zero.1 e)))
  have := H.r_nn 0; have := H.r_nn 2
  have := H.q_nn 0; have := H.q_nn 1; have := H.q_nn 2; have := H.q_sum
  bd g (r 0); bd g (r 2); bd g (q 0); bd g (q 1); bd g (q 2)
  exact ⟨_, certificate2 h12 h2 (H.r_nn 0) (H.r_nn 1) (H.q_nn 0) (H.q_nn 1) (H.q_nn 2)
    H.r_sum H.q_sum (by linarith) (by linarith) ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
    (by linarith) (by linarith) H.u01 H.v01 H.v12 (H.r_zero 0 1) (H.r_zero 1 0) (H.r_zero 2 1)
    (H.q_zero 0 1) (H.q_zero 0 2) (H.q_zero 1 2) (H.q_zero 2 1),
    (((a1.sub a2).add (m1.const_mul 281)).add (m2.const_mul 27)).add (m3.const_mul 5)⟩

section AC
variable {f k : ℝ → ℝ} {a b : ℝ}

lemma ac_pos (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t => max (f t) 0) a b :=
  (LipschitzWith.id.max_const 0).comp_absolutelyContinuousOnInterval hf

lemma ac_max (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval k a b) :
    AbsolutelyContinuousOnInterval (fun t => max (f t) (k t)) a b := by
  have := (ac_pos (hf.fun_sub hg)).fun_add hg
  refine this.congr ?_ 
  intro t _
  simp only
  rcases le_total (f t) (k t) with h | h
  · rw [max_eq_right (by linarith), max_eq_right h]; ring
  · rw [max_eq_left (by linarith), max_eq_left h]; ring

lemma Play.R_ac (h : Play g R Q) (ha : 0 ≤ a) (hb : 0 ≤ b) (i) :
    AbsolutelyContinuousOnInterval (R i) a b :=
  ((h.R_lip i).mono fun _ hx => (le_min ha hb).trans hx.1).absolutelyContinuousOnInterval
lemma Play.Q_ac (h : Play g R Q) (ha : 0 ≤ a) (hb : 0 ≤ b) (i) :
    AbsolutelyContinuousOnInterval (Q i) a b :=
  ((h.Q_lip i).mono fun _ hx => (le_min ha hb).trans hx.1).absolutelyContinuousOnInterval

lemma Play.U_ac (h : Play g R Q) (ha : 0 ≤ a) (hb : 0 ≤ b) (i) :
    AbsolutelyContinuousOnInterval (U g Q i) a b := by
  have q := h.Q_ac ha hb
  fin_cases i
  · exact (((q 0).const_mul g.a).fun_add ((q 1).const_mul g.α)).fun_add ((q 2).const_mul g.β)
  · exact (q 1).const_mul g.L
  · exact (q 2).const_mul 210
lemma Play.V_ac (h : Play g R Q) (ha : 0 ≤ a) (hb : 0 ≤ b) (i) :
    AbsolutelyContinuousOnInterval (V g R i) a b := by
  have r := h.R_ac ha hb
  fin_cases i
  · exact (r 2).const_mul g.C
  · exact (r 0).const_mul g.e
  · exact ((r 0).const_mul g.f).fun_add ((r 1).const_mul 5)

lemma Play.L_ac (h : Play g R Q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    AbsolutelyContinuousOnInterval (L g R Q) a b := by
  have u := h.U_ac ha hb; have v := h.V_ac ha hb
  exact (((((((v 2).fun_sub (v 1)).const_mul 120).fun_add
    ((ac_pos ((u 0).fun_sub (u 2))).const_mul 48)).fun_add
    ((ac_pos ((u 2).fun_sub (u 0))).const_mul 15)).fun_add
    ((ac_pos ((v 2).fun_sub (v 0))).const_mul 10)).fun_add
    ((ac_pos ((v 0).fun_sub (v 2))).const_mul 4)).fun_add
    ((ac_pos ((u 1).fun_sub (ac_max (u 0) (u 2)))).const_mul 12)
lemma Play.G_ac (h : Play g R Q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    AbsolutelyContinuousOnInterval (G g R Q) a b := by
  have u := h.U_ac ha hb; have v := h.V_ac ha hb
  exact ((((u 1).fun_sub (u 2)).fun_add
    ((ac_pos ((v 1).fun_sub (v 2))).const_mul 281)).fun_add
    ((ac_pos ((v 2).fun_sub (v 1))).const_mul 27)).fun_add
    ((ac_pos ((u 0).fun_sub (u 1))).const_mul 5)
end AC

/-- Continuity: a strict inequality between scores persists for a while. -/
lemma persist {f g : ℝ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ) (hf : ContinuousOn f (Ici 0))
    (hg : ContinuousOn g (Ici 0)) (hl : f τ < g τ) :
    ∃ δ > 0, ∀ s ∈ Icc τ (τ + δ), f s < g s := by
  have e : ∀ᶠ s in 𝓝[Ici 0] τ, f s < g s := (hf τ hτ).eventually_lt (hg τ hτ) hl
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhdsWithin_iff.1 e
  refine ⟨δ / 2, by linarith, fun s hs => hb ⟨?_, hτ.trans hs.1⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
  linarith [hs.2]

/-- After a tied state, a crossing happens at once. -/
theorem Play.exists_crossing [Near g] (h : Play g R Q) {a t : ℝ} (ha : 0 ≤ a) (hat : a < t)
    (hT : Tied g R Q a) (hne : ∀ s ∈ Ioc a t, ¬ Tied g R Q s) : ∃ τ ∈ Ioo a t, Crossing g R Q τ := by
  by_contra hno
  have hno' : ∀ τ ∈ Ico a t, ¬ Crossing g R Q τ := fun τ hτ hc => by
    rcases hτ.1.eq_or_lt with rfl | hl
    · exact h.not_crossing_of_tied hT hc
    · exact hno ⟨τ, ⟨hl, hτ.2⟩, hc⟩
  -- `v1 > v2` at a time when `u1 ≤ u2` would trace back to a crossing
  have key : ∀ s ∈ Ico a t, U g Q 1 s ≤ U g Q 2 s → V g R 1 s ≤ V g R 2 s := fun s hs hu => by
    by_contra hv
    obtain ⟨τ, hτ, e1, e2, e3, e4⟩ := h.run ha hs.1 (by rw [← hT.2.2.1, ← hT.2.2.2]) (not_le.1 hv)
    exact hno' τ ⟨hτ.1, hτ.2.trans hs.2⟩ ⟨ha.trans hτ.1, e1, by linarith, e2, s - τ,
      sub_pos.2 hτ.2, fun σ hσ => e4 σ ⟨hσ.1, by linarith [hσ.2]⟩⟩
  have step1 : ∀ s ∈ Ico a t, U g Q 1 s ≤ U g Q 2 s := fun s hs => by
    by_contra hu
    obtain ⟨τ, hτ, e, hp⟩ := last_nonpos hs.1 (h.U_sub 1 2 ha)
      (by rw [← hT.1, ← hT.2.1, sub_self]) (sub_pos.2 (not_le.1 hu))
    have hτ0 := ha.trans hτ.1
    have hτt : τ ∈ Ico a t := ⟨hτ.1, hτ.2.trans hs.2⟩
    have e := sub_eq_zero.1 e
    have hp : ∀ σ ∈ Ioc τ s, U g Q 2 σ < U g Q 1 σ := fun σ hσ => sub_pos.1 (hp σ hσ)
    have v12 : V g R 1 τ = V g R 2 τ := by
      refine le_antisymm (key τ hτt e.le) (not_lt.1 fun hc => ?_)
      obtain ⟨δ, hδ, hb⟩ := persist hτ0 (h.V_cont 1) (h.V_cont 2) hc
      set m := min (τ + δ) s
      have m1 : τ < m := lt_min (by linarith) hτ.2
      have := h.Q_stuck (i := 1) hτ0 m1.le fun σ hσ =>
        ⟨2, hb σ ⟨hσ.1.le, hσ.2.le.trans (min_le_left _ _)⟩⟩
      have := (h.Q_le hτ0 m1.le 2).1
      have k := hp m ⟨m1, min_le_right _ _⟩
      simp only [U1, U2] at *; rw [← ‹Q 1 τ = Q 1 m›] at k; linarith
    have u01 : U g Q 0 τ ≤ U g Q 1 τ := by
      by_contra hc
      have hc := not_le.1 hc
      obtain ⟨δ, hδ, hb⟩ := persist hτ0 (h.U_cont 1) (h.U_cont 0) hc
      obtain ⟨δ', hδ', hb'⟩ := persist hτ0 (h.U_cont 2) (h.U_cont 0) (e ▸ hc)
      refine hno' τ hτt ⟨hτ0, v12, e.le, (e ▸ hc).le, min δ δ', lt_min hδ hδ', fun σ hσ => ?_⟩
      have l1 := min_le_left δ δ'; have l2 := min_le_right δ δ'
      have r1 := h.R_stuck (i := 1) hτ0 hσ.1.le fun x hx =>
        ⟨0, hb x ⟨hx.1.le, by linarith [hx.2, hσ.2]⟩⟩
      have r2 := h.R_stuck (i := 2) hτ0 hσ.1.le fun x hx =>
        ⟨0, hb' x ⟨hx.1.le, by linarith [hx.2, hσ.2]⟩⟩
      have := h.R_sum τ hτ0; have := h.R_sum σ (hτ0.trans hσ.1.le)
      have := hσ.1; have e0 : R 0 σ = R 0 τ + (σ - τ) := by linarith
      bd g (σ - τ)
      simp only [V1, V2] at *; rw [e0, ← r1]; linarith
    have k := growth_le (c := -1) hτ.2.le (h.G_ac hτ0 (hτ0.trans hτ.2.le)) (by
      filter_upwards [h.ae_rates] with x hx hm
      have hx0 := hτ0.trans_lt hm.1
      obtain ⟨r, q, H⟩ := hx hx0
      have hu := hp x ⟨hm.1, hm.2.le⟩
      exact G_deriv H hu (h.order2 hx0.le hu))
    have g0 : G g R Q τ = 0 := by
      unfold G
      rw [v12, e, max_eq_right (by linarith : U g Q 0 τ - U g Q 2 τ ≤ 0)]; simp
    have g1 : U g Q 1 s - U g Q 2 s ≤ G g R Q s := by
      unfold G
      have := le_max_right (V g R 1 s - V g R 2 s) 0; have := le_max_right (V g R 2 s - V g R 1 s) 0
      have := le_max_right (U g Q 0 s - U g Q 1 s) 0
      linarith
    linarith [hτ.2, not_le.1 hu]
  -- so `L` decreases from zero, though it is nonnegative
  set m := (a + t) / 2 with hm
  have am : a < m := by linarith
  have mt : m < t := by linarith
  have k := growth_le (c := -1) am.le (h.L_ac ha (ha.trans am.le)) (by
    filter_upwards [h.ae_rates] with x hx hmx
    obtain ⟨r, q, H⟩ := hx (ha.trans_lt hmx.1)
    have hxt : x ∈ Ico a t := ⟨hmx.1.le, hmx.2.trans mt⟩
    have u := step1 x hxt
    exact L_deriv H (hne x ⟨hmx.1, hxt.2.le⟩) (key x hxt u) (fun hc => absurd u (not_le.2 hc)))
  have l0 : L g R Q a = 0 := by
    obtain ⟨e1, e2, e3, e4⟩ := hT
    unfold L; rw [← e3, ← e4, ← e1, ← e2]; simp
  have l1 : 0 ≤ L g R Q m := by
    have hmt : m ∈ Ico a t := ⟨am.le, mt⟩
    have := key m hmt (step1 m hmt)
    unfold L
    have := le_max_right (U g Q 0 m - U g Q 2 m) 0; have := le_max_right (U g Q 2 m - U g Q 0 m) 0
    have := le_max_right (V g R 2 m - V g R 0 m) 0; have := le_max_right (V g R 0 m - V g R 2 m) 0
    have := le_max_right (U g Q 1 m - max (U g Q 0 m) (U g Q 2 m)) 0
    linarith
  linarith

end HofbauerBR
