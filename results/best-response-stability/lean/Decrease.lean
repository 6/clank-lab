import Basic

open Set Filter Topology MeasureTheory

namespace HofbauerBR
variable {g : Payoffs} {R Q : Fin 3 → ℝ → ℝ}

/-- Rates of use at a time `t`: what holds at almost every time. -/
structure Rates (g : Payoffs) (R Q : Fin 3 → ℝ → ℝ) (t : ℝ) (r q : Fin 3 → ℝ) : Prop where
  dR : ∀ i, HasDerivAt (R i) (r i) t
  dQ : ∀ i, HasDerivAt (Q i) (q i) t
  r_nn : ∀ i, 0 ≤ r i
  q_nn : ∀ i, 0 ≤ q i
  r_sum : r 0 + r 1 + r 2 = 1
  q_sum : q 0 + q 1 + q 2 = 1
  r_zero : ∀ i j, U g Q i t < U g Q j t → r i = 0
  q_zero : ∀ i j, V g R i t < V g R j t → q i = 0
  u01 : U g Q 0 t = U g Q 1 t → g.a * q 0 + g.α * q 1 + g.β * q 2 = g.L * q 1
  u02 : U g Q 0 t = U g Q 2 t → g.a * q 0 + g.α * q 1 + g.β * q 2 = 210 * q 2
  u12 : U g Q 1 t = U g Q 2 t → g.L * q 1 = 210 * q 2
  v01 : V g R 0 t = V g R 1 t → g.C * r 2 = g.e * r 0
  v02 : V g R 0 t = V g R 2 t → g.C * r 2 = g.f * r 0 + 5 * r 1
  v12 : V g R 1 t = V g R 2 t → g.e * r 0 = g.f * r 0 + 5 * r 1

lemma dU0 (g : Payoffs) {q : Fin 3 → ℝ} {t} (d : ∀ i, HasDerivAt (Q i) (q i) t) :
    HasDerivAt (U g Q 0) (g.a * q 0 + g.α * q 1 + g.β * q 2) t :=
  (((d 0).const_mul g.a).add ((d 1).const_mul g.α)).add ((d 2).const_mul g.β)
lemma dU1 (g : Payoffs) {q : Fin 3 → ℝ} {t} (d : ∀ i, HasDerivAt (Q i) (q i) t) :
    HasDerivAt (U g Q 1) (g.L * q 1) t := (d 1).const_mul g.L
lemma dU2 (g : Payoffs) {q : Fin 3 → ℝ} {t} (d : ∀ i, HasDerivAt (Q i) (q i) t) :
    HasDerivAt (U g Q 2) (210 * q 2) t := (d 2).const_mul 210
lemma dV0 (g : Payoffs) {r : Fin 3 → ℝ} {t} (d : ∀ i, HasDerivAt (R i) (r i) t) :
    HasDerivAt (V g R 0) (g.C * r 2) t := (d 2).const_mul g.C
lemma dV1 (g : Payoffs) {r : Fin 3 → ℝ} {t} (d : ∀ i, HasDerivAt (R i) (r i) t) :
    HasDerivAt (V g R 1) (g.e * r 0) t := (d 0).const_mul g.e
lemma dV2 (g : Payoffs) {r : Fin 3 → ℝ} {t} (d : ∀ i, HasDerivAt (R i) (r i) t) :
    HasDerivAt (V g R 2) (g.f * r 0 + 5 * r 1) t := ((d 0).const_mul g.f).add ((d 1).const_mul 5)

/-- A cumulative time is stationary where its action is not a best reply. -/
lemma deriv_zero_of_comp {f : ℝ → ℝ} {w : Fin 3 → ℝ → ℝ} {i j : Fin 3} {t f' : ℝ} (ht : 0 < t)
    (hw : ∀ i, ContinuousOn (w i) (Ici 0))
    (hc : ∀ s t, 0 ≤ s → s ≤ t → (∀ τ ∈ Icc s t, ∃ j, w i τ < w j τ) → f s = f t)
    (hd : HasDerivAt f f' t) (hl : w i t < w j t) : f' = 0 := by
  have hn : Ici (0:ℝ) ∈ 𝓝 t := Ici_mem_nhds ht
  have e : ∀ᶠ s in 𝓝 t, w i s < w j s :=
    ((hw i).continuousAt hn).eventually_lt ((hw j).continuousAt hn) hl
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 (e.and (lt_mem_nhds ht))
  have : f =ᶠ[𝓝 t] fun _ => f t := by
    filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
    have hb' : ∀ τ ∈ uIcc s t, τ ∈ Metric.ball t δ := fun τ hτ =>
      (convex_ball t δ).ordConnected.uIcc_subset hs (Metric.mem_ball_self hδ) hτ
    rcases le_total s t with h | h
    · exact hc s t (hb s hs).2.le h fun τ hτ => ⟨j, (hb τ (hb' τ (by rwa [uIcc_of_le h]))).1⟩
    · exact (hc t s ht.le h fun τ hτ => ⟨j, (hb τ (hb' τ (by rwa [uIcc_of_ge h]))).1⟩).symm
  exact hd.unique ((hasDerivAt_const t (f t)).congr_of_eventuallyEq this)

theorem Play.ae_rates (h : Play g R Q) : ∀ᵐ t, 0 < t → ∃ r q, Rates g R Q t r q := by
  have dm : ∀ f : ℝ → ℝ, MonotoneOn f (Ici 0) → ∀ᵐ t, 0 < t → ∃ f', 0 ≤ f' ∧ HasDerivAt f f' t := by
    intro f hf
    filter_upwards [hf.ae_differentiableWithinAt_of_mem] with t ht h0
    have hn : Ici (0:ℝ) ∈ 𝓝 t := Ici_mem_nhds h0
    have hd := ((ht (mem_Ici.2 h0.le)).differentiableAt hn).hasDerivAt
    refine ⟨_, ?_, hd⟩
    rw [← derivWithin_of_mem_nhds hn]
    exact hf.derivWithin_nonneg
  have hR := ae_all_iff.2 fun i => dm _ (h.R_mono i)
  have hQ := ae_all_iff.2 fun i => dm _ (h.Q_mono i)
  have tu := fun i j => ae_deriv_zero (fun t => U g Q i t - U g Q j t)
  have tv := fun i j => ae_deriv_zero (fun t => V g R i t - V g R j t)
  filter_upwards [hR, hQ, tu 0 1, tu 0 2, tu 1 2, tv 0 1, tv 0 2, tv 1 2] with
    t hR hQ u01 u02 u12 v01 v02 v12 ht
  choose r hr dR using fun i => hR i ht
  choose q hq dQ using fun i => hQ i ht
  have sum1 : ∀ (f : Fin 3 → ℝ → ℝ) (g : Fin 3 → ℝ), (∀ i, HasDerivAt (f i) (g i) t) →
      (∀ t, 0 ≤ t → f 0 t + f 1 t + f 2 t = t) → g 0 + g 1 + g 2 = 1 := by
    intro f g hd hs
    refine (((hd 0).add (hd 1)).add (hd 2)).unique ((hasDerivAt_id t).congr_of_eventuallyEq ?_)
    filter_upwards [lt_mem_nhds ht] with s h0
    exact hs s h0.le
  refine ⟨r, q, dR, dQ, hr, hq, sum1 R r dR h.R_sum, sum1 Q q dQ h.Q_sum, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i j hl => deriv_zero_of_comp ht h.U_cont (h.R_comp i) (dR i) hl
  · exact fun i j hl => deriv_zero_of_comp ht h.V_cont (h.Q_comp i) (dQ i) hl
  · exact fun e => sub_eq_zero.1 (u01 _ ((dU0 g dQ).sub (dU1 g dQ)) (sub_eq_zero.2 e))
  · exact fun e => sub_eq_zero.1 (u02 _ ((dU0 g dQ).sub (dU2 g dQ)) (sub_eq_zero.2 e))
  · exact fun e => sub_eq_zero.1 (u12 _ ((dU1 g dQ).sub (dU2 g dQ)) (sub_eq_zero.2 e))
  · exact fun e => sub_eq_zero.1 (v01 _ ((dV0 g dR).sub (dV1 g dR)) (sub_eq_zero.2 e))
  · exact fun e => sub_eq_zero.1 (v02 _ ((dV0 g dR).sub (dV2 g dR)) (sub_eq_zero.2 e))
  · exact fun e => sub_eq_zero.1 (v12 _ ((dV1 g dR).sub (dV2 g dR)) (sub_eq_zero.2 e))

/-- The decreasing function. -/
noncomputable def L (g : Payoffs) (R Q : Fin 3 → ℝ → ℝ) (t : ℝ) : ℝ :=
  120 * (V g R 2 t - V g R 1 t) + 48 * max (U g Q 0 t - U g Q 2 t) 0 + 15 * max (U g Q 2 t - U g Q 0 t) 0
  + 10 * max (V g R 2 t - V g R 0 t) 0 + 4 * max (V g R 0 t - V g R 2 t) 0
  + 12 * max (U g Q 1 t - max (U g Q 0 t) (U g Q 2 t)) 0

/-- The finite certificate, as a statement about real numbers: `x`, `y` are the scores, `r`, `q`
the rates of use, and `u`, `v` the rates of the scores, up to a small error. -/
theorem certificate {x0 x1 x2 y0 y1 y2 r0 r1 r2 q0 q1 q2 u0 u1 v0 v1 v2 : ℝ}
    (hne : ¬ (x0 = x1 ∧ x0 = x2 ∧ y0 = y1 ∧ y0 = y2))
    (hf : y1 ≤ y2) (h2 : x2 < x1 → y0 ≤ y1)
    (hr0 : 0 ≤ r0) (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2) (hq0 : 0 ≤ q0) (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2)
    (r_sum : r0 + r1 + r2 = 1) (q_sum : q0 + q1 + q2 = 1)
    (hu0 : 70 * q0 + 35 * q1 + 128 * q2 - 1 / 1000 ≤ u0)
    (hu0' : u0 ≤ 70 * q0 + 35 * q1 + 128 * q2 + 1 / 1000)
    (hu1 : (1400 - 1 / 1000) * q1 ≤ u1) (hu1' : u1 ≤ (1400 + 1 / 1000) * q1)
    (hv0 : (150 - 1 / 1000) * r2 ≤ v0) (hv0' : v0 ≤ (150 + 1 / 1000) * r2)
    (hv1 : (480 - 1 / 1000) * r0 ≤ v1) (hv1' : v1 ≤ (480 + 1 / 1000) * r0)
    (hv2 : (464 - 1 / 1000) * r0 + 5 * r1 ≤ v2) (hv2' : v2 ≤ (464 + 1 / 1000) * r0 + 5 * r1)
    (u01 : x0 = x1 → u0 = u1) (u02 : x0 = x2 → u0 = 210 * q2) (u12 : x1 = x2 → u1 = 210 * q2)
    (v02 : y0 = y2 → v0 = v2) (v12 : y1 = y2 → v1 = v2)
    (z01 : x0 < x1 → r0 = 0) (z02 : x0 < x2 → r0 = 0) (z10 : x1 < x0 → r1 = 0)
    (z12 : x1 < x2 → r1 = 0) (z20 : x2 < x0 → r2 = 0) (z21 : x2 < x1 → r2 = 0)
    (w02 : y0 < y2 → q0 = 0) (w10 : y1 < y0 → q1 = 0)
    (w12 : y1 < y2 → q1 = 0) (w20 : y2 < y0 → q2 = 0) :
    120 * (v2 - v1)
      + 48 * (if 0 ≤ x0 - x2 then u0 - 210 * q2 else 0)
      + 15 * (if 0 ≤ x2 - x0 then 210 * q2 - u0 else 0)
      + 10 * (if 0 ≤ y2 - y0 then v2 - v0 else 0)
      + 4 * (if 0 ≤ y0 - y2 then v0 - v2 else 0)
      + 12 * (if 0 ≤ x1 - max x0 x2 then u1 - (if x2 ≤ x0 then u0 else 210 * q2) else 0) ≤ -1 := by
  grind

/-- The certificate applied to a play: at every admissible state other than the tied one,
the function falls at rate at least one, whatever best replies are used. -/
theorem L_deriv [Near g] {t : ℝ} {r q : Fin 3 → ℝ} (H : Rates g R Q t r q) (hne : ¬ Tied g R Q t)
    (hf : V g R 1 t ≤ V g R 2 t) (h2 : U g Q 2 t < U g Q 1 t → V g R 0 t ≤ V g R 1 t) :
    ∃ l ≤ (-1 : ℝ), HasDerivAt (L g R Q) l t := by
  obtain ⟨dR, dQ, r_nn, q_nn, r_sum, q_sum, r_zero, q_zero, u01, u02, u12, v01, v02, v12⟩ := H
  have a0 := dU0 g dQ; have a1 := dU1 g dQ; have a2 := dU2 g dQ
  have b0 := dV0 g dR; have b1 := dV1 g dR; have b2 := dV2 g dR
  have z := hasDerivAt_const t (0:ℝ)
  have m1 := hasDerivAt_max' (a0.sub a2) z (fun e => sub_eq_zero.2 (u02 (sub_eq_zero.1 e)))
  have m2 := hasDerivAt_max' (a2.sub a0) z (fun e => sub_eq_zero.2 (u02 (sub_eq_zero.1 e).symm).symm)
  have m3 := hasDerivAt_max' (b2.sub b0) z (fun e => sub_eq_zero.2 (v02 (sub_eq_zero.1 e).symm).symm)
  have m4 := hasDerivAt_max' (b0.sub b2) z (fun e => sub_eq_zero.2 (v02 (sub_eq_zero.1 e)))
  have m5 := hasDerivAt_max' a0 a2 u02
  have m6 := hasDerivAt_max' (a1.sub m5) z (by
    intro e
    have e := sub_eq_zero.1 e
    simp only at e
    split_ifs with c
    · rw [max_eq_left c] at e; linarith [u01 e.symm]
    · rw [max_eq_right (not_le.1 c).le] at e; linarith [u12 e])
  refine ⟨_, ?_, ((((((b2.sub b1).const_mul 120).add (m1.const_mul 48)).add (m2.const_mul 15)).add
    (m3.const_mul 10)).add (m4.const_mul 4)).add (m6.const_mul 12)⟩
  have hr0 := r_nn 0; have hr1 := r_nn 1; have hr2 := r_nn 2
  have hq0 := q_nn 0; have hq1 := q_nn 1; have hq2 := q_nn 2
  clear a0 a1 a2 b0 b1 b2 z m1 m2 m3 m4 m5 m6 dR dQ r_nn q_nn
  have z01 := r_zero 0 1; have z02 := r_zero 0 2; have z10 := r_zero 1 0
  have z12 := r_zero 1 2; have z20 := r_zero 2 0; have z21 := r_zero 2 1
  have w01 := q_zero 0 1; have w02 := q_zero 0 2; have w10 := q_zero 1 0
  have w12 := q_zero 1 2; have w20 := q_zero 2 0; have w21 := q_zero 2 1
  clear r_zero q_zero
  unfold Tied at hne
  simp only [Pi.sub_apply] at *
  bd g (r 0); bd g (r 2); bd g (q 0); bd g (q 1); bd g (q 2)
  exact certificate hne hf h2 hr0 hr1 hr2 hq0 hq1 hq2 r_sum q_sum (by linarith) (by linarith) ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
    (by linarith) (by linarith) u01 u02 u12 v02 v12
    z01 z02 z10 z12 z20 z21 w02 w10 w12 w20

end HofbauerBR
