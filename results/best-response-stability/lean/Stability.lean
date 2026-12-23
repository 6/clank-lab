import Passage

/-!
# From solutions to the undamped system

Every solution, rescaled, is a play with initial scores. Limits of such plays never leave
the tied state, so the equilibrium is stable and attracts every solution uniformly.
-/

open Set Filter Topology MeasureTheory
open scoped Matrix

namespace HofbauerBR

section Cumulative
variable {x : ℝ → Fin 3 → ℝ} {pay : ℝ → Fin 3 → ℝ}

/-- Deviation-free cumulative play `eᵗ x(t) - x(0)`. -/
noncomputable def cum (x : ℝ → Fin 3 → ℝ) (i : Fin 3) (t : ℝ) : ℝ := Real.exp t * x t i - x 0 i

lemma cum_ac (hx : ∀ T, 0 ≤ T → ∀ i, AbsolutelyContinuousOnInterval (fun t => x t i) 0 T)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (i : Fin 3) :
    AbsolutelyContinuousOnInterval (cum x i) s t := by
  have e : AbsolutelyContinuousOnInterval Real.exp 0 t :=
    ContDiffOn.absolutelyContinuousOnInterval (Real.contDiff_exp.contDiffOn)
  have c : AbsolutelyContinuousOnInterval (fun _ : ℝ => x 0 i) 0 t :=
    ContDiffOn.absolutelyContinuousOnInterval contDiff_const.contDiffOn
  exact ((e.fun_mul (hx t (hs.trans hst) i)).fun_sub c).mono (by
    rw [uIcc_of_le hst, uIcc_of_le (hs.trans hst)]; exact Icc_subset_Icc_left hs)

lemma cum_deriv {r : Fin 3 → ℝ} {t : ℝ} (h : HasDerivAt x (r - x t) t) (i : Fin 3) :
    HasDerivAt (cum x i) (Real.exp t * r i) t := by
  have := ((Real.hasDerivAt_exp t).mul (hasDerivAt_pi.1 h i)).sub_const (x 0 i)
  refine this.congr_deriv ?_
  simp only [Pi.sub_apply]; ring

variable (hx : ∀ T, 0 ≤ T → ∀ i, AbsolutelyContinuousOnInterval (fun t => x t i) 0 T)
  (hi : ∀ᵐ t, 0 < t → ∃ r ∈ BestReply (pay t), HasDerivAt x (r - x t) t)
include hx hi

lemma cum_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (i : Fin 3) : cum x i s ≤ cum x i t := by
  have := growth_le (f := fun t => -cum x i t) (c := 0) hst (cum_ac hx hs hst i).fun_neg (by
    filter_upwards [hi] with τ hτ hm
    obtain ⟨r, hr, hd⟩ := hτ (hs.trans_lt hm.1)
    exact ⟨_, by have := hr.1.1 i; have := Real.exp_pos τ; simp; positivity, (cum_deriv hd i).neg⟩)
  linarith

lemma cum_const {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (i : Fin 3)
    (H : ∀ τ ∈ Icc s t, ∃ j, pay τ i < pay τ j) : cum x i s = cum x i t := by
  obtain ⟨C, hC⟩ := (cum_ac hx hs hst i).const_of_ae_hasDerivAt_zero (by
    filter_upwards [hi, (countable_singleton (0:ℝ)).ae_notMem volume] with τ hτ hne hm
    rw [uIcc_of_le hst] at hm
    have h0 : 0 < τ := lt_of_le_of_ne (hs.trans hm.1) fun e => hne e.symm
    obtain ⟨r, hr, hd⟩ := hτ h0
    obtain ⟨j, hj⟩ := H τ hm
    have : r i = 0 := by
      by_contra hc
      exact absurd (hr.2 i hc j) (not_le.2 hj)
    simpa [this] using cum_deriv hd i)
  rw [hC s left_mem_uIcc, hC t right_mem_uIcc]
end Cumulative

lemma cum_sum {x : ℝ → Fin 3 → ℝ} (hm : ∀ t, 0 ≤ t → IsMixed (x t)) {t : ℝ} (ht : 0 ≤ t) :
    cum x 0 t + cum x 1 t + cum x 2 t = Real.exp t - 1 := by
  have a := (hm t ht).2; have b := (hm 0 le_rfl).2
  rw [Fin.sum_univ_three] at a b
  unfold cum
  linear_combination Real.exp t * a - b

lemma rowPay (g : Payoffs) (y : Fin 3 → ℝ) : (rowM g *ᵥ y) 0 = g.a * y 0 + g.α * y 1 + g.β * y 2 ∧
    (rowM g *ᵥ y) 1 = g.L * y 1 ∧ (rowM g *ᵥ y) 2 = 210 * y 2 := by
  simp [rowM, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
lemma colPay (g : Payoffs) (x : Fin 3 → ℝ) : (x ᵥ* colM g) 0 = g.C * x 2 ∧
    (x ᵥ* colM g) 1 = g.e * x 0 ∧ (x ᵥ* colM g) 2 = g.f * x 0 + 5 * x 1 := by
  simp [colM, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  constructor <;> [skip; constructor] <;> ring

lemma U_cum (g : Payoffs) (y : ℝ → Fin 3 → ℝ) (S : ℝ) (k : ℝ → ℝ) (i : Fin 3) (τ : ℝ) :
    U g (fun j τ => cum y j (k τ) / S) i τ + (rowM g *ᵥ y 0) i / S =
      Real.exp (k τ) * (rowM g *ᵥ y (k τ)) i / S := by
  obtain ⟨a0, a1, a2⟩ := rowPay g (y 0); obtain ⟨b0, b1, b2⟩ := rowPay g (y (k τ))
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, U0, U1, U2, cum] <;>
    [rw [a0, b0]; rw [a1, b1]; rw [a2, b2]] <;> ring
lemma V_cum (g : Payoffs) (x : ℝ → Fin 3 → ℝ) (S : ℝ) (k : ℝ → ℝ) (i : Fin 3) (τ : ℝ) :
    V g (fun j τ => cum x j (k τ) / S) i τ + (x 0 ᵥ* colM g) i / S =
      Real.exp (k τ) * (x (k τ) ᵥ* colM g) i / S := by
  obtain ⟨a0, a1, a2⟩ := colPay g (x 0); obtain ⟨b0, b1, b2⟩ := colPay g (x (k τ))
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, V0, V1, V2, cum] <;>
    [rw [a0, b0]; rw [a1, b1]; rw [a2, b2]] <;> ring

/-- A solution, with time `eᵗ - 1` rescaled by `S`, is an offset play. -/
theorem oplay_of_solution {g : Payoffs} {x y : ℝ → Fin 3 → ℝ} (h : IsBRSolution (rowM g) (colM g) x y) {S : ℝ}
    (hS : 0 < S) : OPlay g (fun i => (rowM g *ᵥ y 0) i / S) (fun j => (x 0 ᵥ* colM g) j / S)
      (fun i τ => cum x i (Real.log (1 + S * τ)) / S)
      (fun j τ => cum y j (Real.log (1 + S * τ)) / S) := by
  have hix : ∀ᵐ t, 0 < t → ∃ r ∈ BestReply (rowM g *ᵥ y t), HasDerivAt x (r - x t) t := by
    filter_upwards [h.incl] with t ht h0 using (ht h0).1
  have hiy : ∀ᵐ t, 0 < t → ∃ q ∈ BestReply (x t ᵥ* colM g), HasDerivAt y (q - y t) t := by
    filter_upwards [h.incl] with t ht h0 using (ht h0).2
  have pos : ∀ τ, 0 ≤ τ → 1 ≤ 1 + S * τ := fun τ hτ => by nlinarith
  have g0 : ∀ τ, 0 ≤ τ → 0 ≤ Real.log (1 + S * τ) := fun τ hτ => Real.log_nonneg (pos τ hτ)
  have gm : ∀ s t, 0 ≤ s → s ≤ t → Real.log (1 + S * s) ≤ Real.log (1 + S * t) := fun s t hs hst =>
    Real.log_le_log (by linarith [pos s hs]) (by nlinarith)
  -- a time between two rescaled times is itself a rescaled time
  have back : ∀ s t, 0 ≤ s → s ≤ t → ∀ θ ∈ Icc (Real.log (1 + S * s)) (Real.log (1 + S * t)),
      ∃ τ ∈ Icc s t, Real.log (1 + S * τ) = θ := fun s t hs hst θ hθ => by
    have e : 1 + S * ((Real.exp θ - 1) / S) = Real.exp θ := by field_simp; ring
    have l1 := (Real.log_le_iff_le_exp (by linarith [pos s hs])).1 hθ.1
    have l2 := (Real.le_log_iff_exp_le (by linarith [pos t (hs.trans hst)])).1 hθ.2
    refine ⟨(Real.exp θ - 1) / S, ⟨?_, ?_⟩, by rw [e, Real.log_exp]⟩
    · rw [le_div_iff₀ hS]; linarith
    · rw [div_le_iff₀ hS]; linarith
  have tot : ∀ z : ℝ → Fin 3 → ℝ, (∀ t, 0 ≤ t → IsMixed (z t)) → ∀ t, 0 ≤ t →
      cum z 0 (Real.log (1 + S * t)) / S + cum z 1 (Real.log (1 + S * t)) / S +
        cum z 2 (Real.log (1 + S * t)) / S = t := fun z hz t ht => by
    rw [← add_div, ← add_div, cum_sum hz (g0 t ht), Real.exp_log (by linarith [pos t ht])]
    field_simp; ring
  refine ⟨fun i => by simp [cum], fun i => by simp [cum], ?_, ?_, tot x h.memx, tot y h.memy, ?_, ?_⟩
  · exact fun i s hs t _ hst => div_le_div_of_nonneg_right
      (cum_mono h.acx hix (g0 s hs) (gm s t hs hst) i) hS.le
  · exact fun i s hs t _ hst => div_le_div_of_nonneg_right
      (cum_mono h.acy hiy (g0 s hs) (gm s t hs hst) i) hS.le
  · intro i s t hs hst H
    have := cum_const h.acx hix (g0 s hs) (gm s t hs hst) i fun θ hθ => by
      obtain ⟨τ, hτ, rfl⟩ := back s t hs hst θ hθ
      obtain ⟨j, hj⟩ := H τ hτ
      rw [U_cum g y S (fun τ => Real.log (1 + S * τ)), U_cum g y S (fun τ => Real.log (1 + S * τ)),
        div_lt_div_iff_of_pos_right hS] at hj
      exact ⟨j, lt_of_mul_lt_mul_left hj (Real.exp_pos _).le⟩
    simp only [this]
  · intro i s t hs hst H
    have := cum_const h.acy hiy (g0 s hs) (gm s t hs hst) i fun θ hθ => by
      obtain ⟨τ, hτ, rfl⟩ := back s t hs hst θ hθ
      obtain ⟨j, hj⟩ := H τ hτ
      rw [V_cum g x S (fun τ => Real.log (1 + S * τ)), V_cum g x S (fun τ => Real.log (1 + S * τ)),
        div_lt_div_iff_of_pos_right hS] at hj
      exact ⟨j, lt_of_mul_lt_mul_left hj (Real.exp_pos _).le⟩
    simp only [this]

/-- A solution moves by at most `eᵗ - 1` in time `t`. -/
lemma moved {x : ℝ → Fin 3 → ℝ} {pay : ℝ → Fin 3 → ℝ}
    (hx : ∀ T, 0 ≤ T → ∀ i, AbsolutelyContinuousOnInterval (fun t => x t i) 0 T)
    (hi : ∀ᵐ t, 0 < t → ∃ r ∈ BestReply (pay t), HasDerivAt x (r - x t) t)
    (hm : ∀ t, 0 ≤ t → IsMixed (x t)) {t : ℝ} (ht : 0 ≤ t) : dist (x t) (x 0) ≤ Real.exp t - 1 := by
  have e : 0 ≤ Real.exp t - 1 := by linarith [Real.one_le_exp ht]
  refine (dist_pi_le_iff e).2 fun i => ?_
  have c := fun i => cum_mono hx hi le_rfl ht i
  have c0 : ∀ i, cum x i 0 = 0 := fun i => by simp [cum]
  simp only [c0] at c
  have s := cum_sum hm ht
  have m := (hm t ht).2
  rw [Fin.sum_univ_three] at m
  have n := (hm t ht).1
  have ci : cum x i t ≤ Real.exp t - 1 := by
    have := c 0; have := c 1; have := c 2
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  have ni : x t i ≤ 1 := by
    have := n 0; have := n 1; have := n 2
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  have k : x t i - x 0 i = cum x i t - (Real.exp t - 1) * x t i := by unfold cum; ring
  have := c i; have := n i
  rw [Real.dist_eq, k, abs_le]
  constructor <;> nlinarith

/-- `(p, q)` are the strategies at which all scores tie. -/
structure Centre (g : Payoffs) (p q : Fin 3 → ℝ) : Prop where
  memp : IsMixed p
  memq : IsMixed q
  p1 : g.C * p 2 = g.e * p 0
  p2 : g.e * p 0 = g.f * p 0 + 5 * p 1
  q1 : g.a * q 0 + g.α * q 1 + g.β * q 2 = g.L * q 1
  q2 : g.L * q 1 = 210 * q 2

variable {g : Payoffs} {p q : Fin 3 → ℝ}

lemma row_unique [Near g] {r : Fin 3 → ℝ} (E : Centre g p q) (hs : r 0 + r 1 + r 2 = 1)
    (h1 : g.C * r 2 = g.e * r 0) (h2 : g.e * r 0 = g.f * r 0 + 5 * r 1) (i) : r i = p i := by
  obtain ⟨pa, α0, L0, β0, e0, f0, C0, l0, ef, mb⟩ := Near.pos g
  have hp := E.memp.2; rw [Fin.sum_univ_three] at hp
  have k : (r 0 - p 0) * (5 * g.C + (g.e - g.f) * g.C + 5 * g.e) = 0 := by
    linear_combination 5 * g.C * (hs - hp) - 5 * (h1 - E.p1) + g.C * (h2 - E.p2)
  have k0 := (mul_eq_zero.1 k).resolve_right (by positivity)
  have k1 : r 1 - p 1 = 0 := by
    linear_combination (1 / 5) * ((g.e - g.f) * k0 - h2 + E.p2)
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

lemma col_unique [Near g] {r : Fin 3 → ℝ} (E : Centre g p q) (hs : r 0 + r 1 + r 2 = 1)
    (h1 : g.a * r 0 + g.α * r 1 + g.β * r 2 = g.L * r 1) (h2 : g.L * r 1 = 210 * r 2) (i) :
    r i = q i := by
  obtain ⟨pa, α0, L0, β0, e0, f0, C0, l0, ef, mb⟩ := Near.pos g
  have hp := E.memq.2; rw [Fin.sum_univ_three] at hp
  have k : (r 1 - q 1) * (210 * g.a + g.a * g.L + 210 * (g.L - g.α) - g.β * g.L) = 0 := by
    linear_combination 210 * g.a * (hs - hp) - 210 * (h1 - E.q1) - (g.β - g.a) * (h2 - E.q2)
  have pos : 0 < 210 * g.a + g.a * g.L + 210 * (g.L - g.α) - g.β * g.L := by
    bd g (1 : ℝ); bd g g.L; linarith
  have k0 := (mul_eq_zero.1 k).resolve_right pos.ne'
  have k1 : r 2 - q 2 = 0 := by linear_combination (1 / 210) * (g.L * k0 - h2 + E.q2)
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

/-- If the initial scores and the initial distance become negligible against the elapsed
time `exp (t n) - 1`, the solutions are close to the equilibrium at the times `t n`. -/
theorem close_of_negligible [Near g] [Fit g] (E : Centre g p q) (𝓤 : Ultrafilter ℕ) {x y : ℕ → ℝ → Fin 3 → ℝ} {t : ℕ → ℝ}
    (hsol : ∀ n, IsBRSolution (rowM g) (colM g) (x n) (y n)) (Sp : ∀ n, 0 < Real.exp (t n) - 1)
    (ha : ∀ i j, Tendsto (fun n => (rowM g *ᵥ y n 0) i / (Real.exp (t n) - 1) -
      (rowM g *ᵥ y n 0) j / (Real.exp (t n) - 1)) 𝓤 (𝓝 0))
    (hb : ∀ i j, Tendsto (fun n => (x n 0 ᵥ* colM g) i / (Real.exp (t n) - 1) -
      (x n 0 ᵥ* colM g) j / (Real.exp (t n) - 1)) 𝓤 (𝓝 0))
    (hx0 : ∀ i, Tendsto (fun n => (x n 0 i - p i) / Real.exp (t n)) 𝓤 (𝓝 0))
    (hy0 : ∀ i, Tendsto (fun n => (y n 0 i - q i) / Real.exp (t n)) 𝓤 (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n, dist (x n (t n)) p < ε ∧ dist (y n (t n)) q < ε := by
  set S : ℕ → ℝ := fun n => Real.exp (t n) - 1 with hSdef
  obtain ⟨R, Q, hP, hR, hQ⟩ :=
    limit_play 𝓤 (fun n => oplay_of_solution (hsol n) (Sp n)) ha hb
  -- the limit play is tied at time 1, so its frequencies are the equilibrium
  obtain ⟨e1, e2, e3, e4⟩ := hP.tied zero_le_one
  have sR := hP.R_sum 1 zero_le_one; have sQ := hP.Q_sum 1 zero_le_one
  simp only [U0, U1, U2, V0, V1, V2] at e1 e2 e3 e4
  have hr : ∀ i, R i 1 = p i := row_unique (r := fun i => R i 1) E sR e3 (by linarith)
  have hq : ∀ i, Q i 1 = q i := col_unique (r := fun i => Q i 1) E sQ e1 (by linarith)
  have near : ∀ (z : ℕ → ℝ → Fin 3 → ℝ) (e : Fin 3 → ℝ) (F : Fin 3 → ℝ → ℝ), (∀ i, F i 1 = e i) →
      (∀ i, Tendsto (fun n => (z n 0 i - e i) / Real.exp (t n)) 𝓤 (𝓝 0)) → (∀ i s, 0 ≤ s →
        Tendsto (fun n => cum (z n) i (Real.log (1 + S n * s)) / S n) 𝓤 (𝓝 (F i s))) →
      ∀ᶠ n in (𝓤 : Filter ℕ), dist (z n (t n)) e < ε := by
    intro z e F hF hz hl
    have ev : ∀ i, ∀ᶠ n in (𝓤 : Filter ℕ),
        |cum (z n) i (Real.log (1 + S n * 1)) / S n - e i| < ε / 2 := fun i => by
      have := hl i 1 zero_le_one
      rw [hF i] at this
      simpa [Real.dist_eq] using Metric.tendsto_nhds.1 this (ε / 2) (by linarith)
    have ev2 : ∀ i, ∀ᶠ n in (𝓤 : Filter ℕ), |(z n 0 i - e i) / Real.exp (t n)| < ε / 2 := fun i => by
      simpa only [Real.dist_eq, sub_zero] using Metric.tendsto_nhds.1 (hz i) (ε / 2) (by linarith)
    filter_upwards [eventually_all.2 ev, eventually_all.2 ev2] with n hn hn2
    refine (dist_pi_lt_iff hε).2 fun i => ?_
    have h1 := hn i
    have h2 := hn2 i
    have eS : 1 + S n * 1 = Real.exp (t n) := by simp [hSdef]
    rw [eS, Real.log_exp] at h1
    set c := cum (z n) i (t n) / S n
    have hc : c * S n = Real.exp (t n) * z n (t n) i - z n 0 i := by
      simp only [c]; rw [div_mul_cancel₀ _ (Sp n).ne']; rfl
    set d := (z n 0 i - e i) / Real.exp (t n)
    have hd : d * Real.exp (t n) = z n 0 i - e i := div_mul_cancel₀ _ (Real.exp_pos _).ne'
    have ex : Real.exp (t n) = 1 + S n := by simp [hSdef]
    rw [ex] at hc hd
    have key : (1 + S n) * (z n (t n) i - e i) = S n * (c - e i) + (1 + S n) * d := by
      linear_combination -hc - hd
    have sp := Sp n
    obtain ⟨u1, u2⟩ := abs_lt.1 h1; obtain ⟨w1, w2⟩ := abs_lt.1 h2
    rw [Real.dist_eq, abs_lt]
    constructor <;> by_contra hb <;> have hb := not_lt.1 hb <;> nlinarith
  exact ((near x p R hr hx0 hR).and (near y q Q hq hy0 hQ)).exists

lemma tendsto_of_le (K : ℝ) (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ K * (1 / ((n:ℝ) + 1))) :
    Tendsto f (hyperfilter ℕ) (𝓝 0) := by
  have : Tendsto (fun n : ℕ => K * (1 / ((n:ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul K
  exact (squeeze_zero_norm hf this).mono_left Nat.hyperfilter_le_atTop

/-- Starts within `d` of the equilibrium have initial score differences at most `5000 d`. -/
lemma offsA [Near g] {y : Fin 3 → ℝ} {d : ℝ} (E : Centre g p q) (h : ∀ i, |y i - q i| ≤ d) (i j) :
    |(rowM g *ᵥ y) i - (rowM g *ᵥ y) j| ≤ 5000 * d := by
  obtain ⟨a0, a1, a2⟩ := rowPay g y
  obtain ⟨pa, α0, L0, β0, e0, f0, C0, l0, ef, mb⟩ := Near.pos g
  have n := fun {c : ℝ} (hc : 0 < c) {u v : ℝ} (h1 : u ≤ v) => mul_le_mul_of_nonneg_left h1 hc.le
  have hd := (abs_nonneg _).trans (h 0)
  obtain ⟨b0, b0'⟩ := abs_le.1 (h 0); obtain ⟨b1, b1'⟩ := abs_le.1 (h 1)
  obtain ⟨b2, b2'⟩ := abs_le.1 (h 2)
  have c1 := n pa b0; have c2 := n pa b0'; have c3 := n α0 b1; have c4 := n α0 b1'
  have c5 := n β0 b2; have c6 := n β0 b2'; have c7 := n L0 b1; have c8 := n L0 b1'
  have := E.q1; have := E.q2
  bd g d
  rw [abs_le]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, a0, a1, a2] <;>
    constructor <;> linarith

lemma offsB [Near g] {x : Fin 3 → ℝ} {d : ℝ} (E : Centre g p q) (h : ∀ i, |x i - p i| ≤ d) (i j) :
    |(x ᵥ* colM g) i - (x ᵥ* colM g) j| ≤ 5000 * d := by
  obtain ⟨a0, a1, a2⟩ := colPay g x
  obtain ⟨pa, α0, L0, β0, e0, f0, C0, l0, ef, mb⟩ := Near.pos g
  have n := fun {c : ℝ} (hc : 0 < c) {u v : ℝ} (h1 : u ≤ v) => mul_le_mul_of_nonneg_left h1 hc.le
  have hd := (abs_nonneg _).trans (h 0)
  obtain ⟨b0, b0'⟩ := abs_le.1 (h 0); obtain ⟨b1, b1'⟩ := abs_le.1 (h 1)
  obtain ⟨b2, b2'⟩ := abs_le.1 (h 2)
  have c1 := n C0 b2; have c2 := n C0 b2'; have c3 := n e0 b0; have c4 := n e0 b0'
  have c5 := n f0 b0; have c6 := n f0 b0'
  have := E.p1; have := E.p2
  bd g d
  rw [abs_le]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, a0, a1, a2] <;>
    constructor <;> linarith

/-- If distance `d n` to the equilibrium at time 0 satisfies `d n ≤ K S / (n+1)`, all errors vanish. -/
theorem close_of_bound [Near g] [Fit g] (E : Centre g p q) {x y : ℕ → ℝ → Fin 3 → ℝ} {t : ℕ → ℝ} {d : ℕ → ℝ} {K : ℝ}
    (hsol : ∀ n, IsBRSolution (rowM g) (colM g) (x n) (y n)) (Sp : ∀ n, 0 < Real.exp (t n) - 1)
    (hx : ∀ n, dist (x n 0) p ≤ d n) (hy : ∀ n, dist (y n 0) q ≤ d n)
    (hd : ∀ n, d n ≤ K * (1 / ((n:ℝ) + 1)) * (Real.exp (t n) - 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, dist (x n (t n)) p < ε ∧ dist (y n (t n)) q < ε := by
  have cx := fun n i => (dist_le_pi_dist (x n 0) p i).trans (hx n)
  have cy := fun n i => (dist_le_pi_dist (y n 0) q i).trans (hy n)
  simp only [Real.dist_eq] at cx cy
  have off : ∀ (n : ℕ) (a b : ℝ), |a - b| ≤ 5000 * d n →
      |a / (Real.exp (t n) - 1) - b / (Real.exp (t n) - 1)| ≤ (5000 * K) * (1 / ((n:ℝ) + 1)) :=
    fun n a b h => by
      rw [← sub_div, abs_div, abs_of_pos (Sp n), div_le_iff₀ (Sp n)]
      linarith [hd n]
  have ini : ∀ (n : ℕ) (a : ℝ), |a| ≤ d n → |a / Real.exp (t n)| ≤ K * (1 / ((n:ℝ) + 1)) :=
    fun n a h => by
      have e := Real.exp_pos (t n)
      rw [abs_div, abs_of_pos e, div_le_iff₀ e]
      have := (abs_nonneg a).trans (h.trans (hd n))
      have := nonneg_of_mul_nonneg_left this (Sp n)
      linarith [hd n]
  exact close_of_negligible E (hyperfilter ℕ) hsol Sp
    (fun i j => tendsto_of_le _ _ fun n => off n _ _ (offsA E (cy n) i j))
    (fun i j => tendsto_of_le _ _ fun n => off n _ _ (offsB E (cx n) i j))
    (fun i => tendsto_of_le _ _ fun n => ini n _ (cx n i))
    (fun i => tendsto_of_le _ _ fun n => ini n _ (cy n i)) hε

theorem stable [Near g] [Fit g] (E : Centre g p q) : IsStable (rowM g) (colM g) p q := by
  by_contra hcon
  unfold IsStable at hcon
  push Not at hcon
  obtain ⟨ε, hε, H⟩ := hcon
  have dpos : ∀ n : ℕ, 0 < min (ε / 2) (1 / ((n:ℝ) + 1)) := fun n =>
    lt_min (by linarith) (by positivity)
  choose x y hsol hx0 hy0 t ht hfar using fun n : ℕ => H _ (dpos n)
  have hx1 := fun n => (hx0 n).trans_le (min_le_left _ _)
  have hy1 := fun n => (hy0 n).trans_le (min_le_left _ _)
  have hx2 := fun n => (hx0 n).trans_le (min_le_right _ _)
  have hy2 := fun n => (hy0 n).trans_le (min_le_right _ _)
  -- the solutions need a definite time to get away
  have hS : ∀ n, ε / 2 ≤ Real.exp (t n) - 1 := fun n => by
    have ix : ∀ᵐ s, 0 < s → ∃ r ∈ BestReply (rowM g *ᵥ y n s), HasDerivAt (x n) (r - x n s) s := by
      filter_upwards [(hsol n).incl] with s hs h0 using (hs h0).1
    have iy : ∀ᵐ s, 0 < s → ∃ r ∈ BestReply (x n s ᵥ* colM g), HasDerivAt (y n) (r - y n s) s := by
      filter_upwards [(hsol n).incl] with s hs h0 using (hs h0).2
    have mx := moved (hsol n).acx ix (hsol n).memx (ht n)
    have my := moved (hsol n).acy iy (hsol n).memy (ht n)
    by_cases hc : dist (x n (t n)) p < ε
    · have := hfar n hc
      have := dist_triangle (y n (t n)) (y n 0) q
      linarith [hy1 n]
    · have := dist_triangle (x n (t n)) (x n 0) p
      linarith [hx1 n, not_lt.1 hc]
  obtain ⟨n, h1, h2⟩ := close_of_bound E (K := 2 / ε) hsol (fun n => by linarith [hS n])
    (fun n => (hx2 n).le) (fun n => (hy2 n).le) (fun n => by
      have e : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
      have : 1 ≤ 2 / ε * (Real.exp (t n) - 1) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hε]; linarith [hS n]
      nlinarith) hε
  exact absurd h2 (not_lt.2 (hfar n h1))

lemma dist_le_one {x e : Fin 3 → ℝ} (hx : IsMixed x) (he : IsMixed e) : dist x e ≤ 1 := by
  have le : ∀ {z : Fin 3 → ℝ}, IsMixed z → ∀ i, z i ≤ 1 := fun {z} hz i => by
    have := hz.2; rw [Fin.sum_univ_three] at this
    have := hz.1 0; have := hz.1 1; have := hz.1 2
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  refine (dist_pi_le_iff zero_le_one).2 fun i => ?_
  rw [Real.dist_eq, abs_le]
  have := le hx i; have := le he i; have := hx.1 i; have := he.1 i
  constructor <;> linarith

theorem equilibrium (E : Centre g p q) : IsEquilibrium (rowM g) (colM g) p q := by
  obtain ⟨a0, a1, a2⟩ := rowPay g q; obtain ⟨b0, b1, b2⟩ := colPay g p
  have := E.p1; have := E.p2; have := E.q1; have := E.q2
  refine ⟨⟨E.memp, fun i _ j => ?_⟩, ⟨E.memq, fun i _ j => ?_⟩⟩ <;> fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at * <;> linarith

/-- Resting at an equilibrium is a solution, so the solution class is not empty. -/
theorem rest_isBRSolution (h : IsEquilibrium (rowM g) (colM g) p q) :
    IsBRSolution (rowM g) (colM g) (fun _ => p) (fun _ => q) where
  acx _ _ _ := ContDiffOn.absolutelyContinuousOnInterval contDiff_const.contDiffOn
  acy _ _ _ := ContDiffOn.absolutelyContinuousOnInterval contDiff_const.contDiffOn
  memx _ _ := h.1.1
  memy _ _ := h.2.1
  incl := .of_forall fun t _ => ⟨⟨p, h.1, by simpa using hasDerivAt_const t p⟩,
    ⟨q, h.2, by simpa using hasDerivAt_const t q⟩⟩

/-- Every solution approaches the equilibrium, uniformly in the start. -/
theorem attracting [Near g] [Fit g] (E : Centre g p q) : IsUniformlyAttracting (rowM g) (colM g) p q := by
  by_contra hcon
  unfold IsUniformlyAttracting at hcon
  push Not at hcon
  obtain ⟨ε, hε, H⟩ := hcon
  choose x y hsol t ht hfar using fun n : ℕ => H ((n:ℝ) + 1)
  have hS : ∀ n : ℕ, (n:ℝ) + 1 ≤ Real.exp (t n) - 1 := fun n => by
    linarith [Real.add_one_le_exp (t n), ht n]
  obtain ⟨n, h1, h2⟩ := close_of_bound E (K := 1) (d := fun _ => 1) hsol
    (fun n => lt_of_lt_of_le (by positivity) (hS n))
    (fun n => dist_le_one ((hsol n).memx 0 le_rfl) E.memp)
    (fun n => dist_le_one ((hsol n).memy 0 le_rfl) E.memq) (fun n => by
      have : (0:ℝ) < (n:ℝ) + 1 := by positivity
      rw [one_mul, one_div, inv_mul_eq_div, le_div_iff₀ this, one_mul]
      exact hS n) hε
  exact absurd h2 (not_lt.2 (hfar n h1))

/-- The equilibrium is the only one: any other would be a solution that stays away. -/
theorem unique [Near g] [Fit g] (E : Centre g p q) {p' q' : Fin 3 → ℝ}
    (h : IsEquilibrium (rowM g) (colM g) p' q') : p' = p ∧ q' = q := by
  constructor <;> refine eq_of_forall_dist_le fun ε hε => ?_ <;>
    obtain ⟨T, hT⟩ := attracting E ε hε
  · exact (hT _ _ (rest_isBRSolution h) T le_rfl).1.le
  · exact (hT _ _ (rest_isBRSolution h) T le_rfl).2.le

theorem not_rescaled [Near g] : ¬ IsRescaledZeroSum (rowM g) (colM g) := by
  rintro ⟨c, hc, D, α, β, h⟩
  have k : ∀ i j, colM g i j = c * rowM g i j - c * α j + β i := fun i j => by
    rw [(h i j).1, (h i j).2]; ring
  have h10 := k 1 0; have h11 := k 1 1; have h20 := k 2 0; have h21 := k 2 1
  simp [rowM, colM] at h10 h11 h20 h21
  -- on rows 1, 2 and columns 0, 1 both players' double differences have the same sign
  obtain ⟨pa, α0, L0, β0, e0, f0, C0, l0, ef, mb⟩ := Near.pos g
  have : c * g.L = g.C := by linarith
  nlinarith

end HofbauerBR
