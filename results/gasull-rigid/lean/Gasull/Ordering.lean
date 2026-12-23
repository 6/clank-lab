import Gasull.Order

/-! The ordering of two paired branches along a periodic orbit with multiplier one. -/

open Set Filter Topology Real

namespace Gasull

theorem hasDerivAt_tanh' (x : ℝ) : HasDerivAt tanh (1 - tanh x ^ 2) x := by
  have hc := (cosh_pos x).ne'
  have h := (hasDerivAt_sinh x).div (hasDerivAt_cosh x) hc
  have e : tanh = sinh / cosh := by ext y; simp [tanh_eq_sinh_div_cosh]
  rw [e]
  refine h.congr_deriv ?_
  simp only [Pi.div_apply]
  field_simp

theorem tanh_sq_lt (x : ℝ) : tanh x ^ 2 < 1 := by
  have h : tanh x ∈ Ioo (-1 : ℝ) 1 := tanh_bijOn.mapsTo (mem_univ x)
  nlinarith [h.1, h.2]

theorem tanh_strictMono' : StrictMono tanh :=
  strictMono_of_hasDerivAt_pos hasDerivAt_tanh' fun x => sub_pos.2 (tanh_sq_lt x)

theorem tanh_sub_le {x y : ℝ} (h : x ≤ y) : tanh y - tanh x ≤ y - x := by
  have hm : Monotone fun z => z - tanh z :=
    monotone_of_hasDerivAt_nonneg (fun z => (hasDerivAt_id' z).sub (hasDerivAt_tanh' z))
      fun z => by simp only [Pi.zero_apply]; nlinarith [sq_nonneg (tanh z)]
  have := hm h
  simp only at this
  linarith

/-- Derivative of the slope `2 j + G` where `G = (1 - j²) g`. -/
theorem slope_deriv {A g : ℝ → ℝ} {K t : ℝ}
    (hA : HasDerivAt A (2*tanh (A t) + (1 - tanh (A t)^2)*g t) t)
    (hg : HasDerivAt g (g t*(K*((1 - tanh (A t)^2)*g t)^2 - 1 + tanh (A t)^2)) t) :
    HasDerivAt (fun s => 2*tanh (A s) + (1 - tanh (A s)^2)*g s)
      (K*((1 - tanh (A t)^2)*g t)^3
        - 2*tanh (A t)*(2*tanh (A t) + (1 - tanh (A t)^2)*g t)^2
        + (1 + 3*tanh (A t)^2)*(2*tanh (A t) + (1 - tanh (A t)^2)*g t)
        + 2*tanh (A t)*(1 - tanh (A t)^2)) t := by
  have hj := (hasDerivAt_tanh' (A t)).comp t hA
  have h := (hj.const_mul 2).add (((hj.pow 2).const_sub 1).mul hg)
  refine h.congr_deriv ?_
  simp only [Function.comp, Pi.pow_apply]
  push_cast
  ring

/-- Sign of the second derivative of `A₂ - A₁` at a stationary point. -/
theorem stationary_neg {j1 j2 G1 G2 K1 K2 K0 B : ℝ} (hK1 : K1 < K0) (hK2 : K0 < K2)
    (hK0 : 0 < K0) (hB : 0 < B) (hBK : 2 ≤ (3/2 + 6*K0)*B^2) (hG1 : G1 ≤ -B) (hG2 : G2 < 0)
    (hd : j1 < j2) (hs : 2*j2 + G2 = 2*j1 + G1) :
    (K2*G2^3 - 2*j2*(2*j2 + G2)^2 + (1 + 3*j2^2)*(2*j2 + G2) + 2*j2*(1 - j2^2))
      - (K1*G1^3 - 2*j1*(2*j1 + G1)^2 + (1 + 3*j1^2)*(2*j1 + G1) + 2*j1*(1 - j1^2)) < 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, j2 = j1 + d := ⟨j2 - j1, by ring⟩
  have hd0 : 0 < d := by linarith
  obtain ⟨z, hz⟩ : ∃ z, z = d - G1 := ⟨_, rfl⟩
  have e1 : G1 = d - z := by linarith
  have e2 : G2 = -d - z := by linarith
  have hzB : B < z := by linarith
  have h2 : K2*G2^3 < K0*G2^3 := by
    have : G2^3 < 0 := Odd.pow_neg (by decide) hG2
    nlinarith
  have hG1' : G1 < 0 := by linarith
  have h1 : K0*G1^3 < K1*G1^3 := by
    have : G1^3 < 0 := Odd.pow_neg (by decide) hG1'
    nlinarith
  have hz2 : 2 < (3/2 + 6*K0)*z^2 := by
    have : B^2 < z^2 := by nlinarith
    nlinarith
  have key : (K0*G2^3 - K0*G1^3) + d*(2 - 2*z^2 + (2*j1+d)*z - ((2*j1+d)^2 + d^2)/2) < 0 := by
    rw [e1, e2]
    have : K0*(-d-z)^3 - K0*(d-z)^3 = -d*(6*K0*z^2) - 2*K0*d^3 := by ring
    rw [this]
    have h3 : 0 < 2*K0*d^3 := by positivity
    have h4 : 2 - 2*z^2 + (2*j1+d)*z - ((2*j1+d)^2 + d^2)/2 ≤ 2 - 3/2*z^2 := by
      nlinarith [sq_nonneg (z - (2*j1+d)), sq_nonneg d]
    nlinarith
  have e3 : (K2*G2^3 - 2*(j1+d)*(2*(j1+d) + G2)^2 + (1 + 3*(j1+d)^2)*(2*(j1+d) + G2)
        + 2*(j1+d)*(1 - (j1+d)^2))
      - (K1*G1^3 - 2*j1*(2*j1 + G1)^2 + (1 + 3*j1^2)*(2*j1 + G1) + 2*j1*(1 - j1^2))
      = K2*G2^3 - K1*G1^3 + d*(2 - 2*z^2 + (2*j1+d)*z - ((2*j1+d)^2 + d^2)/2) := by
    rw [e1, e2]; ring
  rw [e3]
  linarith

/-- Slope of a branch: the derivative of `A` along the orbit. -/
noncomputable def sl (A g : ℝ) : ℝ := 2*tanh A + (1 - tanh A^2)*g

/-- Logarithmic derivative of the coefficient `g`. -/
noncomputable def ld (A g K : ℝ) : ℝ := K*((1 - tanh A^2)*g)^2 - 1 + tanh A^2

/-- `2A + sinh 2A` has derivative `4 sinh 2A + 4 g` along a branch. -/
theorem dX {A : ℝ → ℝ} {g t : ℝ} (h : HasDerivAt A (sl (A t) g) t) :
    HasDerivAt (fun s => 2*A s + sinh (2*A s)) (4*sinh (2*A t) + 4*g) t := by
  have h1 := (h.const_mul 2).add ((h.const_mul 2).sinh)
  refine h1.congr_deriv ?_
  have hc := (cosh_pos (A t)).ne'
  have h2 := cosh_sq (A t)
  rw [cosh_two_mul, sinh_two_mul, sl, tanh_eq_sinh_div_cosh]
  field_simp
  simp only [h2]
  ring

/-- The paired equations on `(0,T)`. The second coefficient changes sign at `m`. -/
structure Pair (T m K0 Ks B : ℝ) (A1 A2 g1 g2 K1 K2 : ℝ → ℝ) : Prop where
  hm : 0 < m
  hmT : m < T
  cA1 : ContinuousOn A1 (Icc 0 T)
  cA2 : ContinuousOn A2 (Icc 0 T)
  start : A1 0 = A2 0
  stop : A1 T + A2 T = 0
  dA1 : ∀ t ∈ Ioo 0 T, HasDerivAt A1 (sl (A1 t) (g1 t)) t
  dA2 : ∀ t ∈ Ioo 0 T, HasDerivAt A2 (sl (A2 t) (g2 t)) t
  dg1 : ∀ t ∈ Ioo 0 T, HasDerivAt g1 (g1 t*ld (A1 t) (g1 t) (K1 t)) t
  dg2 : ∀ t ∈ Ioo 0 T, t ≠ m → HasDerivAt g2 (g2 t*ld (A2 t) (g2 t) (K2 t)) t
  cg2 : ContinuousAt g2 m
  g1neg : ∀ t ∈ Ioo 0 T, g1 t < 0
  g2pos : ∀ t ∈ Ioo 0 m, 0 < g2 t
  g2m : g2 m = 0
  g2neg : ∀ t ∈ Ioo m T, g2 t < 0
  hKs : Ks < 0
  hK0 : 0 < K0
  K2s : ∀ t ∈ Ioo 0 m, K2 t < Ks
  K1s : ∀ t ∈ Ioo 0 m, Ks < K1 t
  K10 : ∀ t ∈ Ioo m T, K1 t < K0
  K20 : ∀ t ∈ Ioo m T, K0 < K2 t
  hB : 0 < B
  hBK : 2 ≤ (3/2 + 6*K0)*B^2
  b1 : ∀ t ∈ Ioo m T, (1 - tanh (A1 t)^2)*g1 t ≤ -B
  b2 : ∀ t ∈ Ioo m T, 1 < 2*K0*(1 - tanh (A1 t)^2)*g1 t^2
  lim0 : Tendsto (fun t => g2 t/g1 t) (𝓝[>] 0) (𝓝 (-1))
  limT : Tendsto (fun t => g2 t/g1 t) (𝓝[<] T) (𝓝 1)

namespace Pair
variable {T m K0 Ks B : ℝ} {A1 A2 g1 g2 K1 K2 : ℝ → ℝ} (H : Pair T m K0 Ks B A1 A2 g1 g2 K1 K2)
include H

theorem dq {t : ℝ} (ht : t ∈ Ioo 0 T) (hne : t ≠ m) :
    HasDerivAt (fun t => g2 t/g1 t)
      (g2 t/g1 t*(ld (A2 t) (g2 t) (K2 t) - ld (A1 t) (g1 t) (K1 t))) t := by
  have h := (H.dg2 t ht hne).div (H.dg1 t ht) (H.g1neg t ht).ne
  refine h.congr_deriv ?_
  have := (H.g1neg t ht).ne
  field_simp

theorem dU {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun t => A2 t - A1 t) (sl (A2 t) (g2 t) - sl (A1 t) (g1 t)) t :=
  (H.dA2 t ht).sub (H.dA1 t ht)

theorem dV {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun t => A1 t + A2 t) (sl (A1 t) (g1 t) + sl (A2 t) (g2 t)) t :=
  (H.dA1 t ht).add (H.dA2 t ht)

theorem cU : ContinuousOn (fun t => A2 t - A1 t) (Icc 0 T) := H.cA2.sub H.cA1
theorem cV : ContinuousOn (fun t => A1 t + A2 t) (Icc 0 T) := H.cA1.add H.cA2

/-- `A₁ < A₂` up to the sign change. -/
theorem U_pos1 : ∀ t ∈ Ioc 0 m, 0 < A2 t - A1 t := by
  refine pos_of_growth (c := 2) (H.cU.mono (Icc_subset_Icc_right H.hmT.le))
    (by simp [H.start]) (fun t ht => H.dU ⟨ht.1, ht.2.trans_lt H.hmT⟩) fun t ht hle => ?_
  have h1 := tanh_sub_le (show A2 t ≤ A1 t by linarith)
  have h2 : 0 ≤ g2 t := by
    rcases eq_or_lt_of_le ht.2 with h | h
    · rw [h, H.g2m]
    · exact (H.g2pos t ⟨ht.1, h⟩).le
  have h3 := H.g1neg t ⟨ht.1, ht.2.trans_lt H.hmT⟩
  have h4 := mul_nonneg (sub_pos.2 (tanh_sq_lt (A2 t))).le h2
  have h5 := mul_neg_of_pos_of_neg (sub_pos.2 (tanh_sq_lt (A1 t))) h3
  unfold sl
  linarith

/-- `A₁ + A₂ > 0` after the sign change. -/
theorem V_pos2 : ∀ t ∈ Ico m T, 0 < A1 t + A2 t := by
  have hc : ContinuousOn (fun s => A1 (-s) + A2 (-s)) (Icc (-T) (-m)) :=
    (H.cV.mono (Icc_subset_Icc_left H.hm.le)).comp continuous_neg.continuousOn
      fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h := pos_of_growth (c := 0) (f' := fun s => -(sl (A1 (-s)) (g1 (-s)) + sl (A2 (-s)) (g2 (-s))))
    hc (by simp [H.stop]) (fun t ht => ?_) (fun t ht hle => ?_)
  · intro t ht
    simpa using h (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · have h1 := (H.dV (t := -t) ⟨by linarith [ht.2, H.hm], by linarith [ht.1]⟩).comp t (hasDerivAt_neg t)
    refine h1.congr_deriv (by ring)
  · obtain ⟨s, rfl⟩ : ∃ s, t = -s := ⟨-t, by ring⟩
    simp only [neg_neg] at hle ⊢
    have hs : s ∈ Ico m T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h2 : g2 s ≤ 0 := by
      rcases eq_or_lt_of_le hs.1 with h | h
      · rw [← h, H.g2m]
      · exact (H.g2neg s ⟨h, hs.2⟩).le
    have h3 := H.g1neg s ⟨H.hm.trans_le hs.1, hs.2⟩
    have h1 := tanh_strictMono'.monotone (show A2 s ≤ -A1 s by linarith)
    rw [tanh_neg] at h1
    have h4 := mul_nonpos_of_nonneg_of_nonpos (sub_pos.2 (tanh_sq_lt (A2 s))).le h2
    have h5 := mul_neg_of_pos_of_neg (sub_pos.2 (tanh_sq_lt (A1 s))) h3
    unfold sl
    linarith

/-- Before the sign change, the ratio moves one way while `A₁ + A₂ ≤ 0`. -/
theorem ld_lt {t : ℝ} (ht : t ∈ Ioo 0 m) (hV : A1 t + A2 t ≤ 0) (hg : -g1 t ≤ g2 t) :
    ld (A2 t) (g2 t) (K2 t) - ld (A1 t) (g1 t) (K1 t) < 0 := by
  have hU := H.U_pos1 t ⟨ht.1, ht.2.le⟩
  have h1 := tanh_strictMono' (show A1 t < A2 t by linarith)
  have h2 := tanh_strictMono'.monotone (show A2 t ≤ -A1 t by linarith)
  rw [tanh_neg] at h2
  have h3 := H.g1neg t ⟨ht.1, ht.2.trans H.hmT⟩
  have h4 := sub_pos.2 (tanh_sq_lt (A1 t))
  have hj : tanh (A2 t)^2 ≤ tanh (A1 t)^2 := by nlinarith
  have h5 : -((1 - tanh (A1 t)^2)*g1 t) ≤ (1 - tanh (A2 t)^2)*g2 t := by nlinarith
  have h6 : (1 - tanh (A1 t)^2)*g1 t < 0 := mul_neg_of_pos_of_neg h4 h3
  have k1 := H.K1s t ht
  have k2 := H.K2s t ht
  have k3 := H.hKs
  unfold ld
  generalize (1 - tanh (A1 t)^2)*g1 t = G1 at *
  generalize (1 - tanh (A2 t)^2)*g2 t = G2 at *
  have e1 : 0 < G1^2 := sq_pos_of_neg h6
  have e2 : G1^2 ≤ G2^2 := by nlinarith
  nlinarith

/-- `A₁ + A₂ > 0` before the sign change. -/
theorem V_pos1 : ∀ t ∈ Ioo 0 m, 0 < A1 t + A2 t := by
  intro t1 ht1
  by_contra hn
  have hsub : ∀ {x y : ℝ}, 0 < x → y ≤ m → Icc x y ⊆ Icc 0 T := fun hx hy z hz =>
    ⟨hx.le.trans hz.1, hz.2.trans (hy.trans H.hmT.le)⟩
  obtain ⟨s, hs, hs0, hs1⟩ := last_nonpos ht1.2.le (H.cV.mono (hsub ht1.1 le_rfl))
    (not_lt.1 hn) (H.V_pos2 m ⟨le_rfl, H.hmT⟩)
  have hsm : s ∈ Ioo 0 m := ⟨ht1.1.trans_le hs.1, hs.2⟩
  have hin : ∀ {t}, t ∈ Ioo 0 m → t ∈ Ioo 0 T := fun h => ⟨h.1, h.2.trans H.hmT⟩
  let e := fun t => -(g2 t/g1 t) - 1
  have he : ∀ {t}, t ∈ Ioo 0 m → (0 ≤ e t ↔ -g1 t ≤ g2 t) := fun {t} ht => by
    have := H.g1neg t (hin ht)
    simp only [e]
    rw [← div_neg, sub_nonneg, le_div_iff₀ (neg_pos.2 this), one_mul]
  have he' : ∀ {t}, t ∈ Ioo 0 m → (0 < e t ↔ -g1 t < g2 t) := fun {t} ht => by
    have := H.g1neg t (hin ht)
    simp only [e]
    rw [← div_neg, sub_pos, lt_div_iff₀ (neg_pos.2 this), one_mul]
  have hq : ∀ {t}, t ∈ Ioo 0 m → g2 t/g1 t < 0 := fun ht =>
    div_neg_of_pos_of_neg (H.g2pos _ ht) (H.g1neg _ (hin ht))
  have de : ∀ {t}, t ∈ Ioo 0 m → HasDerivAt e
      (-(g2 t/g1 t*(ld (A2 t) (g2 t) (K2 t) - ld (A1 t) (g1 t) (K1 t)))) t := fun ht =>
    ((H.dq (hin ht) ht.2.ne).neg).sub_const 1
  have de' : ∀ {t}, t ∈ Ioo 0 m → A1 t + A2 t ≤ 0 → 0 ≤ e t →
      -(g2 t/g1 t*(ld (A2 t) (g2 t) (K2 t) - ld (A1 t) (g1 t) (K1 t))) < 0 := fun ht h1 h2 =>
    neg_neg_of_pos (mul_pos_of_neg_of_neg (hq ht) (H.ld_lt ht h1 ((he ht).1 h2)))
  -- at the last zero of the sum the second coefficient dominates
  have hes : 0 ≤ e s := by
    rw [he hsm]
    by_contra hlt
    have hlt := not_le.1 hlt
    have hA : A2 s = -A1 s := by linarith
    have hneg : sl (A1 s) (g1 s) + sl (A2 s) (g2 s) < 0 := by
      have := sub_pos.2 (tanh_sq_lt (A1 s))
      unfold sl
      rw [hA, tanh_neg]
      nlinarith
    have h1 := eventually_right (H.dV (hin hsm)).neg (neg_pos.2 hneg)
    obtain ⟨y, hy, hy'⟩ := (h1.and (Ioc_mem_nhdsGT hsm.2)).exists
    have := hs1 y hy'
    simp only [Pi.neg_apply] at hy
    linarith
  have hnear : ∀ᶠ y in 𝓝[<] s, 0 < e y := by
    rcases eq_or_lt_of_le hes with h | h
    · have h1 := eventually_left (de hsm).neg (neg_pos.2 (de' hsm hs0.le hes))
      filter_upwards [h1] with y hy
      simp only [Pi.neg_apply] at hy
      linarith
    · exact ((de hsm).continuousAt.eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
  obtain ⟨l, hl, hl'⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 hnear
  -- where the coefficient dominates up to `s`, the sum is negative
  have P : ∀ t ∈ Ioo 0 s, (∀ y ∈ Ico t s, 0 < e y) → A1 t + A2 t < 0 := by
    intro t ht hy
    by_contra hge
    have hge := not_lt.1 hge
    have hpos : ∀ y ∈ Ico t s, 0 ≤ A1 y + A2 y := by
      intro y hyt
      rcases eq_or_lt_of_le hyt.1 with h | h
      · rwa [← h]
      · refine (pos_of_growth (c := 2) (H.cV.mono (hsub ht.1 (hyt.2.le.trans hsm.2.le))) hge
          (fun z hz => H.dV (hin ⟨ht.1.trans hz.1, hz.2.trans_lt (hyt.2.trans hsm.2)⟩))
          (fun z hz hz0 => ?_) y ⟨h, le_rfl⟩).le
        have hzm : z ∈ Ioo 0 m := ⟨ht.1.trans hz.1, hz.2.trans_lt (hyt.2.trans hsm.2)⟩
        have h1 := (he' hzm).1 (hy z ⟨hz.1.le, hz.2.trans_lt hyt.2⟩)
        have h2 := tanh_sub_le (show A2 z ≤ -A1 z by linarith)
        have hU := H.U_pos1 z ⟨hzm.1, hzm.2.le⟩
        have h3 := tanh_strictMono' (show A1 z < A2 z by linarith)
        have h4 := tanh_strictMono'.monotone (show A2 z ≤ -A1 z by linarith)
        rw [tanh_neg] at h2 h4
        have h5 := sub_pos.2 (tanh_sq_lt (A1 z))
        have h6 := H.g1neg z (hin hzm)
        have hj : tanh (A2 z)^2 ≤ tanh (A1 z)^2 := by nlinarith
        have h7 : -((1 - tanh (A1 z)^2)*g1 z) < (1 - tanh (A2 z)^2)*g2 z := by nlinarith
        unfold sl
        linarith
    let X := fun t => (2*A1 t + sinh (2*A1 t)) + (2*A2 t + sinh (2*A2 t))
    have hX : StrictMonoOn X (Icc t s) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ fun y hy' => ?_
      · have c1 := H.cA1.mono (hsub ht.1 hsm.2.le)
        have c2 := H.cA2.mono (hsub ht.1 hsm.2.le)
        fun_prop
      · rw [interior_Icc] at hy'
        have hym : y ∈ Ioo 0 m := ⟨ht.1.trans hy'.1, hy'.2.trans hsm.2⟩
        have d := (dX (H.dA1 y (hin hym))).add (dX (H.dA2 y (hin hym)))
        have d' : deriv X y = _ := d.deriv
        rw [d']
        have h1 := (he' hym).1 (hy y ⟨hy'.1.le, hy'.2⟩)
        have h2 := hpos y ⟨hy'.1.le, hy'.2⟩
        have h3 := sinh_strictMono.monotone (show -(2*A1 y) ≤ 2*A2 y by linarith)
        rw [sinh_neg] at h3
        linarith
    have h1 := hX ⟨le_rfl, ht.2.le⟩ ⟨ht.2.le, le_rfl⟩ ht.2
    have h2 : X s = 0 := by
      have : A2 s = -A1 s := by linarith
      simp only [X, this, mul_neg, sinh_neg]; ring
    have h3 : 0 ≤ X t := by
      have h3 := sinh_strictMono.monotone (show -(2*A1 t) ≤ 2*A2 t by linarith)
      rw [sinh_neg] at h3
      simp only [X]; linarith
    linarith
  -- the coefficient dominates all the way back to 0
  have Q : ∀ t ∈ Ioo 0 s, 0 < e t := by
    intro t ht
    by_contra hle
    have hle := not_lt.1 hle
    obtain ⟨y0, hy0, hy0s⟩ := exists_between (max_lt hl ht.2)
    have hy0e : 0 < e y0 := hl' ⟨(le_max_left _ _).trans_lt hy0, hy0s⟩
    have hce : ContinuousOn e (Icc t y0) := fun y hy =>
      (de ⟨ht.1.trans_le hy.1, hy.2.trans_lt (hy0s.trans hsm.2)⟩).continuousAt.continuousWithinAt
    obtain ⟨s4, h4, h40, h41⟩ := last_nonpos ((le_max_right _ _).trans hy0.le) hce hle hy0e
    have h4s : s4 < s := h4.2.trans hy0s
    have h4m : s4 ∈ Ioo 0 m := ⟨ht.1.trans_le h4.1, h4s.trans hsm.2⟩
    have hall : ∀ y ∈ Ioo s4 s, 0 < e y := fun y hy => by
      by_cases h : y ≤ y0
      · exact h41 y ⟨hy.1, h⟩
      · exact hl' ⟨((le_max_left _ _).trans_lt hy0).trans (not_le.1 h), hy.2⟩
    have hV : A1 s4 + A2 s4 ≤ 0 := by
      have hc : ContinuousWithinAt (fun t => A1 t + A2 t) (Ioi s4) s4 :=
        (H.dV (hin h4m)).continuousAt.continuousWithinAt
      refine le_of_tendsto hc ?_
      filter_upwards [Ioo_mem_nhdsGT h4s] with y hy
      exact (P y ⟨h4m.1.trans hy.1, hy.2⟩ fun z hz => hall z ⟨hy.1.trans_le hz.1, hz.2⟩).le
    have h1 := eventually_right (de h4m).neg (neg_pos.2 (de' h4m hV h40.ge))
    obtain ⟨y, hy, hy'⟩ := (h1.and (Ioo_mem_nhdsGT h4s)).exists
    have := hall y hy'
    simp only [Pi.neg_apply] at hy
    linarith
  have hanti : StrictAntiOn e (Ioo 0 s) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) (fun y hy =>
      (de ⟨hy.1, hy.2.trans hsm.2⟩).continuousAt.continuousWithinAt) fun y hy => ?_
    rw [interior_Ioo] at hy
    have hym : y ∈ Ioo 0 m := ⟨hy.1, hy.2.trans hsm.2⟩
    rw [(de hym).deriv]
    exact de' hym (P y hy fun z hz => Q z ⟨hy.1.trans_le hz.1, hz.2⟩).le (Q y hy).le
  have hlim : Tendsto e (𝓝[>] 0) (𝓝 0) := by
    have := H.lim0.neg.sub_const 1
    simpa [e] using this
  have h2 : s/2 ∈ Ioo 0 s := ⟨by linarith [hsm.1], by linarith [hsm.1]⟩
  have h3 : e (s/2) ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT h2.1] with y hy
    exact (hanti ⟨hy.1, hy.2.trans h2.2⟩ h2 hy.2).le
  exact absurd (Q _ h2) (not_lt.2 h3)

theorem V_pos : ∀ t ∈ Ioo 0 T, 0 < A1 t + A2 t := fun t ht =>
  (lt_or_ge t m).elim (fun h => H.V_pos1 t ⟨ht.1, h⟩) fun h => H.V_pos2 t ⟨h, ht.2⟩

/-- After the sign change, the ratio moves the other way while the slope difference is `≤ 0`. -/
theorem ld_gt {t : ℝ} (ht : t ∈ Ioo m T) (hD : sl (A2 t) (g2 t) ≤ sl (A1 t) (g1 t))
    (hg : g2 t ≤ g1 t) :
    0 < ld (A2 t) (g2 t) (K2 t) - ld (A1 t) (g1 t) (K1 t) := by
  have hV := H.V_pos2 t ⟨ht.1.le, ht.2⟩
  have h0 : t ∈ Ioo 0 T := ⟨H.hm.trans ht.1, ht.2⟩
  have h3 := H.g1neg t h0
  have h2 := tanh_strictMono' (show -A1 t < A2 t by linarith)
  rw [tanh_neg] at h2
  have h4 := sub_pos.2 (tanh_sq_lt (A1 t))
  have h5 := sub_pos.2 (tanh_sq_lt (A2 t))
  have h6 : (1 - tanh (A1 t)^2)*g1 t < 0 := mul_neg_of_pos_of_neg h4 h3
  have h7 : (1 - tanh (A2 t)^2)*g2 t < 0 := mul_neg_of_pos_of_neg h5 (H.g2neg t ht)
  have k1 := H.K10 t ht
  have k2 := H.K20 t ht
  have k0 := H.hK0
  have b2 := H.b2 t ht
  unfold sl at hD
  unfold ld
  have m1 : K1 t*((1 - tanh (A1 t)^2)*g1 t)^2 < K0*((1 - tanh (A1 t)^2)*g1 t)^2 :=
    mul_lt_mul_of_pos_right k1 (sq_pos_of_neg h6)
  have m2 : K0*((1 - tanh (A2 t)^2)*g2 t)^2 < K2 t*((1 - tanh (A2 t)^2)*g2 t)^2 :=
    mul_lt_mul_of_pos_right k2 (sq_pos_of_neg h7)
  generalize tanh (A1 t) = j1 at *
  generalize tanh (A2 t) = j2 at *
  rcases le_total j1 j2 with h | h
  · have e1 : (1 - j2^2)*g2 t ≤ (1 - j1^2)*g1 t := by linarith
    have e2 : ((1 - j1^2)*g1 t)^2 ≤ ((1 - j2^2)*g2 t)^2 := by nlinarith
    have e3 : j1^2 ≤ j2^2 := by nlinarith
    nlinarith
  · have e3 : j2^2 ≤ j1^2 := by nlinarith
    have e4 : ((1 - j2^2)*g1 t)^2 ≤ ((1 - j2^2)*g2 t)^2 := by
      have : (1 - j2^2)*g2 t ≤ (1 - j2^2)*g1 t := mul_le_mul_of_nonneg_left hg h5.le
      have : (1 - j2^2)*g1 t < 0 := mul_neg_of_pos_of_neg h5 h3
      nlinarith
    have e5 : K0*((1 - j2^2)*g1 t)^2 ≤ K0*((1 - j2^2)*g2 t)^2 := mul_le_mul_of_nonneg_left e4 k0.le
    have e6 : 0 ≤ (j1^2 - j2^2)*(K0*g1 t^2*(2 - j1^2 - j2^2) - 1) := by
      refine mul_nonneg (by linarith) ?_
      have : 0 ≤ K0*g1 t^2 := by positivity
      nlinarith
    nlinarith

/-- The slope of branch 2 exceeds that of branch 1 after the sign change. -/
theorem D_pos2 : ∀ t ∈ Ico m T, sl (A1 t) (g1 t) < sl (A2 t) (g2 t) := by
  intro t1 ht1
  by_contra hn
  have hn := not_lt.1 hn
  have hin : ∀ {t}, t ∈ Ico m T → t ∈ Ioo 0 T := fun h => ⟨H.hm.trans_le h.1, h.2⟩
  let D := fun t => sl (A2 t) (g2 t) - sl (A1 t) (g1 t)
  have cg2 : ∀ {t}, t ∈ Ico m T → ContinuousAt g2 t := fun {t} ht => by
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h]; exact H.cg2
    · exact (H.dg2 t (hin ht) h.ne').continuousAt
  have cD : ∀ {t}, t ∈ Ico m T → ContinuousAt D t := fun {t} ht => by
    have c1 := (H.dA1 t (hin ht)).continuousAt
    have c2 := (H.dA2 t (hin ht)).continuousAt
    have c3 := (H.dg1 t (hin ht)).continuousAt
    have c4 := cg2 ht
    have c5 := (hasDerivAt_tanh' (A1 t)).continuousAt.comp c1
    have c6 := (hasDerivAt_tanh' (A2 t)).continuousAt.comp c2
    exact ((c6.const_mul 2).add ((continuousAt_const.sub (c6.pow 2)).mul c4)).sub
      ((c5.const_mul 2).add ((continuousAt_const.sub (c5.pow 2)).mul c3))
  have hDm : 0 < D m := by
    have h1 := tanh_strictMono' (show A1 m < A2 m by linarith [H.U_pos1 m ⟨H.hm, le_rfl⟩])
    have h2 := mul_neg_of_pos_of_neg (sub_pos.2 (tanh_sq_lt (A1 m))) (H.g1neg m ⟨H.hm, H.hmT⟩)
    simp only [D, sl, H.g2m]
    linarith
  obtain ⟨s, hs, hs0, hs1⟩ := first_nonpos ht1.1
    (fun t ht => (cD ⟨ht.1, ht.2.trans_lt ht1.2⟩).continuousWithinAt) hDm (sub_nonpos.2 hn)
  have hsT : s < T := hs.2.trans_lt ht1.2
  have hUs : 0 < A2 s - A1 s := by
    have hmono : MonotoneOn (fun t => A2 t - A1 t) (Icc m s) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (H.cU.mono fun x hx => ⟨H.hm.le.trans hx.1, hx.2.trans hsT.le⟩)
        (fun x hx => ?_) fun x hx => ?_
      all_goals rw [interior_Icc] at hx
      · exact (H.dU (hin ⟨hx.1.le, hx.2.trans hsT⟩)).differentiableAt.differentiableWithinAt
      · rw [(H.dU (hin ⟨hx.1.le, hx.2.trans hsT⟩)).deriv]
        exact (hs1 x ⟨hx.1.le, hx.2⟩).le
    exact (H.U_pos1 m ⟨H.hm, le_rfl⟩).trans_le (hmono ⟨le_rfl, hs.1.le⟩ ⟨hs.1.le, le_rfl⟩ hs.1.le)
  let w := fun t => g2 t/g1 t - 1
  have hoo : ∀ {t}, t ∈ Ico s T → t ∈ Ioo m T := fun h => ⟨hs.1.trans_le h.1, h.2⟩
  have hw : ∀ {t}, t ∈ Ioo m T → (0 < w t ↔ g2 t < g1 t) := fun {t} ht => by
    have := H.g1neg t (hin ⟨ht.1.le, ht.2⟩)
    simp only [w]
    rw [sub_pos, lt_div_iff_of_neg this, one_mul]
  have hw' : ∀ {t}, t ∈ Ioo m T → (0 ≤ w t ↔ g2 t ≤ g1 t) := fun {t} ht => by
    have := H.g1neg t (hin ⟨ht.1.le, ht.2⟩)
    simp only [w]
    rw [sub_nonneg, le_div_iff_of_neg this, one_mul]
  have dw : ∀ {t}, t ∈ Ioo m T → HasDerivAt w
      (g2 t/g1 t*(ld (A2 t) (g2 t) (K2 t) - ld (A1 t) (g1 t) (K1 t))) t := fun ht =>
    (H.dq (hin ⟨ht.1.le, ht.2⟩) ht.1.ne').sub_const 1
  have dw' : ∀ {t}, t ∈ Ioo m T → D t ≤ 0 → 0 ≤ w t →
      0 < g2 t/g1 t*(ld (A2 t) (g2 t) (K2 t) - ld (A1 t) (g1 t) (K1 t)) := fun ht h1 h2 =>
    mul_pos (div_pos_of_neg_of_neg (H.g2neg _ ht) (H.g1neg _ (hin ⟨ht.1.le, ht.2⟩)))
      (H.ld_gt ht (sub_nonpos.1 h1) ((hw' ht).1 h2))
  have hws : 0 < w s := by
    have hsm : s ∈ Ioo m T := ⟨hs.1, hsT⟩
    rw [hw hsm]
    have h1 := tanh_strictMono' (show A1 s < A2 s by linarith)
    have h2 := tanh_strictMono' (show -A1 s < A2 s by linarith [H.V_pos2 s ⟨hs.1.le, hsT⟩])
    rw [tanh_neg] at h2
    have h3 := H.g1neg s (hin ⟨hs.1.le, hsT⟩)
    have h4 := sub_pos.2 (tanh_sq_lt (A2 s))
    simp only [D, sl] at hs0
    by_contra hge
    have hge := not_lt.1 hge
    have h5 := mul_le_mul_of_nonneg_left hge h4.le
    have h6 : (1 - tanh (A1 s)^2)*g1 s ≤ (1 - tanh (A2 s)^2)*g1 s :=
      mul_le_mul_of_nonpos_right (by nlinarith) h3.le
    linarith
  have P : ∀ t ∈ Ico s T, (∀ y ∈ Ico s t, 0 < w y) → D t ≤ 0 := by
    intro t ht hy
    refine nonpos_of_zero (f := D) (fun x hx =>
      (cD ⟨hs.1.le.trans hx.1, hx.2.trans_lt ht.2⟩).continuousWithinAt) hs0.le
      (fun x hx hx0 => ?_) t ⟨ht.1, le_rfl⟩
    have hxm : x ∈ Ioo m T := hoo ⟨hx.1, hx.2.trans ht.2⟩
    have hxT := hin ⟨hxm.1.le, hxm.2⟩
    have h1 := (slope_deriv (H.dA2 x hxT) (H.dg2 x hxT hxm.1.ne')).sub
      (slope_deriv (H.dA1 x hxT) (H.dg1 x hxT))
    refine ⟨_, h1, ?_⟩
    have hgg := (hw hxm).1 (hy x hx)
    have h5 := sub_pos.2 (tanh_sq_lt (A2 x))
    have hG2 := mul_neg_of_pos_of_neg h5 (H.g2neg x hxm)
    have hD0 : 2*tanh (A2 x) + (1 - tanh (A2 x)^2)*g2 x
        = 2*tanh (A1 x) + (1 - tanh (A1 x)^2)*g1 x := by
      simp only [D, sl] at hx0; linarith
    refine stationary_neg (H.K10 x hxm) (H.K20 x hxm) H.hK0 H.hB H.hBK (H.b1 x hxm) hG2 ?_ hD0
    by_contra hge
    have hge := not_lt.1 hge
    have h2 := tanh_strictMono' (show -A1 x < A2 x by linarith [H.V_pos2 x ⟨hxm.1.le, hxm.2⟩])
    rw [tanh_neg] at h2
    have h6 := mul_lt_mul_of_pos_left hgg h5
    have h7 : (1 - tanh (A2 x)^2)*g1 x ≤ (1 - tanh (A1 x)^2)*g1 x :=
      mul_le_mul_of_nonpos_right (by nlinarith) (H.g1neg x hxT).le
    linarith
  have Q : ∀ t ∈ Ico s T, 0 < w t := by
    intro t ht
    by_contra hle
    have hle := not_lt.1 hle
    obtain ⟨s5, h5, h50, h51⟩ := first_nonpos ht.1 (fun x hx =>
      (dw (hoo ⟨hx.1, hx.2.trans_lt ht.2⟩)).continuousAt.continuousWithinAt) hws hle
    have h5T : s5 ∈ Ico s T := ⟨h5.1.le, h5.2.trans_lt ht.2⟩
    have h1 := eventually_left (dw (hoo h5T)) (dw' (hoo h5T) (P s5 h5T h51) h50.ge)
    obtain ⟨y, hy, hy'⟩ := (h1.and (Ico_mem_nhdsLT h5.1)).exists
    linarith [h51 y hy']
  have hmono : StrictMonoOn w (Ico s T) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico _ _) (fun y hy =>
      (dw (hoo hy)).continuousAt.continuousWithinAt) fun y hy => ?_
    rw [interior_Ico] at hy
    have hy' : y ∈ Ico s T := ⟨hy.1.le, hy.2⟩
    rw [(dw (hoo hy')).deriv]
    exact dw' (hoo hy') (P y hy' fun z hz => Q z ⟨hz.1, hz.2.trans hy.2⟩) (Q y hy').le
  have hlim : Tendsto w (𝓝[<] T) (𝓝 0) := by
    have := H.limT.sub_const 1
    simpa [w] using this
  have h3 : w s ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hsT] with y hy
    exact (hmono ⟨le_rfl, hsT⟩ ⟨hy.1.le, hy.2⟩ hy.1).le
  linarith

/-- The difference `A₂ - A₁` is positive and increasing on the whole interval. -/
theorem D_pos : ∀ t ∈ Ioo 0 T, sl (A1 t) (g1 t) < sl (A2 t) (g2 t) := by
  intro t ht
  rcases lt_or_ge t m with h | h
  · have h1 := tanh_strictMono' (show A1 t < A2 t by linarith [H.U_pos1 t ⟨ht.1, h.le⟩])
    have h2 := mul_neg_of_pos_of_neg (sub_pos.2 (tanh_sq_lt (A1 t))) (H.g1neg t ht)
    have h3 := mul_pos (sub_pos.2 (tanh_sq_lt (A2 t))) (H.g2pos t ⟨ht.1, h⟩)
    unfold sl; linarith
  · exact H.D_pos2 t ⟨h, ht.2⟩

theorem U_pos : ∀ t ∈ Ioo 0 T, 0 < A2 t - A1 t := by
  intro t ht
  have hmono : StrictMonoOn (fun t => A2 t - A1 t) (Icc 0 t) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (H.cU.mono (Icc_subset_Icc_right ht.2.le))
      fun x hx => ?_
    rw [interior_Icc] at hx
    have hx' : x ∈ Ioo 0 T := ⟨hx.1, hx.2.trans ht.2⟩
    rw [(H.dU hx').deriv]
    exact sub_pos.2 (H.D_pos x hx')
  have := hmono ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1
  simp only [H.start, sub_self] at this
  exact this

end Pair

end Gasull
