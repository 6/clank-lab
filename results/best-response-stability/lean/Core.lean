import Lap

open Set Filter Topology MeasureTheory

namespace HofbauerBR
variable {g : Payoffs} {R Q : Fin 3 → ℝ → ℝ}

/-- The exact conditions. With one lap normalised so that column play returns after time `1`
in row 0 before a crossing, `φ, ρ, s3, s4` are the durations of a lap that repeats itself. The
equations `r1`, `r2`, `r3` say that this lap closes up. The equation `one` says that the
recursion for `Z` has coefficient `1` on the positive side; `m` is its coefficient on the
negative side. `K, J, B, B'` are abbreviations. -/
class Fit (g : Payoffs) where
  (φ ρ s3 s4 m K J B B' : ℝ)
  eρ : 5 * ρ = g.e - g.f
  es4 : g.C * s4 = g.f
  es3 : g.C * s3 = g.e * φ + 5 * ρ
  r1 : φ * (g.L - g.α) = 210 * s3 + g.a
  r2 : 210 * ρ = g.a + φ * (g.α + g.L * ρ)
  r3 : g.a * s4 = (g.L - g.α) * ρ * φ - g.β * ρ + (210 - g.β) * s3
  eK : K * (210 * ρ * (g.L - g.α)) = g.C * (g.L - g.α) * ρ + (210 - g.β) * g.e
  eJ : J * g.a = K * φ * (g.L - g.α)
  eB : B * (g.C * ρ * (g.L - g.α)) = g.e * g.a
  eB' : g.a * B' = g.a * m + (210 - g.β)
  one : g.a * g.e = B * g.a * g.e - (210 - g.β) * g.e +
    K * (g.a * (g.a + g.L - g.α) - φ * (g.L - g.α) * (g.a - g.α))
  em : g.a * m * g.f = B * g.a * g.f - (210 - g.β) * g.f -
    K * (g.a * (g.β - g.a) + φ * (g.L - g.α) * (210 - g.β + g.a))
  hm : -(19 / 10) ≤ m ∧ m ≤ 0
  hK : 0 ≤ K ∧ K ≤ 1
  hJ : 0 ≤ J ∧ J ≤ 3
  hB : 0 ≤ B ∧ B ≤ 1
  hB' : -1 ≤ B' ∧ B' ≤ 0

/-- The two transverse coordinates of a crossing. -/
noncomputable def zc (g : Payoffs) (R : Fin 3 → ℝ → ℝ) (τ : ℝ) : ℝ := V g R 0 τ - V g R 1 τ
noncomputable def yc (g : Payoffs) [F : Fit g] (R Q : Fin 3 → ℝ → ℝ) (τ : ℝ) : ℝ :=
  -(F.K * (U g Q 0 τ - U g Q 1 τ)) + F.J * (U g Q 0 τ - U g Q 2 τ) +
    if 0 ≤ zc g R τ then F.B * zc g R τ else F.B' * zc g R τ

/-- The linear algebra of one lap. `D, X, Z` are the score differences at a crossing, the `t`s
and `x` the durations of the lap, `W` its last part in row 0, and `D', X', Z'` the differences at
the next crossing. -/
theorem lap_algebra [Near g] [F : Fit g] {D X Z t0 x t1 t2 t3 t4 t5 t6 D' X' Z' : ℝ}
    (ex : (g.L - g.α) * x = D + g.a * t0) (hz : g.e * t0 = Z ∨ t0 = 0 ∧ Z ≤ 0) (ht0 : 0 ≤ t0)
    (h1 : 5 * t1 = (g.e - g.f) * (t0 + x)) (h2 : 210 * t2 = X + g.a * t0 + g.α * x + g.L * t1)
    (h3 : g.C * t3 = g.e * (t0 + x) - Z + 5 * t2)
    (h4 : g.a * t4 = (g.L - g.α) * t1 - g.β * t2 + (210 - g.β) * t3) (p6 : 0 ≤ t6)
    (h5 : (g.e - g.f) * (t5 + t6) = 5 * t2)
    (h6 : t6 = 0 ∧ g.f * t5 ≤ g.C * t4 ∨ g.f * t5 = g.C * t4)
    (d1 : D' = 210 * t3 + g.a * t5 + g.β * t6) (d2 : X' = g.a * t5 - (210 - g.β) * t6)
    (d3 : Z' = g.C * t4 - g.f * (t5 + t6)) :
    -(F.K * D') + F.J * X' + (if 0 ≤ Z' then F.B * Z' else F.B' * Z') = Z ∧
    Z' = (if 0 ≤ Z then Z else F.m * Z) -
      (-(F.K * D) + F.J * X + (if 0 ≤ Z then F.B * Z else F.B' * Z)) ∧
    (Z = 0 → -(F.K * D) + F.J * X + (if 0 ≤ Z then F.B * Z else F.B' * Z) = 0 → D' = D) := by
  obtain ⟨pa, α0, L0, β0, e0, f0, C0, l0, ef, mb⟩ := Near.pos g
  obtain ⟨φ, ρ, s3, s4, m, K, J, B, B', eρ, es4, es3, r1, r2, r3, eK, eJ, eB, eB', one, em, -⟩ := F
  have ρ0 : 0 < ρ := by linarith
  set l := g.L - g.α with hl
  have hL : g.L = l + g.α := by rw [hl]; ring
  have t1ρ : t1 = ρ * (t0 + x) := by linear_combination (1 / 5) * h1 - (1 / 5) * (t0 + x) * eρ
  have t2ρ : t2 = ρ * (t5 + t6) := by linear_combination (1 / 5) * (t5 + t6) * (-eρ) - (1 / 5) * h5
  obtain ⟨W, hW⟩ : ∃ W, W = t5 + t6 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = t0 + x := ⟨_, rfl⟩
  rw [← hW] at t2ρ d3
  rw [← hT] at t1ρ h3
  -- deviations from the repeating lap
  have A1 : g.C * (t3 - s3 * W) = g.e * (T - φ * W) - Z := by
    rw [t2ρ] at h3; linear_combination h3 - W * es3
  have A2 : g.a * Z' = g.C * l * ρ * (T - φ * W) + g.C * (210 - g.β) * (t3 - s3 * W) := by
    rw [t1ρ, t2ρ] at h4
    linear_combination g.a * d3 + g.C * h4 - g.C * W * r3 + g.a * W * es4
  have A3 : g.a * Z' = K * (210 * ρ * l) * (T - φ * W) - (210 - g.β) * Z := by
    linear_combination A2 + (210 - g.β) * A1 - (T - φ * W) * eK
  have A4 : 210 * ρ * l * (T - φ * W) =
      g.a * (D + (g.a + l) * t0) - φ * l * (X + (g.a - g.α) * t0) := by
    rw [t1ρ, t2ρ] at h2
    have hx : x = T - t0 := by rw [hT]; ring
    rw [hx] at ex h2
    linear_combination -(φ * l) * h2 + l * T * r2 + g.a * ex
  have A5 : 210 * K * (t3 - s3 * W) = B * Z' - Z := by
    have h : g.C * ρ * l ≠ 0 := by positivity
    refine mul_left_cancel₀ h ?_
    linear_combination (g.C * (t3 - s3 * W)) * eK - Z' * eB - g.e * A2 + (g.C * l * ρ) * A1
  have two : Z' = (if 0 ≤ Z then Z else m * Z) -
      (-(K * D) + J * X + (if 0 ≤ Z then B * Z else B' * Z)) := by
    refine mul_left_cancel₀ pa.ne' ?_
    split_ifs with hZ
    · have hz : Z = g.e * t0 := by
        rcases hz with hz | ⟨hz, hz'⟩
        · exact hz.symm
        · rw [hz]; linarith
      linear_combination A3 + K * A4 + X * eJ - t0 * one +
        (g.a * B - g.a - (210 - g.β)) * hz - K * g.a * t0 * hL
    · have hz : t0 = 0 := by
        rcases hz with hz | hz
        · exact absurd (hz ▸ mul_nonneg e0.le ht0) hZ
        · exact hz.1
      rw [hz] at A4
      linear_combination A3 + K * A4 + X * eJ + Z * eB'
  refine ⟨?_, two, fun hZ hY => ?_⟩
  · refine mul_left_cancel₀ pa.ne' ?_
    have t5' : t5 = W - t6 := by rw [hW]; ring
    rw [t5'] at d1 d2 h6
    have base : -(K * D') * g.a + J * g.a * X' = -g.a * (B * Z' - Z) -
        K * t6 * (g.a * (g.β - g.a) + φ * l * (210 - g.β + g.a)) := by
      rw [d1, d2]
      linear_combination -g.a * A5 + (g.a * (W - t6) - (210 - g.β) * t6) * eJ + K * g.a * W * r1
    split_ifs with hZ
    · have t60 : t6 = 0 := by
        rcases h6 with h | h
        · exact h.1
        · have : g.f * t6 ≤ 0 := by linarith
          exact le_antisymm (nonpos_of_mul_nonpos_right this f0) p6
      rw [t60] at base
      linear_combination base
    · have hf : Z' = -(g.f * t6) := by
        rcases h6 with h | h
        · have h1 := h.2
          rw [h.1, sub_zero] at h1
          exact absurd (by rw [d3]; linarith : 0 ≤ Z') hZ
        · linear_combination d3 - h
      linear_combination base + Z' * eB' - t6 * em + (g.a * m + (210 - g.β) - B * g.a) * hf
  · have Z'0 : Z' = 0 := by
      simp only [hZ, le_refl, ite_true, mul_zero, add_zero, zero_sub] at two hY
      linarith
    have δ0 : T - φ * W = 0 := by
      have pN : 0 < K * (210 * ρ * l) := by rw [eK]; positivity
      have : K * (210 * ρ * l) * (T - φ * W) = 0 := by rw [Z'0, hZ] at A3; linarith
      exact (mul_eq_zero.1 this).resolve_left pN.ne'
    have δ3 : t3 - s3 * W = 0 := by
      rw [δ0, hZ] at A1
      exact (mul_eq_zero.1 (by linarith : g.C * (t3 - s3 * W) = 0)).resolve_left C0.ne'
    have t60 : t6 = 0 := by
      rcases h6 with h | h
      · exact h.1
      · have : g.f * t6 = 0 := by rw [hW] at d3; linarith
        exact (mul_eq_zero.1 this).resolve_left f0.ne'
    have t00 : t0 = 0 := by
      rcases hz with h | h
      · exact (mul_eq_zero.1 (h.trans hZ)).resolve_left e0.ne'
      · exact h.1
    rw [t60, add_zero] at hW
    rw [t00, zero_add] at hT
    rw [t60, ← hW] at d1
    rw [t00, ← hT] at ex
    linear_combination d1 + 210 * δ3 + W * (-r1) - l * δ0 + ex

/-- The forced passage from one crossing to the next. -/
theorem Play.lap [Near g] [F : Fit g] (h : Play g R Q) {τ : ℝ} (hc : Crossing g R Q τ) :
    ∃ τ' > τ, Crossing g R Q τ' ∧
    (∀ s ∈ Ioo τ τ', ¬ Crossing g R Q s) ∧ yc g R Q τ' = zc g R τ ∧
    zc g R τ' = (if 0 ≤ zc g R τ then zc g R τ else F.m * zc g R τ) - yc g R Q τ ∧
    (zc g R τ = 0 → yc g R Q τ = 0 → U g Q 0 τ' - U g Q 1 τ' = U g Q 0 τ - U g Q 1 τ) ∧
    U g Q 0 τ - U g Q 1 τ + |zc g R τ| ≤ 2000 * (τ' - τ) := by
  obtain ⟨t0, x, ht0, hx, ex, hz, hpos, a0, a1, a2, b0, b1, b2⟩ := h.leg1 hc
  have hτ := hc.nonneg; have e := hc.tie; have o1 := hc.u12; have o2 := hc.u20
  obtain ⟨pa, α0, L0, β0, e0, f0, C0, l0, ef, mb⟩ := Near.pos g
  have q1 := mul_nonneg pa.le ht0; have q2 := mul_pos α0 hx; have q3 := mul_pos l0 hx
  have q4 := mul_pos ef hx; have q5 := mul_nonneg ef.le ht0
  have hZ : V g R 0 τ - V g R 1 τ ≤ g.e * t0 := by
    rcases hz with hz | ⟨hz, hz'⟩
    · exact hz.ge
    · rw [hz]; linarith
  have hJ : g.e * x ≤ V g R 1 (τ + t0 + x) - V g R 0 (τ + t0 + x) := by linarith
  obtain ⟨t1, t2, t3, t4, σ, p1, p2, p3, p4, hσ, h1, h2, h3, h4, s1, s2, s3, s4, neg, pos⟩ :=
    h.leg2 (τ := τ + t0 + x) (by linarith) ht0 hx (by linarith) (by linarith) (by linarith)
      (by linarith) hJ
  have good : 5225 / 10000 * t2 ≤ t4 := by
    have k1 : 5 * t1 = (g.e - g.f) * (t0 + x) := by linarith
    have k2 : 210 * t2 ≤ g.L * x + g.L * t1 := by linarith
    have k3 : g.e * x + 5 * t2 ≤ g.C * t3 := by linarith
    clear * - ht0 hx p1 p2 p3 p4 k1 k2 k3 h4
    bd g t0; bd g x; bd g t1; bd g t2; bd g t3; bd g t4; linarith
  obtain ⟨t5, t6, τ', p5, p6, hτ', h5, h6, neg', hc', hlt, d1, d2, d3⟩ :=
    h.leg3 (by linarith) p2 p3 p4 good s1 s2 s3 s4
  obtain ⟨r1, r2, r3⟩ := lap_algebra (D := U g Q 0 τ - U g Q 1 τ) (X := U g Q 0 τ - U g Q 2 τ)
    (Z := V g R 0 τ - V g R 1 τ) ex (hz.imp id fun h => ⟨h.1, by linarith [h.2]⟩) ht0 (by linarith)
    (by linarith) (by linarith) h4 p6 h5 h6 d1 d2 d3
  refine ⟨τ', by linarith, hc', fun s hs hcs => ?_, r1, r2, r3, ?_⟩
  · -- in between, `v1 = v2` only when `v1` is about to fall behind
    rcases lt_trichotomy s (τ + t0 + x + t1) with k | k | k
    · rcases le_total s (τ + t0 + x) with k' | k'
      · exact absurd hcs.tie (hpos s ⟨hs.1, k'⟩).ne'
      · exact absurd hcs.tie (pos s ⟨k', k⟩).ne'
    · obtain ⟨δ, hδ, hv⟩ := hcs.after
      set m := min (s + δ / 2) σ
      have m1 : s < m := lt_min (by linarith) (by linarith)
      have m2 : m ≤ s + δ / 2 := min_le_left _ _
      exact absurd (hv m ⟨m1, by linarith⟩) (not_lt.2 (neg m ⟨by linarith, min_le_right _ _⟩).le)
    · rcases le_total s σ with k' | k'
      · exact absurd hcs.tie (neg s ⟨k, k'⟩).ne
      · exact absurd hcs.tie (neg' s ⟨k', hs.2⟩).ne
  · have k3 : -(V g R 0 τ - V g R 1 τ) ≤ g.C * t3 := by
      have := mul_nonneg e0.le ht0; have := mul_pos e0 hx; linarith
    have k1 : (g.L - g.α) * x = U g Q 0 τ - U g Q 1 τ + g.a * t0 := ex
    have dur : t0 + x + t3 ≤ τ' - τ := by linarith
    have : |zc g R τ| ≤ g.e * t0 + g.C * t3 := by
      unfold zc
      have := mul_nonneg e0.le ht0; have := mul_pos C0 p3
      exact abs_le.2 ⟨by linarith, by linarith⟩
    clear * - ht0 hx p3 k1 dur this q1 
    bd g t0; bd g x; bd g t3; linarith

/-- The conserved quadratic; `-m` is the constant `c < 2` of the paper. -/
noncomputable def I (m y z : ℝ) : ℝ :=
  if 0 ≤ y ∧ 0 ≤ z then
    (if z ≤ y then z ^ 2 - m * z * (z - y) + (z - y) ^ 2
      else (z - y) ^ 2 + m * (z - y) * y + y ^ 2)
  else y ^ 2 - m * y * z + z ^ 2

lemma I_step (m y z : ℝ) : I m z ((if 0 ≤ z then z else m * z) - y) = I m y z := by
  unfold I
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 <;> first
    | ring1
    | (exfalso; simp only [not_and_or, not_le] at *; grind)
    | (have : z = y := by grind
       subst this; ring1)

lemma I_lower {m : ℝ} (hm : -(19 / 10) ≤ m ∧ m ≤ 0) (y z : ℝ) :
    0 ≤ I m y z ∧ (I m y z = 0 → y = 0 ∧ z = 0) := by
  obtain ⟨m1, m2⟩ := hm
  have key : ∀ a b : ℝ, (a ^ 2 + b ^ 2) / 100 ≤ a ^ 2 - m * a * b + b ^ 2 := fun a b => by
    nlinarith [mul_nonneg (by linarith : 0 ≤ m + 19 / 10) (sq_nonneg (a - b)),
      mul_nonneg (by linarith : 0 ≤ -m) (sq_nonneg (a + b)), sq_nonneg (a + b), sq_nonneg (a - b),
      sq_nonneg a, sq_nonneg b]
  have zero : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 0 → a = 0 ∧ b = 0 := fun a b hab =>
    ⟨by nlinarith [sq_nonneg a, sq_nonneg b], by nlinarith [sq_nonneg a, sq_nonneg b]⟩
  unfold I
  split_ifs
  · have := key z (z - y)
    refine ⟨by nlinarith [sq_nonneg z, sq_nonneg (z - y)], fun h => ?_⟩
    obtain ⟨a, b⟩ := zero z (z - y) (by linarith)
    exact ⟨by linarith, a⟩
  · have := key (z - y) (-y)
    refine ⟨by nlinarith [sq_nonneg y, sq_nonneg (z - y)], fun h => ?_⟩
    obtain ⟨a, b⟩ := zero (z - y) (-y) (by linarith)
    exact ⟨by linarith, by linarith⟩
  · have := key y z
    exact ⟨by nlinarith [sq_nonneg y, sq_nonneg z], fun h => zero y z (by linarith)⟩

lemma I_upper {m y z b : ℝ} (hm : -(19 / 10) ≤ m ∧ m ≤ 0) (hy : |y| ≤ b) (hz : |z| ≤ b) : I m y z ≤ 20 * b ^ 2 := by
  obtain ⟨y1, y2⟩ := abs_le.1 hy; obtain ⟨z1, z2⟩ := abs_le.1 hz
  have a1 : y ^ 2 ≤ b ^ 2 := sq_le_sq' y1 y2
  have a2 : z ^ 2 ≤ b ^ 2 := sq_le_sq' z1 z2
  have a3 : (z - y) ^ 2 ≤ 4 * b ^ 2 := by nlinarith [sq_nonneg (z + y)]
  have a4 : ∀ p q : ℝ, |m * p * q| ≤ 2 * (p ^ 2 + q ^ 2) := fun p q => by
    rw [mul_assoc, abs_mul]
    have h1 : |m| ≤ 2 := abs_le.2 ⟨by linarith [hm.1], by linarith [hm.2]⟩
    have h2 : |p * q| ≤ p ^ 2 + q ^ 2 :=
      abs_le.2 ⟨by nlinarith [sq_nonneg (p + q)], by nlinarith [sq_nonneg (p - q)]⟩
    exact mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
  have b1 := abs_le.1 (a4 z (z - y)); have b2 := abs_le.1 (a4 (z - y) y); have b3 := abs_le.1 (a4 y z)
  unfold I
  split_ifs <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]

/-- What passes unchanged along the chain of crossings. -/
def Same (g : Payoffs) [F : Fit g] (R Q : Fin 3 → ℝ → ℝ) (σ σ' : ℝ) : Prop :=
  I F.m (yc g R Q σ) (zc g R σ) = I F.m (yc g R Q σ') (zc g R σ') ∧
  (I F.m (yc g R Q σ) (zc g R σ) = 0 → U g Q 0 σ - U g Q 1 σ = U g Q 0 σ' - U g Q 1 σ')

lemma Crossing.tied {τ : ℝ} (hc : Crossing g R Q τ) (hd : U g Q 0 τ - U g Q 1 τ ≤ 0)
    (hz : zc g R τ = 0) : Tied g R Q τ := by
  have := hc.tie; have := hc.u12; have := hc.u20
  unfold zc at hz
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem Play.chain [Near g] [F : Fit g] (h : Play g R Q) {σ₁ σ' : ℝ} (h1 : 0 ≤ σ₁) (hc' : Crossing g R Q σ')
    (hne : ∀ s ∈ Icc σ₁ σ', ¬ Tied g R Q s) :
    ∀ σ ∈ Icc σ₁ σ', Crossing g R Q σ → Same g R Q σ σ' := by
  by_cases hle : σ₁ ≤ σ'
  swap
  · exact fun σ hσ => absurd (hσ.1.trans hσ.2) hle
  -- laps take a time bounded below, since the state is bounded away from tied
  obtain ⟨m, hm, hmin⟩ : ∃ m > 0, ∀ s ∈ Icc σ₁ σ', m ≤ |U g Q 0 s - U g Q 1 s| + |U g Q 0 s - U g Q 2 s| +
      |V g R 0 s - V g R 1 s| + |V g R 0 s - V g R 2 s| := by
    have cont : ContinuousOn (fun s => |U g Q 0 s - U g Q 1 s| + |U g Q 0 s - U g Q 2 s| +
      |V g R 0 s - V g R 1 s| + |V g R 0 s - V g R 2 s|) (Icc σ₁ σ') :=
      (((h.U_sub 0 1 h1).abs.add (h.U_sub 0 2 h1).abs).add (h.V_sub 0 1 h1).abs).add
        (h.V_sub 0 2 h1).abs
    obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨σ₁, left_mem_Icc.2 hle⟩ cont
    refine ⟨_, ?_, fun s' hs' => hmin hs'⟩
    by_contra hcon
    have := abs_nonneg (U g Q 0 s - U g Q 1 s); have := abs_nonneg (U g Q 0 s - U g Q 2 s)
    have := abs_nonneg (V g R 0 s - V g R 1 s); have := abs_nonneg (V g R 0 s - V g R 2 s)
    refine hne s hs ⟨?_, ?_, ?_, ?_⟩ <;> exact sub_eq_zero.1 (abs_eq_zero.1 (by linarith))
  have main : ∀ n : ℕ, ∀ σ ∈ Icc σ₁ σ', σ' - σ ≤ n * (m / 4000) → Crossing g R Q σ →
      Same g R Q σ σ' := by
    intro n
    induction n with
    | zero =>
      intro σ hσ hn _
      have : σ = σ' := le_antisymm hσ.2 (by simp at hn; linarith)
      subst this; exact ⟨rfl, fun _ => rfl⟩
    | succ n ih =>
      intro σ hσ hn hc
      rcases hσ.2.eq_or_lt with rfl | hl
      · exact ⟨rfl, fun _ => rfl⟩
      obtain ⟨τ', hτ', hcτ, hno, ey, ez, ed, hdur⟩ := h.lap hc
      have hle' : τ' ≤ σ' := not_lt.1 fun hcon => hno σ' ⟨hl, hcon⟩ hc'
      have long : m / 4000 ≤ τ' - σ := by
        have := hmin σ hσ
        have k1 := hc.u12; have k2 := hc.u20; have k3 := hc.tie
        rw [← k3, abs_of_nonneg (by linarith : 0 ≤ U g Q 0 σ - U g Q 1 σ),
          abs_of_nonneg (by linarith : 0 ≤ U g Q 0 σ - U g Q 2 σ)] at this
        unfold zc at hdur
        have := abs_nonneg (V g R 0 σ - V g R 1 σ)
        linarith
      have r := ih τ' ⟨hσ.1.trans hτ'.le, hle'⟩ (by push_cast at hn; linarith) hcτ
      have inv : I F.m (yc g R Q τ') (zc g R τ') = I F.m (yc g R Q σ) (zc g R σ) := by rw [ey, ez, I_step]
      refine ⟨inv.symm.trans r.1, fun h0 => ?_⟩
      obtain ⟨y0, z0⟩ := (I_lower F.hm _ _).2 h0
      rw [← ed z0 y0]
      exact r.2 (inv.trans h0)
  intro σ hσ hc
  obtain ⟨n, hn⟩ := exists_nat_ge ((σ' - σ) / (m / 4000))
  exact main n σ hσ ((div_le_iff₀ (by linarith)).1 hn) hc

/-- **Core theorem.** The undamped system never leaves the tied state. -/
theorem Play.tied [Near g] [F : Fit g] (h : Play g R Q) {T : ℝ} (hT : 0 ≤ T) : Tied g R Q T := by
  by_contra hcon
  -- the last tied time before `T`
  have hK : IsCompact {s ∈ Icc 0 T | |U g Q 0 s - U g Q 1 s| + |U g Q 0 s - U g Q 2 s| +
      |V g R 0 s - V g R 1 s| + |V g R 0 s - V g R 2 s| ≤ 0} := by
    refine isCompact_Icc.of_isClosed_subset ?_ (sep_subset _ _)
    exact ContinuousOn.preimage_isClosed_of_isClosed
      ((((h.U_sub 0 1 le_rfl).abs.add (h.U_sub 0 2 le_rfl).abs).add (h.V_sub 0 1 le_rfl).abs).add
        (h.V_sub 0 2 le_rfl).abs) isClosed_Icc isClosed_Iic
  have iff : ∀ s, Tied g R Q s ↔ |U g Q 0 s - U g Q 1 s| + |U g Q 0 s - U g Q 2 s| +
      |V g R 0 s - V g R 1 s| + |V g R 0 s - V g R 2 s| ≤ 0 := fun s => by
    constructor
    · rintro ⟨e1, e2, e3, e4⟩; rw [← e1, ← e2, ← e3, ← e4]; simp
    · intro hs
      have := abs_nonneg (U g Q 0 s - U g Q 1 s); have := abs_nonneg (U g Q 0 s - U g Q 2 s)
      have := abs_nonneg (V g R 0 s - V g R 1 s); have := abs_nonneg (V g R 0 s - V g R 2 s)
      refine ⟨?_, ?_, ?_, ?_⟩ <;> exact sub_eq_zero.1 (abs_eq_zero.1 (by linarith))
  obtain ⟨a, ⟨ha, ha0⟩, hmax⟩ := hK.exists_isGreatest
    ⟨0, left_mem_Icc.2 hT, by simp [h.Q_zero, h.R_zero]⟩
  have hTa : Tied g R Q a := (iff a).2 ha0
  have haT : a < T := lt_of_le_of_ne ha.2 (by rintro rfl; exact hcon hTa)
  have hne : ∀ s ∈ Ioc a T, ¬ Tied g R Q s := fun s hs ht =>
    absurd (hmax ⟨⟨ha.1.trans hs.1.le, hs.2⟩, (iff s).1 ht⟩) (not_le.2 hs.1)
  obtain ⟨σ', hσ', hc'⟩ := h.exists_crossing ha.1 haT hTa hne
  -- crossings arbitrarily close to `a` carry the same conserved quantity
  have small : ∀ ε > 0, ∃ σ ∈ Ioo a σ', σ - a < ε ∧ Same g R Q σ σ' := fun ε hε => by
    obtain ⟨σ, hσ, hc⟩ := h.exists_crossing (t := min σ' (a + ε)) ha.1
      (lt_min hσ'.1 (by linarith)) hTa fun s hs =>
        hne s ⟨hs.1, hs.2.trans ((min_le_left _ _).trans hσ'.2.le)⟩
    have l1 := hσ.2.trans_le (min_le_left _ _); have l2 := hσ.2.trans_le (min_le_right _ _)
    exact ⟨σ, ⟨hσ.1, l1⟩, by linarith, h.chain (ha.1.trans hσ.1.le) hc'
      (fun s hs => hne s ⟨hσ.1.trans_le hs.1, hs.2.trans hσ'.2.le⟩) σ ⟨le_rfl, l1.le⟩ hc⟩
  have bound : ∀ σ, a ≤ σ → U g Q 0 σ - U g Q 1 σ ≤ 1500 * (σ - a) ∧ |zc g R σ| ≤ 6000 * (σ - a) ∧
      |yc g R Q σ| ≤ 6000 * (σ - a) := fun σ hσ => by
    have q := h.Q_le ha.1 hσ; have r := h.R_le ha.1 hσ
    obtain ⟨q0, q0'⟩ := q 0; obtain ⟨q1, q1'⟩ := q 1; obtain ⟨q2, q2'⟩ := q 2
    obtain ⟨r0, r0'⟩ := r 0; obtain ⟨r1, r1'⟩ := r 1; obtain ⟨r2, r2'⟩ := r 2
    obtain ⟨e1, e2, e3, e4⟩ := hTa
    simp only [U0, U1, U2, V0, V1, V2] at e1 e2 e3 e4
    have sa := sub_nonneg.2 hσ
    obtain ⟨pa, α0, L0, β0, e0, f0, C0, l0, ef, mb⟩ := Near.pos g
    have n := fun {c : ℝ} (hc : 0 < c) {u v : ℝ} (h1 : u ≤ v) => mul_le_mul_of_nonneg_left h1 hc.le
    have a1 := n pa q0; have a2 := n pa q0'; have a3 := n α0 q1; have a4 := n α0 q1'
    have a5 := n β0 q2; have a6 := n β0 q2'; have a7 := n L0 q1; have a8 := n L0 q1'
    have a9 := n C0 r2; have b1 := n C0 r2'; have b2 := n e0 r0; have b3 := n e0 r0'
    have d1 : U g Q 0 σ - U g Q 1 σ ≤ 1500 * (σ - a) := by
      simp only [U0, U1]; bd g (σ - a); linarith
    have d2 : -(1500 * (σ - a)) ≤ U g Q 0 σ - U g Q 1 σ := by
      simp only [U0, U1]; bd g (σ - a); linarith
    have x1 : U g Q 0 σ - U g Q 2 σ ≤ 400 * (σ - a) := by
      simp only [U0, U2]; bd g (σ - a); linarith
    have x2 : -(400 * (σ - a)) ≤ U g Q 0 σ - U g Q 2 σ := by
      simp only [U0, U2]; bd g (σ - a); linarith
    have z1 : zc g R σ ≤ 500 * (σ - a) := by simp only [zc, V0, V1]; bd g (σ - a); linarith
    have z2 : -(500 * (σ - a)) ≤ zc g R σ := by simp only [zc, V0, V1]; bd g (σ - a); linarith
    have za := abs_le.2 ⟨z2, z1⟩
    refine ⟨d1, za.trans (by linarith), ?_⟩
    have m1 : |F.K * (U g Q 0 σ - U g Q 1 σ)| ≤ 1 * (1500 * (σ - a)) := by
      rw [abs_mul, abs_of_nonneg F.hK.1]
      exact mul_le_mul F.hK.2 (abs_le.2 ⟨d2, d1⟩) (abs_nonneg _) zero_le_one
    have m2 : |F.J * (U g Q 0 σ - U g Q 2 σ)| ≤ 3 * (400 * (σ - a)) := by
      rw [abs_mul, abs_of_nonneg F.hJ.1]
      exact mul_le_mul F.hJ.2 (abs_le.2 ⟨x2, x1⟩) (abs_nonneg _) (by norm_num)
    have m3 : |F.B * zc g R σ| ≤ 1 * (500 * (σ - a)) := by
      rw [abs_mul, abs_of_nonneg F.hB.1]
      exact mul_le_mul F.hB.2 za (abs_nonneg _) zero_le_one
    have m4 : |F.B' * zc g R σ| ≤ 1 * (500 * (σ - a)) := by
      rw [abs_mul]
      exact mul_le_mul (abs_le.2 ⟨F.hB'.1, F.hB'.2.trans zero_le_one⟩) za (abs_nonneg _) zero_le_one
    obtain ⟨m1, m1'⟩ := abs_le.1 m1; obtain ⟨m2, m2'⟩ := abs_le.1 m2
    obtain ⟨m3, m3'⟩ := abs_le.1 m3; obtain ⟨m4, m4'⟩ := abs_le.1 m4
    unfold yc
    refine abs_le.2 ?_
    split_ifs <;> constructor <;> linarith
  have I0 : I F.m (yc g R Q σ') (zc g R σ') = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (I_lower F.hm _ _).1
    obtain ⟨σ, hσ, hs, hsame⟩ := small (min 1 (ε / (20 * 6000 ^ 2))) (lt_min one_pos (by positivity))
    have s1 := hs.trans_le (min_le_left _ _); have s2 := hs.trans_le (min_le_right _ _)
    have sp : 0 < σ - a := sub_pos.2 hσ.1
    obtain ⟨-, bz, by'⟩ := bound σ hσ.1.le
    have := I_upper F.hm by' bz
    rw [lt_div_iff₀ (by positivity)] at s2
    rw [← hsame.1]
    nlinarith
  have d0 : U g Q 0 σ' - U g Q 1 σ' ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨σ, hσ, hs, hsame⟩ := small (ε / 1500) (by positivity)
    rw [← hsame.2 (hsame.1.trans I0)]
    have := (bound σ hσ.1.le).1
    rw [lt_div_iff₀ (by positivity)] at hs
    linarith
  exact hne σ' ⟨hσ'.1, hσ'.2.le⟩ (hc'.tied d0 ((I_lower F.hm _ _).2 I0).2)

end HofbauerBR
