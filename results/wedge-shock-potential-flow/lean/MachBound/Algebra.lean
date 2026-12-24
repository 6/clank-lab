import Mathlib

/-! # The algebra at a maximum of `M² + bump`

Units `ρ₁ = c₁ = 1`, `a = γ - 1 > 0`. At a maximum point of `M² + b` put `β = M²` there.
All statements are about real numbers; the derivatives enter as unknowns.

* `one_lt_of_supersonic`, `normal_subsonic`: the jump relations give `r > 1`, `n² < c²`.
* `no_shock_max`: the differentiated jump conditions, the equation, a vanishing tangential
  derivative and a nonpositive inward derivative contradict each other near `M = 1`.
* `no_smooth_max`: the interior step ([B] Theorem 5.2.1 (ii)), and the same at a straight wall. -/

open Filter Topology

namespace MachBound

/-- Behind a shock with supersonic upstream state and `M ≤ 1` the density increases. -/
theorem one_lt_of_supersonic {a n t n1 c2 : ℝ} (ha : 0 < a) (hB : c2 = 1 + a / 2 * (n1 ^ 2 - n ^ 2))
    (hup : 1 < n1 ^ 2 + t ^ 2) (hM : n ^ 2 + t ^ 2 ≤ c2) : 1 < c2 := by
  by_contra h
  have : a / 2 * (n1 ^ 2 - n ^ 2) ≤ 0 := by linarith
  have : n1 ^ 2 - n ^ 2 ≤ 0 := by
    by_contra h'
    have := mul_pos (half_pos ha) (not_le.1 h')
    linarith
  linarith

/-- The normal speed behind a shock is subsonic. -/
theorem normal_subsonic {a n n1 c2 r : ℝ} (ha : 0 < a) (hB : c2 = 1 + a / 2 * (n1 ^ 2 - n ^ 2))
    (hr : r = c2 ^ (1 / a)) (hflux : r * n = n1) (hc : 1 < c2) : 1 < r ∧ n ^ 2 < c2 := by
  have hc0 : 0 < c2 := by linarith
  have hr1 : 1 < r := hr ▸ Real.one_lt_rpow hc (by positivity)
  refine ⟨hr1, ?_⟩
  by_contra h
  have hlog : Real.log c2 = a * Real.log r := by
    rw [hr, Real.log_rpow hc0]; field_simp
  have h1 : Real.log r * 2 < r ^ 2 - 1 := by
    have := Real.log_lt_sub_one_of_pos (x := r ^ 2) (by positivity) (by nlinarith)
    rw [Real.log_pow] at this; push_cast at this; linarith
  have h2 : 1 - 1 / c2 ≤ Real.log c2 := by
    have := Real.one_sub_inv_le_log_of_pos hc0
    simpa using this
  have h3 : c2 - 1 = a / 2 * (n ^ 2 * (r ^ 2 - 1)) := by rw [hB, ← hflux]; ring
  have h4 : c2 * (r ^ 2 - 1) ≤ n ^ 2 * (r ^ 2 - 1) :=
    mul_le_mul_of_nonneg_right (not_lt.1 h) (by nlinarith)
  have h5 : a / 2 * (c2 * (r ^ 2 - 1)) ≤ c2 - 1 := h3 ▸ mul_le_mul_of_nonneg_left h4 (by positivity)
  have h6 : c2 * (1 - 1 / c2) = c2 - 1 := by field_simp
  have h7 : c2 * (1 - 1 / c2) ≤ c2 * (a * Real.log r) := by
    rw [← hlog]; exact mul_le_mul_of_nonneg_left h2 hc0.le
  have h8 : c2 * (a * (Real.log r * 2)) < c2 * (a * (r ^ 2 - 1)) :=
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h1 ha) hc0
  nlinarith

/-- The one-point data at a maximum of `M² + b` on the shock. `(n,t)` are the components of `Dφ`
along the inward normal and the tangent, `(n1,t)` those of `Dφ₁`, `r = ρ/ρ₁`, and `A, B, C` are
`H_ντ, H_ττ, H_νν` for `H = D²φ + I`; `e, e'` are the errors made by the bump. -/
structure ShockMax (a η Cm ε n t n1 c2 r β e e' A B C : ℝ) : Prop where
  β_near : |β - 1| ≤ ε
  e_small : |e| ≤ ε
  e'_small : |e'| ≤ ε
  mach : n ^ 2 + t ^ 2 = β * c2
  bernoulli : c2 = 1 + a / 2 * (n1 ^ 2 - n ^ 2)
  dens : r = c2 ^ (1 / a)
  flux : r * n = n1
  order : n ≤ n1
  up : 1 + η ≤ n1 ^ 2 + t ^ 2
  c2_le : c2 ≤ Cm
  β_le : β ≤ 1
  c2_pos : 0 < c2
  jump : r * n * (c2 - n ^ 2) * A = t * (r * n ^ 2 + c2) * B
  eqn : (c2 - n ^ 2) * C = 2 * n * t * A - (c2 - t ^ 2) * B
  tang : (2 + a * β) * (n * A + t * B) = 2 * t + e
  inward : (2 + a * β) * (n * C + t * A) ≤ 2 * n + e'

/-- The solution of the linear system for `A, B, C`. -/
theorem ShockMax.inward_eq {a η Cm ε n t n1 c2 r β e e' A B C : ℝ} (ha : 0 < a)
    (h : ShockMax a η Cm ε n t n1 c2 r β e e' A B C) (hβ : 0 ≤ β) (hr : 1 < r) (hn : 0 < n)
    (ht : t ≠ 0) (hnc : n ^ 2 < c2) :
    (2 * t + e) * ((2 * n * t / (c2 - n ^ 2) * n + t) * (c2 + r * n ^ 2) / (n * c2 * (r + 1)) -
      n * (c2 - t ^ 2) * r / (t * c2 * (r + 1))) ≤ 2 * n + e' := by
  have hc := h.c2_pos
  have hd : 0 < c2 - n ^ 2 := by linarith
  have hk : 0 < 2 + a * β := by positivity
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r + 1 := by linarith
  obtain ⟨S, hS⟩ : ∃ S, S = n * A + t * B := ⟨_, rfl⟩
  have hB : t * B * (c2 * (r + 1)) = S * ((c2 - n ^ 2) * r) := by
    rw [hS]; linear_combination -h.jump
  have hA : n * A * (c2 * (r + 1)) = S * (c2 + r * n ^ 2) := by
    linear_combination c2 * (r + 1) * (-hS) - hB
  have hB' : B = S * ((c2 - n ^ 2) * r) / (t * c2 * (r + 1)) := by
    rw [eq_div_iff (by positivity)]; linear_combination hB
  have hA' : A = S * (c2 + r * n ^ 2) / (n * c2 * (r + 1)) := by
    rw [eq_div_iff (by positivity)]; linear_combination hA
  have hC' : C = (2 * n * t * A - (c2 - t ^ 2) * B) / (c2 - n ^ 2) := by
    rw [eq_div_iff hd.ne']; linear_combination h.eqn
  have hT : (2 + a * β) * S = 2 * t + e := by rw [hS]; exact h.tang
  have key : (2 + a * β) * (n * C + t * A) =
      (2 * t + e) * ((2 * n * t / (c2 - n ^ 2) * n + t) * (c2 + r * n ^ 2) / (n * c2 * (r + 1)) -
      n * (c2 - t ^ 2) * r / (t * c2 * (r + 1))) := by
    rw [← hT, hC', hB', hA']
    have := hd.ne'
    field_simp
    ring
  rw [← key]; exact h.inward

/-- **No maximum on the shock**: near the sonic state the inward derivative would tend to
`2 / (n (r + 1)) > 0`. -/
theorem no_shock_max {a η Cm : ℝ} (ha : 0 < a) (hη : 0 < η) :
    ∃ ε₀ > 0, ∀ ε ≤ ε₀, ∀ n t n1 c2 r β e e' A B C : ℝ,
      ¬ ShockMax a η Cm ε n t n1 c2 r β e e' A B C := by
  by_contra hcon
  push Not at hcon
  choose ε hε n t n1 c2 r β e e' A B C h using fun k : ℕ =>
    hcon (1 / ((k : ℝ) + 1)) (by positivity)
  have hlim : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have small : ∀ f : ℕ → ℝ, (∀ k, |f k| ≤ ε k) → Tendsto f atTop (𝓝 0) := fun f hf =>
    squeeze_zero_norm (fun k => (hf k).trans (hε k)) hlim
  have hβ : Tendsto β atTop (𝓝 1) := by
    simpa using (small _ fun k => (h k).β_near).add_const 1
  have he := small _ fun k => (h k).e_small
  have he' := small _ fun k => (h k).e'_small
  -- compactness
  have hCm : 0 < Cm := (h 0).c2_pos.trans_le (h 0).c2_le
  have hpc : ∀ k, n k ^ 2 + t k ^ 2 ≤ c2 k := fun k => by
    rw [(h k).mach]; nlinarith [(h k).β_le, (h k).c2_pos]
  have hbn : ∀ k, n k ∈ Set.Icc (-(Cm + 1)) (Cm + 1) := fun k =>
    abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [hpc k, (h k).c2_le, sq_nonneg (t k)]) (by linarith))
  have hbt : ∀ k, t k ∈ Set.Icc (-(Cm + 1)) (Cm + 1) := fun k =>
    abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [hpc k, (h k).c2_le, sq_nonneg (n k)]) (by linarith))
  have hbc : ∀ k, c2 k ∈ Set.Icc 0 Cm := fun k => ⟨(h k).c2_pos.le, (h k).c2_le⟩
  obtain ⟨⟨n0, t0, c0⟩, -, κ, hκ, hl⟩ :=
    ((isCompact_Icc (a := -(Cm + 1)) (b := Cm + 1)).prod
      ((isCompact_Icc (a := -(Cm + 1)) (b := Cm + 1)).prod
        (isCompact_Icc (a := (0 : ℝ)) (b := Cm)))).tendsto_subseq
      (x := fun k => (n k, t k, c2 k)) fun k => ⟨hbn k, hbt k, hbc k⟩
  have ln : Tendsto (fun k => n (κ k)) atTop (𝓝 n0) := (continuous_fst.tendsto _).comp hl
  have lt : Tendsto (fun k => t (κ k)) atTop (𝓝 t0) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hl
  have lc : Tendsto (fun k => c2 (κ k)) atTop (𝓝 c0) :=
    ((continuous_snd.comp continuous_snd).tendsto _).comp hl
  have lβ := hβ.comp hκ.tendsto_atTop
  have le := he.comp hκ.tendsto_atTop
  have le' := he'.comp hκ.tendsto_atTop
  obtain ⟨r0, hr0⟩ : ∃ r0, r0 = c0 ^ (1 / a) := ⟨_, rfl⟩
  have lr : Tendsto (fun k => r (κ k)) atTop (𝓝 r0) := by
    simp only [fun k => (h (κ k)).dens, hr0]
    exact ((Real.continuous_rpow_const (by positivity)).tendsto _).comp lc
  have l1 : Tendsto (fun k => n1 (κ k)) atTop (𝓝 (r0 * n0)) :=
    (lr.mul ln).congr fun k => (h (κ k)).flux
  -- the limit state
  have m0 : n0 ^ 2 + t0 ^ 2 = c0 := by
    have := tendsto_nhds_unique (((ln.pow 2).add (lt.pow 2)).congr fun k => (h (κ k)).mach)
      (lβ.mul lc)
    simpa using this
  have b0 : c0 = 1 + a / 2 * ((r0 * n0) ^ 2 - n0 ^ 2) :=
    tendsto_nhds_unique (lc.congr fun k => (h (κ k)).bernoulli)
      ((((l1.pow 2).sub (ln.pow 2)).const_mul (a / 2)).const_add 1)
  have u0 : 1 + η ≤ (r0 * n0) ^ 2 + t0 ^ 2 :=
    ge_of_tendsto' ((l1.pow 2).add (lt.pow 2)) fun k => (h (κ k)).up
  have o0 : n0 ≤ r0 * n0 := le_of_tendsto_of_tendsto' ln l1 fun k => (h (κ k)).order
  have hc1 : 1 < c0 := one_lt_of_supersonic ha b0 (by linarith) m0.le
  obtain ⟨hr1, hnc⟩ := normal_subsonic ha b0 hr0 rfl hc1
  have hn0 : 0 < n0 := by
    rcases lt_trichotomy n0 0 with h' | h' | h'
    · nlinarith
    · rw [h'] at b0; norm_num at b0; linarith
    · exact h'
  have ht0 : t0 ≠ 0 := by rintro rfl; norm_num at m0; linarith
  have hd0 : c0 - n0 ^ 2 ≠ 0 := by linarith
  have hc0 : c0 ≠ 0 := by linarith
  have hr2 : r0 + 1 ≠ 0 := by linarith
  -- pass to the limit in `inward_eq`
  have hev : ∀ᶠ k in atTop, (2 * t (κ k) + e (κ k)) * ((2 * n (κ k) * t (κ k) /
      (c2 (κ k) - n (κ k) ^ 2) * n (κ k) + t (κ k)) * (c2 (κ k) + r (κ k) * n (κ k) ^ 2) /
      (n (κ k) * c2 (κ k) * (r (κ k) + 1)) - n (κ k) * (c2 (κ k) - t (κ k) ^ 2) * r (κ k) /
      (t (κ k) * c2 (κ k) * (r (κ k) + 1))) ≤ 2 * n (κ k) + e' (κ k) := by
    filter_upwards [lr.eventually (lt_mem_nhds hr1), ln.eventually (lt_mem_nhds hn0),
      lt.eventually (isOpen_ne.mem_nhds ht0), (lc.sub (ln.pow 2)).eventually
        (lt_mem_nhds (by linarith : (0 : ℝ) < c0 - n0 ^ 2)),
      lβ.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with k k1 k2 k3 k4 k5
    exact (h (κ k)).inward_eq ha k5.le k1 k2 k3 (by linarith)
  have L := le_of_tendsto_of_tendsto
    (((lt.const_mul 2).add le).mul
      (((((((ln.const_mul 2).mul lt).div (lc.sub (ln.pow 2)) hd0).mul ln).add lt).mul
        (lc.add (lr.mul (ln.pow 2)))).div ((ln.mul lc).mul (lr.add_const 1))
          (by positivity) |>.sub
      (((ln.mul (lc.sub (lt.pow 2))).mul lr).div ((lt.mul lc).mul (lr.add_const 1))
          (by positivity))))
    ((ln.const_mul 2).add le') hev
  have e1 : c0 - n0 ^ 2 = t0 ^ 2 := by linarith
  have e2 : c0 - t0 ^ 2 = n0 ^ 2 := by linarith
  rw [e1, e2] at L
  have e3 : (2 * t0 + 0) * ((2 * n0 * t0 / t0 ^ 2 * n0 + t0) * (c0 + r0 * n0 ^ 2) /
      (n0 * c0 * (r0 + 1)) - n0 * n0 ^ 2 * r0 / (t0 * c0 * (r0 + 1))) - (2 * n0 + 0) =
      2 * c0 / (n0 * (r0 + 1)) := by
    rw [← m0] at hc0 ⊢
    have := hn0.ne'
    field_simp
    ring
  have : 0 < 2 * c0 / (n0 * (r0 + 1)) := by positivity
  linarith

/-- The one-point data at a maximum of `M² + b` where `φ` is `C³` and `Dφ = (s, 0)` in an
orthonormal frame: `gij` and `Tijk` are the second and third derivatives of `φ`, `b1, b2, bb` the
derivatives of `β = m₀ - b`. -/
structure SmoothMax (a cl Cm ε s c2 β b1 b2 bb g11 g12 g22 T111 T122 : ℝ) : Prop where
  β_near : |β - 1| ≤ ε
  b1_small : |b1| ≤ ε
  b2_small : |b2| ≤ ε
  bb_small : |bb| ≤ ε
  mach : s ^ 2 = β * c2
  β_le : β ≤ 1
  le_c2 : cl ≤ c2
  c2_le : c2 ≤ Cm
  d1 : s * (2 + a * β) * g11 + a * β * s = b1 * c2
  d2 : s * (2 + a * β) * g12 = b2 * c2
  eqn : (c2 - s ^ 2) * (g11 + 1) + c2 * (g22 + 1) = 0
  eqn1 : -(a * s * (g11 + 1)) * (g11 + g22 + 2) + c2 * (T111 + T122) -
    2 * s * (g11 ^ 2 + g12 ^ 2) - s ^ 2 * T111 - 2 * s * g11 = 0
  d11 : (1 + a * β / 2) * (2 * (g11 ^ 2 + g12 ^ 2) + 2 * s * T111) + 2 * a * b1 * s * g11 +
    2 * a * b1 * s + a * β * g11 - bb * c2 ≤ 0
  d22 : (1 + a * β / 2) * (2 * (g12 ^ 2 + g22 ^ 2) + 2 * s * T122) + 2 * a * b2 * s * g12 +
    a * β * g22 - bb * c2 ≤ 0

/-- The third derivatives cancel in `a_jk D_jk (M² + b)`. -/
theorem SmoothMax.combine {a cl Cm ε s c2 β b1 b2 bb g11 g12 g22 T111 T122 : ℝ} (hcl : 0 < cl)
    (h : SmoothMax a cl Cm ε s c2 β b1 b2 bb g11 g12 g22 T111 T122) :
    (1 + a * β / 2) * (2 * (c2 - s ^ 2) * (g11 ^ 2 + g12 ^ 2) + 2 * c2 * (g12 ^ 2 + g22 ^ 2) +
      2 * s ^ 2 * (2 * (g11 ^ 2 + g12 ^ 2) + 2 * g11 + a * (g11 + 1) * (g11 + g22 + 2))) +
      (c2 - s ^ 2) * (2 * a * b1 * s * (g11 + 1) + a * β * g11) +
      c2 * (2 * a * b2 * s * g12 + a * β * g22) - bb * c2 * (2 * c2 - s ^ 2) ≤ 0 := by
  have hc : 0 < c2 := hcl.trans_le h.le_c2
  have h1 : 0 ≤ c2 - s ^ 2 := by rw [h.mach]; nlinarith [h.β_le]
  have h2 := add_nonpos (mul_nonpos_of_nonneg_of_nonpos h1 h.d11)
    (mul_nonpos_of_nonneg_of_nonpos hc.le h.d22)
  refine le_of_eq_of_le ?_ h2
  linear_combination (-(1 + a * β / 2) * 2 * s) * h.eqn1

/-- **No maximum inside or on a wall**: near the sonic state `a_jk D_jk (M² + b) → 2`. This is what
the proof needs of [B] Theorem 5.2.1 (ii). -/
theorem no_smooth_max {a cl Cm : ℝ} (ha : 0 < a) (hcl : 0 < cl) :
    ∃ ε₀ > 0, ∀ ε ≤ ε₀, ∀ s c2 β b1 b2 bb g11 g12 g22 T111 T122 : ℝ,
      ¬ SmoothMax a cl Cm ε s c2 β b1 b2 bb g11 g12 g22 T111 T122 := by
  by_contra hcon
  push Not at hcon
  choose ε hε s c2 β b1 b2 bb g11 g12 g22 T111 T122 h using fun k : ℕ =>
    hcon (1 / ((k : ℝ) + 1)) (by positivity)
  have hlim : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have small : ∀ f : ℕ → ℝ, (∀ k, |f k| ≤ ε k) → Tendsto f atTop (𝓝 0) := fun f hf =>
    squeeze_zero_norm (fun k => (hf k).trans (hε k)) hlim
  have hβ : Tendsto β atTop (𝓝 1) := by
    simpa using (small _ fun k => (h k).β_near).add_const 1
  have hc : ∀ k, 0 < c2 k := fun k => hcl.trans_le (h k).le_c2
  have hCm : 0 < Cm := (hc 0).trans_le (h 0).c2_le
  have hbs : ∀ k, s k ∈ Set.Icc (-(Cm + 1)) (Cm + 1) := fun k =>
    abs_le.1 (abs_le_of_sq_le_sq
      (by nlinarith [(h k).mach, (h k).c2_le, (h k).β_le, hc k]) (by linarith))
  obtain ⟨⟨s0, c0⟩, hmem, κ, hκ, hl⟩ :=
    ((isCompact_Icc (a := -(Cm + 1)) (b := Cm + 1)).prod
        (isCompact_Icc (a := cl) (b := Cm))).tendsto_subseq
      (x := fun k => (s k, c2 k)) fun k => ⟨hbs k, (h k).le_c2, (h k).c2_le⟩
  have hc0 : 0 < c0 := hcl.trans_le hmem.2.1
  have ls : Tendsto (fun k => s (κ k)) atTop (𝓝 s0) := (continuous_fst.tendsto _).comp hl
  have lc : Tendsto (fun k => c2 (κ k)) atTop (𝓝 c0) := (continuous_snd.tendsto _).comp hl
  have lβ := hβ.comp hκ.tendsto_atTop
  have l1 := (small _ fun k => (h k).b1_small).comp hκ.tendsto_atTop
  have l2 := (small _ fun k => (h k).b2_small).comp hκ.tendsto_atTop
  have lb := (small _ fun k => (h k).bb_small).comp hκ.tendsto_atTop
  have m0 : s0 ^ 2 = c0 := by
    simpa using tendsto_nhds_unique ((ls.pow 2).congr fun k => (h (κ k)).mach) (lβ.mul lc)
  have hs0 : s0 ≠ 0 := by rintro rfl; norm_num at m0; linarith
  have hk0 : s0 * (2 + a * 1) ≠ 0 := mul_ne_zero hs0 (by linarith)
  have lk : Tendsto (fun k => s (κ k) * (2 + a * β (κ k))) atTop (𝓝 (s0 * (2 + a * 1))) :=
    ls.mul ((lβ.const_mul a).const_add 2)
  have hev : ∀ᶠ k in atTop, s (κ k) * (2 + a * β (κ k)) ≠ 0 :=
    lk.eventually (isOpen_ne.mem_nhds hk0)
  have L11 : Tendsto (fun k => g11 (κ k)) atTop
      (𝓝 ((0 * c0 - a * 1 * s0) / (s0 * (2 + a * 1)))) := by
    refine (((l1.mul lc).sub ((lβ.const_mul a).mul ls)).div lk hk0).congr' ?_
    filter_upwards [hev] with k hk
    simp only [Pi.div_apply, Function.comp_apply]
    rw [div_eq_iff hk]; linear_combination -(h (κ k)).d1
  have L12 : Tendsto (fun k => g12 (κ k)) atTop (𝓝 (0 * c0 / (s0 * (2 + a * 1)))) := by
    refine ((l2.mul lc).div lk hk0).congr' ?_
    filter_upwards [hev] with k hk
    simp only [Pi.div_apply, Function.comp_apply]
    rw [div_eq_iff hk]; linear_combination -(h (κ k)).d2
  obtain ⟨G, hG⟩ : ∃ G, G = (0 * c0 - a * 1 * s0) / (s0 * (2 + a * 1)) := ⟨_, rfl⟩
  have hG' : G = -a / (2 + a) := by rw [hG]; have : 2 + a ≠ 0 := by positivity
                                    field_simp; ring
  rw [← hG] at L11
  rw [zero_mul, zero_div] at L12
  have L22 : Tendsto (fun k => g22 (κ k)) atTop
      (𝓝 (-((c0 - s0 ^ 2) * (G + 1)) / c0 - 1)) := by
    refine ((((lc.sub (ls.pow 2)).mul (L11.add_const 1)).neg.div lc hc0.ne').sub_const 1).congr ?_
    intro k
    simp only [Pi.div_apply]
    have := (hc (κ k)).ne'
    rw [sub_eq_iff_eq_add, div_eq_iff this]; linear_combination -(h (κ k)).eqn
  rw [m0, sub_self, zero_mul, neg_zero, zero_div, zero_sub] at L22
  have hs := (ls.pow 2)
  have key := le_of_tendsto' (((((((lβ.const_mul a).div_const 2).const_add 1).mul
    (((((lc.sub hs).const_mul 2).mul ((L11.pow 2).add (L12.pow 2))).add
      ((lc.const_mul 2).mul ((L12.pow 2).add (L22.pow 2)))).add
      ((hs.const_mul 2).mul (((((L11.pow 2).add (L12.pow 2)).const_mul 2).add (L11.const_mul 2)).add
        (((L11.add_const 1).const_mul a).mul ((L11.add L22).add_const 2)))))).add
      ((lc.sub hs).mul ((((l1.const_mul (2 * a)).mul ls).mul (L11.add_const 1)).add
        ((lβ.const_mul a).mul L11)))).add
      (lc.mul ((((l2.const_mul (2 * a)).mul ls).mul L12).add ((lβ.const_mul a).mul L22)))).sub
      ((lb.mul lc).mul ((lc.const_mul 2).sub hs)))
    fun k => (h (κ k)).combine hcl
  rw [m0, hG'] at key
  have e : ∀ X : ℝ, X = 2 * c0 → X ≤ 0 → False := fun X h1 h2 => by linarith
  refine e _ ?_ key
  have : 2 + a ≠ 0 := by positivity
  field_simp
  ring

end MachBound
