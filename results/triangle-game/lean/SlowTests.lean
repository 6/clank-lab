import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Counting lemma: one turn, for tests whose weights change slowly

No graph and no game: `T` are the tests, `E` the pairs. A test `τ` has a weight `w τ`, an exponent `κ τ`, a
number `P τ`, and weights `g τ f ∈ [0, 1]` at the pairs.
-/

namespace SlowTests

open Finset

variable {T E : Type*} [Fintype T]

/-- The potential. -/
noncomputable def phi (w κ P : T → ℝ) : ℝ := ∑ τ, w τ * Real.exp (κ τ * P τ)

/-- The value of a pair. -/
noncomputable def val (w κ : T → ℝ) (g : T → E → ℝ) (P : T → ℝ) (f : E) : ℝ :=
  ∑ τ, w τ * κ τ * Real.exp (κ τ * P τ) * g τ f

/-- Breaker's closings in one turn, one by one, with fixed weights `g`. `free` are the free pairs.
`other`: any closing (threat or direct claim), which lowers each `P τ` by some amount `≥ 0`.
`best`: a claim on a free pair of largest value. The number counts the `best` claims. -/
inductive Closings (w κ : T → ℝ) (g : T → E → ℝ) : ℕ → Set E → (T → ℝ) → Set E → (T → ℝ) → Prop
  | done (F : Set E) (P : T → ℝ) : Closings w κ g 0 F P F P
  | other {k : ℕ} {F F' : Set E} {P P₁ P' : T → ℝ} (f : E) (low : P₁ ≤ P)
      (rest : Closings w κ g k (F \ {f}) P₁ F' P') : Closings w κ g k F P F' P'
  | best {k : ℕ} {F F' : Set E} {P P' : T → ℝ} (f : E) (free : f ∈ F)
      (largest : ∀ f' ∈ F, val w κ g P f' ≤ val w κ g P f)
      (rest : Closings w κ g k (F \ {f}) (fun τ => P τ - g τ f) F' P') : Closings w κ g (k + 1) F P F' P'

/-- The standing conditions on weights and exponents. -/
structure Good (w κ : T → ℝ) (g : T → E → ℝ) (K : ℝ) : Prop where
  w0 : ∀ τ, 0 ≤ w τ
  κ0 : ∀ τ, 0 ≤ κ τ
  κK : ∀ τ, κ τ ≤ K
  g0 : ∀ τ f, 0 ≤ g τ f
  g1 : ∀ τ f, g τ f ≤ 1

variable {w κ : T → ℝ} {g : T → E → ℝ} {K : ℝ}

lemma phi_mono (h : Good w κ g K) {P P' : T → ℝ} (hP : P' ≤ P) : phi w κ P' ≤ phi w κ P :=
  sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hP τ) (h.κ0 τ))) (h.w0 τ)

lemma val_mono (h : Good w κ g K) {P P' : T → ℝ} (hP : P' ≤ P) (f : E) :
    val w κ g P' f ≤ val w κ g P f :=
  sum_le_sum fun τ _ => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hP τ) (h.κ0 τ)))
    (mul_nonneg (h.w0 τ) (h.κ0 τ))) (h.g0 τ f)

lemma exp_le (x : ℝ) (hx : |x| ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 := by
  have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le hx)).2
  linarith

/-- A claim on `f` lowers the potential by at least `(1 - K) val f`. -/
lemma phi_claim (h : Good w κ g K) (hK : K ≤ 1) (P : T → ℝ) (f : E) :
    phi w κ (fun τ => P τ - g τ f) ≤ phi w κ P - (1 - K) * val w κ g P f := by
  unfold phi val
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun τ _ => ?_
  have k0 := h.κ0 τ; have kK := h.κK τ; have g0 := h.g0 τ f; have g1 := h.g1 τ f
  set y := κ τ * g τ f with hy
  have y0 : 0 ≤ y := mul_nonneg k0 g0
  have yK : y ≤ K := (mul_le_of_le_one_right k0 g1).trans kK
  have e1 := exp_le (-y) (by rw [abs_neg, abs_of_nonneg y0]; linarith)
  have e2 : Real.exp (-y) ≤ 1 - (1 - K) * y := by nlinarith
  have e3 : Real.exp (κ τ * (P τ - g τ f)) = Real.exp (κ τ * P τ) * Real.exp (-y) := by
    rw [← Real.exp_add]; congr 1; rw [hy]; ring
  rw [e3]
  have := mul_le_mul_of_nonneg_left e2 (mul_nonneg (h.w0 τ) (Real.exp_pos (κ τ * P τ)).le)
  calc _ = w τ * Real.exp (κ τ * P τ) * Real.exp (-y) := by ring
    _ ≤ _ := this
    _ = _ := by rw [hy]; ring

/-- Closings only take pairs away and only lower the numbers. -/
lemma Closings.mono (h : Good w κ g K) {k : ℕ} {F F' : Set E} {P P' : T → ℝ}
    (c : Closings w κ g k F P F' P') : F' ⊆ F ∧ P' ≤ P := by
  induction c with
  | done F P => exact ⟨subset_rfl, le_rfl⟩
  | other f low rest ih => exact ⟨ih.1.trans Set.sdiff_subset, ih.2.trans low⟩
  | best f free largest rest ih =>
    exact ⟨ih.1.trans Set.sdiff_subset, ih.2.trans fun τ => sub_le_self _ (h.g0 τ f)⟩

/-- **Fall.** Each of the `k` best claims lowers the potential by at least `(1 - K) M'`, if `M'` is the value of
a pair that is still free at the end. -/
lemma Closings.fall (h : Good w κ g K) (hK : K ≤ 1) {k : ℕ} {F F' : Set E} {P P' : T → ℝ}
    (c : Closings w κ g k F P F' P') {f' : E} (hf : f' ∈ F') :
    phi w κ P' + k * ((1 - K) * val w κ g P' f') ≤ phi w κ P := by
  induction c with
  | done F P => simp
  | other f low rest ih => exact (ih hf).trans (phi_mono h low)
  | @best k F F' P P' f free largest rest ih =>
    have m := rest.mono h
    have v1 : val w κ g P' f' ≤ val w κ g P f' :=
      val_mono h (m.2.trans fun τ => sub_le_self _ (h.g0 τ f)) f'
    have v2 := largest f' (m.1 hf).1
    have a := ih hf
    have b := phi_claim h hK P f
    have d := mul_le_mul_of_nonneg_left (v1.trans v2) (sub_nonneg.2 hK)
    push_cast
    linarith

/-- **Rise.** Maker's edge `e` raises `P τ` by `d · g τ e`, `d ≤ q`. -/
lemma phi_rise (h : Good w κ g K) {q d : ℝ} (d0 : 0 ≤ d) (dq : d ≤ q) (hq : K * q ≤ 1)
    (P : T → ℝ) (e : E) :
    phi w κ (fun τ => P τ + d * g τ e) ≤ phi w κ P + d * (1 + K * q) * val w κ g P e := by
  unfold phi val
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun τ _ => ?_
  have k0 := h.κ0 τ; have kK := h.κK τ; have g0 := h.g0 τ e; have g1 := h.g1 τ e
  set y := κ τ * (d * g τ e) with hy
  have y0 : 0 ≤ y := mul_nonneg k0 (mul_nonneg d0 g0)
  have yK : y ≤ K * q := mul_le_mul kK ((mul_le_of_le_one_right d0 g1).trans dq)
    (mul_nonneg d0 g0) (k0.trans kK)
  have e1 := exp_le y (by rw [abs_of_nonneg y0]; linarith)
  have e2 : Real.exp y ≤ 1 + (1 + K * q) * y := by nlinarith
  have e3 : Real.exp (κ τ * (P τ + d * g τ e)) = Real.exp (κ τ * P τ) * Real.exp y := by
    rw [← Real.exp_add]; congr 1; rw [hy]; ring
  rw [e3]
  have := mul_le_mul_of_nonneg_left e2 (mul_nonneg (h.w0 τ) (Real.exp_pos (κ τ * P τ)).le)
  calc _ = w τ * Real.exp (κ τ * P τ) * Real.exp y := by ring
    _ ≤ _ := this
    _ = _ := by rw [hy]; ring

/-! ### One turn -/

/-- One turn. Before it: weights `w`, `g`, numbers `P`, free pairs `F`; after it `w'`, `g'`, `P'`, `F'`.
Maker plays `e`, and `c` claims are left after the threats, so `P τ` rises by `(1 - η) c · g τ e` (`Pa`). The new
weights `g'` exceed `g` by at most `ℓ τ` at the free pairs, and `w` is multiplied by `1 - q ℓ κ`. Then
come the closings, `k ≥ (1 - θ) c` of them best claims, down to `Pb`. At last each `P τ < 0` is set to `0`. -/
structure Turn (κ ℓ : T → ℝ) (q η θ : ℝ) (w w' : T → ℝ) (g g' : T → E → ℝ) (P Pa Pb P' : T → ℝ)
    (F F' : Set E) (e : E) (c : ℝ) : Prop where
  free : e ∈ F
  cq : c ≤ q
  dues : Pa = fun τ => P τ + (1 - η) * c * g τ e
  slow : ∀ τ, ∀ f ∈ F, g' τ f ≤ g τ f + ℓ τ
  decay : w' = fun τ => w τ * (1 - q * ℓ τ * κ τ)
  closings : ∃ k : ℕ, (1 - θ) * c ≤ k ∧ (k : ℝ) ≤ c ∧ Closings w' κ g' k (F \ {e}) Pa F' Pb
  reflect : P' = fun τ => max 0 (Pb τ)

lemma phi_reflect (h : Good w κ g K) (P : T → ℝ) :
    phi w κ (fun τ => max 0 (P τ)) ≤ phi w κ P + ∑ τ, w τ := by
  unfold phi
  rw [← sum_add_distrib]
  refine sum_le_sum fun τ _ => ?_
  have hw := h.w0 τ
  have : Real.exp (κ τ * max 0 (P τ)) ≤ Real.exp (κ τ * P τ) + 1 := by
    rcases le_total 0 (P τ) with p | p
    · rw [max_eq_right p]; linarith
    · rw [max_eq_left p, mul_zero, Real.exp_zero]; linarith [Real.exp_pos (κ τ * P τ)]
  nlinarith

lemma val_reflect (h : Good w κ g K) (P : T → ℝ) (f : E) :
    val w κ g (fun τ => max 0 (P τ)) f ≤ val w κ g P f + K * ∑ τ, w τ := by
  unfold val
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun τ _ => ?_
  have hw := h.w0 τ; have k0 := h.κ0 τ; have kK := h.κK τ; have g0 := h.g0 τ f; have g1 := h.g1 τ f
  have : Real.exp (κ τ * max 0 (P τ)) ≤ Real.exp (κ τ * P τ) + 1 := by
    rcases le_total 0 (P τ) with p | p
    · rw [max_eq_right p]; linarith
    · rw [max_eq_left p, mul_zero, Real.exp_zero]; linarith [Real.exp_pos (κ τ * P τ)]
  have a : 0 ≤ w τ * κ τ * g τ f := by positivity
  have b : w τ * κ τ * g τ f ≤ K * w τ := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul kK g1 g0 (k0.trans kK)) hw
    linarith
  nlinarith

/-- **The potential.** `Φ + q M` rises by at most `2 Σ w` in a turn. -/
theorem Turn.potential [Finite E] {ℓ w' P Pa Pb P' : T → ℝ} {g' : T → E → ℝ} {F F' : Set E} {e : E}
    {q η θ c M : ℝ}
    (t : Turn κ ℓ q η θ w w' g g' P Pa Pb P' F F' e c) (h : Good w κ g K) (h' : Good w' κ g' K)
    (ℓ0 : ∀ τ, 0 ≤ ℓ τ) (q1 : 1 ≤ q) (K0 : 0 ≤ K) (Kq : K * q ≤ 1) (η0 : 0 ≤ η) (η1 : η ≤ 1)
    (θ0 : 0 ≤ θ) (c0 : 0 ≤ c) (pay : 4 * K * q * q ≤ (η - θ) * c)
    (M0 : 0 ≤ M) (hM : ∀ f ∈ F, val w κ g P f ≤ M) :
    ∃ M', 0 ≤ M' ∧ (∀ f ∈ F', val w' κ g' P' f ≤ M') ∧
      phi w' κ P' + q * M' ≤ phi w κ P + q * M + 2 * ∑ τ, w τ := by
  obtain ⟨k, k1, k2, cl⟩ := t.closings
  have K1 : K ≤ 1 := by nlinarith
  have dd0 : 0 ≤ (1 - η) * c := mul_nonneg (by linarith) c0
  have ddq : (1 - η) * c ≤ q := by nlinarith [t.cq]
  -- what the slow growth costs
  set Z := ∑ τ, w τ * κ τ * ℓ τ * Real.exp (κ τ * Pa τ) with hZ
  have Z0 : 0 ≤ Z := sum_nonneg fun τ _ => by
    have := h.w0 τ; have := h.κ0 τ; have := ℓ0 τ; positivity
  have w'w : ∀ τ, w' τ ≤ w τ := fun τ => by
    rw [t.decay]
    have : 0 ≤ q * ℓ τ * κ τ := mul_nonneg (mul_nonneg (by linarith) (ℓ0 τ)) (h.κ0 τ)
    nlinarith [h.w0 τ]
  have rise : phi w κ Pa ≤ phi w κ P + (1 - η) * c * (1 + K * q) * M := by
    have a := phi_rise h dd0 ddq Kq P e
    rw [← t.dues] at a
    have b := mul_le_mul_of_nonneg_left (hM e t.free)
      (mul_nonneg dd0 (by nlinarith : (0 : ℝ) ≤ 1 + K * q))
    linarith
  have dec : phi w' κ Pa = phi w κ Pa - q * Z := by
    rw [hZ, mul_sum]; unfold phi; rw [← sum_sub_distrib]
    refine sum_congr rfl fun τ _ => ?_
    rw [t.decay]; ring
  -- the values after Maker's edge
  have up : ∀ f ∈ F, val w' κ g' Pa f ≤ (1 + 2 * (K * q)) * M + Z := fun f hf => by
    have a : val w' κ g' Pa f ≤ ∑ τ, ((1 + 2 * (K * q)) * (w τ * κ τ * Real.exp (κ τ * P τ) * g τ f) +
        w τ * κ τ * ℓ τ * Real.exp (κ τ * Pa τ)) := by
      refine sum_le_sum fun τ _ => ?_
      have hw := h.w0 τ; have k0 := h.κ0 τ; have kK := h.κK τ
      have g0 := h.g0 τ f; have ge0 := h.g0 τ e; have ge1 := h.g1 τ e
      have s := t.slow τ f hf
      have y0 : 0 ≤ κ τ * ((1 - η) * c * g τ e) := mul_nonneg k0 (mul_nonneg dd0 ge0)
      have yK : κ τ * ((1 - η) * c * g τ e) ≤ K * q :=
        mul_le_mul kK ((mul_le_of_le_one_right dd0 ge1).trans ddq) (mul_nonneg dd0 ge0) K0
      have e1 := exp_le _ (by rw [abs_of_nonneg y0]; linarith : |κ τ * ((1 - η) * c * g τ e)| ≤ 1)
      have e2 : Real.exp (κ τ * Pa τ) ≤ (1 + 2 * (K * q)) * Real.exp (κ τ * P τ) := by
        rw [t.dues]
        have : κ τ * (P τ + (1 - η) * c * g τ e) = κ τ * ((1 - η) * c * g τ e) + κ τ * P τ := by ring
        simp only [this, Real.exp_add]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
      have E0 := (Real.exp_pos (κ τ * Pa τ)).le
      have wk : 0 ≤ w τ * κ τ := mul_nonneg hw k0
      calc w' τ * κ τ * Real.exp (κ τ * Pa τ) * g' τ f
          ≤ w τ * κ τ * Real.exp (κ τ * Pa τ) * (g τ f + ℓ τ) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (w'w τ) k0) E0) s
              (h'.g0 τ f) (mul_nonneg wk E0)
        _ = w τ * κ τ * g τ f * Real.exp (κ τ * Pa τ) + w τ * κ τ * ℓ τ * Real.exp (κ τ * Pa τ) := by ring
        _ ≤ w τ * κ τ * g τ f * ((1 + 2 * (K * q)) * Real.exp (κ τ * P τ)) +
            w τ * κ τ * ℓ τ * Real.exp (κ τ * Pa τ) := by
            gcongr
        _ = _ := by ring
    refine a.trans ?_
    rw [sum_add_distrib, ← mul_sum]
    have := mul_le_mul_of_nonneg_left (hM f hf) (by nlinarith : (0 : ℝ) ≤ 1 + 2 * (K * q))
    unfold val at this
    linarith
  have mono := cl.mono h'
  have base : 0 ≤ (1 + 2 * (K * q)) * M + Z := by
    have : 0 ≤ q := by linarith
    positivity
  -- the largest value at the end, before the reflection
  obtain ⟨m, m0, mF, mfall, mup⟩ : ∃ m, 0 ≤ m ∧ (∀ f ∈ F', val w' κ g' Pb f ≤ m) ∧
      phi w' κ Pb + k * ((1 - K) * m) ≤ phi w' κ Pa ∧ m ≤ (1 + 2 * (K * q)) * M + Z := by
    rcases F'.eq_empty_or_nonempty with em | ne
    · refine ⟨0, le_rfl, by simp [em], ?_, base⟩
      simpa using phi_mono h' mono.2
    · obtain ⟨f, hf, hmax⟩ := Set.exists_max_image F' (val w' κ g' Pb) (Set.toFinite _) ne
      refine ⟨_, ?_, hmax, cl.fall h' K1 hf, (val_mono h' mono.2 f).trans (up f (mono.1 hf).1)⟩
      exact sum_nonneg fun τ _ => mul_nonneg (mul_nonneg (mul_nonneg (h'.w0 τ) (h'.κ0 τ))
        (Real.exp_pos _).le) (h'.g0 τ f)
  have sw : ∑ τ, w' τ ≤ ∑ τ, w τ := sum_le_sum fun τ _ => w'w τ
  have sw0 : 0 ≤ ∑ τ, w' τ := sum_nonneg fun τ _ => h'.w0 τ
  refine ⟨m + K * ∑ τ, w' τ, by positivity, fun f hf => ?_, ?_⟩
  · rw [t.reflect]; exact (val_reflect h' Pb f).trans (by linarith [mF f hf])
  · have r := phi_reflect h' Pb
    rw [← t.reflect] at r
    have co : 0 ≤ q - k * (1 - K) := by nlinarith [t.cq, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have s1 := mul_le_mul_of_nonneg_left mup co
    have s2 : (1 - η) * c * (1 + K * q) + (q - k * (1 - K)) * (1 + 2 * (K * q)) - q ≤ 0 := by
      have k3 : (1 - θ) * c * (1 - K) ≤ k * (1 - K) := mul_le_mul_of_nonneg_right k1 (by linarith)
      have k4 : 0 ≤ (k * (1 - K)) * (2 * (K * q)) := by
        have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
        have : 0 ≤ 1 - K := by linarith
        positivity
      have Kc : K * c ≤ K * q := mul_le_mul_of_nonneg_left t.cq K0
      have Kqc : K * q * c ≤ K * q * q := mul_le_mul_of_nonneg_left t.cq (by positivity)
      have x1 : 0 ≤ η * (K * q * c) := by positivity
      have x2 : 0 ≤ θ * (K * c) := by positivity
      have x3 : K * q ≤ K * q * q := by nlinarith [mul_nonneg K0 (by linarith : (0 : ℝ) ≤ q)]
      nlinarith
    have s3 := mul_le_mul_of_nonneg_right s2 M0
    have s4 : 0 ≤ k * (1 - K) * Z :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (by linarith)) Z0
    have s5 : q * (K * ∑ τ, w' τ) ≤ ∑ τ, w τ := by
      have := mul_le_mul_of_nonneg_right Kq sw0
      linarith
    linarith


/-! ### All turns -/

/-- A play of `N` turns from `P = 0`. Index `t` is the position before turn `t`. -/
structure Play (κ ℓ : T → ℝ) (q η θ : ℝ) (N : ℕ) (w : ℕ → T → ℝ) (g : ℕ → T → E → ℝ)
    (P Pa Pb : ℕ → T → ℝ) (F : ℕ → Set E) (e : ℕ → E) (c : ℕ → ℝ) : Prop where
  start : P 0 = fun _ => 0
  turn : ∀ t < N, Turn κ ℓ q η θ (w t) (w (t + 1)) (g t) (g (t + 1)) (P t) (Pa t) (Pb t) (P (t + 1))
    (F t) (F (t + 1)) (e t) (c t)

variable {ℓ : T → ℝ} {q η θ : ℝ} {N : ℕ} {w : ℕ → T → ℝ} {g : ℕ → T → E → ℝ} {P Pa Pb : ℕ → T → ℝ}
  {F : ℕ → Set E} {e : ℕ → E} {c : ℕ → ℝ}

/-- **Intervals.** Dues minus what the closings took off `P τ`, over the turns `i, …, t - 1`, is at most
`P τ` at the end. -/
theorem Play.interval (p : Play κ ℓ q η θ N w g P Pa Pb F e c) (τ : T) {i t : ℕ} (it : i ≤ t) (tN : t ≤ N) :
    ∑ j ∈ Ico i t, ((1 - η) * c j * g j τ (e j) - (Pa j τ - Pb j τ)) ≤ P t τ := by
  have P0 : ∀ j ≤ N, 0 ≤ P j τ := fun j hj => by
    rcases j with _ | j
    · rw [p.start]
    · rw [(p.turn j hj).reflect]; exact le_max_left _ _
  induction t, it using Nat.le_induction with
  | base => simpa using P0 i tN
  | succ t it ih =>
    rw [sum_Ico_succ_top it]
    have h := ih (by omega)
    have d : Pa t τ = P t τ + (1 - η) * c t * g t τ (e t) := congrFun (p.turn t tN).dues τ
    have r : Pb t τ ≤ P (t + 1) τ := by rw [(p.turn t tN).reflect]; exact le_max_right _ _
    linarith

/-- The conditions on the constants, the weights and the numbers of claims. -/
structure Fits (κ ℓ : T → ℝ) (q η θ K : ℝ) (N : ℕ) (w₀ : T → ℝ) (g : ℕ → T → E → ℝ) (c : ℕ → ℝ) :
    Prop where
  w0 : ∀ τ, 0 < w₀ τ
  κ0 : ∀ τ, 0 < κ τ
  κK : ∀ τ, κ τ ≤ K
  ℓ0 : ∀ τ, 0 ≤ ℓ τ
  slow : ∀ τ, q * ℓ τ * κ τ ≤ 1 / 2
  g0 : ∀ t τ f, 0 ≤ g t τ f
  g1 : ∀ t τ f, g t τ f ≤ 1
  q1 : 1 ≤ q
  Kq : K * q ≤ 1
  η0 : 0 ≤ η
  η1 : η ≤ 1
  θ0 : 0 ≤ θ
  c0 : ∀ t < N, 0 ≤ c t
  pay : ∀ t < N, 4 * K * q * q ≤ (η - θ) * c t

lemma Play.weight (p : Play κ ℓ q η θ N w g P Pa Pb F e c) (h : Fits κ ℓ q η θ K N (w 0) g c) (τ : T) :
    ∀ t ≤ N, w 0 τ * Real.exp (-(2 * (q * ℓ τ * κ τ) * t)) ≤ w t τ ∧ w t τ ≤ w 0 τ := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro tN
    obtain ⟨a, b⟩ := ih (by omega)
    have d : w (t + 1) τ = w t τ * (1 - q * ℓ τ * κ τ) := congrFun (p.turn t tN).decay τ
    set x := q * ℓ τ * κ τ with hx
    have x0 : 0 ≤ x := mul_nonneg (mul_nonneg (by linarith [h.q1]) (h.ℓ0 τ)) (h.κ0 τ).le
    have x1 : x ≤ 1 / 2 := h.slow τ
    have wt0 : 0 ≤ w t τ := (mul_nonneg (h.w0 τ).le (Real.exp_pos _).le).trans a
    have ex : Real.exp (-(2 * x)) ≤ 1 - x := by
      have := exp_le (-(2 * x)) (by rw [abs_neg, abs_of_nonneg (by linarith)]; linarith)
      by_cases hx4 : x ≤ 1 / 4
      · nlinarith
      · push Not at hx4
        have y := Real.add_one_le_exp (2 * x)
        have z : Real.exp (-(2 * x)) * Real.exp (2 * x) = 1 := by rw [← Real.exp_add]; simp
        have := Real.exp_pos (-(2 * x))
        nlinarith
    constructor
    · rw [d]
      have : Real.exp (-(2 * x * ((t + 1 : ℕ) : ℝ))) = Real.exp (-(2 * x * t)) * Real.exp (-(2 * x)) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      rw [this, ← mul_assoc]
      exact mul_le_mul a ex (Real.exp_pos _).le wt0
    · rw [d]; nlinarith

/-- **Theorem 1, finite form.** Every number `P τ` stays small. -/
theorem Play.bound [Finite E] (p : Play κ ℓ q η θ N w g P Pa Pb F e c)
    (h : Fits κ ℓ q η θ K N (w 0) g c) (τ : T) {t : ℕ} (tN : t ≤ N) :
    κ τ * P t τ ≤ Real.log (2 * (t + 1) * (∑ σ, w 0 σ) / w 0 τ) + 2 * (q * ℓ τ * κ τ) * t := by
  have K0 : 0 ≤ K := (h.κ0 τ).le.trans (h.κK τ)
  have q0 : 0 ≤ q := by linarith [h.q1]
  have good : ∀ t ≤ N, Good (w t) κ (g t) K := fun t ht =>
    ⟨fun σ => (mul_nonneg (h.w0 σ).le (Real.exp_pos _).le).trans (p.weight h σ t ht).1,
      fun σ => (h.κ0 σ).le, h.κK, h.g0 t, h.g1 t⟩
  have A0 : 0 < ∑ σ, w 0 σ := sum_pos (fun σ _ => h.w0 σ) ⟨τ, mem_univ τ⟩
  have key : ∀ t ≤ N, ∃ M, 0 ≤ M ∧ (∀ f ∈ F t, val (w t) κ (g t) (P t) f ≤ M) ∧
      phi (w t) κ (P t) + q * M ≤ 2 * (t + 1) * ∑ σ, w 0 σ := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨K * ∑ σ, w 0 σ, by positivity, fun f _ => ?_, ?_⟩
      · unfold val
        rw [mul_sum]
        refine sum_le_sum fun σ _ => ?_
        have := mul_le_mul_of_nonneg_left (mul_le_mul (h.κK σ) (h.g1 0 σ f) (h.g0 0 σ f) K0) (h.w0 σ).le
        simp only [p.start, mul_zero, Real.exp_zero]
        linarith
      · have : phi (w 0) κ (P 0) = ∑ σ, w 0 σ := by simp [phi, p.start]
        rw [this]; push_cast
        nlinarith [h.Kq]
    | succ t ih =>
      intro tN
      obtain ⟨M, M0, hM, b⟩ := ih (by omega)
      obtain ⟨M', M'0, hM', b'⟩ := (p.turn t tN).potential (good t (by omega)) (good (t + 1) tN) h.ℓ0 h.q1
        K0 h.Kq h.η0 h.η1 h.θ0 (h.c0 t tN) (h.pay t tN) M0 hM
      refine ⟨M', M'0, hM', ?_⟩
      have : ∑ σ, w t σ ≤ ∑ σ, w 0 σ := sum_le_sum fun σ _ => (p.weight h σ t (by omega)).2
      push_cast; linarith
  obtain ⟨M, M0, -, b⟩ := key t tN
  have one : w t τ * Real.exp (κ τ * P t τ) ≤ phi (w t) κ (P t) :=
    single_le_sum (f := fun σ => w t σ * Real.exp (κ σ * P t σ))
      (fun σ _ => mul_nonneg ((good t tN).w0 σ) (Real.exp_pos _).le) (mem_univ τ)
  have two := mul_le_mul_of_nonneg_right (p.weight h τ t tN).1 (Real.exp_pos (κ τ * P t τ)).le
  have tot : w 0 τ * Real.exp (κ τ * P t τ - 2 * (q * ℓ τ * κ τ) * t) ≤ 2 * (t + 1) * ∑ σ, w 0 σ := by
    have : Real.exp (κ τ * P t τ - 2 * (q * ℓ τ * κ τ) * t) =
        Real.exp (-(2 * (q * ℓ τ * κ τ) * t)) * Real.exp (κ τ * P t τ) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this, ← mul_assoc]
    nlinarith [mul_nonneg q0 M0]
  have := (Real.le_log_iff_exp_le (by have := h.w0 τ; positivity)).2
    ((le_div_iff₀' (h.w0 τ)).2 tot)
  linarith

end SlowTests
