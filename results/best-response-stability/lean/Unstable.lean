import Basic

/-!
# Unstable games near the explicit game

For `0 < μ < 1` the game `(Aμ, B)` below has a completely mixed equilibrium that is not stable: an
explicit solution starts at the equilibrium and leaves it. In the undamped time `τ = eᵗ - 1` its
pattern of play repeats when `τ` is multiplied by `b = 1/μ`, with infinitely many laps after `τ = 0`.
At `μ = 1` this is the explicit game.
-/

open Set Filter Topology MeasureTheory
open scoped Matrix

namespace HofbauerBR

/-- The reduced time in `[1, b)`: `τ` divided by a power of `b`. -/
noncomputable def red (b τ : ℝ) : ℝ := b ^ Int.fract (Real.logb b τ)

section Fold
variable {b : ℝ} (hb : 1 < b)
include hb

lemma red_mul (τ : ℝ) : red b (b * τ) = red b τ := by
  rcases eq_or_ne τ 0 with rfl | h
  · simp
  · unfold red
    rw [Real.logb_mul (by positivity) h, Real.logb_self_eq_one hb, add_comm, Int.fract_add_one]

lemma red_eq {τ : ℝ} (h : τ ∈ Ico 1 b) : red b τ = τ := by
  have h0 : 0 < τ := by linarith [h.1]
  have : Int.fract (Real.logb b τ) = Real.logb b τ :=
    Int.fract_eq_self.2 ⟨Real.logb_nonneg hb h.1, (Real.logb_lt_iff_lt_rpow hb h0).2 (by simpa using h.2)⟩
  rw [red, this, Real.rpow_logb (by linarith) hb.ne' h0]

lemma red_mem (τ : ℝ) : red b τ ∈ Ico 1 b := by
  refine ⟨Real.one_le_rpow hb.le (Int.fract_nonneg _), ?_⟩
  have := Real.rpow_lt_rpow_of_exponent_lt hb (Int.fract_lt_one (Real.logb b τ))
  rwa [Real.rpow_one] at this

omit hb in
lemma red_measurable : Measurable (red b) := by
  unfold red Real.logb
  have : Measurable fun τ : ℝ => Int.fract (Real.log τ / Real.log b) :=
    (Real.measurable_log.div_const _).fract
  exact measurable_const.pow this

/-- Every positive time is a power of `b` times its reduced time. -/
lemma red_zpow {τ : ℝ} (h : 0 < τ) : τ = b ^ ⌊Real.logb b τ⌋ * red b τ := by
  have b0 : 0 < b := by linarith
  rw [red, ← Real.rpow_intCast, ← Real.rpow_add b0, Int.floor_add_fract,
    Real.rpow_logb b0 hb.ne' h]
end Fold

/-- The time spent up to `τ` where the self-similar indicator `f` is one. -/
noncomputable def cumf (b : ℝ) (f : ℝ → ℝ) (τ : ℝ) : ℝ := ∫ x in (0:ℝ)..τ, f (red b x)

section Cum
variable {b : ℝ} (hb : 1 < b) {f : ℝ → ℝ} (hf : Measurable f) (h01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)

@[simp] lemma cumf_zero : cumf b f 0 = 0 := by simp [cumf]

include hf h01 in
lemma cumf_locInt : LocallyIntegrable (fun x => f (red b x)) := by
  refine (locallyIntegrable_const (1:ℝ)).mono (hf.comp red_measurable).aestronglyMeasurable
    (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (h01 _).1, norm_one]; exact (h01 _).2

include hf h01 in
lemma cumf_int (s t : ℝ) : IntervalIntegrable (fun x => f (red b x)) volume s t :=
  intervalIntegrable_iff.2 (((cumf_locInt hf h01).integrableOn_isCompact isCompact_uIcc).mono_set
    uIoc_subset_uIcc)

include hf h01 in
lemma cumf_sub (s t : ℝ) : cumf b f t - cumf b f s = ∫ x in s..t, f (red b x) :=
  intervalIntegral.integral_interval_sub_left (cumf_int hf h01 _ _) (cumf_int hf h01 _ _)

include hf h01 in
lemma cumf_le {s t : ℝ} (hst : s ≤ t) : cumf b f s ≤ cumf b f t ∧ cumf b f t ≤ cumf b f s + (t - s) := by
  have h := cumf_sub (b := b) hf h01 s t
  have h1 : 0 ≤ ∫ x in s..t, f (red b x) :=
    intervalIntegral.integral_nonneg hst fun x _ => (h01 _).1
  have h2 : ∫ x in s..t, f (red b x) ≤ ∫ _ in s..t, (1:ℝ) :=
    intervalIntegral.integral_mono_on hst (cumf_int hf h01 _ _) (by simp) fun x _ => (h01 _).2
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h2
  constructor <;> linarith

include hf h01 in
lemma cumf_lip : LipschitzOnWith 1 (cumf b f) (Ici 0) :=
  lip_of_le fun _ _ _ hst => cumf_le hf h01 hst

include hb in
lemma cumf_mul (τ : ℝ) : cumf b f (b * τ) = b * cumf b f τ := by
  have := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := τ) (fun x => f (red b x)) b
  simp only [red_mul hb, mul_zero, smul_eq_mul] at this
  exact this.symm

include hb in
lemma cumf_zpow (n : ℤ) (τ : ℝ) : cumf b f (b ^ n * τ) = b ^ n * cumf b f τ := by
  have b0 : b ≠ 0 := by positivity
  induction n using Int.induction_on generalizing τ with
  | zero => simp
  | succ n ih => rw [zpow_add_one₀ b0, mul_assoc, ih, cumf_mul hb, mul_assoc]
  | pred n ih =>
    have h := cumf_mul hb (f := f) (b⁻¹ * τ)
    rw [mul_inv_cancel_left₀ b0] at h
    rw [zpow_sub_one₀ b0, mul_assoc, ih, h]; field_simp

include hb hf h01 in
/-- On a leg, the time grows at the constant rate `c`. -/
lemma cumf_step {s t c : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) (ht : t ≤ b) (hc : ∀ x ∈ Ico s t, f x = c) :
    cumf b f t = cumf b f s + c * (t - s) := by
  have h := cumf_sub (b := b) hf h01 s t
  have : ∫ x in s..t, f (red b x) = ∫ _ in s..t, c := by
    refine intervalIntegral.integral_congr_ae ?_
    have h1 : ∀ᵐ x : ℝ, x ≠ t := by simp [ae_iff, measure_singleton]
    filter_upwards [h1] with x hx hm
    rw [uIoc_of_le hst] at hm
    have hm' : x ∈ Ico s t := ⟨hm.1.le, lt_of_le_of_ne hm.2 hx⟩
    rw [red_eq hb ⟨hs.trans hm'.1, hm'.2.trans_le ht⟩, hc x hm']
  rw [this, intervalIntegral.integral_const, smul_eq_mul] at h
  linarith
end Cum

/-- The row used at reduced time `σ`, where `h` is the length of the lap divided by `629`. -/
noncomputable def ro (h σ : ℝ) : Fin 3 :=
  if σ < 1 + 10 * h then 0 else if σ < 1 + 282 * h then 1 else if σ < 1 + 554 * h then 2 else 0
/-- The column used at reduced time `σ`. -/
noncomputable def co (h σ : ℝ) : Fin 3 :=
  if σ < 1 + 42 * h then 1 else if σ < 1 + 322 * h then 2 else 0

/-- The indicator of the action `i`. -/
noncomputable def ind (a : ℝ → Fin 3) (i : Fin 3) (σ : ℝ) : ℝ := if a σ = i then 1 else 0

lemma ind_01 (a : ℝ → Fin 3) (i : Fin 3) (x : ℝ) : 0 ≤ ind a i x ∧ ind a i x ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

lemma ro_measurable (h : ℝ) : Measurable (ro h) :=
  .ite measurableSet_Iio measurable_const (.ite measurableSet_Iio measurable_const
    (.ite measurableSet_Iio measurable_const measurable_const))
lemma co_measurable (h : ℝ) : Measurable (co h) :=
  .ite measurableSet_Iio measurable_const (.ite measurableSet_Iio measurable_const measurable_const)
lemma ind_measurable {a : ℝ → Fin 3} (ha : Measurable a) (i : Fin 3) : Measurable (ind a i) :=
  .ite (ha (measurableSet_singleton i)) measurable_const measurable_const

lemma ind_mixed (a : ℝ → Fin 3) (σ : ℝ) : IsMixed (fun i => ind a i σ) := by
  refine ⟨fun i => (ind_01 a i σ).1, ?_⟩
  simp [ind]

lemma cumf_sum {b : ℝ} {a : ℝ → Fin 3} (ha : Measurable a) (τ : ℝ) :
    ∑ i, cumf b (ind a i) τ = τ := by
  unfold cumf
  rw [← intervalIntegral.integral_finsetSum fun i _ => cumf_int (ind_measurable ha i) (ind_01 a i) _ _]
  simp [(ind_mixed a _).2]

/-- The perturbed row payoffs. -/
noncomputable def Amu (μ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![70, 1200 - 1165 * μ, 156 * μ - 28; 0, 1200 + 200 * μ, 0; 0, 0, 210]
/-- The column payoffs of the explicit game. -/
noncomputable def Bx : Matrix (Fin 3) (Fin 3) ℝ := !![0, 480, 464; 0, 0, 5; 150, 0, 0]
/-- The row player's equilibrium strategy. -/
noncomputable def pm : Fin 3 → ℝ := ![5/37, 16/37, 16/37]
/-- The column player's equilibrium strategy. -/
noncomputable def qm (μ : ℝ) : Fin 3 → ℝ :=
  ![(672 + 2101 * μ - 624 * μ ^ 2) / (2646 + 2381 * μ - 624 * μ ^ 2),
    294 / (2646 + 2381 * μ - 624 * μ ^ 2), 280 * (μ + 6) / (2646 + 2381 * μ - 624 * μ ^ 2)]

lemma pm_mixed : IsMixed pm := by
  refine ⟨fun i => ?_, by norm_num [pm, Fin.sum_univ_three]⟩
  fin_cases i <;> norm_num [pm]

lemma qm_pos {μ : ℝ} (h0 : 0 < μ) (h1 : μ < 1) (j) : 0 < qm μ j := by
  have d : 0 < 2646 + 2381 * μ - 624 * μ ^ 2 := by nlinarith
  have n : 0 < 672 + 2101 * μ - 624 * μ ^ 2 := by nlinarith
  fin_cases j
  · exact div_pos n d
  · exact div_pos (by norm_num) d
  · exact div_pos (by linarith) d

lemma qm_mixed {μ : ℝ} (h0 : 0 < μ) (h1 : μ < 1) : IsMixed (qm μ) := by
  refine ⟨fun i => (qm_pos h0 h1 i).le, ?_⟩
  have : 2646 + 2381 * μ - 624 * μ ^ 2 ≠ 0 := by nlinarith
  rw [Fin.sum_univ_three]
  change (672 + 2101 * μ - 624 * μ ^ 2) / _ + 294 / _ + 280 * (μ + 6) / _ = 1
  rw [← add_div, ← add_div, div_eq_one_iff_eq this]; ring

lemma payA (μ : ℝ) (y : Fin 3 → ℝ) : Amu μ *ᵥ y =
    ![70 * y 0 + (1200 - 1165 * μ) * y 1 + (156 * μ - 28) * y 2, (1200 + 200 * μ) * y 1, 210 * y 2] := by
  ext i; fin_cases i <;> simp [Amu, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
lemma payB (x : Fin 3 → ℝ) : x ᵥ* Bx = ![150 * x 2, 480 * x 0, 464 * x 0 + 5 * x 1] := by
  ext i; fin_cases i <;> simp [Bx, Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;> ring

lemma qm_tie {μ : ℝ} (h0 : 0 < μ) (h1 : μ < 1) (i j) : (Amu μ *ᵥ qm μ) i = (Amu μ *ᵥ qm μ) j := by
  have : 2646 + 2381 * μ - 624 * μ ^ 2 ≠ 0 := by nlinarith
  have a : 70 * qm μ 0 + (1200 - 1165 * μ) * qm μ 1 + (156 * μ - 28) * qm μ 2 = 210 * qm μ 2 := by
    simp [qm]; field_simp; ring
  have b : (1200 + 200 * μ) * qm μ 1 = 210 * qm μ 2 := by simp [qm]; field_simp; ring
  rw [payA]; fin_cases i <;> fin_cases j <;> simp [a, b]
lemma pm_tie (i j) : (pm ᵥ* Bx) i = (pm ᵥ* Bx) j := by
  rw [payB]; fin_cases i <;> fin_cases j <;> norm_num [pm]

lemma mu_equilibrium {μ : ℝ} (h0 : 0 < μ) (h1 : μ < 1) : IsEquilibrium (Amu μ) Bx pm (qm μ) :=
  ⟨⟨pm_mixed, fun i _ j => (qm_tie h0 h1 j i).le⟩, ⟨qm_mixed h0 h1, fun i _ j => (pm_tie j i).le⟩⟩

section Orbit
variable {h : ℝ} (h0 : 0 < h)

/-- Cumulative row and column play. -/
noncomputable def cR (h : ℝ) (i : Fin 3) : ℝ → ℝ := cumf (1 + 629 * h) (ind (ro h) i)
noncomputable def cQ (h : ℝ) (j : Fin 3) : ℝ → ℝ := cumf (1 + 629 * h) (ind (co h) j)

include h0

lemma stepR (i : Fin 3) {s t : ℝ} (k : Fin 3) (hs : 1 ≤ s) (hst : s ≤ t) (ht : t ≤ 1 + 629 * h)
    (hk : ∀ x ∈ Ico s t, ro h x = k) :
    cR h i t = cR h i s + (if k = i then 1 else 0) * (t - s) :=
  cumf_step (by linarith) (ind_measurable (ro_measurable h) i) (ind_01 _ i) hs hst ht
    fun x hx => by rw [ind, hk x hx]
lemma stepQ (i : Fin 3) {s t : ℝ} (k : Fin 3) (hs : 1 ≤ s) (hst : s ≤ t) (ht : t ≤ 1 + 629 * h)
    (hk : ∀ x ∈ Ico s t, co h x = k) :
    cQ h i t = cQ h i s + (if k = i then 1 else 0) * (t - s) :=
  cumf_step (by linarith) (ind_measurable (co_measurable h) i) (ind_01 _ i) hs hst ht
    fun x hx => by rw [ind, hk x hx]

omit h0 in
lemma ro1 {x : ℝ} (hx : x < 1 + 10 * h) : ro h x = 0 := by simp [ro, hx]
omit h0 in
lemma ro2 {x : ℝ} (hx : 1 + 10 * h ≤ x) (hx' : x < 1 + 282 * h) : ro h x = 1 := by
  simp [ro, hx', not_lt.2 hx]
lemma ro3 {x : ℝ} (hx : 1 + 282 * h ≤ x) (hx' : x < 1 + 554 * h) : ro h x = 2 := by
  simp [ro, hx', not_lt.2 hx, not_lt.2 (show 1 + 10 * h ≤ x by linarith)]
lemma ro4 {x : ℝ} (hx : 1 + 554 * h ≤ x) : ro h x = 0 := by
  simp [ro, not_lt.2 hx, not_lt.2 (show 1 + 10 * h ≤ x by linarith),
    not_lt.2 (show 1 + 282 * h ≤ x by linarith)]
omit h0 in
lemma co1 {x : ℝ} (hx : x < 1 + 42 * h) : co h x = 1 := by simp [co, hx]
omit h0 in
lemma co2 {x : ℝ} (hx : 1 + 42 * h ≤ x) (hx' : x < 1 + 322 * h) : co h x = 2 := by
  simp [co, hx', not_lt.2 hx]
lemma co3 {x : ℝ} (hx : 1 + 322 * h ≤ x) : co h x = 0 := by
  simp [co, not_lt.2 hx, not_lt.2 (show 1 + 42 * h ≤ x by linarith)]

/-- Play at the breakpoints of the rows. -/
lemma R_at : (cR h 0 1 = 5/37 ∧ cR h 1 1 = 16/37 ∧ cR h 2 1 = 16/37) ∧
    (cR h 0 (1 + 10 * h) = 5/37 + 10 * h ∧ cR h 1 (1 + 10 * h) = 16/37 ∧
      cR h 2 (1 + 10 * h) = 16/37) ∧
    (cR h 0 (1 + 282 * h) = 5/37 + 10 * h ∧ cR h 1 (1 + 282 * h) = 16/37 + 272 * h ∧
      cR h 2 (1 + 282 * h) = 16/37) ∧
    (cR h 0 (1 + 554 * h) = 5/37 + 10 * h ∧ cR h 1 (1 + 554 * h) = 16/37 + 272 * h ∧
      cR h 2 (1 + 554 * h) = 16/37 + 272 * h) := by
  have a := fun i => stepR h0 i 0 le_rfl (by linarith) (by linarith) fun x hx => ro1 hx.2
  have b := fun i => stepR h0 i 1 (by linarith) (by linarith) (by linarith)
    fun x (hx : x ∈ Ico (1 + 10 * h) (1 + 282 * h)) => ro2 hx.1 hx.2
  have c := fun i => stepR h0 i 2 (by linarith) (by linarith) (by linarith)
    fun x (hx : x ∈ Ico (1 + 282 * h) (1 + 554 * h)) => ro3 h0 hx.1 hx.2
  have d := fun i => stepR h0 i 0 (by linarith) (by linarith) le_rfl
    fun x (hx : x ∈ Ico (1 + 554 * h) (1 + 629 * h)) => ro4 h0 hx.1
  have e : ∀ i, cR h i (1 + 629 * h) = (1 + 629 * h) * cR h i 1 := fun i => by
    have := cumf_mul (b := 1 + 629 * h) (by linarith) (f := ind (ro h) i) 1
    rwa [mul_one] at this
  have a0 := a 0; have a1 := a 1; have a2 := a 2; have b0 := b 0; have b1 := b 1; have b2 := b 2
  have c0 := c 0; have c1 := c 1; have c2 := c 2; have d0 := d 0; have d1 := d 1; have d2 := d 2
  have e0 := e 0; have e1 := e 1; have e2 := e 2
  simp at a0 a1 a2 b0 b1 b2 c0 c1 c2 d0 d1 d2
  have x0 : cR h 0 1 = 5/37 := mul_left_cancel₀ h0.ne' (by linarith)
  have x1 : cR h 1 1 = 16/37 := mul_left_cancel₀ h0.ne' (by linarith)
  have x2 : cR h 2 1 = 16/37 := mul_left_cancel₀ h0.ne' (by linarith)
  refine ⟨⟨x0, x1, x2⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> linarith

/-- Play at the breakpoints of the columns. -/
lemma Q_at : (cQ h 0 1 = 307/629 ∧ cQ h 1 1 = 42/629 ∧ cQ h 2 1 = 280/629) ∧
    (cQ h 0 (1 + 42 * h) = 307/629 ∧ cQ h 1 (1 + 42 * h) = 42/629 + 42 * h ∧
      cQ h 2 (1 + 42 * h) = 280/629) ∧
    (cQ h 0 (1 + 322 * h) = 307/629 ∧ cQ h 1 (1 + 322 * h) = 42/629 + 42 * h ∧
      cQ h 2 (1 + 322 * h) = 280/629 + 280 * h) := by
  have a := fun i => stepQ h0 i 1 le_rfl (by linarith) (by linarith) fun x hx => co1 hx.2
  have b := fun i => stepQ h0 i 2 (by linarith) (by linarith) (by linarith)
    fun x (hx : x ∈ Ico (1 + 42 * h) (1 + 322 * h)) => co2 hx.1 hx.2
  have d := fun i => stepQ h0 i 0 (by linarith) (by linarith) le_rfl
    fun x (hx : x ∈ Ico (1 + 322 * h) (1 + 629 * h)) => co3 h0 hx.1
  have e : ∀ i, cQ h i (1 + 629 * h) = (1 + 629 * h) * cQ h i 1 := fun i => by
    have := cumf_mul (b := 1 + 629 * h) (by linarith) (f := ind (co h) i) 1
    rwa [mul_one] at this
  have a0 := a 0; have a1 := a 1; have a2 := a 2; have b0 := b 0; have b1 := b 1; have b2 := b 2
  have d0 := d 0; have d1 := d 1; have d2 := d 2
  have e0 := e 0; have e1 := e 1; have e2 := e 2
  simp at a0 a1 a2 b0 b1 b2 d0 d1 d2
  have x0 : cQ h 0 1 = 307/629 := mul_left_cancel₀ h0.ne' (by linarith)
  have x1 : cQ h 1 1 = 42/629 := mul_left_cancel₀ h0.ne' (by linarith)
  have x2 : cQ h 2 1 = 280/629 := mul_left_cancel₀ h0.ne' (by linarith)
  refine ⟨⟨x0, x1, x2⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> linarith

/-- The column in use is a best reply, at reduced times. -/
lemma col_best {σ : ℝ} (hσ : σ ∈ Ico 1 (1 + 629 * h)) (j : Fin 3) :
    ((fun i => cR h i σ) ᵥ* Bx) j ≤ ((fun i => cR h i σ) ᵥ* Bx) (co h σ) := by
  obtain ⟨⟨r0, r1, r2⟩, ⟨s0, s1, s2⟩, ⟨t0, t1, t2⟩, ⟨w0, w1, w2⟩⟩ := R_at h0
  rw [payB]
  rcases lt_or_ge σ (1 + 10 * h) with g1 | g1
  · have R := fun i => stepR h0 i 0 le_rfl hσ.1 hσ.2.le fun x hx => ro1 (hx.2.trans g1)
    have R0 := R 0; have R1 := R 1; have R2 := R 2; simp [r0, r1, r2] at R0 R1 R2
    rw [co1 (by linarith)]; simp only [R0, R1, R2]
    fin_cases j <;> simp <;> linarith [hσ.1]
  rcases lt_or_ge σ (1 + 282 * h) with g2 | g2
  · have R := fun i => stepR h0 i 1 (by linarith) g1 hσ.2.le
      fun x hx => ro2 hx.1 (hx.2.trans g2)
    have R0 := R 0; have R1 := R 1; have R2 := R 2; simp [s0, s1, s2] at R0 R1 R2
    rcases lt_or_ge σ (1 + 42 * h) with g3 | g3
    · rw [co1 g3]; simp only [R0, R1, R2]
      fin_cases j <;> simp <;> linarith
    · rw [co2 g3 (by linarith)]; simp only [R0, R1, R2]
      fin_cases j <;> simp <;> linarith
  rcases lt_or_ge σ (1 + 554 * h) with g3 | g3
  · have R := fun i => stepR h0 i 2 (by linarith) g2 hσ.2.le
      fun x hx => ro3 h0 hx.1 (hx.2.trans g3)
    have R0 := R 0; have R1 := R 1; have R2 := R 2; simp [t0, t1, t2] at R0 R1 R2
    rcases lt_or_ge σ (1 + 322 * h) with g4 | g4
    · rw [co2 (by linarith) g4]; simp only [R0, R1, R2]
      fin_cases j <;> simp <;> linarith
    · rw [co3 h0 g4]; simp only [R0, R1, R2]
      fin_cases j <;> simp <;> linarith
  · have R := fun i => stepR h0 i 0 (by linarith) g3 hσ.2.le fun x hx => ro4 h0 hx.1
    have R0 := R 0; have R1 := R 1; have R2 := R 2; simp [w0, w1, w2] at R0 R1 R2
    rw [co3 h0 (by linarith)]; simp only [R0, R1, R2]
    fin_cases j <;> simp <;> linarith [hσ.2]

/-- The row in use is a best reply, at reduced times. -/
lemma row_best {μ : ℝ} (hμ : μ * (1 + 629 * h) = 1) {σ : ℝ} (hσ : σ ∈ Ico 1 (1 + 629 * h))
    (i : Fin 3) :
    (Amu μ *ᵥ fun j => cQ h j σ) i ≤ (Amu μ *ᵥ fun j => cQ h j σ) (ro h σ) := by
  obtain ⟨⟨r0, r1, r2⟩, ⟨s0, s1, s2⟩, ⟨t0, t1, t2⟩⟩ := Q_at h0
  have b0 : 0 < 1 + 629 * h := by linarith
  have μ0 : 0 < μ := pos_of_mul_pos_left (by rw [hμ]; exact one_pos) b0.le
  have m0 := mul_pos μ0 h0
  have e : μ = 1 - 629 * (μ * h) := by linarith
  rw [payA]
  rcases lt_or_ge σ (1 + 42 * h) with g1 | g1
  · have Q := fun i => stepQ h0 i 1 le_rfl hσ.1 hσ.2.le fun x hx => co1 (hx.2.trans g1)
    have Q0 := Q 0; have Q1 := Q 1; have Q2 := Q 2; simp [r0, r1, r2] at Q0 Q1 Q2
    have k0 := mul_nonneg μ0.le (sub_nonneg.2 hσ.1)
    have k1 := mul_pos μ0 (sub_pos.2 g1)
    rcases lt_or_ge σ (1 + 10 * h) with g3 | g3
    · have k2 := mul_pos μ0 (sub_pos.2 g3)
      rw [ro1 g3]; simp only [Q0, Q1, Q2]
      fin_cases i <;> simp <;> nlinarith
    · have k2 := mul_nonneg μ0.le (sub_nonneg.2 g3)
      rw [ro2 g3 (by linarith)]; simp only [Q0, Q1, Q2]
      fin_cases i <;> simp <;> nlinarith
  rcases lt_or_ge σ (1 + 322 * h) with g2 | g2
  · have Q := fun i => stepQ h0 i 2 (by linarith) g1 hσ.2.le
      fun x hx => co2 hx.1 (hx.2.trans g2)
    have Q0 := Q 0; have Q1 := Q 1; have Q2 := Q 2; simp [s0, s1, s2] at Q0 Q1 Q2
    have k0 := mul_nonneg μ0.le (sub_nonneg.2 g1)
    have k1 := mul_pos μ0 (sub_pos.2 g2)
    rcases lt_or_ge σ (1 + 282 * h) with g3 | g3
    · have k2 := mul_pos μ0 (sub_pos.2 g3)
      rw [ro2 (by linarith) g3]; simp only [Q0, Q1, Q2]
      fin_cases i <;> simp <;> nlinarith
    · have k2 := mul_nonneg μ0.le (sub_nonneg.2 g3)
      rw [ro3 h0 g3 (by linarith)]; simp only [Q0, Q1, Q2]
      fin_cases i <;> simp <;> nlinarith
  · have Q := fun i => stepQ h0 i 0 (by linarith) g2 hσ.2.le fun x hx => co3 h0 hx.1
    have Q0 := Q 0; have Q1 := Q 1; have Q2 := Q 2; simp [t0, t1, t2] at Q0 Q1 Q2
    rcases lt_or_ge σ (1 + 554 * h) with g3 | g3
    · rw [ro3 h0 (by linarith) g3]; simp only [Q0, Q1, Q2]
      fin_cases i <;> simp <;> nlinarith
    · rw [ro4 h0 g3]; simp only [Q0, Q1, Q2]
      fin_cases i <;> simp <;> nlinarith [hσ.2]

/-- The column in use is a best reply at all times. -/
lemma col_best' {τ : ℝ} (hτ : 0 < τ) (j : Fin 3) : ((fun i => cR h i τ) ᵥ* Bx) j ≤
    ((fun i => cR h i τ) ᵥ* Bx) (co h (red (1 + 629 * h) τ)) := by
  have hb : 1 < 1 + 629 * h := by linarith
  have e : (fun i => cR h i τ) =
      (1 + 629 * h) ^ ⌊Real.logb (1 + 629 * h) τ⌋ • fun i => cR h i (red (1 + 629 * h) τ) := by
    ext i; conv_lhs => rw [red_zpow hb hτ]
    exact cumf_zpow hb _ _
  rw [e, Matrix.smul_vecMul]
  exact mul_le_mul_of_nonneg_left (col_best h0 (red_mem hb τ) j) (by positivity)

/-- The row in use is a best reply at all times. -/
lemma row_best' {μ : ℝ} (hμ : μ * (1 + 629 * h) = 1) {τ : ℝ} (hτ : 0 < τ) (i : Fin 3) :
    (Amu μ *ᵥ fun j => cQ h j τ) i ≤
      (Amu μ *ᵥ fun j => cQ h j τ) (ro h (red (1 + 629 * h) τ)) := by
  have hb : 1 < 1 + 629 * h := by linarith
  have e : (fun i => cQ h i τ) =
      (1 + 629 * h) ^ ⌊Real.logb (1 + 629 * h) τ⌋ • fun i => cQ h i (red (1 + 629 * h) τ) := by
    ext i; conv_lhs => rw [red_zpow hb hτ]
    exact cumf_zpow hb _ _
  rw [e, Matrix.mulVec_smul]
  exact mul_le_mul_of_nonneg_left (row_best h0 hμ (red_mem hb τ) i) (by positivity)
end Orbit

/-- The damped path with given start and given cumulative play. -/
noncomputable def path (b : ℝ) (a : ℝ → Fin 3) (z : Fin 3 → ℝ) (t : ℝ) (i : Fin 3) : ℝ :=
  Real.exp (-t) * (z i + cumf b (ind a i) (Real.exp t - 1))

/-- A property of almost every `τ > 0` holds at `τ = eᵗ - 1` for almost every `t > 0`. -/
lemma ae_exp {P : ℝ → Prop} (h : ∀ᵐ τ, P τ) : ∀ᵐ t, 0 < t → P (Real.exp t - 1) := by
  rw [ae_iff] at h ⊢
  have h3 := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (f := fun τ : ℝ => Real.log (τ + 1)) (s := {τ | ¬ P τ} ∩ Ioi 0)
    (fun τ hτ => ((differentiableAt_id.add_const 1).log
      (add_pos (mem_Ioi.1 hτ.2) one_pos).ne').differentiableWithinAt) (measure_mono_null inter_subset_left h)
  refine measure_mono_null (fun t ht => ?_) h3
  obtain ⟨h1, h2⟩ := Classical.not_imp.1 ht
  exact ⟨Real.exp t - 1, ⟨h2, sub_pos.2 (Real.one_lt_exp_iff.2 h1)⟩, by simp⟩

section Path
variable {b : ℝ} {a : ℝ → Fin 3} (ha : Measurable a) {z : Fin 3 → ℝ} (hz : IsMixed z)

lemma path_zero : path b a z 0 = z := by ext i; simp [path]

include ha in
lemma path_ac {T : ℝ} (hT : 0 ≤ T) (i : Fin 3) :
    AbsolutelyContinuousOnInterval (fun t => path b a z t i) 0 T := by
  have h1 : AbsolutelyContinuousOnInterval (fun t : ℝ => Real.exp (-t)) 0 T :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have h2 : AbsolutelyContinuousOnInterval (fun t : ℝ => Real.exp t - 1) 0 T :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have h3 := (cumf_lip (b := b) (ind_measurable ha i) (ind_01 a i)).comp_absolutelyContinuousOnInterval
    (fun t ht => by
      rw [uIcc_of_le hT] at ht
      exact mem_Ici.2 (by linarith [Real.one_le_exp ht.1])) h2
  have h4 : AbsolutelyContinuousOnInterval (fun _ : ℝ => z i) 0 T :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  exact h1.mul (h4.add h3)

include ha hz in
lemma path_mixed {t : ℝ} (ht : 0 ≤ t) : IsMixed (path b a z t) := by
  have e := Real.one_le_exp ht
  refine ⟨fun i => mul_nonneg (Real.exp_pos _).le (add_nonneg (hz.1 i) ?_), ?_⟩
  · have := (cumf_le (b := b) (ind_measurable ha i) (ind_01 a i) (show 0 ≤ Real.exp t - 1 by linarith)).1
    simpa using this
  · unfold path
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hz.2, cumf_sum ha, add_sub_cancel,
      ← Real.exp_add]
    simp

include ha in
/-- Almost everywhere the path moves toward the action in use. -/
lemma path_deriv : ∀ᵐ t, 0 < t →
    HasDerivAt (path b a z) ((fun i => ind a i (red b (Real.exp t - 1))) - path b a z t) t := by
  have h1 : ∀ᵐ τ, ∀ i, HasDerivAt (cumf b (ind a i)) (ind a i (red b τ)) τ := by
    rw [ae_all_iff]; intro i
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral
      (cumf_locInt (ind_measurable ha i) (ind_01 a i))]
      with τ hτ using hτ 0
  have h2 := ae_exp h1
  filter_upwards [h2] with t ht h0
  rw [hasDerivAt_pi]; intro i
  have d1 := (ht h0 i).comp t ((Real.hasDerivAt_exp t).sub_const 1)
  have d2 := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
  have d : HasDerivAt (fun t => path b a z t i) _ t := d2.mul (d1.const_add (z i))
  convert d using 1
  have : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  simp only [Pi.sub_apply, path, Function.comp]
  linear_combination (-(ind a i (red b (Real.exp t - 1)))) * this
end Path

/-- The solution that starts at the equilibrium and leaves it. -/
theorem orbit {h μ : ℝ} (h0 : 0 < h) (hμ : μ * (1 + 629 * h) = 1) (m0 : 0 < μ) (m1 : μ < 1) :
    IsBRSolution (Amu μ) Bx (path (1 + 629 * h) (ro h) pm) (path (1 + 629 * h) (co h) (qm μ)) := by
  refine ⟨fun T hT => path_ac (ro_measurable h) hT, fun T hT => path_ac (co_measurable h) hT,
    fun t => path_mixed (ro_measurable h) pm_mixed,
    fun t => path_mixed (co_measurable h) (qm_mixed m0 m1), ?_⟩
  filter_upwards [path_deriv (b := 1 + 629 * h) (ro_measurable h) (z := pm),
    path_deriv (b := 1 + 629 * h) (co_measurable h) (z := qm μ)] with t d1 d2 ht
  have hτ : 0 < Real.exp t - 1 := by linarith [Real.add_one_lt_exp ht.ne']
  have ep := Real.exp_pos (-t)
  refine ⟨⟨_, ⟨ind_mixed _ _, fun i hi j => ?_⟩, d1 ht⟩, ⟨_, ⟨ind_mixed _ _, fun i hi j => ?_⟩, d2 ht⟩⟩
  · have hi' : ro h (red (1 + 629 * h) (Real.exp t - 1)) = i := by
      by_contra hne; exact hi (by simp [ind, hne])
    have e : path (1 + 629 * h) (co h) (qm μ) t =
        Real.exp (-t) • (qm μ + fun j => cQ h j (Real.exp t - 1)) := by ext j; rfl
    rw [e, Matrix.mulVec_smul, Matrix.mulVec_add]
    refine mul_le_mul_of_nonneg_left (add_le_add (qm_tie m0 m1 _ _).le ?_) ep.le
    rw [← hi']; exact row_best' h0 hμ hτ j
  · have hi' : co h (red (1 + 629 * h) (Real.exp t - 1)) = i := by
      by_contra hne; exact hi (by simp [ind, hne])
    have e : path (1 + 629 * h) (ro h) pm t =
        Real.exp (-t) • (pm + fun j => cR h j (Real.exp t - 1)) := by ext j; rfl
    rw [e, Matrix.smul_vecMul, Matrix.add_vecMul]
    refine mul_le_mul_of_nonneg_left (add_le_add (pm_tie _ _).le ?_) ep.le
    rw [← hi']; exact col_best' h0 hτ j

/-- For `0 < μ < 1` the equilibrium is not stable. -/
theorem not_stable {μ : ℝ} (m0 : 0 < μ) (m1 : μ < 1) : ¬ IsStable (Amu μ) Bx pm (qm μ) := by
  intro H
  have i1 : 1 < μ⁻¹ := (one_lt_inv₀ m0).2 m1
  obtain ⟨h, h0, hh⟩ : ∃ h > 0, 1 + 629 * h = μ⁻¹ :=
    ⟨(μ⁻¹ - 1) / 629, by linarith [div_pos (sub_pos.2 i1) (by norm_num : (0:ℝ) < 629)], by ring⟩
  have hμ : μ * (1 + 629 * h) = 1 := by rw [hh, mul_inv_cancel₀ m0.ne']
  have D : 0 < 2646 + 2381 * μ - 624 * μ ^ 2 := by nlinarith
  have hq : 42 / 629 < qm μ 1 := by
    simp only [qm, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [div_lt_div_iff₀ (by norm_num) D]; nlinarith
  obtain ⟨δ, hδ, K⟩ := H ((qm μ 1 - 42 / 629) / 2) (by linarith)
  have := (K _ _ (orbit h0 hμ m0 m1) (by simpa [path_zero] using hδ) (by simpa [path_zero] using hδ)
    (Real.log 2) (Real.log_nonneg (by norm_num))).2
  have h2 := (dist_le_pi_dist _ _ (1 : Fin 3)).trans_lt this
  have h3 : path (1 + 629 * h) (co h) (qm μ) (Real.log 2) 1 = (qm μ 1 + 42 / 629) / 2 := by
    have : cumf (1 + 629 * h) (ind (co h) 1) 1 = 42 / 629 := (Q_at h0).1.2.1
    rw [path, Real.exp_neg, Real.exp_log two_pos, show (2:ℝ) - 1 = 1 by norm_num, this]; ring
  rw [h3, Real.dist_eq, abs_lt] at h2
  linarith [h2.1]

/-- As `μ → 1` the payoffs and the equilibrium tend to those of the explicit game. -/
lemma qm_tendsto (j) : Tendsto (fun μ => qm μ j) (𝓝 1) (𝓝 (![307/629, 42/629, 280/629] j)) := by
  have h : ContinuousAt (fun μ => qm μ j) 1 := by
    fin_cases j <;> simp only [qm, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  convert h.tendsto using 2
  fin_cases j <;> norm_num [qm]

lemma Amu_tendsto (i j) : Tendsto (fun μ => Amu μ i j) (𝓝 1)
    (𝓝 ((!![70, 35, 128; 0, 1400, 0; 0, 0, 210] : Matrix (Fin 3) (Fin 3) ℝ) i j)) := by
  have h : ContinuousAt (fun μ => Amu μ i j) 1 := by
    fin_cases i <;> fin_cases j <;> simp [Amu] <;> fun_prop
  convert h.tendsto using 2
  fin_cases i <;> fin_cases j <;> norm_num [Amu]

end HofbauerBR
