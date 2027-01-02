import Tests

/-! Every decomposition of a trial limit into pure states charges pure ground
states with both means positive, and no trial limit is pure. -/
namespace NJL.Model
open Filter Topology Choquet MeasureTheory
open scoped ComplexOrder
noncomputable section

/-! ## Means under the symmetries -/

theorem size_pull (T : CAR ≃⋆ₐ[ℂ] CAR) (φ : CAR →L[ℂ] ℂ) (A : CAR) : size (pull T φ) A = size φ (T A) := by
  rw [size, pull_apply, map_mul, map_star]; rfl

theorem SharpMean.comb {T : CAR ≃⋆ₐ[ℂ] CAR} {φ : CAR →L[ℂ] ℂ} (hφ : φ ∈ States) {F E D : Site → CAR}
    {p q u v w : ℝ} (h : ∀ x, T (F x) = (p : ℂ) • E x + (q : ℂ) • D x) (hu : SharpMean φ E u)
    (hv : SharpMean φ D v) (hw : w = p * u + q * v) : SharpMean (pull T φ) F w := by
  have t := (hu.const_mul (2 * p ^ 2)).add (hv.const_mul (2 * q ^ 2))
  rw [mul_zero, mul_zero, add_zero] at t
  refine squeeze_zero (fun n => size_nonneg (pull_state T hφ) _) (fun n => ?_) t
  have e : T (mean F n - (w:ℂ) • 1) = (p:ℂ) • (mean E n - (u:ℂ) • 1) + (q:ℂ) • (mean D n - (v:ℂ) • 1) := by
    rw [map_sub, mean_comb h, map_smul, map_one, hw]
    push_cast
    module
  have s1 := size_smul φ (p:ℂ) (mean E n - (u:ℂ) • 1)
  have s2 := size_smul φ (q:ℂ) (mean D n - (v:ℂ) • 1)
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs] at s1 s2
  rw [size_pull, e]
  linarith [size_add hφ ((p:ℂ) • (mean E n - (u:ℂ) • 1)) ((q:ℂ) • (mean D n - (v:ℂ) • 1))]

/-- The action of the flavour rotation on the four means. -/
def flavourAct (t : ℝ) (v : Means ℝ) : Means ℝ :=
  ⟨Real.cos t * v.a - Real.sin t * v.b, Real.cos t * v.b + Real.sin t * v.a,
    Real.cos t * v.c - Real.sin t * v.d, Real.cos t * v.d + Real.sin t * v.c⟩

theorem Settled.flavour {φ : CAR →L[ℂ] ℂ} (hφ : φ ∈ States) {v : Means ℝ} (h : Settled φ v) (t : ℝ) :
    Settled (pull (flavour t) φ) (flavourAct t v) := by
  obtain ⟨ha, hb, hc, hd⟩ := h
  have r (D : Dirac) (x : Site) := three_S x t D
  exact ⟨ha.comb hφ (fun x => (r γ₀ x).1) hb (by simp only [flavourAct]; ring),
    hb.comb hφ (fun x => (r γ₀ x).2) ha (by simp only [flavourAct]),
    hc.comb hφ (fun x => (r _ x).1) hd (by simp only [flavourAct]; ring),
    hd.comb hφ (fun x => (r _ x).2) hc (by simp only [flavourAct])⟩

/-- The four symmetries used in `orbit`. -/
inductive Move
  | ax | pl | mi | tr

def Move.code : Move → ℕ
  | .ax => 0
  | .pl => 1
  | .mi => 2
  | .tr => 3

instance : Countable Move :=
  ⟨Move.code, fun a b h => by cases a <;> cases b <;> first | rfl | exact absurd h (by decide)⟩

def Move.auto : Move → CAR ≃⋆ₐ[ℂ] CAR
  | .ax => rot axial axial_star (-(Real.pi / 8))
  | .pl => rot (spin 3) (spin_star 3) (-(Real.pi / 4))
  | .mi => rot (spin 3) (spin_star 3) (Real.pi / 4)
  | .tr => rot (spin 1) (spin_star 1) Real.pi

def Move.act : Move → Means ℝ → Means ℝ
  | .ax => NJL.axial (√2 / 2)
  | .pl => NJL.plus (√2 / 2)
  | .mi => NJL.minus (√2 / 2)
  | .tr => NJL.turn

/-- The action of a move on the four values, for any property R of fields and
values that passes through linear combinations. -/
theorem move_rule (s : Move) {R R' : (Site → CAR) → ℝ → Prop}
    (comb : ∀ {F E D : Site → CAR} {p q u v w : ℝ},
      (∀ x, s.auto (F x) = (p : ℂ) • E x + (q : ℂ) • D x) → R E u → R D v → w = p * u + q * v → R' F w)
    {v : Means ℝ} (h : R (S 1) v.a ∧ R (S 2) v.b ∧ R (P 1) v.c ∧ R (P 2) v.d) :
    R' (S 1) (s.act v).a ∧ R' (S 2) (s.act v).b ∧ R' (P 1) (s.act v).c ∧ R' (P 2) (s.act v).d := by
  obtain ⟨ha, hb, hc, hd⟩ := h
  cases s with
  | ax =>
    have e : 2 * -(Real.pi / 8) = -(Real.pi / 4) := by ring
    have hS (j : Fin 4) (x : Site) : rot axial axial_star (-(Real.pi/8)) (S j x) =
        ((√2/2 : ℝ) : ℂ) • S j x + ((√2/2 : ℝ) : ℂ) • P j x := by
      rw [(axial_rotates j x _).1, e, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
        Real.sin_pi_div_four, Complex.ofReal_neg, neg_smul, sub_neg_eq_add]
    have hP (j : Fin 4) (x : Site) : rot axial axial_star (-(Real.pi/8)) (P j x) =
        ((√2/2 : ℝ) : ℂ) • P j x + ((-(√2/2) : ℝ) : ℂ) • S j x := by
      rw [(axial_rotates j x _).2, e, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
        Real.sin_pi_div_four]
    exact ⟨comb (hS 1) ha hc (by simp only [Move.act, NJL.axial]; ring),
      comb (hS 2) hb hd (by simp only [Move.act, NJL.axial]; ring),
      comb (hP 1) hc ha (by simp only [Move.act, NJL.axial]; ring),
      comb (hP 2) hd hb (by simp only [Move.act, NJL.axial]; ring)⟩
  | pl =>
    have r (D : Dirac) (x : Site) := three_S x (-(Real.pi/4)) D
    simp only [Real.cos_neg, Real.sin_neg, neg_neg, Real.cos_pi_div_four, Real.sin_pi_div_four] at r
    exact ⟨comb (fun x => (r γ₀ x).1) ha hb (by simp only [Move.act, NJL.plus]; ring),
      comb (fun x => (r γ₀ x).2) hb ha (by simp only [Move.act, NJL.plus]; ring),
      comb (fun x => (r _ x).1) hc hd (by simp only [Move.act, NJL.plus]; ring),
      comb (fun x => (r _ x).2) hd hc (by simp only [Move.act, NJL.plus]; ring)⟩
  | mi =>
    have r (D : Dirac) (x : Site) := three_S x (Real.pi/4) D
    simp only [Real.cos_pi_div_four, Real.sin_pi_div_four] at r
    exact ⟨comb (fun x => (r γ₀ x).1) ha hb (by simp only [Move.act, NJL.minus]; ring),
      comb (fun x => (r γ₀ x).2) hb ha (by simp only [Move.act, NJL.minus]; ring),
      comb (fun x => (r _ x).1) hc hd (by simp only [Move.act, NJL.minus]; ring),
      comb (fun x => (r _ x).2) hd hc (by simp only [Move.act, NJL.minus]; ring)⟩
  | tr =>
    exact ⟨comb (fun x => (half_turn x γ₀).1) ha ha (by simp only [Move.act, NJL.turn]; ring),
      comb (fun x => (half_turn x γ₀).2) hb hb (by simp only [Move.act, NJL.turn]; ring),
      comb (fun x => (half_turn x _).1) hc hc (by simp only [Move.act, NJL.turn]; ring),
      comb (fun x => (half_turn x _).2) hd hd (by simp only [Move.act, NJL.turn]; ring)⟩

theorem Settled.move {φ : CAR →L[ℂ] ℂ} (hφ : φ ∈ States) {v : Means ℝ} (h : Settled φ v) (s : Move) :
    Settled (pull s.auto φ) (s.act v) :=
  move_rule s (R := SharpMean φ) (R' := SharpMean (pull s.auto φ))
    (fun e hu hv hw => SharpMean.comb hφ e hu hv hw) h

/-- Finite products of the four symmetries. -/
def wordAuto : List Move → CAR ≃⋆ₐ[ℂ] CAR
  | [] => StarAlgEquiv.refl ℂ CAR
  | s :: w => s.auto.trans (wordAuto w)

def wordAct : List Move → Means ℝ → Means ℝ
  | [] => id
  | s :: w => fun v => s.act (wordAct w v)

theorem Settled.word {φ : CAR →L[ℂ] ℂ} (hφ : φ ∈ States) {v : Means ℝ} (h : Settled φ v)
    (w : List Move) : Settled (pull (wordAuto w) φ) (wordAct w v) := by
  induction w with
  | nil => exact h
  | cons s w ih => exact ih.move (pull_state _ hφ) s

theorem JointLimit.move {κ g : ℝ} {η ρ : CAR →L[ℂ] ℂ} (h : JointLimit κ g η ρ) (s : Move) (X : CAR) :
    ρ (s.auto X) = ρ X := by
  have c := conserved κ g
  cases s with
  | ax => exact h.rotated _ c.1 _ X
  | pl => exact h.rotated _ c.2.1 _ X
  | mi => exact h.rotated _ c.2.1 _ X
  | tr => exact h.rotated _ c.2.2 _ X

theorem JointLimit.word {κ g : ℝ} {η ρ : CAR →L[ℂ] ℂ} (h : JointLimit κ g η ρ) (w : List Move) :
    ∀ X, ρ (wordAuto w X) = ρ X := by
  induction w with
  | nil => exact fun _ => rfl
  | cons s w ih => exact fun X => (ih (s.auto X)).trans (h.move s X)

/-! ## Sharp means in almost every component -/

theorem component_sharp {κ g : ℝ} {η : CAR →L[ℂ] ℂ} (h : TrialLimit κ g η)
    {μ : Measure (StateSpace CAR)} [IsFiniteMeasure μ] (avg : ∀ a, ∫ φ, φ.fn a ∂μ = η a)
    (pure : ∀ᵐ φ ∂μ, IsPure φ.fn) (D : Dirac) (U : Flavour)
    (sa : ∀ x, star (bilinear D U x x) = bilinear D U x x) (bd : ∀ x, ‖bilinear D U x x‖ ≤ 4) :
    ∀ᵐ φ ∂μ, ∃ m, SharpMean φ.fn (fun x => bilinear D U x x) m := by
  have c1 := (component_means h avg D U sa).1
  obtain ⟨T, t1, t2, t3⟩ := shifts
  have c2 := Averages.field_square (F := fun x => bilinear D U x x) (η := point h.state) sa
    (site_commute D U) (T := fun k => StarAlgHom.ofClass (T k)) t2 t3 (shift_bilinear t1 D U)
    (fun k a => h.invariant t1 t2 t3 k a) avg
  filter_upwards [pure, c1, c2] with φ hp ⟨m, lim⟩ sq
  refine ⟨m, sharp hp (mean_star sa) (mean_norm bd) (mean_central D U bd) ?_ lim⟩
  simpa only [mean_match] using sq

/-- Lemma 7: in almost every component all four means are sharp. -/
theorem components_settled {κ g : ℝ} {η : CAR →L[ℂ] ℂ} (h : TrialLimit κ g η)
    {μ : Measure (StateSpace CAR)} [IsFiniteMeasure μ] (avg : ∀ a, ∫ φ, φ.fn a ∂μ = η a)
    (pure : ∀ᵐ φ ∂μ, IsPure φ.fn) : ∀ᵐ φ ∂μ, ∃ v, Settled φ.fn v := by
  filter_upwards [component_sharp h avg pure γ₀ (τ 1) (S_star 1) fun x => (order_norm x).1,
    component_sharp h avg pure γ₀ (τ 2) (S_star 2) fun x => (order_norm x).2.1,
    component_sharp h avg pure (Complex.I • (γ₀ * γ₅)) (τ 1) (P_star 1) fun x => (order_norm x).2.2.1,
    component_sharp h avg pure (Complex.I • (γ₀ * γ₅)) (τ 2) (P_star 2) fun x => (order_norm x).2.2.2]
    with φ ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩
  exact ⟨⟨a, b, c, d⟩, ha, hb, hc, hd⟩

theorem sharp_bound {φ : CAR →L[ℂ] ℂ} (hφ : φ ∈ States) {F : Site → CAR} (sa : ∀ x, star (F x) = F x)
    (bd : ∀ x, ‖F x‖ ≤ 4) {m : ℝ} (h : SharpMean φ F m) : |m| ≤ 4 := by
  have l := (h.lim hφ).norm
  rw [Complex.norm_real, Real.norm_eq_abs] at l
  exact le_of_tendsto' l fun n => (state_adjoint hφ (mean_star sa n)).trans (mean_norm bd n)

/-! ## Integrating the tests -/

theorem tests_limit {η : CAR →L[ℂ] ℂ} {μ : Measure (StateSpace CAR)} [IsFiniteMeasure μ]
    (avg : ∀ a, ∫ φ, φ.fn a ∂μ = η a) {A : ℕ → CAR} {C : ℝ} (bd : ∀ n, ‖A n‖ ≤ C)
    {G : StateSpace CAR → ℝ}
    (lim : ∀ᵐ φ ∂μ, Tendsto (fun n => (φ.fn (A n)).re) atTop (𝓝 (G φ))) :
    Integrable G μ ∧ Tendsto (fun n => (η (A n)).re) atTop (𝓝 (∫ φ, G φ ∂μ)) := by
  have cont (a : CAR) : Continuous fun φ : StateSpace CAR => φ.fn a :=
    (WeakDual.eval_continuous a).comp continuous_subtype_val
  have cr (a : CAR) : Continuous fun φ : StateSpace CAR => (φ.fn a).re := Complex.continuous_re.comp (cont a)
  have b (n : ℕ) : ∀ᵐ φ : StateSpace CAR ∂μ, ‖(φ.fn (A n)).re‖ ≤ 2 * C := ae_of_all _ fun φ =>
    (state_norm φ.mem _).trans (mul_le_mul_of_nonneg_left (bd n) (by norm_num))
  have m (n : ℕ) : AEStronglyMeasurable (fun φ : StateSpace CAR => (φ.fn (A n)).re) μ :=
    (cr (A n)).measurable.aestronglyMeasurable
  have i : Integrable (fun _ : StateSpace CAR => 2 * C) μ := integrable_const _
  refine ⟨⟨aestronglyMeasurable_of_tendsto_ae _ m lim,
    hasFiniteIntegral_of_dominated_convergence i.hasFiniteIntegral b lim⟩, ?_⟩
  refine (tendsto_integral_of_dominated_convergence _ m i b lim).congr fun n => ?_
  have int : Integrable (fun φ : StateSpace CAR => φ.fn (A n)) μ :=
    (cont _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← avg]
  exact integral_re int

theorem moved_norm (σ : CAR ≃⋆ₐ[ℂ] CAR) {f : ℝ → ℝ} (hf : TestFunction f) (n : ℕ) :
    ‖σ (star (probe f n) * probe f n)‖ ≤ 256 := by
  rw [StarAlgEquiv.norm_map, CStarRing.norm_star_mul_self]
  calc _ ≤ (16:ℝ) * 16 := mul_le_mul (probe_norm hf n) (probe_norm hf n) (norm_nonneg _) (by norm_num)
    _ = 256 := by norm_num

/-- If the test vanishes in three rotations of almost every component, it
vanishes in every image of almost every component. -/
theorem vanish {κ g : ℝ} {η ρ : CAR →L[ℂ] ℂ} (h : JointLimit κ g η ρ) {μ : Measure (StateSpace CAR)}
    [IsFiniteMeasure μ] (avg : ∀ a, ∫ φ, φ.fn a ∂μ = η a) {v : StateSpace CAR → Means ℝ}
    (settled : ∀ᵐ φ ∂μ, Settled φ.fn (v φ)) {f : ℝ → ℝ} (hf : TestFunction f) {t : ℝ}
    (ht : Real.cos t < 1) (zero : ∀ᵐ φ ∂μ, f (v φ).d * f (v φ).a = 0 ∧
      f (flavourAct t (v φ)).d * f (flavourAct t (v φ)).a = 0 ∧
      f (flavourAct (-t) (v φ)).d * f (flavourAct (-t) (v φ)).a = 0) (w : List Move) :
    ∀ᵐ φ ∂μ, f (wordAct w (v φ)).d * f (wordAct w (v φ)).a = 0 := by
  have lim (σ : CAR ≃⋆ₐ[ℂ] CAR) (a : Means ℝ → Means ℝ)
      (s : ∀ φ ∈ States, ∀ u, Settled φ u → Settled (pull σ φ) (a u)) :=
    tests_limit avg (moved_norm σ hf) (G := fun φ => (f (a (v φ)).d * f (a (v φ)).a) ^ 2)
      (settled.mono fun φ hφ => probe_limit (pull_state σ φ.mem) (s φ.fn φ.mem _ hφ) hf)
  have none {a : Means ℝ → Means ℝ} (z : ∀ᵐ φ ∂μ, f (a (v φ)).d * f (a (v φ)).a = 0) :
      ∫ φ, (f (a (v φ)).d * f (a (v φ)).a) ^ 2 ∂μ = 0 :=
    integral_eq_zero_of_ae (z.mono fun φ hφ => by simp only [hφ]; simp)
  have l0 := (lim (StarAlgEquiv.refl ℂ CAR) id fun _ _ _ hu => hu).2
  have l1 := (lim (flavour t) (flavourAct t) fun _ hφ _ hu => hu.flavour hφ t).2
  have l2 := (lim (flavour (-t)) (flavourAct (-t)) fun _ hφ _ hu => hu.flavour hφ (-t)).2
  rw [none (a := id) (zero.mono fun _ z => z.1)] at l0
  rw [none (zero.mono fun _ z => z.2.1)] at l1
  rw [none (zero.mono fun _ z => z.2.2)] at l2
  obtain ⟨int, lw⟩ := lim (wordAuto w) (wordAct w) fun _ hφ _ hu => hu.word hφ w
  have le := le_of_tendsto_of_tendsto' (lw.const_mul (4 * (1 - Real.cos t) ^ 2))
    (((l0.add l1).add l2).const_mul ((2 + 4 * Real.cos t ^ 2) * 81 ^ 2))
    fun n => h.comparison t (h.word w) (probe f n)
  rw [add_zero, add_zero, mul_zero] at le
  have c : 0 < 4 * (1 - Real.cos t) ^ 2 := by have := sub_pos.mpr ht; positivity
  have z : ∫ φ, (f (wordAct w (v φ)).d * f (wordAct w (v φ)).a) ^ 2 ∂μ = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right le c) (integral_nonneg fun _ => sq_nonneg _)
  exact ((integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) int).mp z).mono fun φ hφ =>
    pow_eq_zero_iff two_ne_zero |>.mp hφ

/-! ## Part (b) -/

/-- x ↦ max(x − r, 0). -/
def ramp (r x : ℝ) : ℝ := max (x - r) 0

theorem ramp_test {r : ℝ} (hr : 0 ≤ r) : TestFunction (ramp r) := by
  refine ⟨(continuous_id.sub continuous_const).max continuous_const, fun x y => ?_, fun x => ?_⟩
  · refine sq_le_sq.mpr ((abs_max_sub_max_le_abs _ _ _).trans_eq ?_)
    congr 1; ring
  · rw [ramp, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [le_abs_self x]) (abs_nonneg x)

theorem ramp_zero {r x : ℝ} (h : x ≤ r) : ramp r x = 0 := max_eq_right (by linarith)

theorem ramp_pos {r x : ℝ} (h : r < x) : 0 < ramp r x := lt_max_of_lt_left (by linarith)

/-- A small angle for the threshold r. -/
theorem small_angle {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ t, 0 ≤ Real.sin t ∧ 4 * Real.sin t ≤ r ∧ 0 ≤ Real.cos t ∧ Real.cos t < 1 := by
  have p := Real.two_le_pi
  refine ⟨r / 4, Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith), ?_,
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith), ?_⟩
  · linarith [Real.sin_le (show 0 ≤ r / 4 by linarith)]
  · have := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (x := 0) (y := r / 4) le_rfl (by linarith)
      (by linarith)
    rwa [Real.cos_zero] at this

theorem ramp_flavour {r t : ℝ} (hs : 0 ≤ Real.sin t) (hr : 4 * Real.sin t ≤ r) (hc : 0 ≤ Real.cos t)
    {v : Means ℝ} (hb : |v.b| ≤ 4) (hc' : |v.c| ≤ 4) (h : v.a ≤ 0 ∨ v.d ≤ 0) :
    ramp r v.d * ramp r v.a = 0 ∧
      ramp r (flavourAct t v).d * ramp r (flavourAct t v).a = 0 ∧
      ramp r (flavourAct (-t) v).d * ramp r (flavourAct (-t) v).a = 0 := by
  have r0 : 0 ≤ r := by linarith
  obtain ⟨b1, b2⟩ := abs_le.mp hb
  obtain ⟨c1, c2⟩ := abs_le.mp hc'
  rcases h with h | h
  · have k := mul_nonpos_of_nonneg_of_nonpos hc h
    refine ⟨by rw [ramp_zero (h.trans r0), mul_zero], ?_, ?_⟩ <;>
    · rw [mul_eq_zero]
      right
      refine ramp_zero ?_
      simp only [flavourAct, Real.cos_neg, Real.sin_neg]
      nlinarith
  · have k := mul_nonpos_of_nonneg_of_nonpos hc h
    refine ⟨by rw [ramp_zero (h.trans r0), zero_mul], ?_, ?_⟩ <;>
    · rw [mul_eq_zero]
      left
      refine ramp_zero ?_
      simp only [flavourAct, Real.cos_neg, Real.sin_neg]
      nlinarith

/-- Theorem 1(b), decompositions. Let η be a trial limit and μ a probability
measure carried by pure states with barycentre η. Then the pure ground states
with both means positive are not μ-negligible. -/
theorem every_decomposition {κ g : ℝ} (order : LongRangeOrder κ g) {η : CAR →L[ℂ] ℂ}
    (h : TrialLimit κ g η) {μ : Measure (StateSpace CAR)} [IsFiniteMeasure μ]
    (avg : ∀ a, ∫ φ, φ.fn a ∂μ = η a) (pure : ∀ᵐ φ ∂μ, IsPure φ.fn) :
    ∃ᵐ φ ∂μ, IsGround κ g φ.fn ∧ IsPure φ.fn ∧ ∃ s p : ℝ, 0 < s ∧ 0 < p ∧
      Tendsto (fun n => φ.fn (mean (S 1) n)) atTop (𝓝 (s : ℂ)) ∧
      Tendsto (fun n => φ.fn (mean (P 2) n)) atTop (𝓝 (p : ℂ)) := by
  classical
  intro bad
  obtain ⟨ρ, j⟩ := h.joint
  let v : StateSpace CAR → Means ℝ := fun φ => if e : ∃ v, Settled φ.fn v then e.choose else ⟨0, 0, 0, 0⟩
  have settled : ∀ᵐ φ ∂μ, Settled φ.fn (v φ) := (components_settled h avg pure).mono fun φ e => by
    simp only [v, dite_eq_left e]; exact e.choose_spec
  have sign : ∀ᵐ φ ∂μ, (v φ).a ≤ 0 ∨ (v φ).d ≤ 0 := by
    filter_upwards [bad, settled, components_ground h avg, pure] with φ b s hg hp
    by_contra k
    push Not at k
    exact b ⟨hg, hp, _, _, k.1, k.2, s.1.lim φ.mem, s.2.2.2.lim φ.mem⟩
  have all : ∀ᵐ φ ∂μ, ∀ w : List Move, ∀ k : ℕ,
      ramp (1 / ((k:ℝ) + 1)) (wordAct w (v φ)).d * ramp (1 / ((k:ℝ) + 1)) (wordAct w (v φ)).a = 0 := by
    refine ae_all_iff.mpr fun w => ae_all_iff.mpr fun k => ?_
    have r0 : 0 < 1 / ((k:ℝ) + 1) := by positivity
    have r1 : 1 / ((k:ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    obtain ⟨t, t1, t2, t3, t4⟩ := small_angle r0 r1
    refine vanish j avg settled (ramp_test r0.le) t4 ?_ w
    filter_upwards [settled, sign] with φ s z
    exact ramp_flavour t1 t2 t3 (sharp_bound φ.mem (S_star 2) (fun x => (order_norm x).2.1) s.2.1)
      (sharp_bound φ.mem (P_star 1) (fun x => (order_norm x).2.2.1) s.2.2.1) z
  refine components_realized order h avg pure ?_
  filter_upwards [settled, all] with φ s z
  rintro ⟨u, ua, -, -, l1, -⟩
  have va : 0 < (v φ).a := by
    rwa [show (v φ).a = u.a from Complex.ofReal_injective (tendsto_nhds_unique (s.1.lim φ.mem) l1)]
  have sym : Symmetries (fun u => ∃ w, wordAct w (v φ) = u) (√2 / 2) := by
    refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨w, rfl⟩; exact ⟨.ax :: w, rfl⟩
    · rintro _ ⟨w, rfl⟩; exact ⟨.pl :: w, rfl⟩
    · rintro _ ⟨w, rfl⟩; exact ⟨.mi :: w, rfl⟩
    · rintro _ ⟨w, rfl⟩; exact ⟨.tr :: w, rfl⟩
  obtain ⟨_, ⟨w, rfl⟩, pa, pd⟩ := orbit sym (v φ) ⟨[], rfl⟩ va
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min pa pd)
  exact (mul_pos (ramp_pos (hk.trans_le (min_le_right _ _))) (ramp_pos (hk.trans_le (min_le_left _ _)))).ne'
    (z w k)

/-- Theorem 1(b), first statement: each trial limit is a ground state. -/
theorem trial_ground {κ g : ℝ} {η : CAR →L[ℂ] ℂ} (h : TrialLimit κ g η) : IsGround κ g η := by
  obtain ⟨b, pass, all⟩ := ground_tests κ g
  obtain ⟨ρ, j⟩ := h.joint
  exact pass η h.state (all η ρ j).2

/-- The means of a trial limit over cubes do not depend on the cube. -/
theorem trial_mean {κ g : ℝ} {η : CAR →L[ℂ] ℂ} (h : TrialLimit κ g η) (n : ℕ) :
    η (mean (S 1) n) = η (S 1 0) := by
  obtain ⟨T, t1, t2, t3⟩ := shifts
  have e (x : Site) : η (S 1 x) = η (S 1 0) := by
    have m : T x (S 1 0) = S 1 x := by
      have := shift_bilinear t1 γ₀ (τ 1) x 0
      rwa [add_zero] at this
    rw [← m]
    exact h.invariant t1 t2 t3 x _
  have c : ((cube n).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Finset.card_ne_zero_of_mem (mem_cube.mpr fun i => by simp : (0 : Site) ∈ cube n))
  rw [mean, map_smul, map_sum]
  simp only [e]
  rw [Finset.sum_const, nsmul_eq_mul, smul_eq_mul, inv_mul_cancel_left₀ c]

/-- Proposition 4, last part: the first mean integrates to p = η(S₁(0)), which is positive. -/
theorem first_mean {κ g : ℝ} (order : LongRangeOrder κ g) {η : CAR →L[ℂ] ℂ} (h : TrialLimit κ g η)
    {μ : Measure (StateSpace CAR)} [IsFiniteMeasure μ] (avg : ∀ a, ∫ φ, φ.fn a ∂μ = η a)
    {a : StateSpace CAR → ℝ}
    (lim : ∀ᵐ φ ∂μ, Tendsto (fun n => φ.fn (mean (S 1) n)) atTop (𝓝 (a φ : ℂ))) :
    Integrable a μ ∧ ∫ φ, a φ ∂μ = (η (S 1 0)).re ∧ 0 < ∫ φ, a φ ∂μ := by
  obtain ⟨i, t⟩ := tests_limit avg (mean_norm fun x => (order_norm x).1) (G := a)
    (lim.mono fun φ hφ => (Complex.continuous_re.tendsto _).comp hφ)
  simp only [trial_mean h] at t
  have e := tendsto_nhds_unique t tendsto_const_nhds
  obtain ⟨c, hc, ord⟩ := order
  exact ⟨i, e, e ▸ lt_of_lt_of_le (by positivity) (h.positive hc ord)⟩

/-- x ↦ max(−x, 0). -/
def negative (x : ℝ) : ℝ := max (-x) 0

theorem negative_test : TestFunction negative := by
  refine ⟨continuous_neg.max continuous_const, fun x y => ?_, fun x => ?_⟩
  · refine sq_le_sq.mpr ((abs_max_sub_max_le_abs _ _ _).trans_eq ?_)
    rw [← abs_neg]; congr 1; ring
  · rw [negative, abs_of_nonneg (le_max_right _ _)]
    exact max_le (neg_le_abs x) (abs_nonneg x)

/-- Theorem 1(b), second statement: no trial limit is pure. -/
theorem trial_mixed {κ g : ℝ} (order : LongRangeOrder κ g) {η : CAR →L[ℂ] ℂ} (h : TrialLimit κ g η) :
    ¬ IsPure η := by
  intro pure
  obtain ⟨ρ, j⟩ := h.joint
  let μ : Measure (StateSpace CAR) := Measure.dirac (point h.state)
  have avg (a : CAR) : ∫ φ, φ.fn a ∂μ = η a := integral_dirac _ _
  have at_eta {p : StateSpace CAR → Prop} (hp : ∀ᵐ φ ∂μ, p φ) : p (point h.state) := by
    rw [ae_dirac_eq] at hp; exact hp
  have hp : ∀ᵐ φ ∂μ, IsPure φ.fn := by rw [ae_dirac_eq]; exact pure
  obtain ⟨v, s⟩ := at_eta (components_settled h avg hp)
  change Settled η v at s
  have va : 0 < v.a := by
    have l := s.1.lim h.state
    simp only [trial_mean h] at l
    have e := tendsto_nhds_unique l tendsto_const_nhds
    obtain ⟨c, hc, ord⟩ := order
    have p := lt_of_lt_of_le (show 0 < 2 * c / 81 by positivity) (h.positive hc ord)
    rwa [← e, Complex.ofReal_re] at p
  have a4 := (abs_le.mp (sharp_bound h.state (S_star 1) (fun x => (order_norm x).1) s.1)).2
  obtain ⟨b1, b2⟩ := abs_le.mp (sharp_bound h.state (S_star 2) (fun x => (order_norm x).2.1) s.2.1)
  obtain ⟨t, t1, t2, t3⟩ : ∃ t, 0 ≤ Real.sin t ∧ 4 * Real.sin t < Real.cos t * v.a ∧ Real.cos t < 1 := by
    have p := Real.two_le_pi
    have c := Real.one_sub_sq_div_two_le_cos (x := v.a / 8)
    refine ⟨v.a / 8, Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith), ?_, ?_⟩
    · have q := Real.sin_le (show 0 ≤ v.a / 8 by linarith)
      have c' : 7 / 8 ≤ Real.cos (v.a / 8) := by nlinarith
      nlinarith
    · have := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (x := 0) (y := v.a / 8) le_rfl (by linarith)
        (by linarith)
      rwa [Real.cos_zero] at this
  let Z : ℕ → CAR := fun n => cfc negative (mean (S 1) n)
  have lim {φ : CAR →L[ℂ] ℂ} (hφ : φ ∈ States) {u : Means ℝ} (hu : Settled φ u) :
      Tendsto (fun n => size φ (Z n)) atTop (𝓝 (negative u.a ^ 2)) :=
    size_near (fun _ => hφ) (squeeze_zero (fun n => size_nonneg hφ _)
      (fun n => test_size hφ (mean_star (S_star 1) n) negative_test u.a) hu.1)
  have l0 := lim h.state s
  have l1 := lim (pull_state (flavour t) h.state) (s.flavour h.state t)
  have l2 := lim (pull_state (flavour (-t)) h.state) (s.flavour h.state (-t))
  have l3 := lim (pull_state (flavour Real.pi) h.state) (s.flavour h.state Real.pi)
  have z {x : ℝ} (hx : 0 ≤ x) : negative x ^ 2 = 0 := by
    rw [negative, max_eq_right (by linarith)]; norm_num
  rw [z va.le] at l0
  rw [z (by simp only [flavourAct]; nlinarith)] at l1
  rw [z (by simp only [flavourAct, Real.cos_neg, Real.sin_neg]; nlinarith)] at l2
  have e3 : negative (flavourAct Real.pi v).a ^ 2 = v.a ^ 2 := by
    simp only [flavourAct, Real.cos_pi, Real.sin_pi, negative]
    rw [max_eq_left (by linarith)]; ring
  rw [e3] at l3
  have le := le_of_tendsto_of_tendsto' (l3.const_mul (4 * (1 - Real.cos t) ^ 2))
    (((l0.add l1).add l2).const_mul ((2 + 4 * Real.cos t ^ 2) * 81 ^ 2))
    fun n => j.comparison t (j.rotated (spin_star 3) (conserved κ g).2.1 Real.pi) (Z n)
  rw [add_zero, add_zero, mul_zero] at le
  have c : 0 < 4 * (1 - Real.cos t) ^ 2 := by have := sub_pos.mpr t3; positivity
  exact absurd le (not_le.mpr (by positivity))

#print axioms first_mean
#print axioms trial_mixed
#print axioms every_decomposition
#print axioms trial_ground
end
end NJL.Model
