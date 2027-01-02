import Decomposition

/-! The numbered statements of the paper, for the model of Model.lean. The
only hypothesis taken from Goto and Koma is their bound (4.1), as
`OrderBound α₀` or, at one pair of parameters, `LongRangeOrder κ g`.
A positive element is written D* D, and K² = 81. -/
namespace NJL.Paper
open NJL.Model NJL.Choquet Filter Topology MeasureTheory
open scoped ComplexOrder
noncomputable section

/-- Inequality (4.1) of Goto and Koma in the range |κ|/g ≤ α₀. -/
def OrderBound (α₀ : ℝ) : Prop := ∀ g > 0, ∀ κ : ℝ, |κ| / g ≤ α₀ → LongRangeOrder κ g

/-- φ is a pure ground state in which both means exist and are positive. -/
def BreaksBoth (κ g : ℝ) (φ : CAR →L[ℂ] ℂ) : Prop :=
  IsGround κ g φ ∧ IsPure φ ∧ ∃ s p : ℝ, 0 < s ∧ 0 < p ∧
    Tendsto (fun n => φ (mean (S 1) n)) atTop (𝓝 (s : ℂ)) ∧
    Tendsto (fun n => φ (mean (P 2) n)) atTop (𝓝 (p : ℂ))

/-- μ is a Borel probability measure on states, carried by the pure ones, with barycentre η. -/
structure Decomposes (μ : Measure (StateSpace CAR)) (η : CAR →L[ℂ] ℂ) : Prop where
  prob : IsProbabilityMeasure μ
  pure : ∀ᵐ φ ∂μ, IsPure φ.fn
  barycentre : ∀ A, ∫ φ, φ.fn A ∂μ = η A

/-! ## Theorem 1 -/

/-- Theorem 1(a). -/
theorem main_a {α₀ : ℝ} (gk : OrderBound α₀) {g κ : ℝ} (hg : 0 < g) (hκ : |κ| / g ≤ α₀) :
    ∃ ψ, BreaksBoth κ g ψ := existence (gk g hg κ hκ)

/-- The set in Theorem 1(b) contains a Borel set of positive measure. -/
theorem borel_part {κ g : ℝ} (order : LongRangeOrder κ g) {η : CAR →L[ℂ] ℂ} (h : TrialLimit κ g η)
    {μ : Measure (StateSpace CAR)} (d : Decomposes μ η) :
    ∃ B, MeasurableSet B ∧ (∀ φ ∈ B, BreaksBoth κ g φ.fn) ∧ 0 < μ B := by
  classical
  have := d.prob
  let v : StateSpace CAR → Means ℝ := fun φ => if e : ∃ v, Settled φ.fn v then e.choose else ⟨0, 0, 0, 0⟩
  have settled : ∀ᵐ φ ∂μ, Settled φ.fn (v φ) := (components_settled h d.barycentre d.pure).mono
    fun φ e => by simp only [v, dite_eq_left e]; exact e.choose_spec
  have re {f : ℕ → ℂ} {z : ℝ} (hf : Tendsto f atTop (𝓝 (z:ℂ))) : Tendsto (fun n => (f n).re) atTop (𝓝 z) :=
    (Complex.continuous_re.tendsto _).comp hf
  have ma := (tests_limit d.barycentre (mean_norm fun x => (order_norm x).1) (G := fun φ => (v φ).a)
    (settled.mono fun φ s => re (s.1.lim φ.mem))).1.aestronglyMeasurable.aemeasurable
  have md := (tests_limit d.barycentre (mean_norm fun x => (order_norm x).2.2.2) (G := fun φ => (v φ).d)
    (settled.mono fun φ s => re (s.2.2.2.lim φ.mem))).1.aestronglyMeasurable.aemeasurable
  let E : Set (StateSpace CAR) := {φ | BreaksBoth κ g φ.fn}
  have null : NullMeasurableSet E μ := by
    refine ((nullMeasurableSet_lt (f := fun _ => (0:ℝ)) aemeasurable_const ma).inter
      (nullMeasurableSet_lt (f := fun _ => (0:ℝ)) aemeasurable_const md)).congr ?_
    filter_upwards [settled, components_ground h d.barycentre, d.pure] with φ s hg hp
    refine propext ⟨fun k => ⟨hg, hp, _, _, k.1, k.2, s.1.lim φ.mem, s.2.2.2.lim φ.mem⟩, ?_⟩
    rintro ⟨-, -, x, y, hx, hy, lx, ly⟩
    have ea := Complex.ofReal_injective (tendsto_nhds_unique (s.1.lim φ.mem) lx)
    have ed := Complex.ofReal_injective (tendsto_nhds_unique (s.2.2.2.lim φ.mem) ly)
    exact ⟨show 0 < (v φ).a from ea ▸ hx, show 0 < (v φ).d from ed ▸ hy⟩
  obtain ⟨B, sub, meas, eq⟩ := null.exists_measurable_subset_ae_eq
  refine ⟨B, meas, fun φ hφ => sub hφ, ?_⟩
  rw [measure_congr eq]
  exact pos_iff_ne_zero.mpr (frequently_ae_iff.mp (every_decomposition order h d.barycentre d.pure))

/-- Theorem 1(b). -/
theorem main_b {α₀ : ℝ} (gk : OrderBound α₀) {g κ : ℝ} (hg : 0 < g) (hκ : |κ| / g ≤ α₀)
    {η : CAR →L[ℂ] ℂ} (h : TrialLimit κ g η) :
    IsGround κ g η ∧ ¬ IsPure η ∧ ∀ μ, Decomposes μ η →
      ∃ B, MeasurableSet B ∧ (∀ φ ∈ B, BreaksBoth κ g φ.fn) ∧ 0 < μ B :=
  ⟨trial_ground h, trial_mixed (gk g hg κ hκ) h, fun _ => borel_part (gk g hg κ hκ) h⟩

/-- Trial limits exist, and each has a decomposition into pure states. -/
theorem not_vacuous (κ g : ℝ) :
    (∃ η, TrialLimit κ g η) ∧ ∀ η, TrialLimit κ g η → ∃ μ, Decomposes μ η := by
  refine ⟨trialLimit_exists κ g, fun η h => ?_⟩
  obtain ⟨μ, p, avg, pure⟩ := pure_decomposition (point h.state)
  exact ⟨μ, p, pure, avg⟩

/-! ## Section 2 -/

/-- Finite products of chiral and flavour rotations. The flips iτ₃, iτ₁ and iτ₂
are half turns and their product. -/
inductive Product : (CAR ≃⋆ₐ[ℂ] CAR) → Prop
  | one : Product (StarAlgEquiv.refl ℂ CAR)
  | chiral (t : ℝ) {σ} : Product σ → Product ((rot Model.axial axial_star t).trans σ)
  | flavour (t : ℝ) {σ} : Product σ → Product ((rot (spin 3) (spin_star 3) t).trans σ)
  | flip (t : ℝ) {σ} : Product σ → Product ((rot (spin 1) (spin_star 1) t).trans σ)

theorem Product.fixes {κ g : ℝ} {η ρ : CAR →L[ℂ] ℂ} (h : JointLimit κ g η ρ) {σ : CAR ≃⋆ₐ[ℂ] CAR}
    (p : Product σ) : ∀ X, ρ (σ X) = ρ X := by
  have c := conserved κ g
  induction p with
  | one => exact fun _ => rfl
  | chiral t _ ih => exact fun X => (ih _).trans (h.rotated _ c.1 t X)
  | flavour t _ ih => exact fun X => (ih _).trans (h.rotated _ c.2.1 t X)
  | flip t _ ih => exact fun X => (ih _).trans (h.rotated _ c.2.2 t X)

/-- Lemma 2. -/
theorem domination {κ g : ℝ} {η ρ : CAR →L[ℂ] ℂ} (h : JointLimit κ g η ρ) {σ : CAR ≃⋆ₐ[ℂ] CAR}
    (p : Product σ) (D : CAR) : (η (σ (star D * D))).re ≤ 81 * (ρ (star D * D)).re := by
  have d := h.dominated (σ D)
  rwa [← map_star, ← map_mul, p.fixes h] at d

/-- The states that pass all tests of negative frequency for the evolution b. -/
def Tested (b : Ground.Motion CAR) : Set (CAR →L[ℂ] ℂ) :=
  {φ | φ ∈ States ∧ ∀ f, Ground.Negative f → ∀ A, φ (star (Ground.smear b f A) * Ground.smear b f A) = 0}

/-- Lemma 8. The torus evolutions converge to a strongly continuous group of automorphisms. -/
theorem evolution (κ g : ℝ) : ∃ β : ℝ → CAR ≃⋆ₐ[ℂ] CAR,
    (∀ t X, Tendsto (fun L => Dynamics.evolve ((system κ g).H L) t X) atTop (𝓝 (β t X))) ∧
    (∀ s t X, β (s + t) X = β s (β t X)) ∧ ∀ X, Continuous fun t => β t X := dynamics κ g

/-- Lemmas 9 and 3. For the infinite-volume evolution, tested states are ground
states. They form a convex, weak-* closed face of the state space, which
contains the limits of the torus states and of the trial states. -/
theorem face (κ g : ℝ) : ∃ b : Ground.Motion CAR,
    (∀ t X, Tendsto (fun L => Dynamics.evolve ((system κ g).H L) t X) atTop (𝓝 (b.act t X))) ∧
    (∀ φ ∈ Tested b, IsGround κ g φ) ∧
    IsClosed {φ : StateSpace CAR | φ.fn ∈ Tested b} ∧ Convex ℝ (Tested b) ∧
    IsExtreme ℝ States (Tested b) ∧
    ∀ η ρ, JointLimit κ g η ρ → ρ ∈ Tested b ∧ η ∈ Tested b := by
  obtain ⟨b, bn, act, lim, pass⟩ := passage κ g
  have passes {φ : CAR →L[ℂ] ℂ} (h : φ ∈ Tested b) : Ground.Passes b (Frequency.real φ) := fun f hf A =>
    congrArg Complex.re (h.2 f hf A)
  have back {φ : CAR →L[ℂ] ℂ} (h : φ ∈ States) (p : Ground.Passes b (Frequency.real φ)) : φ ∈ Tested b :=
    ⟨h, fun f hf A => by
      have r : (φ (star (Ground.smear b f A) * Ground.smear b f A)).re = 0 := p f hf A
      rw [(state_value h _).2, r, Complex.ofReal_zero]⟩
  refine ⟨b, fun t X => (lim X t).congr fun L => act L t X, fun φ h => pass φ h.1 (passes h), ?_, ?_, ?_, ?_⟩
  · have e : {φ : StateSpace CAR | φ.fn ∈ Tested b} = ⋂ f : {f : ℝ → ℂ // Ground.Negative f}, ⋂ A : CAR,
        {φ | φ.fn (star (Ground.smear b f.1 A) * Ground.smear b f.1 A) = 0} := by
      ext φ
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall]
      exact ⟨fun h => h.2, fun h => ⟨φ.mem, h⟩⟩
    rw [e]
    exact isClosed_iInter fun f => isClosed_iInter fun A => isClosed_eq
      ((WeakDual.eval_continuous _).comp continuous_subtype_val) continuous_const
  · intro φ hφ ψ hψ s t hs ht st
    refine ⟨⟨?_, fun A => ?_⟩, fun f hf A => ?_⟩
    · change s • φ 1 + t • ψ 1 = 1
      rw [hφ.1.1, hψ.1.1, ← add_smul, st, one_smul]
    · change 0 ≤ s • φ _ + t • ψ _
      exact add_nonneg (smul_nonneg hs (hφ.1.2 A)) (smul_nonneg ht (hψ.1.2 A))
    · change s • φ _ + t • ψ _ = 0
      rw [hφ.2 f hf A, hψ.2 f hf A, smul_zero, smul_zero, add_zero]
  · refine ⟨fun φ h => h.1, fun φ hφ ψ hψ χ hχ => ?_⟩
    rintro ⟨s, t, hs, ht, -, rfl⟩
    refine ⟨hφ, fun f hf A => ?_⟩
    have z : s • φ (star (Ground.smear b f A) * Ground.smear b f A) +
        t • ψ (star (Ground.smear b f A) * Ground.smear b f A) = 0 := hχ.2 f hf A
    have p := (state_value hφ (Ground.smear b f A)).1
    have q := (state_value hψ (Ground.smear b f A)).1
    have zr := congrArg Complex.re z
    rw [Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul, Complex.zero_re] at zr
    have r : (φ (star (Ground.smear b f A) * Ground.smear b f A)).re = 0 := by
      have := mul_nonneg ht.le q
      nlinarith [mul_nonneg hs.le p]
    rw [(state_value hφ _).2, r, Complex.ofReal_zero]
  · intro η ρ h
    have hρ : Ground.Passes b (Frequency.real ρ) := by
      obtain ⟨k, hk, _, l2⟩ := h
      refine Ground.passes_of_bottom fields_dense
        (ρn := fun n => Frequency.real (torusState κ g (k n)))
        (bn := fun n => bn (k n)) (fun n => real_norm (torusState_mem κ g (k n)))
        (fun X _ => (Complex.continuous_re.tendsto _).comp (l2 X))
        (fun A _ t => (lim A t).comp hk.tendsto_atTop) fun A hA => ?_
      exact hk.tendsto_atTop.eventually (vacuum_bottom_local κ g act hA)
    refine ⟨back h.ground_state hρ, back h.trial.state fun f hf A => ?_⟩
    have d := h.dominated (Ground.smear b f A)
    have z : (ρ (star (Ground.smear b f A) * Ground.smear b f A)).re = 0 := hρ f hf A
    rw [z, mul_zero] at d
    exact le_antisymm d (state_value h.trial.state _).1

/-! ## Section 3 -/

/-- Proposition 4. Almost every component is a ground state in which the four
means exist, and the first mean integrates to p = η(S₁(0)) > 0. -/
theorem component_means {κ g : ℝ} (order : LongRangeOrder κ g) {η : CAR →L[ℂ] ℂ} (h : TrialLimit κ g η)
    {μ : Measure (StateSpace CAR)} (d : Decomposes μ η) : ∃ v : StateSpace CAR → Means ℝ,
      (∀ᵐ φ ∂μ, IsGround κ g φ.fn ∧
        Tendsto (fun n => φ.fn (mean (S 1) n)) atTop (𝓝 ((v φ).a : ℂ)) ∧
        Tendsto (fun n => φ.fn (mean (S 2) n)) atTop (𝓝 ((v φ).b : ℂ)) ∧
        Tendsto (fun n => φ.fn (mean (P 1) n)) atTop (𝓝 ((v φ).c : ℂ)) ∧
        Tendsto (fun n => φ.fn (mean (P 2) n)) atTop (𝓝 ((v φ).d : ℂ))) ∧
      Integrable (fun φ => (v φ).a) μ ∧ ∫ φ, (v φ).a ∂μ = (η (S 1 0)).re ∧ 0 < (η (S 1 0)).re := by
  classical
  have := d.prob
  let v : StateSpace CAR → Means ℝ := fun φ => if e : ∃ v, Settled φ.fn v then e.choose else ⟨0, 0, 0, 0⟩
  have settled : ∀ᵐ φ ∂μ, Settled φ.fn (v φ) := (components_settled h d.barycentre d.pure).mono
    fun φ e => by simp only [v, dite_eq_left e]; exact e.choose_spec
  obtain ⟨i, e, p⟩ := first_mean order h d.barycentre (a := fun φ => (v φ).a)
    (settled.mono fun φ s => s.1.lim φ.mem)
  refine ⟨v, ?_, i, e, e ▸ p⟩
  filter_upwards [settled, components_ground h d.barycentre] with φ s hg
  exact ⟨hg, s.1.lim φ.mem, s.2.1.lim φ.mem, s.2.2.1.lim φ.mem, s.2.2.2.lim φ.mem⟩

/-- The four means exist in φ, with the values v. -/
def HasMeans (φ : CAR →L[ℂ] ℂ) (v : Means ℝ) : Prop :=
  Tendsto (fun n => φ (mean (S 1) n)) atTop (𝓝 (v.a : ℂ)) ∧
  Tendsto (fun n => φ (mean (S 2) n)) atTop (𝓝 (v.b : ℂ)) ∧
  Tendsto (fun n => φ (mean (P 1) n)) atTop (𝓝 (v.c : ℂ)) ∧
  Tendsto (fun n => φ (mean (P 2) n)) atTop (𝓝 (v.d : ℂ))

theorem HasMeans.word {φ : CAR →L[ℂ] ℂ} {v : Means ℝ} (h : HasMeans φ v) (w : List Move) :
    HasMeans (pull (wordAuto w) φ) (wordAct w v) := by
  induction w with
  | nil => exact h
  | cons s w ih =>
    exact move_rule s
      (R := fun F u => Tendsto (fun n => pull (wordAuto w) φ (mean F n)) atTop (𝓝 (u : ℂ)))
      (R' := fun F u => Tendsto (fun n => pull s.auto (pull (wordAuto w) φ) (mean F n)) atTop (𝓝 (u : ℂ)))
      (fun e hu hv hw => lim_comb e hu hv hw) ih

/-- Lemma 5. A finite product of the chiral rotation by π/8, the flavour rotations
by ±π/4 and the half turn iτ₁ makes the first and last means positive. -/
theorem orbit {φ : CAR →L[ℂ] ℂ} {v : Means ℝ} (h : HasMeans φ v) (ha : 0 < v.a) :
    ∃ w : List Move, ∃ u : Means ℝ, HasMeans (pull (wordAuto w) φ) u ∧ 0 < u.a ∧ 0 < u.d := by
  have sym : Symmetries (fun u => ∃ w, wordAct w v = u) (√2 / 2) := by
    refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨w, rfl⟩; exact ⟨.ax :: w, rfl⟩
    · rintro _ ⟨w, rfl⟩; exact ⟨.pl :: w, rfl⟩
    · rintro _ ⟨w, rfl⟩; exact ⟨.mi :: w, rfl⟩
    · rintro _ ⟨w, rfl⟩; exact ⟨.tr :: w, rfl⟩
  obtain ⟨_, ⟨w, rfl⟩, pa, pd⟩ := NJL.orbit sym v ⟨[], rfl⟩ ha
  exact ⟨w, _, h.word w, pa, pd⟩

/-! ## Section 4 -/

/-- Lemma 6, with K⁴ = 81². -/
theorem three_rotations {κ g : ℝ} {η : CAR →L[ℂ] ℂ} (h : TrialLimit κ g η) {σ : CAR ≃⋆ₐ[ℂ] CAR}
    (p : Product σ) (t : ℝ) (D : CAR) :
    4 * (1 - Real.cos t) ^ 2 * (η (σ (star D * D))).re ≤ (2 + 4 * Real.cos t ^ 2) * 81 ^ 2 *
      ((η (star D * D)).re + (η (flavour t (star D * D))).re + (η (flavour (-t) (star D * D))).re) := by
  obtain ⟨ρ, j⟩ := h.joint
  exact j.comparison t (p.fixes j) D

/-- Lemma 7. In almost every component the means converge strongly to scalars.
With Ω the GNS vector of φ, φ(A* (M − m)* (M − m) A) is ‖(M − m) A Ω‖². -/
theorem scalar_means {κ g : ℝ} {η : CAR →L[ℂ] ℂ} (h : TrialLimit κ g η) {μ : Measure (StateSpace CAR)}
    (d : Decomposes μ η) : ∀ᵐ φ ∂μ, ∃ v, HasMeans φ.fn v ∧
      ∀ F : Site → CAR, ∀ m : ℝ, (F, m) ∈ [(S 1, v.a), (S 2, v.b), (P 1, v.c), (P 2, v.d)] → ∀ A,
        Tendsto (fun n => (φ.fn (star ((mean F n - (m:ℂ) • 1) * A) * ((mean F n - (m:ℂ) • 1) * A))).re)
          atTop (𝓝 0) := by
  have := d.prob
  filter_upwards [components_settled h d.barycentre d.pure] with φ ⟨v, s⟩
  refine ⟨v, ⟨s.1.lim φ.mem, s.2.1.lim φ.mem, s.2.2.1.lim φ.mem, s.2.2.2.lim φ.mem⟩, fun F m hF A => ?_⟩
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hF
  rcases hF with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact SharpMean.strong φ.mem (B := γ₀) (T := τ 1) (fun x => (order_norm x).1) s.1 A
  · exact SharpMean.strong φ.mem (B := γ₀) (T := τ 2) (fun x => (order_norm x).2.1) s.2.1 A
  · exact SharpMean.strong φ.mem (B := Complex.I • (γ₀ * γ₅)) (T := τ 1)
      (fun x => (order_norm x).2.2.1) s.2.2.1 A
  · exact SharpMean.strong φ.mem (B := Complex.I • (γ₀ * γ₅)) (T := τ 2)
      (fun x => (order_norm x).2.2.2) s.2.2.2 A

/-! ## Appendix -/

/-- Lemma 10. For a shift-invariant probability measure on [−M,M]^(ℤ³) the averages
over cubes converge almost everywhere. -/
theorem ergodic {M : ℝ} {ν : Measure (Site → Set.Icc (-M) M)} [IsProbabilityMeasure ν]
    (inv : ∀ k : Site, MeasurePreserving (fun z x => z (x + k)) ν ν) :
    ∀ᵐ z ∂ν, ∃ l : ℝ, Tendsto (fun n : ℕ => ((cube n).card : ℝ)⁻¹ * ∑ x ∈ cube n, (z x : ℝ))
      atTop (𝓝 l) := by
  have h := Ergodic.cube_ergodic (μ := ν) (a := fun k z x => z (x + k)) (f := fun z => (z 0 : ℝ)) (M := M)
    (fun z => by simp) (fun j k z => by funext x; simp only [add_assoc]) inv
    (measurable_subtype_coe.comp (measurable_pi_apply 0)) fun z => abs_le.mpr (z 0).2
  refine h.mono fun z ⟨l, hl⟩ => ⟨l, hl.congr fun n => ?_⟩
  have c : ((cube n).card : ℝ) = (2 * (n:ℝ) + 1) ^ 3 := by
    rw [cube, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Nat.cast_pow, Ergodic.times_card]
  rw [c]
  simp only [Ergodic.cubeMean, zero_add]
  rfl

#print axioms main_a
#print axioms main_b
#print axioms domination
#print axioms face
#print axioms component_means
#print axioms orbit
#print axioms three_rotations
#print axioms scalar_means
#print axioms evolution
#print axioms ergodic
end
end NJL.Paper
