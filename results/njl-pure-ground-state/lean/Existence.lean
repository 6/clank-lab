import Domination
import Passage
import States
import PureStates

/-! Infinite-volume limits of the trial states, and the existence of a pure
ground state with both means positive. -/
namespace NJL.Choquet
open TopologicalSpace
variable {E : Type} [CStarAlgebra E] [SeparableSpace E]

instance : MetrizableSpace (StateSpace E) := WeakDual.metrizable_of_isCompact ℂ E _ states_compact

instance : SecondCountableTopology (StateSpace E) := by
  let _ := metrizableSpaceMetric (StateSpace E)
  infer_instance

end NJL.Choquet

namespace NJL.Model
open Filter Topology Choquet Dynamics MeasureTheory
open scoped ComplexOrder
noncomputable section

/-! ## Separability and subsequences -/

theorem adjoin_separable {A : Type} [CStarAlgebra A] {s : Set A} (hs : s.Countable) :
    TopologicalSpace.IsSeparable (StarAlgebra.adjoin ℂ s : Set A) := by
  have c : (s ∪ star s).Countable := hs.union (hs.preimage star_injective)
  have m : ((Submonoid.closure (s ∪ star s) : Submonoid A) : Set A).Countable := by
    have : Countable ↥(s ∪ star s) := c.to_subtype
    have : Countable (FreeMonoid ↥(s ∪ star s)) := inferInstanceAs (Countable (List _))
    rw [Submonoid.closure_eq_mrange]
    exact Set.countable_range _
  have e : (StarAlgebra.adjoin ℂ s : Set A) =
      (Submodule.span ℂ ((Submonoid.closure (s ∪ star s) : Submonoid A) : Set A) : Set A) := by
    rw [← Algebra.adjoin_eq_span]
    rfl
  rw [e]
  exact m.isSeparable.span

instance : TopologicalSpace.SeparableSpace CAR := by
  rw [← TopologicalSpace.isSeparable_univ_iff, ← fields_dense.closure_eq]
  exact (adjoin_separable (Set.countable_range field)).closure

/-- States as points of the compact state space. -/
def point {φ : CAR →L[ℂ] ℂ} (h : φ ∈ States) : StateSpace CAR := ⟨StrongDual.toWeakDual φ, h⟩

theorem point_fn {φ : CAR →L[ℂ] ℂ} (h : φ ∈ States) : (point h).fn = φ := rfl

theorem subsequence {φ : ℕ → CAR →L[ℂ] ℂ} (h : ∀ n, φ n ∈ States) :
    ∃ ψ ∈ States, ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ A, Tendsto (fun n => φ (k n) A) atTop (𝓝 (ψ A)) := by
  obtain ⟨ψ, k, hk, lim⟩ := CompactSpace.tendsto_subseq fun n => point (h n)
  exact ⟨ψ.fn, ψ.mem, k, hk, fun A =>
    (((WeakDual.eval_continuous A).comp continuous_subtype_val).tendsto ψ).comp lim⟩

/-- States that converge pointwise converge along moving observables. -/
theorem moving {φ : ℕ → CAR →L[ℂ] ℂ} (h : ∀ n, φ n ∈ States) {ψ : CAR →L[ℂ] ℂ}
    (lim : ∀ A, Tendsto (fun n => φ n A) atTop (𝓝 (ψ A))) {X : ℕ → CAR} {Y : CAR}
    (hX : Tendsto X atTop (𝓝 Y)) : Tendsto (fun n => φ n (X n)) atTop (𝓝 (ψ Y)) := by
  have d : Tendsto (fun n => φ n (X n) - φ n Y) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_)
      (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hX).const_mul 2)
    rw [← map_sub]
    exact state_bound (h n) _
  simpa using d.add (lim Y)

theorem real_norm {E : Type} [CStarAlgebra E] {φ : E →L[ℂ] ℂ} (h : φ ∈ stateSet E) : ‖Frequency.real φ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => ?_
  have half (B : E) (n : ℝ) (hn : ‖B‖ = n) : (φ B).re ≤ n := by
    have p := (state_value h ((n:ℂ) • 1 - B)).1
    have q := state_sandwich h hn.le 1
    have s := Frequency.state_star h B
    rw [mul_one, star_one, mul_one, h.1, Complex.one_re, mul_one] at q
    have e : star ((n:ℂ) • (1:E) - B) * ((n:ℂ) • 1 - B) =
        ((n * n : ℝ) : ℂ) • 1 - (n:ℂ) • B - (n:ℂ) • star B + star B * B := by
      rw [star_sub, star_smul, star_one, RCLike.star_def, Complex.conj_ofReal]
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub]
      push_cast
      rw [mul_smul]
      abel
    rw [e, map_add, map_sub, map_sub, map_smul, map_smul, map_smul, s, h.1] at p
    simp only [Complex.add_re, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul, Complex.one_re,
      RCLike.star_def, Complex.conj_re] at p
    rcases (norm_nonneg B).eq_or_lt with z | z
    · rw [← hn, norm_eq_zero.mp z.symm, map_zero, norm_zero, Complex.zero_re]
    · rw [hn] at z
      nlinarith
  rw [one_mul]
  change |(φ A).re| ≤ _
  refine abs_le.mpr ⟨?_, half A _ rfl⟩
  have := half (-A) _ (norm_neg A)
  rw [map_neg, Complex.neg_re] at this
  linarith

/-- Comparison on squares passes from a dense set to the whole algebra. -/
theorem dense_dominated {E : Type} [CStarAlgebra E] {η ρ : E →L[ℂ] ℂ} {K : ℝ} {S : Set E}
    (hS : Dense S) (h : ∀ D ∈ S, (η (star D * D)).re ≤ K * (ρ (star D * D)).re) (D : E) :
    (η (star D * D)).re ≤ K * (ρ (star D * D)).re := by
  have q (φ : E →L[ℂ] ℂ) : Continuous fun D : E => (φ (star D * D)).re :=
    Complex.continuous_re.comp (φ.continuous.comp (continuous_star.mul continuous_id))
  exact hS.induction (P := fun D => (η (star D * D)).re ≤ K * (ρ (star D * D)).re) h
    (isClosed_le (q η) (continuous_const.mul (q ρ))) D

/-! ## The limits -/

/-- η is a limit of the trial states along a subsequence. -/
def TrialLimit (κ g : ℝ) (η : CAR →L[ℂ] ℂ) : Prop :=
  ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ A, Tendsto (fun n => trialState κ g (k n) A) atTop (𝓝 (η A))

/-- η and ρ are limits of the trial states and the torus ground states along
the same subsequence. -/
def JointLimit (κ g : ℝ) (η ρ : CAR →L[ℂ] ℂ) : Prop :=
  ∃ k : ℕ → ℕ, StrictMono k ∧ (∀ A, Tendsto (fun n => trialState κ g (k n) A) atTop (𝓝 (η A))) ∧
    ∀ A, Tendsto (fun n => torusState κ g (k n) A) atTop (𝓝 (ρ A))

theorem trialLimit_exists (κ g : ℝ) : ∃ η, TrialLimit κ g η := by
  obtain ⟨η, _, k, hk, lim⟩ := subsequence (trial_mem κ g)
  exact ⟨η, k, hk, lim⟩

theorem TrialLimit.joint {κ g : ℝ} {η : CAR →L[ℂ] ℂ} (h : TrialLimit κ g η) :
    ∃ ρ, JointLimit κ g η ρ := by
  obtain ⟨k, hk, lim⟩ := h
  obtain ⟨ρ, _, m, hm, lim'⟩ := subsequence fun n => torusState_mem κ g (k n)
  exact ⟨ρ, k ∘ m, hk.comp hm, fun A => (lim A).comp hm.tendsto_atTop, lim'⟩

theorem limit_state {φ : ℕ → CAR →L[ℂ] ℂ} (h : ∀ n, φ n ∈ States) {ψ : CAR →L[ℂ] ℂ}
    (lim : ∀ A, Tendsto (fun n => φ n A) atTop (𝓝 (ψ A))) : ψ ∈ States :=
  ⟨tendsto_nhds_unique (lim 1) (tendsto_const_nhds.congr fun n => (h n).1.symm),
    fun A => ge_of_tendsto' (lim _) fun n => (h n).2 A⟩

theorem TrialLimit.state {κ g : ℝ} {η : CAR →L[ℂ] ℂ} (h : TrialLimit κ g η) : η ∈ States := by
  obtain ⟨k, _, lim⟩ := h
  exact limit_state (fun n => trial_mem κ g (k n)) lim

namespace JointLimit
variable {κ g : ℝ} {η ρ : CAR →L[ℂ] ℂ} (h : JointLimit κ g η ρ)
include h

theorem trial : TrialLimit κ g η := by
  obtain ⟨k, hk, l, _⟩ := h
  exact ⟨k, hk, l⟩

theorem ground_state : ρ ∈ States := by
  obtain ⟨k, _, _, lim⟩ := h
  exact limit_state (fun n => torusState_mem κ g (k n)) lim

/-- η ≤ 81 ρ on positive elements. -/
theorem dominated (D : CAR) : (η (star D * D)).re ≤ 81 * (ρ (star D * D)).re := by
  refine dense_dominated local_dense ?_ D
  rintro D ⟨s, hD⟩
  obtain ⟨k, hk, l1, l2⟩ := h
  have c := ((multiplier_central hD).comp hk.tendsto_atTop).const_mul (36 * ‖D‖)
  have r := (((Complex.continuous_re.tendsto _).comp (l2 (star D * D))).const_mul 81).add c
  rw [mul_zero, add_zero] at r
  exact le_of_tendsto_of_tendsto' ((Complex.continuous_re.tendsto _).comp (l1 (star D * D))) r
    fun n => trial_dominated κ g (k n) D

end JointLimit

/-- The order bound gives a positive scalar expectation at the origin. -/
theorem TrialLimit.positive {κ g c : ℝ} {η : CAR →L[ℂ] ℂ} (h : TrialLimit κ g η) (hc : 0 < c)
    (order : ∀ᶠ L in atTop, ∃ w : ℝ, c < w ∧
      Tendsto (fun β => gibbs κ g L β (torusMean (S 1) L * torusMean (S 1) L)) atTop (𝓝 (w : ℂ))) :
    2 * c / 81 ≤ (η (S 1 0)).re := by
  obtain ⟨k, hk, lim⟩ := h
  refine ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (lim (S 1 0))) ?_
  refine hk.tendsto_atTop.eventually (p := fun L => 2 * c / 81 ≤ (trialState κ g L (S 1 0)).re) ?_
  filter_upwards [order, eventually_ge_atTop 1] with L ⟨w, hw, hl⟩ hL
  refine trial_lower hc hw ?_ (mem_torus.mpr fun i => ?_)
  · rw [torusState_apply]
    exact tendsto_nhds_unique (gibbs_vacuum κ g L _) hl
  · simp only [Pi.zero_apply]; omega

/-- The limits are invariant under the shifts of ℤ³. -/
theorem TrialLimit.invariant {κ g : ℝ} {η : CAR →L[ℂ] ℂ} (h : TrialLimit κ g η)
    {T : Site → CAR ≃⋆ₐ[ℂ] CAR} (field_shift : ∀ k x d f, T k (field ⟨x, d, f⟩) = field ⟨k + x, d, f⟩)
    (zero : ∀ X, T 0 X = X) (add : ∀ k l X, T (k + l) X = T k (T l X)) (k : Site) (X : CAR) :
    η (T k X) = η X := by
  have unit (r : Fin 3) (X : CAR) : η (T (Pi.single r 1) X) = η X := by
    obtain ⟨k, hk, lim⟩ := h
    choose σ hσ sym using fun L => shift_symmetry κ g L r
    obtain ⟨U, hU, lU⟩ := step_shift r σ hσ
    have e : T (Pi.single r 1) X = U X := auto_ext (fun m => by
      rw [field_shift _ m.x m.d m.f, hU m.x m.d m.f]
      congr 2
      funext i
      rcases eq_or_ne i r with rfl | ne
      · simp [next, add_comm]
      · simp [next, ne]) X
    rw [e]
    refine tendsto_nhds_unique (moving (fun n => trial_mem κ g (k n)) lim
      ((lU X).comp hk.tendsto_atTop)) ((lim X).congr fun n => ?_)
    exact (trial_invariant (sym (k n)) (shift_multiplier (hσ (k n))) X).symm
  let G : AddSubgroup Site :=
    { carrier := {k | ∀ X, η (T k X) = η X}
      add_mem' := fun {k l} hk hl X => by rw [add, hk, hl]
      zero_mem' := fun X => by rw [zero]
      neg_mem' := fun {k} hk X => by rw [← hk (T (-k) X), ← add, add_neg_cancel, zero] }
  have e : k = ∑ r, k r • Pi.single r (1:ℤ) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  have m : k ∈ G := by
    rw [e]
    exact G.sum_mem fun r _ => G.zsmul_mem (unit r) _
  exact m X

/-! ## Ground states -/

/-- The test characterizing the ground states used here, for the time evolution of the model. -/
theorem ground_tests (κ g : ℝ) : ∃ b : Ground.Motion CAR,
    (∀ φ ∈ States, Ground.Passes b (Frequency.real φ) → IsGround κ g φ) ∧
    ∀ η ρ, JointLimit κ g η ρ →
      Ground.Passes b (Frequency.real ρ) ∧ Ground.Passes b (Frequency.real η) := by
  obtain ⟨b, bn, act, lim, pass⟩ := passage κ g
  refine ⟨b, pass, fun η ρ h => ?_⟩
  have hρ : Ground.Passes b (Frequency.real ρ) := by
    obtain ⟨k, hk, _, l2⟩ := h
    refine Ground.passes_of_bottom fields_dense (ρn := fun n => Frequency.real (torusState κ g (k n)))
      (bn := fun n => bn (k n)) (fun n => real_norm (torusState_mem κ g (k n)))
      (fun X _ => (Complex.continuous_re.tendsto _).comp (l2 X))
      (fun A _ t => (lim A t).comp hk.tendsto_atTop) fun A hA => ?_
    exact hk.tendsto_atTop.eventually (vacuum_bottom_local κ g act hA)
  refine ⟨hρ, fun f hf A => ?_⟩
  have d := h.dominated (Ground.smear b f A)
  have z : (ρ (star (Ground.smear b f A) * Ground.smear b f A)).re = 0 := hρ f hf A
  rw [z, mul_zero] at d
  exact le_antisymm d (state_value h.trial.state _).1

/-- Almost every component of a trial limit is a ground state. -/
theorem components_ground {κ g : ℝ} {η : CAR →L[ℂ] ℂ} (h : TrialLimit κ g η)
    {μ : Measure (StateSpace CAR)} [IsFiniteMeasure μ] (avg : ∀ a, ∫ φ, φ.fn a ∂μ = η a) :
    ∀ᵐ φ ∂μ, IsGround κ g φ.fn := by
  obtain ⟨b, pass, all⟩ := ground_tests κ g
  obtain ⟨ρ, j⟩ := h.joint
  have hη := (all η ρ j).2
  let test (i : {f : ℝ → ℂ // Ground.Negative f} × CAR) : CAR :=
    star (Ground.smear b i.1.1 i.2) * Ground.smear b i.1.1 i.2
  have cont (a : CAR) : Continuous fun φ : StateSpace CAR => φ.fn a :=
    (WeakDual.eval_continuous a).comp continuous_subtype_val
  have zero := Ground.all_zero (μ := μ) (F := fun i φ => (φ.fn (test i)).re)
    (fun i => Complex.continuous_re.comp (cont _)) (fun i φ => (state_value φ.mem _).1) fun i => by
      have int : Integrable (fun φ : StateSpace CAR => φ.fn (test i)) μ :=
        (cont _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have e := integral_re int
      rw [avg] at e
      exact e.trans (hη i.1.1 i.1.2 i.2)
  exact zero.mono fun φ hφ => pass φ.fn φ.mem fun f hf A => hφ (⟨f, hf⟩, A)

/-! ## Means of the components -/

/-- The four order fields are self-adjoint commuting fields moved by the shifts. -/
theorem component_means {κ g : ℝ} {η : CAR →L[ℂ] ℂ} (h : TrialLimit κ g η)
    {μ : Measure (StateSpace CAR)} [IsFiniteMeasure μ] (avg : ∀ a, ∫ φ, φ.fn a ∂μ = η a)
    (D : Dirac) (U : Flavour) (sa : ∀ x, star (bilinear D U x x) = bilinear D U x x) :
    (∀ᵐ φ ∂μ, ∃ l : ℝ, Tendsto (fun n => φ.fn (mean (fun x => bilinear D U x x) n)) atTop (𝓝 (l:ℂ))) ∧
    (0 < (η (bilinear D U 0 0)).re → ∃ᵐ φ ∂μ, ∃ l : ℝ, 0 < l ∧
      Tendsto (fun n => φ.fn (mean (fun x => bilinear D U x x) n)) atTop (𝓝 (l:ℂ))) := by
  obtain ⟨T, t1, t2, t3⟩ := shifts
  have m := Averages.field_means (F := fun x => bilinear D U x x) (η := point h.state) sa
    (site_commute D U) (T := fun k => StarAlgHom.ofClass (T k)) t2 t3 (shift_bilinear t1 D U)
    (fun k a => h.invariant t1 t2 t3 k a) avg
  simp only [mean_match]
  exact m

/-- All four means exist in almost every component, and the first is positive in
a non-negligible set of components. -/
theorem components_realized {κ g : ℝ} (order : LongRangeOrder κ g) {η : CAR →L[ℂ] ℂ}
    (h : TrialLimit κ g η) {μ : Measure (StateSpace CAR)} [IsFiniteMeasure μ]
    (avg : ∀ a, ∫ φ, φ.fn a ∂μ = η a) (pure : ∀ᵐ φ ∂μ, IsPure φ.fn) :
    ∃ᵐ φ ∂μ, ∃ v : Means ℝ, 0 < v.a ∧ IsGround κ g φ.fn ∧ IsPure φ.fn ∧
      Tendsto (fun n => φ.fn (mean (S 1) n)) atTop (𝓝 (v.a:ℂ)) ∧
      Tendsto (fun n => φ.fn (mean (S 2) n)) atTop (𝓝 (v.b:ℂ)) ∧
      Tendsto (fun n => φ.fn (mean (P 1) n)) atTop (𝓝 (v.c:ℂ)) ∧
      Tendsto (fun n => φ.fn (mean (P 2) n)) atTop (𝓝 (v.d:ℂ)) := by
  obtain ⟨c, hc, ord⟩ := order
  have pos : 0 < (η (S 1 0)).re := lt_of_lt_of_le (by positivity) (h.positive hc ord)
  have m1 := (component_means h avg γ₀ (τ 1) (S_star 1)).2 pos
  have m2 := (component_means h avg γ₀ (τ 2) (S_star 2)).1
  have m3 := (component_means h avg (Complex.I • (γ₀ * γ₅)) (τ 1) (P_star 1)).1
  have m4 := (component_means h avg (Complex.I • (γ₀ * γ₅)) (τ 2) (P_star 2)).1
  refine (m1.and_eventually (((components_ground h avg).and pure).and (m2.and (m3.and m4)))).mono ?_
  rintro φ ⟨⟨a, ha, l1⟩, ⟨hg, hp⟩, ⟨b, l2⟩, ⟨c, l3⟩, ⟨d, l4⟩⟩
  exact ⟨⟨a, b, c, d⟩, ha, hg, hp, l1, l2, l3, l4⟩

/-- Theorem 1(a): the order bound of Goto and Koma at (κ, g) gives one pure
ground state with both means strictly positive. -/
theorem existence {κ g : ℝ} (order : LongRangeOrder κ g) : Coexistence κ g := by
  obtain ⟨η, h⟩ := trialLimit_exists κ g
  obtain ⟨μ, _, avg, pure⟩ := pure_decomposition (point h.state)
  obtain ⟨φ, v, ha, hg, hp, l1, l2, l3, l4⟩ := (components_realized order h avg pure).exists
  exact coexistence_of_one_mean ⟨v, ⟨φ.fn, hg, hp, l1, l2, l3, l4⟩, ha⟩

theorem target : Target := fun _ _ _ order => existence order

#print axioms existence
#print axioms target
end
end NJL.Model
