import Cubes
import PureStates

/-! Let a commuting family be shift invariant in a state. In any decomposition
of that state, almost every component has convergent averages over cubes.
The commuting family is given as an image of continuous functions on a
compact space Ω on which the shifts act. -/
namespace NJL.Averages
open MeasureTheory Filter Topology NJL.Choquet NJL.Ergodic
open scoped ComplexOrder
noncomputable section
variable {Ω : Type} [TopologicalSpace Ω]

/-- A real function as a complex function. -/
def lift (g : C(Ω, ℝ)) : C(Ω, ℂ) := ⟨fun ω => (g ω : ℂ), Complex.continuous_ofReal.comp g.continuous⟩

variable {E : Type} [CStarAlgebra E] (j : C(Ω, ℂ) →⋆ₐ[ℂ] E)

/-- The value of a state on a real function, as a linear functional. -/
def value (φ : StateSpace E) : C(Ω, ℝ) →ₗ[ℝ] ℝ where
  toFun g := (φ.fn (j (lift g))).re
  map_add' g h := by
    rw [show lift (g + h) = lift g + lift h by ext ω; simp [lift], map_add, map_add, Complex.add_re]
  map_smul' c g := by
    rw [show lift (c • g) = (c:ℂ) • lift g by ext ω; simp [lift], map_smul, map_smul, smul_eq_mul,
      Complex.re_ofReal_mul]
    rfl

theorem value_nonneg (φ : StateSpace E) (g : C(Ω, ℝ)) (h : ∀ ω, 0 ≤ g ω) : 0 ≤ value j φ g := by
  let r : C(Ω, ℝ) := ⟨fun ω => √(g ω), Real.continuous_sqrt.comp g.continuous⟩
  have e : lift g = star (lift r) * lift r := by
    ext ω
    simp only [lift, ContinuousMap.coe_mk, ContinuousMap.mul_apply, ContinuousMap.star_apply, r,
      RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (h ω)]
  have := φ.mem.2 (j (lift r))
  rw [← map_star, ← map_mul, ← e] at this
  exact (Complex.le_def.mp this).1

theorem value_mono (φ : StateSpace E) {g h : C(Ω, ℝ)} (gh : ∀ ω, g ω ≤ h ω) :
    value j φ g ≤ value j φ h := by
  have := value_nonneg j φ (h - g) fun ω => sub_nonneg.mpr (gh ω)
  rwa [map_sub, sub_nonneg] at this

theorem value_one (φ : StateSpace E) : value j φ 1 = 1 := by
  change (φ.fn (j (lift 1))).re = 1
  rw [show lift (1 : C(Ω, ℝ)) = 1 by ext ω; simp [lift], map_one, φ.mem.1, Complex.one_re]

theorem value_le (φ : StateSpace E) {g : C(Ω, ℝ)} {M : ℝ} (h : ∀ ω, g ω ≤ M) :
    value j φ g ≤ M := by
  have := value_mono j φ (h := M • 1) fun ω => by simpa using h ω
  rwa [map_smul, value_one, smul_eq_mul, mul_one] at this

theorem value_abs (φ : StateSpace E) {g h : C(Ω, ℝ)} (gh : ∀ ω, |g ω| ≤ h ω) :
    |value j φ g| ≤ value j φ h := by
  refine abs_le.mpr ⟨?_, value_mono j φ fun ω => (le_abs_self _).trans (gh ω)⟩
  have := value_mono j φ (g := -g) fun ω => (neg_le_abs _).trans (gh ω)
  rw [map_neg] at this
  linarith

/-- The value is real. -/
theorem value_eq (φ : StateSpace E) (g : C(Ω, ℝ)) : φ.fn (j (lift g)) = (value j φ g : ℂ) := by
  have sa : IsSelfAdjoint (j (lift g)) := by
    rw [IsSelfAdjoint, ← map_star]
    congr 1; ext ω; simp [lift]
  have := (Complex.le_def.mp (state_real φ.mem sa)).2
  exact Complex.ext rfl (by simpa using this)

theorem value_continuous (g : C(Ω, ℝ)) : Continuous fun φ : StateSpace E => value j φ g :=
  Complex.continuous_re.comp ((WeakDual.eval_continuous _).comp continuous_subtype_val)

theorem value_average {μ : Measure (StateSpace E)} [IsFiniteMeasure μ] {η : StateSpace E}
    (avg : ∀ a, ∫ φ, φ.fn a ∂μ = η.fn a) (g : C(Ω, ℝ)) :
    ∫ φ, value j φ g ∂μ = value j η g := by
  have cont : Continuous fun φ : StateSpace E => φ.fn (j (lift g)) :=
    (WeakDual.eval_continuous _).comp continuous_subtype_val
  have int : Integrable (fun φ : StateSpace E => φ.fn (j (lift g))) μ :=
    cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change ∫ φ, (φ.fn (j (lift g))).re ∂μ = (η.fn (j (lift g))).re
  rw [← avg]
  exact integral_re int

/-- The average of f over the shifts in the cube of radius n. -/
def cubeAverage (a : (Fin 3 → ℤ) → C(Ω, Ω)) (f : C(Ω, ℝ)) (n : ℕ) : C(Ω, ℝ) :=
  ((2 * (n:ℝ) + 1) ^ 3)⁻¹ •
    ∑ k ∈ Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(n:ℤ)) n, f.comp (a k)

theorem cubeAverage_apply (a : (Fin 3 → ℤ) → C(Ω, Ω)) (f : C(Ω, ℝ)) (n : ℕ) (ω : Ω) :
    cubeAverage a f n ω = cubeMean (fun k => a k) f n ω := by
  simp [cubeAverage, cubeMean]

/-- The largest distance of U N, ..., U (N+m) from U N. -/
def spread (U : ℕ → C(Ω, ℝ)) (N : ℕ) : ℕ → C(Ω, ℝ)
  | 0 => 0
  | m+1 => spread U N m ⊔ |U (N+(m+1)) - U N|

theorem spread_step (U : ℕ → C(Ω, ℝ)) (N m : ℕ) (ω : Ω) :
    spread U N m ω ≤ spread U N (m+1) ω := le_sup_left (a := spread U N m ω)

theorem le_spread (U : ℕ → C(Ω, ℝ)) (N m : ℕ) (ω : Ω) : |U (N+m) ω - U N ω| ≤ spread U N m ω := by
  cases m with
  | zero => simp [spread]
  | succ m => exact le_sup_right (b := |U (N+(m+1)) ω - U N ω|)

theorem spread_le (U : ℕ → C(Ω, ℝ)) (N : ℕ) (ω : Ω) {r : ℝ} (hr : ∀ m, |U (N+m) ω - U N ω| ≤ r)
    (m : ℕ) : spread U N m ω ≤ r := by
  induction m with
  | zero => exact (abs_nonneg _).trans (hr 0)
  | succ m ih => exact sup_le (a := spread U N m ω) ih (hr (m+1))

variable [CompactSpace Ω]

/-- If U converges almost everywhere for the law of η, then in almost every
component of η the largest later distance from U N is small on average. -/
theorem uniform_of_law [MeasurableSpace Ω] [BorelSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    {μ : Measure (StateSpace E)} [IsFiniteMeasure μ] {η : StateSpace E}
    (avg : ∀ a, ∫ φ, φ.fn a ∂μ = η.fn a) (law : ∀ g : C(Ω, ℝ), ∫ ω, g ω ∂ν = value j η g)
    {U : ℕ → C(Ω, ℝ)} {M : ℝ} (hM : ∀ n ω, |U n ω| ≤ M)
    (lim : ∀ᵐ ω ∂ν, ∃ l, Tendsto (fun n => U n ω) atTop (𝓝 l)) :
    ∀ᵐ φ ∂μ, ∀ ε > 0, ∃ N, ∀ m, value j φ (spread U N m) < ε := by
  have two : ∀ N m ω, |U (N+m) ω - U N ω| ≤ 2 * M := fun N m ω =>
    (abs_sub _ _).trans (by linarith [hM (N+m) ω, hM N ω])
  let w : ℕ → Ω → ℝ := fun N ω => ⨆ m, |U (N+m) ω - U N ω|
  have wb (N : ℕ) (ω : Ω) : BddAbove (Set.range fun m => |U (N+m) ω - U N ω|) :=
    ⟨2 * M, by rintro _ ⟨m, rfl⟩; exact two N m ω⟩
  have w0 (N : ℕ) (ω : Ω) : 0 ≤ w N ω := (abs_nonneg _).trans (le_ciSup (wb N ω) 0)
  have w2 (N : ℕ) (ω : Ω) : w N ω ≤ 2 * M := ciSup_le fun m => two N m ω
  have wm (N : ℕ) : Measurable (w N) := Measurable.iSup fun m =>
    ((U (N+m)).continuous.sub (U N).continuous).abs.measurable
  have wi (N : ℕ) : Integrable (w N) ν := (integrable_const (2 * M)).mono'
    (wm N).aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (w0 N ω)]; exact w2 N ω)
  have small : Tendsto (fun N => ∫ ω, w N ω ∂ν) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := ν) (f := fun _ => (0:ℝ))
      (fun _ => 2 * M) (fun N => (wm N).aestronglyMeasurable) (integrable_const _)
      (fun N => ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (w0 N ω)]; exact w2 N ω)
      (lim.mono fun ω ⟨l, hl⟩ => by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hl.cauchySeq (ε/2) (by linarith)
        refine ⟨N, fun n hn => ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (w0 n ω)]
        exact lt_of_le_of_lt (ciSup_le fun m => (hN _ (by omega) _ hn).le) (half_lt_self hε))
    simpa using this
  let V : ℕ → ℕ → StateSpace E → ℝ := fun N m φ => value j φ (spread U N m)
  have V2 (N m : ℕ) (φ) : V N m φ ≤ 2 * M := value_le j φ fun ω => spread_le U N ω (two N · ω) m
  have V0 (N m : ℕ) (φ) : 0 ≤ V N m φ :=
    value_nonneg j φ _ fun ω => (abs_nonneg _).trans (le_spread U N m ω)
  have Vb (N : ℕ) (φ) : BddAbove (Set.range fun m => V N m φ) :=
    ⟨2 * M, by rintro _ ⟨m, rfl⟩; exact V2 N m φ⟩
  let g : ℕ → StateSpace E → ℝ := fun N φ => ⨆ m, V N m φ
  have g0 (N : ℕ) (φ) : 0 ≤ g N φ := (V0 N 0 φ).trans (le_ciSup (Vb N φ) 0)
  have g2 (N : ℕ) (φ) : g N φ ≤ 2 * M := ciSup_le fun m => V2 N m φ
  have gm (N : ℕ) : Measurable (g N) :=
    Measurable.iSup fun m => (value_continuous j _).measurable
  have gint (N : ℕ) : ∫ φ, g N φ ∂μ ≤ ∫ ω, w N ω ∂ν := by
    refine le_of_tendsto' (tendsto_integral_of_dominated_convergence (F := V N) (fun _ => 2 * M)
      (fun m => (value_continuous j _).measurable.aestronglyMeasurable) (integrable_const _)
      (fun m => ae_of_all _ fun φ => by rw [Real.norm_of_nonneg (V0 N m φ)]; exact V2 N m φ)
      (ae_of_all _ fun φ => tendsto_atTop_ciSup
        (monotone_nat_of_le_succ fun m => value_mono j φ (spread_step U N m)) (Vb N φ)))
      fun m => ?_
    change ∫ φ, value j φ (spread U N m) ∂μ ≤ _
    rw [value_average j avg, ← law]
    exact integral_mono ((spread U N m).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (wi N) fun ω => spread_le U N ω (le_ciSup (wb N ω)) m
  let i : StateSpace E → ℝ := fun φ => ⨅ N, g N φ
  have ib (φ) : BddBelow (Set.range fun N => g N φ) := ⟨0, by rintro _ ⟨N, rfl⟩; exact g0 N φ⟩
  have i0 (φ) : 0 ≤ i φ := le_ciInf fun N => g0 N φ
  have bound {h : StateSpace E → ℝ} (hm : Measurable h) (h0 : ∀ φ, 0 ≤ h φ)
      (h2 : ∀ φ, h φ ≤ 2 * M) : Integrable h μ :=
    (integrable_const (2 * M)).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun φ => by rw [Real.norm_of_nonneg (h0 φ)]; exact h2 φ)
  have ii : Integrable i μ := bound (Measurable.iInf gm) i0 fun φ => (ciInf_le (ib φ) 0).trans (g2 0 φ)
  have iz : ∫ φ, i φ ∂μ = 0 := le_antisymm
    (ge_of_tendsto' small fun N => (integral_mono ii (bound (gm N) (g0 N) (g2 N))
      fun φ => ciInf_le (ib φ) N).trans (gint N)) (integral_nonneg i0)
  filter_upwards [(integral_eq_zero_iff_of_nonneg i0 ii).mp iz] with φ hφ
  intro ε hε
  obtain ⟨N, hN⟩ := exists_lt_of_ciInf_lt (show (⨅ N, g N φ) < ε from hφ.trans_lt hε)
  exact ⟨N, fun m => (le_ciSup (Vb N φ) m).trans_lt hN⟩

omit [CompactSpace Ω] in
theorem converges_of_uniform {φ : StateSpace E} {U : ℕ → C(Ω, ℝ)}
    (h : ∀ ε > 0, ∃ N, ∀ m, value j φ (spread U N m) < ε) :
    ∃ l, Tendsto (fun n => value j φ (U n)) atTop (𝓝 l) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Real.dist_eq, ← map_sub]
  exact (value_abs j φ (le_spread U N m)).trans_lt (hN m)

omit [CompactSpace Ω] in
/-- The same estimate for the squared distance. -/
theorem square_of_uniform {φ : StateSpace E} {U : ℕ → C(Ω, ℝ)} {M : ℝ} (hM : ∀ n ω, |U n ω| ≤ M)
    (h : ∀ ε > 0, ∃ N, ∀ m, value j φ (spread U N m) < ε) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, value j φ ((U n - U N) * (U n - U N)) < ε := by
  have M1 : 0 < 2 * |M| + 1 := by positivity
  obtain ⟨N, hN⟩ := h (ε / (2 * |M| + 1)) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have b := value_mono j φ (g := (U (N+m) - U N) * (U (N+m) - U N)) (h := (2 * |M| + 1) • spread U N m)
    fun ω => by
      have s1 := le_spread U N m ω
      have s2 : |U (N+m) ω - U N ω| ≤ 2 * |M| + 1 := by
        have := abs_sub (U (N+m) ω) (U N ω)
        linarith [hM (N+m) ω, hM N ω, le_abs_self M]
      change (U (N+m) ω - U N ω) * (U (N+m) ω - U N ω) ≤ (2 * |M| + 1) * spread U N m ω
      rw [← abs_mul_abs_self]
      exact mul_le_mul s2 s1 (abs_nonneg _) M1.le
  rw [map_smul, smul_eq_mul] at b
  exact b.trans_lt ((mul_lt_mul_of_pos_left (hN m) M1).trans_eq (mul_div_cancel₀ _ M1.ne'))

variable [T2Space Ω]

/-- The law on Ω of a shift-invariant state. -/
theorem invariant_law [MeasurableSpace Ω] [BorelSpace Ω] {a : (Fin 3 → ℤ) → C(Ω, Ω)}
    (zero : ∀ ω, a 0 ω = ω) (add : ∀ k l ω, a (k + l) ω = a k (a l ω)) (η : StateSpace E)
    (inv : ∀ k g, value j η (g.comp (a k)) = value j η g) :
    ∃ ν : Measure Ω, IsProbabilityMeasure ν ∧ (∀ g : C(Ω, ℝ), ∫ ω, g ω ∂ν = value j η g) ∧
      ∀ k, MeasurePreserving (a k) ν ν := by
  obtain ⟨ν', hν', law'⟩ := represent (value j η) (value_nonneg j η) (value_one j η)
  obtain ⟨ν, reg, fin, law⟩ := Measure.exists_regular_eq_of_compactSpace ν'
  have law (g : C(Ω, ℝ)) : ∫ ω, g ω ∂ν = value j η g :=
    (law (BoundedContinuousFunction.mkOfCompact g)).symm.trans (law' g)
  have prob : IsProbabilityMeasure ν := ⟨by
    have h1 := law 1
    simp only [ContinuousMap.one_apply, integral_const, smul_eq_mul, mul_one, value_one] at h1
    exact (ENNReal.toReal_eq_one_iff _).mp h1⟩
  refine ⟨ν, prob, law, fun k => ⟨(a k).continuous.measurable, ?_⟩⟩
  let e : Ω ≃ₜ Ω :=
    { toFun := a k
      invFun := a (-k)
      left_inv := fun ω => by rw [← add, neg_add_cancel, zero]
      right_inv := fun ω => by rw [← add, add_neg_cancel, zero]
      continuous_toFun := (a k).continuous
      continuous_invFun := (a (-k)).continuous }
  have r : (ν.map (a k)).Regular := Measure.Regular.map e
  refine Measure.ext_of_integral_eq_on_compactlySupported fun g => ?_
  rw [integral_map (f := fun ω => g ω) (a k).continuous.measurable.aemeasurable
    g.continuous.measurable.aestronglyMeasurable]
  exact (law ((g : C(Ω, ℝ)).comp (a k))).trans ((inv k g).trans (law g).symm)

variable {a : (Fin 3 → ℤ) → C(Ω, Ω)} (zero : ∀ ω, a 0 ω = ω)
  (add : ∀ k l ω, a (k + l) ω = a k (a l ω)) {η : StateSpace E}
  (inv : ∀ k g, value j η (g.comp (a k)) = value j η g)
  {μ : Measure (StateSpace E)} [IsFiniteMeasure μ] (avg : ∀ a, ∫ φ, φ.fn a ∂μ = η.fn a)
  (f : C(Ω, ℝ))

include zero add inv avg

theorem components_uniform :
    ∀ᵐ φ ∂μ, ∀ ε > 0, ∃ N, ∀ m, value j φ (spread (cubeAverage a f) N m) < ε := by
  let _ : MeasurableSpace Ω := borel Ω
  have : BorelSpace Ω := ⟨rfl⟩
  obtain ⟨ν, _, law, pres⟩ := invariant_law j zero add η inv
  have b : ∀ ω, |f ω| ≤ ‖f‖ := f.norm_coe_le_norm
  refine uniform_of_law j avg law (U := cubeAverage a f) (M := ‖f‖) (fun n ω => ?_) ?_
  · rw [cubeAverage_apply, ← cube_nested add]
    exact both_bound (both_bound (both_bound b n) n) n ω
  · simp only [cubeAverage_apply]
    exact cube_ergodic zero add pres f.continuous.measurable b

/-- In almost every component the cube averages of f converge. -/
theorem components_converge :
    ∀ᵐ φ ∂μ, ∃ l, Tendsto (fun n => value j φ (cubeAverage a f n)) atTop (𝓝 l) :=
  (components_uniform j zero add inv avg f).mono fun _ => converges_of_uniform j

/-- In almost every component they are Cauchy in mean square. -/
theorem components_square : ∀ᵐ φ ∂μ, ∀ ε > 0, ∃ N, ∀ n ≥ N,
    value j φ ((cubeAverage a f n - cubeAverage a f N) * (cubeAverage a f n - cubeAverage a f N)) < ε := by
  refine (components_uniform j zero add inv avg f).mono fun φ h ε hε =>
    square_of_uniform j (M := ‖f‖) (fun n ω => ?_) h hε
  rw [cubeAverage_apply, ← cube_nested add]
  exact both_bound (both_bound (both_bound f.norm_coe_le_norm n) n) n ω

/-- If f has positive value in η, a non-negligible set of components has a
positive limit. -/
theorem components_positive (p : 0 < value j η f) :
    ∃ᵐ φ ∂μ, ∃ l, 0 < l ∧ Tendsto (fun n => value j φ (cubeAverage a f n)) atTop (𝓝 l) := by
  intro bad
  obtain ⟨L, Lm, hL⟩ := measurable_limit_of_tendsto_metrizable_ae
    (fun n => (value_continuous j (cubeAverage a f n)).measurable.aemeasurable)
    (components_converge j zero add inv avg f)
  have same (n : ℕ) : ∫ φ, value j φ (cubeAverage a f n) ∂μ = value j η f := by
    rw [value_average j avg, cubeAverage, map_smul, map_sum]
    simp only [inv, Finset.sum_const, nsmul_eq_mul, smul_eq_mul, Fintype.card_piFinset,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow, times_card]
    have : (2 * (n:ℝ) + 1) ≠ 0 := by positivity
    field_simp
  have b (n : ℕ) (φ : StateSpace E) : ‖value j φ (cubeAverage a f n)‖ ≤ ‖f‖ := by
    have := value_abs j φ (g := cubeAverage a f n) (h := ‖f‖ • 1) fun ω => by
      rw [cubeAverage_apply, ← cube_nested add]
      simpa using both_bound (both_bound (both_bound f.norm_coe_le_norm n) n) n ω
    rwa [map_smul, value_one, smul_eq_mul, mul_one] at this
  have t := tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun n => (value_continuous j (cubeAverage a f n)).measurable.aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ (b n)) hL
  simp only [same] at t
  have : ∫ φ, L φ ∂μ ≤ 0 := integral_nonpos_of_ae (by
    filter_upwards [bad, hL] with φ h1 h2
    exact le_of_not_gt fun h => h1 ⟨_, h, h2⟩)
  linarith [tendsto_nhds_unique tendsto_const_nhds t]

#print axioms components_converge
#print axioms components_positive
end
end NJL.Averages
