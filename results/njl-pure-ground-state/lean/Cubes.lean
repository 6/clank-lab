import Ergodic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! Averages over the cubes [-n,n]³ of a bounded field on ℤ³ whose law is
invariant under shifts converge almost surely. -/
namespace NJL.Ergodic
open MeasureTheory Filter Topology
noncomputable section
variable {Ω : Type}

/-- The average over the times -n, ..., n of a flow a. -/
def both (a : ℤ → Ω → Ω) (u : Ω → ℝ) (n : ℕ) (x : Ω) : ℝ :=
  (2 * (n:ℝ) + 1)⁻¹ * ∑ k ∈ Finset.Icc (-(n:ℤ)) n, u (a k x)

theorem times_card (n : ℕ) : ((Finset.Icc (-(n:ℤ)) n).card : ℝ) = 2 * n + 1 := by
  rw [Int.card_Icc]
  have : ((n:ℤ) + 1 - -(n:ℤ)).toNat = 2 * n + 1 := by omega
  rw [this]; push_cast; ring

theorem both_mono {a : ℤ → Ω → Ω} {u v : Ω → ℝ} (h : ∀ x, u x ≤ v x) (n : ℕ) (x : Ω) :
    both a u n x ≤ both a v n x :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => h _) (by positivity)

theorem both_const (a : ℤ → Ω → Ω) (c : ℝ) (n : ℕ) (x : Ω) : both a (fun _ => c) n x = c := by
  rw [both, Finset.sum_const, nsmul_eq_mul, times_card]
  field_simp

theorem both_sub (a : ℤ → Ω → Ω) (u v : Ω → ℝ) (n : ℕ) (x : Ω) :
    both a (fun x => u x - v x) n x = both a u n x - both a v n x := by
  simp only [both, Finset.sum_sub_distrib, mul_sub]

theorem both_abs {a : ℤ → Ω → Ω} {u v : Ω → ℝ} (h : ∀ x, |u x| ≤ v x) (n : ℕ) (x : Ω) :
    |both a u n x| ≤ both a v n x := by
  rw [both, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (2 * (n:ℝ) + 1)⁻¹)]
  exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun _ _ => h _)) (by positivity)

theorem both_bound {a : ℤ → Ω → Ω} {u : Ω → ℝ} {M : ℝ} (h : ∀ x, |u x| ≤ M) (n : ℕ) (x : Ω) :
    |both a u n x| ≤ M := (both_abs h n x).trans_eq (both_const a M n x)

variable [MeasurableSpace Ω] {μ : Measure Ω}

/-- A measure-preserving action of ℤ. -/
structure Flow (μ : Measure Ω) (a : ℤ → Ω → Ω) : Prop where
  zero : ∀ x, a 0 x = x
  add : ∀ j k x, a (j + k) x = a j (a k x)
  preserve : ∀ k, MeasurePreserving (a k) μ μ

theorem Flow.iterate {a : ℤ → Ω → Ω} (h : Flow μ a) (j : ℤ) (n : ℕ) (x : Ω) :
    (a j)^[n] x = a (n * j) x := by
  induction n with
  | zero => simp [h.zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, ← h.add]
    congr 1; push_cast; ring

theorem Flow.sum_eq {a : ℤ → Ω → Ω} (h : Flow μ a) (u : Ω → ℝ) (n : ℕ) (x : Ω) :
    ∑ k ∈ Finset.Icc (-(n:ℤ)) n, u (a k x) =
      birkhoffSum (a 1) u (n+1) x + birkhoffSum (a (-1)) u (n+1) x - u x := by
  induction n with
  | zero => simp [h.zero]
  | succ n ih =>
    have e : Finset.Icc (-((n+1:ℕ):ℤ)) ((n+1:ℕ):ℤ) =
        insert ((n+1:ℕ):ℤ) (insert (-((n+1:ℕ):ℤ)) (Finset.Icc (-(n:ℤ)) n)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    rw [e, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih,
      birkhoffSum_succ (a 1) u (n+1), birkhoffSum_succ (a (-1)) u (n+1)]
    simp only [Pi.add_apply, Function.comp_apply, h.iterate, mul_one, mul_neg_one]
    ring

theorem Flow.measurable {a : ℤ → Ω → Ω} (h : Flow μ a) {u : Ω → ℝ} (hu : Measurable u) (n : ℕ) :
    Measurable (both a u n) :=
  (Finset.measurable_sum _ fun k _ => hu.comp (h.preserve k).measurable).const_mul _

variable [IsFiniteMeasure μ]

theorem bounded_integrable {u : Ω → ℝ} (hu : Measurable u) {M : ℝ} (h : ∀ x, |u x| ≤ M) :
    Integrable u μ := (integrable_const M).mono' hu.aestronglyMeasurable (ae_of_all _ h)

theorem Flow.integral {a : ℤ → Ω → Ω} (h : Flow μ a) {u : Ω → ℝ} (hu : Measurable u) {M : ℝ}
    (hM : ∀ x, |u x| ≤ M) (n : ℕ) : ∫ x, both a u n x ∂μ = ∫ x, u x ∂μ := by
  have one (k : ℤ) : ∫ x, u (a k x) ∂μ = ∫ x, u x ∂μ := by
    have := integral_map (μ := μ) (h.preserve k).measurable.aemeasurable
      (f := u) hu.aestronglyMeasurable
    rwa [(h.preserve k).map_eq, eq_comm] at this
  simp only [both]
  rw [integral_const_mul, integral_finsetSum (f := fun k x => u (a k x)) _ fun k _ =>
    (bounded_integrable (hu.comp (h.preserve k).measurable) fun x => hM _)]
  simp only [one, Finset.sum_const, nsmul_eq_mul, times_card]
  field_simp

/-- The two-sided theorem for one function. -/
theorem Flow.converges {a : ℤ → Ω → Ω} (h : Flow μ a) {u : Ω → ℝ} (hu : Measurable u) {M : ℝ}
    (hM : ∀ x, |u x| ≤ M) : ∀ᵐ x ∂μ, ∃ l, Tendsto (fun n => both a u n x) atTop (𝓝 l) := by
  filter_upwards [birkhoff (h.preserve 1) hu hM, birkhoff (h.preserve (-1)) hu hM]
    with x ⟨p, hp⟩ ⟨q, hq⟩
  have t0 : Tendsto (fun n : ℕ => (2 * (n:ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos))
  have t1 : Tendsto (fun n : ℕ => (1 + (2 * (n:ℝ) + 1)⁻¹) / 2) atTop (𝓝 ((1 + 0) / 2)) :=
    (t0.const_add 1).div_const 2
  refine ⟨_, ((t1.mul ((hp.comp (tendsto_add_atTop_nat 1)).add
    (hq.comp (tendsto_add_atTop_nat 1)))).sub (t0.mul_const (u x))).congr fun n => ?_⟩
  rw [both, h.sum_eq]
  simp only [Function.comp_apply, birkhoffAverage, smul_eq_mul]
  have h1 : (2 * (n:ℝ) + 1) ≠ 0 := by positivity
  have h2 : ((n:ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- If bounded functions converge almost everywhere, so do their averages
along the flow with the same index. -/
theorem Flow.step {a : ℤ → Ω → Ω} (h : Flow μ a) {v : ℕ → Ω → ℝ} (hv : ∀ n, Measurable (v n))
    {M : ℝ} (hM : ∀ n x, |v n x| ≤ M)
    (lim : ∀ᵐ x ∂μ, ∃ l, Tendsto (fun n => v n x) atTop (𝓝 l)) :
    ∀ᵐ x ∂μ, ∃ l, Tendsto (fun n => both a (v n) n x) atTop (𝓝 l) := by
  let w : ℕ → Ω → ℝ := fun N x => ⨆ p : ℕ × ℕ, |v (N + p.1) x - v (N + p.2) x|
  have le2 : ∀ N x (p : ℕ × ℕ), |v (N + p.1) x - v (N + p.2) x| ≤ 2 * M := fun N x p =>
    (abs_sub _ _).trans (by linarith [hM (N+p.1) x, hM (N+p.2) x])
  have bdd : ∀ N x, BddAbove (Set.range fun p : ℕ × ℕ => |v (N + p.1) x - v (N + p.2) x|) :=
    fun N x => ⟨2 * M, by rintro _ ⟨p, rfl⟩; exact le2 N x p⟩
  have wm (N : ℕ) : Measurable (w N) :=
    Measurable.iSup fun p => ((hv _).sub (hv _)).norm
  have w0 : ∀ N x, 0 ≤ w N x := fun N x =>
    (abs_nonneg _).trans (le_ciSup (bdd N x) (0, 0))
  have wM : ∀ N x, |w N x| ≤ 2 * M := fun N x => by
    rw [abs_of_nonneg (w0 N x)]
    exact ciSup_le (le2 N x)
  have wlim : ∀ᵐ x ∂μ, Tendsto (fun N => w N x) atTop (𝓝 0) := by
    filter_upwards [lim] with x ⟨l, hl⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hl.cauchySeq (ε/2) (by linarith)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (w0 n x)]
    refine lt_of_le_of_lt (ciSup_le fun p => ?_) (half_lt_self hε)
    exact (hN _ (by omega) _ (by omega)).le
  have wint : Tendsto (fun N => ∫ x, w N x ∂μ) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (fun _ => 2 * M)
      (fun N => (wm N).aestronglyMeasurable) (integrable_const _)
      (fun N => ae_of_all _ (wM N)) wlim
    simpa using this
  have conv : ∀ᵐ x ∂μ, ∀ N, ∃ l, Tendsto (fun n => both a (w N) n x) atTop (𝓝 l) :=
    ae_all_iff.mpr fun N => h.converges (wm N) (wM N)
  have base : ∀ᵐ x ∂μ, ∀ N, ∃ l, Tendsto (fun n => both a (v N) n x) atTop (𝓝 l) :=
    ae_all_iff.mpr fun N => h.converges (hv N) (hM N)
  choose L Lm hL using fun N => measurable_limit_of_tendsto_metrizable_ae
    (fun n => (h.measurable (wm N) n).aemeasurable) (h.converges (wm N) (wM N))
  have L0 (N : ℕ) : 0 ≤ᵐ[μ] L N := (hL N).mono fun x hx =>
    ge_of_tendsto' hx fun n => (both_const a 0 n x).symm.trans_le (both_mono (w0 N) n x)
  have Li (N : ℕ) : ∫ x, L N x ∂μ = ∫ x, w N x ∂μ := by
    refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence (fun _ => 2 * M)
      (fun n => (h.measurable (wm N) n).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (both_bound (wM N) n)) (hL N)) ?_
    simp only [h.integral (wm N) (wM N)]
    exact tendsto_const_nhds
  have LI (N : ℕ) : Integrable (L N) μ := by
    refine (integrable_const (2 * M)).mono' (Lm N).aestronglyMeasurable ((hL N).mono fun x hx => ?_)
    exact le_of_tendsto' hx.abs (both_bound (wM N) · x)
  have small : ∀ᵐ x ∂μ, ∀ m : ℕ, ∃ N, L N x < 1 / ((m:ℝ) + 1) := by
    refine ae_all_iff.mpr fun m => ?_
    have pos : (0:ℝ) < 1 / ((m:ℝ) + 1) := by positivity
    have z : μ.real {x | ∀ N, 1 / ((m:ℝ) + 1) ≤ L N x} = 0 := by
      refine le_antisymm (ge_of_tendsto' (by simpa using wint.const_mul ((m:ℝ) + 1)) fun N => ?_)
        measureReal_nonneg
      have mk := mul_meas_ge_le_integral_of_nonneg (L0 N) (LI N) (1 / ((m:ℝ) + 1))
      rw [Li] at mk
      have sub : μ.real {x | ∀ N, 1 / ((m:ℝ) + 1) ≤ L N x} ≤
          μ.real {x | 1 / ((m:ℝ) + 1) ≤ L N x} := measureReal_mono fun x hx => hx N
      have m0 : (0:ℝ) < (m:ℝ) + 1 := by positivity
      rw [one_div, inv_mul_le_iff₀ m0] at mk
      rw [one_div] at sub ⊢
      exact sub.trans mk
    refine (measure_eq_zero_iff_ae_notMem.mp ((measureReal_eq_zero_iff).mp z)).mono fun x hx => ?_
    by_contra bad
    push Not at bad
    exact hx bad
  filter_upwards [base, ae_all_iff.mpr hL, small] with x hb hl hs
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < ε / 4 by linarith)
  obtain ⟨N, hN⟩ := hs m
  obtain ⟨l, hl'⟩ := hb N
  obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hl'.cauchySeq (ε/4) (by linarith)
  obtain ⟨J, hJ⟩ := eventually_atTop.mp ((hl N).eventually_lt_const (hN.trans hm))
  have near : ∀ n, N ≤ n → |both a (v n) n x - both a (v N) n x| ≤ both a (w N) n x := by
    intro n hn
    rw [← both_sub]
    refine both_abs (fun y => ?_) n x
    have := le_ciSup (bdd N y) (n - N, 0)
    simpa [Nat.add_sub_cancel' hn] using this
  refine ⟨max N (max K J), fun n hn => ?_⟩
  have b1 := near n (by omega)
  have b2 := near (max N (max K J)) (by omega)
  have c1 := hJ n (by omega)
  have c2 := hJ (max N (max K J)) (by omega)
  have d := hK n (by omega) (max N (max K J)) (by omega)
  rw [Real.dist_eq] at d ⊢
  rw [abs_le] at b1 b2
  rw [abs_lt] at d ⊢
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, d.1, d.2]

/-- The average over the cube [-n,n]³ of f along an action of ℤ³. -/
def cubeMean (a : (Fin 3 → ℤ) → Ω → Ω) (f : Ω → ℝ) (n : ℕ) (x : Ω) : ℝ :=
  ((2 * (n:ℝ) + 1) ^ 3)⁻¹ *
    ∑ k ∈ Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(n:ℤ)) n, f (a k x)

omit [MeasurableSpace Ω] in
theorem cube_nested {a : (Fin 3 → ℤ) → Ω → Ω} (add : ∀ j k x, a (j + k) x = a j (a k x))
    (f : Ω → ℝ) (n : ℕ) (x : Ω) :
    both (fun k => a (Pi.single 2 k)) (both (fun k => a (Pi.single 1 k))
      (both (fun k => a (Pi.single 0 k)) f n) n) n x = cubeMean a f n x := by
  have e : ∑ k ∈ Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(n:ℤ)) n, f (a k x) =
      ∑ p ∈ Finset.Icc (-(n:ℤ)) n ×ˢ (Finset.Icc (-(n:ℤ)) n ×ˢ Finset.Icc (-(n:ℤ)) n),
        f (a ![p.2.2, p.2.1, p.1] x) := by
    refine Finset.sum_nbij' (fun k => (k 2, k 1, k 0)) (fun p => ![p.2.2, p.2.1, p.1]) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      have := Fintype.mem_piFinset.mp hk
      exact Finset.mem_product.mpr ⟨this 2, Finset.mem_product.mpr ⟨this 1, this 0⟩⟩
    · intro p hp
      obtain ⟨h2, h⟩ := Finset.mem_product.mp hp
      obtain ⟨h1, h0⟩ := Finset.mem_product.mp h
      refine Fintype.mem_piFinset.mpr fun i => ?_
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    · intro k _
      ext i; fin_cases i <;> rfl
    · intro p _; rfl
    · intro k _
      congr 2
      ext i; fin_cases i <;> rfl
  have v (i j k : ℤ) : (![k, j, i] : Fin 3 → ℤ) =
      Pi.single 0 k + (Pi.single 1 j + Pi.single 2 i) := by
    ext l; fin_cases l <;> simp
  rw [cubeMean, e, Finset.sum_product]
  simp only [Finset.sum_product, both, ← Finset.mul_sum, v, add]
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  rw [← mul_inv, ← mul_inv]
  congr 1; ring

/-- Averages over the cubes [-n,n]³ of a bounded measurable function converge
almost everywhere, for every measure-preserving action of ℤ³. -/
theorem cube_ergodic {a : (Fin 3 → ℤ) → Ω → Ω} (zero : ∀ x, a 0 x = x)
    (add : ∀ j k x, a (j + k) x = a j (a k x)) (pres : ∀ k, MeasurePreserving (a k) μ μ)
    {f : Ω → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    ∀ᵐ x ∂μ, ∃ l, Tendsto (fun n => cubeMean a f n x) atTop (𝓝 l) := by
  have fl (i : Fin 3) : Flow μ fun k => a (Pi.single i k) :=
    ⟨fun x => by simp [zero], fun j k x => by rw [Pi.single_add, add], fun k => pres _⟩
  have m1 := fun n => (fl 0).measurable hf n
  have m2 := fun n => (fl 1).measurable (m1 n) n
  have b1 := fun n => both_bound (a := fun k => a (Pi.single 0 k)) hM n
  have b2 := fun n => both_bound (a := fun k => a (Pi.single 1 k)) (b1 n) n
  refine ((fl 2).step m2 b2 ((fl 1).step m1 b1 ((fl 0).converges hf hM))).mono ?_
  rintro x ⟨l, hl⟩
  exact ⟨l, hl.congr fun n => cube_nested add f n x⟩

/-- The integral of every cube average is the integral of the function. -/
theorem cube_integral {a : (Fin 3 → ℤ) → Ω → Ω} (zero : ∀ x, a 0 x = x)
    (add : ∀ j k x, a (j + k) x = a j (a k x)) (pres : ∀ k, MeasurePreserving (a k) μ μ)
    {f : Ω → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) (n : ℕ) :
    ∫ x, cubeMean a f n x ∂μ = ∫ x, f x ∂μ := by
  have fl (i : Fin 3) : Flow μ fun k => a (Pi.single i k) :=
    ⟨fun x => by simp [zero], fun j k x => by rw [Pi.single_add, add], fun k => pres _⟩
  have m1 := (fl 0).measurable hf n
  have b1 := both_bound (a := fun k => a (Pi.single 0 k)) hM n
  simp only [← cube_nested add]
  rw [(fl 2).integral ((fl 1).measurable m1 n) (both_bound b1 n), (fl 1).integral m1 b1,
    (fl 0).integral hf hM]

#print axioms cube_ergodic
#print axioms cube_integral
end
end NJL.Ergodic
