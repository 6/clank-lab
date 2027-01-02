import Torus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.Exponential

/-! Passage from finite negative-frequency tests to almost every component.
The real functional of a complex state takes the real part of its values.
The finite dynamics and bottom trace restrictions are inputs. -/
namespace NJL.Ground
open MeasureTheory Filter Topology

/-- With the plus sign in the transform, positive energies give zero. -/
structure Negative (f : ℝ → ℂ) : Prop where
  cont : Continuous f
  integrable : Integrable f
  zero : ∀ w : ℝ, 0 ≤ w → (∫ t : ℝ, f t * Complex.exp (↑(t*w) * Complex.I)) = 0

variable {E : Type} [NormedRing E] [StarRing E] [NormedStarGroup E]
  [NormedSpace ℝ E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Only the isometric action and continuity of the orbits are used. -/
structure Motion (E : Type) [NormedRing E] where
  act : ℝ → E → E
  iso : ∀ t, Isometry (act t)
  norm : ∀ t A, ‖act t A‖ = ‖A‖
  cont : ∀ A, Continuous fun t => act t A

noncomputable def smear (b : Motion E) (f : ℝ → ℂ) (A : E) : E :=
  ∫ t : ℝ, f t • b.act t A

def square (A : E) := star A * A

def Passes (b : Motion E) (ρ : E →L[ℝ] ℝ) : Prop :=
  ∀ (f : ℝ → ℂ), Negative f → ∀ A, ρ (square (smear b f A)) = 0

omit [StarRing E] [NormedStarGroup E] [CompleteSpace E] in
theorem smear_limit {f : ℝ → ℂ} (hf : Negative f)
    {b : Motion E} {bn : ℕ → Motion E} {A : E} {An : ℕ → E}
    (hA : Tendsto An atTop (𝓝 A))
    (hc : ∀ t, Tendsto (fun n => (bn n).act t (An n)) atTop (𝓝 (b.act t A))) :
    Tendsto (fun n => smear (bn n) f (An n)) atTop (𝓝 (smear b f A)) := by
  obtain ⟨C, hC⟩ := hA.norm.bddAbove_range
  refine tendsto_integral_of_dominated_convergence (fun t => ‖f t‖ * C)
    (fun n => (hf.cont.smul ((bn n).cont (An n))).aestronglyMeasurable)
    (hf.integrable.norm.mul_const C) ?_ ?_
  · intro n
    apply ae_of_all
    intro t
    change ‖f t • (bn n).act t (An n)‖ ≤ _
    rw [norm_smul, (bn n).norm]
    exact mul_le_mul_of_nonneg_left (hC (Set.mem_range_self n)) (norm_nonneg _)
  · exact ae_of_all _ fun t => tendsto_const_nhds.smul (hc t)

omit [StarRing E] [NormedStarGroup E] [CompleteSpace E] in
theorem smear_continuous (b : Motion E) {f : ℝ → ℂ} (hf : Negative f) :
    Continuous (smear b f) := by
  apply continuous_iff_seqContinuous.mpr
  intro u A hu
  exact smear_limit (bn := fun _ => b) hf hu fun t =>
    ((b.iso t).continuous.tendsto A).comp hu

omit [StarRing E] [NormedStarGroup E] [NormedSpace ℂ E] [CompleteSpace E] in
theorem moving_reading {D : Set E} (dense : Dense D)
    {ρ : E →L[ℝ] ℝ} {ρn : ℕ → E →L[ℝ] ℝ}
    (hn : ∀ n, ‖ρn n‖ ≤ 1)
    (hρ : ∀ X ∈ D, Tendsto (fun n => ρn n X) atTop (𝓝 (ρ X)))
    {A : E} {An : ℕ → E} (hA : Tendsto An atTop (𝓝 A)) :
    Tendsto (fun n => ρn n (An n)) atTop (𝓝 (ρ A)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε / 5 := by linarith
  obtain ⟨δ, hd, hδ⟩ := Metric.continuousAt_iff.mp (ρ.continuous.continuousAt (x := A)) _ he
  obtain ⟨X, hX, hx⟩ := dense.exists_dist_lt A (lt_min he hd)
  obtain ⟨hx1, hx2⟩ := lt_min_iff.mp hx
  have h3 := hδ (show dist X A < δ by rwa [dist_comm])
  filter_upwards [Metric.tendsto_nhds.mp hA _ he, Metric.tendsto_nhds.mp (hρ X hX) _ he]
    with n ha hr
  have hh : dist (ρn n (An n)) (ρn n X) ≤ dist (An n) X := by
    rw [dist_eq_norm, ← map_sub, dist_eq_norm]
    simpa using (ρn n).le_of_opNorm_le (hn n) (An n - X)
  refine (dist_triangle4 _ (ρn n X) (ρ X) _).trans_lt ?_
  linarith [dist_triangle (An n) A X]

/-- V is the finite local algebra as a real subspace. Each output coordinate
reads one transition out of a bottom vector, including the trace weight. -/
def Bottom (b : Motion E) (ρ : E →L[ℝ] ℝ) (A : E) : Prop :=
  ∃ (V : Submodule ℝ E) (_ : CompleteSpace V)
    (inside : ∀ (t : ℝ) (c : ℂ), c • b.act t A ∈ V)
    (k : ℕ) (T : Fin k → V →L[ℝ] ℂ) (w : Fin k → ℝ) (a : Fin k → ℂ),
    (∀ X : V, ρ (square (X : E)) = ∑ j, ‖T j X‖^2) ∧
    (∀ j, 0 ≤ w j) ∧ (∀ j t c, T j ⟨c • b.act t A, inside t c⟩ =
      c * Complex.exp (↑(t * w j) * Complex.I) * a j)

omit [NormedStarGroup E] in
theorem Bottom.test {b : Motion E} {ρ : E →L[ℝ] ℝ} {A : E}
    (h : Bottom b ρ A) {f : ℝ → ℂ} (hf : Negative f) :
    ρ (square (smear b f A)) = 0 := by
  obtain ⟨V, _, inside, k, T, w, a, readout, pos, mode⟩ := h
  let v : ℝ → V := fun t => ⟨f t • b.act t A, inside t (f t)⟩
  have hv : Continuous v := (hf.cont.smul (b.cont A)).subtype_mk _
  have hi : Integrable v := by
    apply (hf.integrable.norm.mul_const ‖A‖).mono' hv.aestronglyMeasurable
    apply ae_of_all
    intro t
    change ‖f t • b.act t A‖ ≤ _
    rw [norm_smul, b.norm]
  have hs : smear b f A = V.subtypeL (∫ t, v t) :=
    V.subtypeL.integral_comp_comm hi
  rw [hs]
  change ρ (square ((∫ t, v t : V) : E)) = 0
  rw [readout]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hz : T j (∫ t, v t) = 0 := by
    rw [← (T j).integral_comp_comm hi]
    simp only [v, mode]
    rw [integral_mul_const, hf.zero (w j) (pos j), zero_mul]
  simp [hz]

theorem passes_of_bottom {D : Set E} (dense : Dense D)
    {ρ : E →L[ℝ] ℝ} {ρn : ℕ → E →L[ℝ] ℝ} {b : Motion E} {bn : ℕ → Motion E}
    (hn : ∀ n, ‖ρn n‖ ≤ 1)
    (hρ : ∀ X ∈ D, Tendsto (fun n => ρn n X) atTop (𝓝 (ρ X)))
    (dyn : ∀ A ∈ D, ∀ t, Tendsto (fun n => (bn n).act t A) atTop (𝓝 (b.act t A)))
    (bot : ∀ A ∈ D, ∀ᶠ n in atTop, Bottom (bn n) (ρn n) A) :
    Passes b ρ := by
  intro f hf A
  refine dense.induction (P := fun X => ρ (square (smear b f X)) = 0) ?_ ?_ A
  · intro X hx
    have h := smear_limit hf (tendsto_const_nhds (x := X)) (dyn X hx)
    have hm := moving_reading dense hn hρ (h.star.mul h)
    refine tendsto_nhds_unique hm (tendsto_const_nhds.congr' ?_)
    exact (bot X hx).mono fun _ ht => (ht.test hf).symm
  · have h := smear_continuous b hf
    exact isClosed_eq (ρ.continuous.comp (h.star.mul h)) continuous_const

/-- Use the identity in each symmetry slot. The bound is uniform in
the support and norm of the fixed local test. -/
theorem dominate {L R V : ℝ} (lp : 0 ≤ L) (data : SiteLimits L 1 0 R V V V V) :
    V ≤ (1+L)^2 * R := by
  obtain ⟨N, m, D, r, v₀, vp, vm, u, size, t, lr, _, _, _, lu⟩ := data
  have vol : Tendsto (fun i => (N i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp size
  have step i := torus_bound ((t i).toTorus lp)
  have hr : 0 ≤ R := ge_of_tendsto' lr fun i => (step i).1
  have hu : 0 ≤ V := ge_of_tendsto' lu fun i => (step i).2.1
  have cmp : √V ≤ (1+L) * √R + 0 := le_of_tendsto_of_tendsto' lu.sqrt
    (((tendsto_const_nhds (x := 1+L)).mul lr.sqrt).add
      (vol.const_div_atTop (m * (2*L*D)))) fun i => (step i).2.2.1
  rw [add_zero] at cmp
  have sq := pow_le_pow_left₀ (Real.sqrt_nonneg _) cmp 2
  rwa [Real.sq_sqrt hu, mul_pow, Real.sq_sqrt hr] at sq

variable {S : Type} [MeasurableSpace S] [TopologicalSpace S]
  [SecondCountableTopology S] [CompactSpace S] [BorelSpace S]
  {μ : Measure S} [IsFiniteMeasure μ]

/-- An arbitrary family of zero tests. One full-measure set works
simultaneously for all indices, even if the family is uncountable. -/
theorem all_zero {I : Type} {F : I → S → ℝ}
    (cont : ∀ i, Continuous (F i)) (pos : ∀ i s, 0 ≤ F i s)
    (zero : ∀ i, ∫ s, F i s ∂μ = 0) :
    ∀ᵐ s ∂μ, ∀ i, F i s = 0 := by
  let U : I → Set S := fun i => {s | F i s ≠ 0}
  obtain ⟨T, ht, hT⟩ := TopologicalSpace.isOpen_iUnion_countable U
    (fun i => isOpen_ne_fun (cont i) continuous_const)
  have h : ∀ᵐ s ∂μ, ∀ i ∈ T, F i s = 0 := by
    refine (ae_ball_iff ht).mpr ?_
    intro i _
    have hi : Integrable (F i) μ := (cont i).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    exact (integral_eq_zero_iff_of_nonneg (pos i) hi).mp (zero i)
  apply h.mono
  intro s hs i
  by_contra bad
  have hU : s ∈ ⋃ j, U j := Set.mem_iUnion.mpr ⟨i, bad⟩
  rw [← hT] at hU
  obtain ⟨j, hj, he⟩ := Set.mem_iUnion₂.mp hU
  exact he (hs j hj)

/-- Section 2 and the support assertion of the component proof. Purity
is not required. There is no assumption that a finite trial state is
itself supported on the bottom eigenspace. -/
theorem trial_and_components {D : Set E} (dense : Dense D)
    {ρ η : E →L[ℝ] ℝ} {ρn : ℕ → E →L[ℝ] ℝ} {b : Motion E} {bn : ℕ → Motion E}
    (hn : ∀ n, ‖ρn n‖ ≤ 1)
    (hρ : ∀ X ∈ D, Tendsto (fun n => ρn n X) atTop (𝓝 (ρ X)))
    (dyn : ∀ A ∈ D, ∀ t, Tendsto (fun n => (bn n).act t A) atTop (𝓝 (b.act t A)))
    (bot : ∀ A ∈ D, ∀ᶠ n in atTop, Bottom (bn n) (ρn n) A)
    {L : ℝ} (lp : 0 ≤ L)
    (sites : ∀ Z ∈ D, SiteLimits L 1 0 (ρ (square Z))
      (η (square Z)) (η (square Z)) (η (square Z)) (η (square Z)))
    (ev : S → E →L[ℝ] ℝ) (cont : ∀ X, Continuous fun s => ev s X)
    (pos : ∀ s X, 0 ≤ ev s (square X))
    (bary : ∀ X, ∫ s, ev s X ∂μ = η X) :
    Passes b ρ ∧ Passes b η ∧ ∀ᵐ s ∂μ, Passes b (ev s) := by
  have hr := passes_of_bottom dense hn hρ dyn bot
  have cmp : ∀ X, η (square X) ≤ (1+L)^2 * ρ (square X) := by
    refine dense.induction (fun Z hZ => dominate lp (sites Z hZ)) ?_
    have hs : Continuous (square : E → E) := continuous_id.star.mul continuous_id
    exact isClosed_le (η.continuous.comp hs) (continuous_const.mul (ρ.continuous.comp hs))
  have he : Passes b η := by
    intro f hf A
    have h := cmp (smear b f A)
    rw [hr f hf A, mul_zero] at h
    exact le_antisymm h (by
      rw [← bary]
      exact integral_nonneg fun s => pos s _)
  refine ⟨hr, he, ?_⟩
  let test := fun i : {f : ℝ → ℂ // Negative f} × E => square (smear b i.1.val i.2)
  have all := all_zero (μ := μ) (F := fun i s => ev s (test i))
    (fun i => cont (test i)) (fun i s => pos s (smear b i.1.val i.2))
    (fun i => (bary (test i)).trans (he _ i.1.property i.2))
  exact all.mono fun _ hs f hf A => hs (⟨f, hf⟩, A)

#print axioms passes_of_bottom
#print axioms trial_and_components
end NJL.Ground
