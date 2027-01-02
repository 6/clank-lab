import Components
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! A realization of the selection and component laws on an actual
probability space. The hypotheses on the spectral measures are separate. -/
namespace NJL
open Filter MeasureTheory Topology
variable {S : Type} [MeasurableSpace S] (μ : Measure S)

theorem lim_real {u : ℕ → ℝ} {a : ℝ} :
    Lim u a ↔ Tendsto u atTop (𝓝 a) := by
  rw [Metric.tendsto_atTop]
  unfold Lim
  refine forall_congr' fun ε => forall_congr' fun _ => exists_congr fun N =>
    forall_congr' fun n => forall_congr' fun _ => ?_
  rw [Real.dist_eq, abs_lt]
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

def Dominated (u : ℕ → S → ℝ) : Prop :=
  ∃ b : S → ℝ, Integrable b μ ∧ (∀ n, AEStronglyMeasurable (u n) μ) ∧
    ∀ n, ∀ᵐ x ∂μ, ‖u n x‖ ≤ b x

noncomputable def lawOfMeasure : Law S ℝ where
  full P := ∀ᵐ x ∂μ, P x
  avg f := ∫ x, f x ∂μ
  good f := Integrable f μ
  test := Dominated μ
  mono hp h := hp.mono h
  inter hp hq := hp.and hq
  nonpos f _ h := integral_nonpos_of_ae h
  dct u test conv := by
    obtain ⟨b, hb, hm, hd⟩ := test
    have pick (x : S) : ∃ y, Converges u x → Lim (fun n => u n x) y := by
      by_cases hc : Converges u x
      · obtain ⟨y, hy⟩ := hc
        exact ⟨y, fun _ => hy⟩
      · exact ⟨0, fun e => False.elim (hc e)⟩
    choose f hf using pick
    have hlim : ∀ᵐ x ∂μ, Lim (fun n => u n x) (f x) := conv.mono hf
    have ht : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (f x)) :=
      hlim.mono fun _ h => lim_real.mp h
    exact ⟨f, ⟨aestronglyMeasurable_of_tendsto_ae _ hm ht,
      hasFiniteIntegral_of_dominated_convergence hb.hasFiniteIntegral hd ht⟩, hlim,
      lim_real.mpr (tendsto_integral_of_dominated_convergence b hm hb hd ht)⟩

private def code : Word → List ℕ
  | .nil => []
  | .ax w => 0 :: code w
  | .pl w => 1 :: code w
  | .mi w => 2 :: code w
  | .tr w => 3 :: code w

private def decode : List ℕ → Word
  | [] => .nil
  | 0 :: l => .ax (decode l)
  | 1 :: l => .pl (decode l)
  | 2 :: l => .mi (decode l)
  | _ :: l => .tr (decode l)

private theorem code_left : Function.LeftInverse decode code := by
  intro w
  induction w <;> simp_all [decode, code]

theorem integralOfMeasure : NJL.Integral (lawOfMeasure μ) where
  pos f _ h := integral_nonneg h
  zero f _ h := integral_eq_zero_of_ae h
  vanishes f hf hn he := (integral_eq_zero_iff_of_nonneg hn hf).mp he
  many P h := by
    let : Countable Word := code_left.injective.countable
    change ∀ᵐ t ∂μ, ∀ w n, P w n t
    exact ae_all_iff.mpr fun w => ae_all_iff.mpr (h w)

#print axioms lawOfMeasure
#print axioms integralOfMeasure
end NJL

namespace NJL
open MeasureTheory ProbabilityTheory Filter Topology Channel
variable {S K : Type} [MeasurableSpace S] [MeasurableSpace K] [MetricSpace K] [BorelSpace K]
variable (μ : Measure S) [IsProbabilityMeasure μ]

/-- Weak barycentre against bounded continuous functions identifies the mixture. -/
theorem mixture_of_continuous (κ : Kernel S K) [IsMarkovKernel κ]
    (ν : Measure K) [IsProbabilityMeasure ν]
    (h : ∀ F : BoundedContinuousFunction K ℝ, ∫ z, F z ∂ν = ∫ t, ∫ z, F z ∂κ t ∂μ) :
    ν = κ ∘ₘ μ := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  have hf := F.integrable (κ ∘ₘ μ)
  rw [h F, Measure.comp_eq_comp_const_apply]
  rw [Measure.comp_eq_comp_const_apply] at hf
  exact (Kernel.integral_comp hf).symm

/-- Each channel has its own spectral kernel, on one common state space.
Only convergence in the unconditional laws and weak barycentres are needed.
The ground-state support and finite-volume covariance are model inputs. -/
theorem selection_of_measures {C : Type} [Lean.Grind.CommRing C]
    {G : S → Prop} {m : LocalMeans S ℝ} {B : Readout S C ℝ} {i c s l : C} {k p M : ℝ}
    (κ : Channel → Kernel S K) [∀ j, IsMarkovKernel (κ j)]
    (ν : Channel → Measure K) [∀ j, IsProbabilityMeasure (ν j)]
    (u : Channel → ℕ → BoundedContinuousFunction K ℝ)
    (cov : Covariance G m B i c s l k)
    (pure : ∀ᵐ t ∂μ, G t)
    (weak : ∀ j (F : BoundedContinuousFunction K ℝ),
      ∫ z, F z ∂ν j = ∫ t, ∫ z, F z ∂κ j t ∂μ)
    (eval : ∀ j t n, m j n t = ∫ z, u j n z ∂κ j t)
    (bound : ∀ j n z, ‖u j n z‖ ≤ M)
    (first : ∀ n, ∫ z, u sOne n z ∂ν sOne = p)
    (pos : 0 < p)
    (ergodic : ∀ j, ∀ᵐ z ∂ν j, ∃ a, Tendsto (fun n => u j n z) atTop (𝓝 a)) :
    Claim G m := by
  refine main_of_inputs (μ := lawOfMeasure μ) (ν := fun j => lawOfMeasure (ν j))
    (cond := fun j t => lawOfMeasure (κ j t)) (u := fun j n z => u j n z)
    (borel := fun E => MeasurableSet {z | E z}) (p := p) (k := k)
    ⟨pure, ?_, pos, ?_, eval, ?_, ?_, ?_, ?_, symmetries_of_covariance cov⟩
  · intro n
    change ∫ t, m sOne n t ∂μ = p
    simp_rw [eval]
    exact (weak sOne (u sOne n)).symm.trans (first n)
  · refine ⟨fun _ => M, integrable_const M, ?_, ?_⟩
    · intro n
      have hf := (u sOne n).integrable (κ sOne ∘ₘ μ)
      rw [Measure.comp_eq_comp_const_apply] at hf
      have he : m sOne n = fun t => ∫ z, u sOne n z ∂κ sOne t :=
        funext fun t => eval sOne t n
      rw [he]
      exact hf.integral_comp.aestronglyMeasurable
    · intro n
      apply ae_of_all
      intro t
      rw [eval]
      simpa using norm_integral_le_of_norm_le_const
        (ae_of_all (κ sOne t) (bound sOne n))
  · intro j t
    exact ⟨fun _ => M, integrable_const M, fun n =>
      ((u j n).integrable (κ j t)).aestronglyMeasurable,
      fun n => ae_of_all _ (bound j n)⟩
  · intro j E _ h
    change ∀ᵐ z ∂ν j, E z at h
    rw [mixture_of_continuous μ (κ j) (ν j) (weak j)] at h
    exact Measure.ae_ae_of_ae_comp h
  · intro j
    simpa only [Converges, lim_real] using measurableSet_exists_tendsto
      (l := atTop) (f := fun n z => u j n z) (fun n => (u j n).continuous.measurable)
  · intro j
    exact (ergodic j).mono fun _ h => ⟨h.choose, lim_real.mpr h.choose_spec⟩

#print axioms mixture_of_continuous
#print axioms selection_of_measures
end NJL

namespace NJL
open MeasureTheory Filter Topology
variable {S : Type} [MeasurableSpace S] (μ : Measure S)

/-- The pointwise output of scalar concentration in a component. -/
def ScalarTest (r : ℝ) (v : S → Means ℝ) (f : ℕ → S → ℝ) : Prop :=
  Dominated μ f ∧ ∀ᵐ t ∂μ, Tendsto (fun n => f n t) atTop
    (𝓝 (max ((v t).a - r) 0 ^ 2 * max ((v t).d - r) 0 ^ 2))

theorem detect_real (r : ℝ) (v : Means ℝ) :
    detect r v = max (v.a - r) 0 ^ 2 * max (v.d - r) 0 ^ 2 := by
  by_cases b : Below r v
  · rw [detect, ite_eq_left b]
    rcases b with ha | hd
    · simp [max_eq_right (sub_nonpos.mpr ha)]
    · simp [max_eq_right (sub_nonpos.mpr hd)]
  · rw [detect, ite_eq_right b]
    unfold Below at b
    rw [max_eq_left (sub_nonneg.mpr (by grind)),
      max_eq_left (sub_nonneg.mpr (by grind))]

theorem reading_of_scalar {r : ℝ} {v : S → Means ℝ} {f : ℕ → S → ℝ}
    (x : ScalarTest μ r v f) :
    Integrable (fun t => detect r (v t)) μ ∧
      Lim (fun n => ∫ t, f n t ∂μ) (reading (lawOfMeasure μ) r v) := by
  obtain ⟨⟨b, hb, hm, hd⟩, ht⟩ := x
  simp_rw [← detect_real] at ht
  exact ⟨⟨aestronglyMeasurable_of_tendsto_ae _ hm ht,
    hasFiniteIntegral_of_dominated_convergence hb.hasFiniteIntegral hd ht⟩,
    lim_real.mpr (tendsto_integral_of_dominated_convergence b hm hb hd ht)⟩

/-- The finite-volume comparison for each local test and the four
componentwise limits. Here n indexes the threshold, m the local cube.
The torus volume varies inside LocalProbe at fixed n,m,w. -/
def Comparisons (v : S → Means ℝ) (k : ℝ) (r h s : ℕ → ℝ) : Prop :=
  ∀ (w : Word) n, ∃ (C : ℝ) (f g l u : ℕ → S → ℝ), 0 < C ∧
    ScalarTest μ (r n) v f ∧
    ScalarTest μ (r n) (fun t => tilted (h n) (s n) (v t)) g ∧
    ScalarTest μ (r n) (fun t => tilted (h n) (-s n) (v t)) l ∧
    ScalarTest μ (r n) (fun t => w.move k (v t)) u ∧
    ∀ m, LocalProbe (h n) (s n) C (∫ t, f m t ∂μ) (∫ t, g m t ∂μ)
      (∫ t, l m t ∂μ) (∫ t, u m t ∂μ)

/-- G may include purity, the ground-state condition and convergence of
the actual means. A measurable subset of strictly positive measure
consists entirely of components satisfying G with both signs positive. -/
theorem components_of_measures {G : S → Prop} {v : S → Means ℝ}
    {k M : ℝ} {r h s : ℕ → ℝ}
    (pure : ∀ᵐ t ∂μ, G t)
    (ma : Measurable (fun t => (v t).a)) (md : Measurable (fun t => (v t).d))
    (first : Integrable (fun t => (v t).a) μ) (signal : 0 < ∫ t, (v t).a ∂μ)
    (bound : ∀ᵐ t ∂μ, Bounded M (v t))
    (kp : 0 < k) (rp : ∀ n, 0 < r n) (tends : Tendsto r atTop (𝓝 0))
    (hp : ∀ n, 0 ≤ h n) (lt : ∀ n, h n < 1) (sp : ∀ n, 0 ≤ s n)
    (small : ∀ n, M * s n ≤ r n) (comp : Comparisons μ v k r h s) :
    ∃ E : Set S, MeasurableSet E ∧ 0 < μ E ∧
      ∀ t ∈ E, G t ∧ 0 < (v t).a ∧ 0 < (v t).d := by
  have x : Components (lawOfMeasure μ) v M k r h s := by
    refine ⟨integralOfMeasure μ, first, signal, bound, kp, rp, lim_real.mpr tends,
      hp, lt, sp, small, ?_, ?_, ?_, ?_⟩
    · intro w n
      obtain ⟨_, _, _, _, _, _, _, _, _, hu, _⟩ := comp w n
      exact (reading_of_scalar μ hu).1
    · intro n
      obtain ⟨_, _, _, _, _, _, _, hg, _⟩ := comp .nil n
      exact (reading_of_scalar μ hg).1
    · intro n
      obtain ⟨_, _, _, _, _, _, _, _, hl, _⟩ := comp .nil n
      exact (reading_of_scalar μ hl).1
    · intro w n
      obtain ⟨C, f, g, l, u, cp, hf, hg, hl, hu, probes⟩ := comp w n
      exact ⟨C, _, _, _, _, cp, (reading_of_scalar μ hf).2, (reading_of_scalar μ hg).2,
        (reading_of_scalar μ hl).2, (reading_of_scalar μ hu).2, probes⟩
  obtain ⟨N, sub, ms, null⟩ := exists_measurable_superset_of_null (ae_iff.mp pure)
  let E := Nᶜ ∩ ({t | 0 < (v t).a} ∩ {t | 0 < (v t).d})
  refine ⟨E, ms.compl.inter ((measurableSet_lt measurable_const ma).inter
    (measurableSet_lt measurable_const md)), ?_, ?_⟩
  · by_contra! hn
    have h0 : μ E = 0 := nonpos_iff_eq_zero.mp hn
    have avoid : ∀ᵐ t ∂μ, t ∉ E := by simpa [ae_iff] using h0
    have off : ∀ᵐ t ∂μ, t ∉ N := by simpa [ae_iff] using null
    apply coexistence x
    apply (avoid.and off).mono
    rintro t ⟨hE, hN⟩
    by_cases a : 0 < (v t).a
    · exact Or.inr (le_of_not_gt fun d => hE ⟨hN, a, d⟩)
    · exact Or.inl (le_of_not_gt a)
  · rintro t ⟨hN, signs⟩
    exact ⟨Classical.byContradiction (fun b => hN (sub b)), signs⟩

#print axioms reading_of_scalar
#print axioms components_of_measures
end NJL
