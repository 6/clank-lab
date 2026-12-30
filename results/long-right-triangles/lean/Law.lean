import Rounding
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
Instantiate the finite expectation interface for a single fixed
conditional law. Existence of such conditional laws is a separate step. -/
open MeasureTheory TriangleRound TriangleLadder TriangleRectangle
namespace Graham
variable {X Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (lab : X → Ω → Color) (meas : ∀ x, Measurable (lab x))

private lemma bit {P : Ω → Prop} [DecidablePred P] (hp : MeasurableSet {w | P w}) :
    Integrable (fun w => ((if P w then 1 else 0 : ℕ) : ℝ)) μ ∧
    (∫ w, ((if P w then 1 else 0 : ℕ) : ℝ) ∂μ) = μ.real {w | P w} := by
  have eq : (fun w => ((if P w then 1 else 0 : ℕ) : ℝ)) =
      Set.indicator {w | P w} (fun _ => (1 : ℝ)) := by
    funext w
    by_cases h : P w <;> simp [Set.indicator,h]
  rw [eq]
  exact ⟨(integrable_const _).indicator hp,integral_indicator_one hp⟩

include meas in
private lemma integrable_count {f : Ω → ℕ} (hf : Count lab f) :
    Integrable (fun w => (f w : ℝ)) μ := by
  induction hf with
  | const n => exact integrable_const _
  | oneSite A i => exact (bit μ (measurableSet_eq_fun (meas A) measurable_const)).1
  | twoSites A B i j =>
    exact (bit μ (P := fun w => lab A w = i ∧ lab B w = j) ((measurableSet_eq_fun (meas A) measurable_const).inter
      (measurableSet_eq_fun (meas B) measurable_const))).1
  | agree A B => exact (bit μ (measurableSet_eq_fun (meas A) (meas B))).1
  | plus _ _ ih jh => simp only [Nat.cast_add]; exact ih.add jh
  | scale n _ ih => simp only [Nat.cast_mul]; exact ih.const_mul _
  | @sub f g _ _ ih jh =>
    have eq (w : Ω) : ((f w - g w : ℕ) : ℝ) = ((f w:ℝ) - g w) ⊔ 0 := by
      rcases le_total (g w) (f w) with a|a
      · rw [Nat.cast_sub a,sup_eq_left.mpr (sub_nonneg.mpr (by exact_mod_cast a))]
      · rw [Nat.sub_eq_zero_of_le a,Nat.cast_zero,sup_eq_right.mpr (sub_nonpos.mpr
          (by exact_mod_cast a))]
    simp only [eq]
    exact (ih.sub jh).sup (integrable_const _)

variable (pairwise : ∀ {x y : X}, x ≠ y → ∀ i j,
  μ.real {w | lab x w = i ∧ lab y w = j} =
    μ.real {w | lab x w = i} * μ.real {w | lab y w = j})
include meas pairwise in
/-- Marginals are the actual single-site probabilities. -/
theorem fixed_law : ∃ L : Law Ω X ℝ, L.lab = lab ∧
    ∀ x i, L.p x i = μ.real {w | lab x w = i} := by
  have one (x : X) (i : Color) := (bit μ (measurableSet_eq_fun (meas x)
    (measurable_const (a := i)))).2
  refine ⟨⟨lab, fun f => ∫ w, (f w:ℝ) ∂μ, ?_, ?_, ?_, ?_⟩,rfl,one⟩
  · intro f g cf cg
    simp only [Nat.cast_add]
    exact integral_add (integrable_count μ lab meas cf) (integrable_count μ lab meas cg)
  · intro f g cf cg h
    exact integral_mono (integrable_count μ lab meas cf) (integrable_count μ lab meas cg)
      (fun w => Nat.cast_le.mpr (h w))
  · simp
  · intro x y ne i j
    unfold hit pair
    rw [one x i,one y j,← pairwise ne]
    exact (bit μ (P := fun w => lab x w = i ∧ lab y w = j) ((measurableSet_eq_fun (meas x) measurable_const).inter
      (measurableSet_eq_fun (meas y) measurable_const))).2

/-- Directly in terms of probabilities
under one common law. The orientation is absorbed into the sign of h. -/
theorem round_probability {E : Subfield ℂ} (labels : E → Ω → Color)
    (hm : ∀ x, Measurable (labels x))
    (hp : ∀ {x y : E}, x ≠ y → ∀ i j,
      μ.real {w | labels x w = i ∧ labels y w = j} =
      μ.real {w | labels x w = i} * μ.real {w | labels y w = j})
    {z : E} {h : ℝ} (hz : (z:ℂ) = Complex.I * h) (hh : h ≠ 0)
    (avoid : ∀ (a s : E), ‖(s:ℂ)‖ = 1 → ∀ w : E, w = z ∨ w = -z →
      ∀ ω, labels a ω = labels (a+s) ω → labels a ω ≠ labels (a+w*s) ω)
    (half : ∀ (a s : E), ‖(s:ℂ)‖ = 1 → ∀ w : E, w = z ∨ w = -z → ∀ c,
      μ.real {ω | labels a ω = c} = 1/2 → μ.real {ω | labels (a+s) ω = c} = 1/2 →
      μ.real {ω | labels (a+w*s) ω = c} ≠ 1/2)
    (x t : E) (ht : ‖(t:ℂ)‖ = 1) :
    Law.Clean (fun a => Law.choose (fun c => μ.real {ω | labels a ω = c}))
      x (x+t) (x+z*t) (x+t+z*t) := by
  obtain ⟨L,eq,marg⟩ := fixed_law μ labels hm hp
  have id (a : E) : L.p a = fun c => μ.real {ω | labels a ω = c} := funext (marg a)
  have r := rectangle_rule L hz hh (by rw [eq]; exact avoid) (by
    intro a s hs w hw c
    rw [marg,marg,marg]
    intro ha hb hc
    exact half a s hs w hw c (by linarith) (by linarith) (by linarith)) x t ht
  unfold Law.rounded at r
  simpa only [id] using r

#print axioms fixed_law
#print axioms round_probability
end Graham
