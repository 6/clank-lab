import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Probe

/- Two moments of a signed particle density on the full energy line. -/
abbrev Density := ℝ → ℝ

def mass (f : Density) : ℝ := ∫ e, f e
def heat (f : Density) : ℝ := ∫ e, e * f e

structure Regular (f : Density) : Prop where
  meas : Measurable f
  m0 : Integrable f
  m1 : Integrable (fun e => e * f e)

variable {f g : Density} {S : Set ℝ}

def times (c : ℝ) (f : Density) : Density := fun e => c * f e

theorem Regular.times (hf : Regular f) (c : ℝ) : Regular (Probe.times c f) := by
  refine ⟨measurable_const.mul hf.meas, hf.m0.const_mul c, ?_⟩
  simpa only [Probe.times, mul_left_comm c] using hf.m1.const_mul c

theorem Regular.plus (hf : Regular f) (hg : Regular g) : Regular (f + g) := by
  refine ⟨hf.meas.add hg.meas, hf.m0.add hg.m0, ?_⟩
  simp only [Pi.add_apply, mul_add]
  exact hf.m1.add hg.m1

theorem Regular.cut (hf : Regular f) (hS : MeasurableSet S) : Regular (S.indicator f) := by
  refine ⟨hf.meas.indicator hS, hf.m0.indicator hS, ?_⟩
  have h : (fun e => e * S.indicator f e) = S.indicator (fun e => e * f e) := by
    funext e
    by_cases he : e ∈ S <;> simp [he]
  rw [h]
  exact hf.m1.indicator hS

theorem mass_add (hf : Regular f) (hg : Regular g) : mass (f + g) = mass f + mass g :=
  integral_add hf.m0 hg.m0

theorem heat_add (hf : Regular f) (hg : Regular g) : heat (f + g) = heat f + heat g := by
  simp only [heat, Pi.add_apply, mul_add]
  exact integral_add hf.m1 hg.m1

theorem mass_times (c : ℝ) (f : Density) : mass (times c f) = c * mass f :=
  integral_const_mul c f

theorem heat_times (c : ℝ) (f : Density) : heat (times c f) = c * heat f := by
  simp only [heat, times, mul_left_comm _ c, integral_const_mul]

def center (q : ℝ) (f : Density) : Density := fun e => (e - q) * f e

theorem Regular.center (hf : Regular f) (q : ℝ) : Integrable (Probe.center q f) := by
  unfold Probe.center
  simp only [sub_mul]
  exact hf.m1.sub (hf.m0.const_mul q)

theorem center_eq (q : ℝ) (hf : Regular f) :
    mass (center q f) = heat f - q * mass f := by
  simp only [mass, center, heat, sub_mul]
  rw [integral_sub hf.m1 (hf.m0.const_mul q), integral_const_mul]

theorem center_mono {q : ℝ} (hf : Regular f) (hg : Regular g)
    (h : ∀ e, (e-q) * f e ≤ (e-q) * g e) :
    heat f - q * mass f ≤ heat g - q * mass g := by
  rw [← center_eq q hf, ← center_eq q hg]
  exact integral_mono (hf.center q) (hg.center q) h

theorem center_pos {q : ℝ} (hf : Regular f) (hm : 0 < mass f)
    (h : ∀ e, 0 ≤ (e-q) * f e) (hq : f q = 0) :
    q * mass f < heat f := by
  have hn : 0 ≤ center q f := h
  have hi : 0 ≤ mass (center q f) := integral_nonneg hn
  have hp : 0 < mass (center q f) := by
    refine lt_of_le_of_ne hi ?_
    intro hz
    have hz' := (integral_eq_zero_iff_of_nonneg hn (hf.center q)).mp hz.symm
    have hzero : f =ᵐ[volume] 0 := by
      filter_upwards [hz'] with e he
      change (e - q) * f e = 0 at he
      rcases mul_eq_zero.mp he with ht | ht
      · rw [sub_eq_zero.mp ht]
        exact hq
      · exact ht
    have : mass f = 0 := by
      unfold mass
      rw [integral_congr_ae hzero]
      simp
    exact (ne_of_gt hm) this
  rw [center_eq q hf] at hp
  exact sub_pos.mp hp

end Probe
