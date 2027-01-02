import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Conditional reduction for the uniform joint-slab assertion.
The three sets and their bounds below are inputs, not axioms. -/
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

namespace Planar
noncomputable section
abbrev Plane := ℝ × ℝ
abbrev Five := Fin 5 → Plane
abbrev Phase := (Fin 4 → Plane) × (Fin 4 → Plane)

structure System where
  m : Fin 5 → ℝ
  positive : ∀ i, 0 < m i
  α : ℝ
  pos : 0 < α
  sub : α < 1
  T : ℝ
  horizon : 0 < T

def radius (x : Plane) : ℝ := Real.sqrt (x.1 ^ 2 + x.2 ^ 2)

variable (S : System)

/-- Linear coordinates on the centered space. The constant volume factor
from changing Jacobi basis can be absorbed into the bound. -/
def lift (x : Fin 4 → Plane) : Five :=
  Fin.snoc (α := fun _ => Plane) x
    ((-(S.m 4)⁻¹) • ∑ i, S.m i.castSucc • x i)

def separated (x : Five) : Prop := Function.Injective x

def energy (p : Phase) : ℝ :=
  let x := lift S p.1
  let v := lift S p.2
  (∑ i, S.m i * radius (v i) ^ 2) / 2 -
    (∑ i, ∑ j, if i < j then S.m i * S.m j /
      radius (x i - x j) ^ S.α else 0)

def angular (p : Phase) : ℝ :=
  let x := lift S p.1
  let v := lift S p.2
  ∑ i, S.m i * ((x i).1 * (v i).2 - (x i).2 * (v i).1)

def accel (x : Five) (i : Fin 5) : Plane :=
  ∑ j, if j = i then 0 else
    (S.α * S.m j / radius (x j - x i) ^ (S.α + 2)) • (x j - x i)

def burst (W : ℝ) (p : Phase) : Prop :=
  ∃ (x v : ℝ → Five) (t a b : ℝ), |t| ≤ S.T ∧ 0 ∈ Ioo a b ∧ t ∈ Ioo a b ∧
    x 0 = lift S p.1 ∧ v 0 = lift S p.2 ∧ (∃ i, W < radius (v t i)) ∧
    ∀ s ∈ Ioo a b, separated (x s) ∧ ∀ i,
      HasDerivAt (fun u => x u i) (v s i) s ∧
      HasDerivAt (fun u => v u i) (accel S (x s) i) s

structure Box where
  H : ℝ
  J : ℝ
  h : ℝ
  j : ℝ
  hp : 0 < h
  jp : 0 < j

def slab (B : Box) : Set Phase :=
  {p | energy S p ∈ Ioo B.H (B.H + B.h) ∧ angular S p ∈ Ioo B.J (B.J + B.j)}

structure Launch where
  K : Set Phase
  compact : IsCompact K
  ordinary : ∀ p ∈ K, separated (lift S p.1)

variable (K : Launch S)
def event (W : ℝ) (B : Box) : Set Phase :=
  {p | p ∈ K.K ∧ p ∈ slab S B ∧ burst S W p}

def Claim : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ W : ℝ in atTop, ∀ B : Box,
    volume (event S K W B) ≤
      ENNReal.ofReal (C * B.h * B.j * W ^ (-(1 - S.α) / 36))

def scale (W : ℝ) := W ^ ((36 : ℝ)⁻¹)
def side (V : ℝ) := V ^ (1 + 2 / S.α)
def loss (V : ℝ) := side S V ^ (1 - S.α)
def cost (V : ℝ) (n : ℕ) :=
  V ^ (6 - 12 / S.α) * side S V ^ 2 * loss S V ^ n * (Real.log (side S V)) ^ (n+2)

abbrev Family := ℝ → Box → Set Phase
structure Sections where
  early : Family
  first : Family
  wide : Family
  c : ℝ
  pos : 0 < c

variable (D : Sections)

def Charge (E : Family) (f : ℝ → ℝ) : Prop :=
  ∀ᶠ W : ℝ in atTop, ∀ B : Box,
    volume (E W B) ≤ ENNReal.ofReal (D.c * B.h * B.j * f (scale W))

structure Inputs : Prop where
  cover : ∀ᶠ W : ℝ in atTop, ∀ B : Box, event S K W B ⊆
    (D.early W B ∪ D.first W B) ∪ D.wide W B
  stops : Charge D D.early (fun V => V ^ (-3 : ℝ))
  initial : Charge D D.first (fun V => cost S V 1)
  expansion : Charge D D.wide (fun V => cost S V 2)


private theorem power_budget :
    6 - 12 / S.α + (1 + 2 / S.α) * 2 +
      (1 + 2 / S.α) * (1 - S.α) * 2 + (1 - S.α) ≤ -(1 - S.α) := by
  have hp := S.pos
  field_simp
  nlinarith [sq_nonneg (S.α - 1)]

theorem large_cost : ∀ᶠ V : ℝ in atTop,
    cost S V 1 ≤ cost S V 2 ∧ cost S V 2 ≤ V ^ (-(1 - S.α)) := by
  have a := S.pos
  have b := sub_pos.mpr S.sub
  let k := 1 + 2 / S.α
  have kp : 0 < k := by unfold k; positivity
  have ht : Tendsto (side S) atTop atTop := tendsto_rpow_atTop kp
  have hlog := (isLittleO_log_rpow_rpow_atTop 4 b).bound
    (show 0 < (k ^ 4)⁻¹ by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hlog,
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1)] with V hV hn hL
  change 1 ≤ Real.log (side S V) at hL
  have v : 0 < V := by linarith
  have hside : 1 ≤ side S V := Real.one_le_rpow hV kp.le
  have hF : 1 ≤ loss S V := Real.one_le_rpow hside b.le
  have hs : 0 < side S V := by linarith
  have hf : 0 < loss S V := by linarith
  constructor
  · unfold cost
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hF (by decide))
      (by positivity)) (pow_le_pow_right₀ hL (by decide))
      (pow_nonneg (by linarith) _) (by positivity)
  · have h : (Real.log (side S V)) ^ 4 ≤ V ^ (1 - S.α) := by
      change ‖Real.log V ^ (4 : ℝ)‖ ≤ (k ^ 4)⁻¹ * ‖V ^ (1 - S.α)‖ at hn
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hn
      change (Real.log (V ^ k)) ^ 4 ≤ _
      rw [Real.log_rpow v, mul_pow]
      exact (le_inv_mul_iff₀ (by positivity : 0 < k ^ 4)).mp hn
    unfold cost
    refine le_trans (mul_le_mul_of_nonneg_left h (by positivity)) ?_
    unfold loss side
    rw [← Real.rpow_mul_natCast v.le _ 2,
      ← Real.rpow_mul v.le, ← Real.rpow_mul_natCast v.le _ 2,
      ← Real.rpow_add v, ← Real.rpow_add v, ← Real.rpow_add v]
    push_cast
    exact Real.rpow_le_rpow_of_exponent_le hV (power_budget S)

/-- Set cover, flux bounds and the physical change of scale imply the
uniform joint-slab estimate, including the loss to the logarithms. -/
theorem main_of_inputs (h : Inputs S K D) : Claim S K := by
  refine ⟨3 * D.c, mul_pos (by norm_num) D.pos, ?_⟩
  have ht : Tendsto scale atTop atTop := tendsto_rpow_atTop (by positivity : 0 < (36 : ℝ)⁻¹)
  filter_upwards [h.cover, h.stops, h.initial, h.expansion,
    ht.eventually (large_cost S), ht.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop (0 : ℝ)] with W cov stop first wide cost_le hV hW B
  have a := S.pos
  have e : scale W ^ (-3 : ℝ) ≤ scale W ^ (-(1 - S.α)) :=
    Real.rpow_le_rpow_of_exponent_le hV (by linarith)
  have r : scale W ^ (-(1 - S.α)) = W ^ (-(1 - S.α) / 36) := by
    unfold scale
    rw [← Real.rpow_mul hW]
    congr 1
    ring
  let X := D.c * B.h * B.j
  let Y := scale W ^ (-(1 - S.α))
  have xpos : 0 ≤ X := (mul_pos (mul_pos D.pos B.hp) B.jp).le
  have xy : 0 ≤ X * Y := mul_nonneg xpos (Real.rpow_nonneg (by linarith) _)
  have bound (E : Set Phase) (f : ℝ)
      (he : volume E ≤ ENNReal.ofReal (X * f)) (hf : f ≤ Y) :
      volume E ≤ ENNReal.ofReal (X * Y) :=
    he.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hf xpos))
  apply le_trans (measure_mono (cov B))
  apply le_trans (measure_union_le _ _)
  apply le_trans (add_le_add (measure_union_le _ _) le_rfl)
  refine le_trans (add_le_add (add_le_add (bound _ _ (stop B) e)
    (bound _ _ (first B) (cost_le.1.trans cost_le.2))) (bound _ _ (wide B) cost_le.2)) ?_
  rw [← ENNReal.ofReal_add xy xy, ← ENNReal.ofReal_add (add_nonneg xy xy) xy]
  apply ENNReal.ofReal_le_ofReal
  unfold X Y
  rw [r]
  exact le_of_eq (by ring)
end
end Planar
#print axioms Planar.main_of_inputs
