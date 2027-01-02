import Planar.Boxes

/-! The three early costs in physical units. In the double cost the factor
P^(-2/α) is the section radius and P^(3-4/α) comes from summing the
closest-pair shells. All three costs are absorbed uniformly for V ≥ 1. -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
namespace Planar

variable (S : System) (D : Sections)

def single (V : ℝ) := (V ^ 36) ^ (1 - 2 / S.α) * (V ^ 3) ^ 10
def double (V : ℝ) :=
  V ^ 6 * (V ^ 3) ^ (-2 / S.α) * (V ^ 3) ^ (3 - 4 / S.α)
def merger (V : ℝ) := V ^ (6 - 12 / S.α) * side S V

theorem early_powers {V : ℝ} (hv : 1 ≤ V) :
    single S V ≤ V ^ (-6 : ℝ) ∧ double S V ≤ V ^ (-3 : ℝ) ∧
      merger S V ≤ V ^ (-3 : ℝ) := by
  have v : 0 < V := lt_of_lt_of_le zero_lt_one hv
  have h := S.pos
  have a := S.sub
  refine ⟨?_, ?_, ?_⟩
  · unfold single
    rw [← Real.rpow_natCast_mul v.le 36, ← pow_mul, ← Real.rpow_natCast V,
      ← Real.rpow_add v]
    apply Real.rpow_le_rpow_of_exponent_le hv
    push_cast
    field_simp
    linarith
  · unfold double
    rw [← Real.rpow_natCast_mul v.le 3, ← Real.rpow_natCast_mul v.le 3,
      ← Real.rpow_natCast V, ← Real.rpow_add v, ← Real.rpow_add v]
    apply Real.rpow_le_rpow_of_exponent_le hv
    push_cast
    field_simp
    linarith
  · unfold merger side
    rw [← Real.rpow_add v]
    apply Real.rpow_le_rpow_of_exponent_le hv
    field_simp
    linarith

structure Early where
  one : Family
  two : Family
  join : Family

variable (E : Early)
def part (P : Family) (f : ℝ → ℝ) : Prop :=
  ∀ᶠ W : ℝ in atTop, ∀ B : Box, volume (P W B) ≤
    ENNReal.ofReal (D.c / 3 * B.h * B.j * f (scale W))

structure EarlyInputs : Prop where
  cover : ∀ᶠ W : ℝ in atTop, ∀ B : Box,
    D.early W B ⊆ (E.one W B ∪ E.two W B) ∪ E.join W B
  one : part D E.one (single S)
  two : part D E.two (double S)
  join : part D E.join (merger S)

theorem stops_of_parts (i : EarlyInputs S D E) :
    Charge D D.early (fun V => V ^ (-3 : ℝ)) := by
  have ht : Tendsto scale atTop atTop := tendsto_rpow_atTop (by positivity : 0 < (36 : ℝ)⁻¹)
  filter_upwards [i.cover, i.one, i.two, i.join, ht.eventually (eventually_ge_atTop 1)]
    with W hc h1 h2 h3 hv B
  obtain ⟨a,b,c⟩ := early_powers S hv
  have a' := a.trans (Real.rpow_le_rpow_of_exponent_le hv (show (-6 : ℝ) ≤ -3 by norm_num))
  let X := D.c / 3 * B.h * B.j
  let Y := scale W ^ (-3 : ℝ)
  have x : 0 ≤ X := (mul_pos (mul_pos (div_pos D.pos (by norm_num)) B.hp) B.jp).le
  have xy : 0 ≤ X * Y := mul_nonneg x (Real.rpow_nonneg (by linarith) _)
  have bound (P : Set Phase) (f : ℝ)
      (he : volume P ≤ ENNReal.ofReal (X * f)) (hf : f ≤ Y) :
      volume P ≤ ENNReal.ofReal (X * Y) :=
    he.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hf x))
  apply le_trans (measure_mono (hc B))
  apply le_trans (measure_union_le _ _)
  apply le_trans (add_le_add (measure_union_le _ _) le_rfl)
  apply le_trans (add_le_add (add_le_add (bound _ _ (h1 B) a')
    (bound _ _ (h2 B) b)) (bound _ _ (h3 B) c))
  rw [← ENNReal.ofReal_add xy xy, ← ENNReal.ofReal_add (add_nonneg xy xy) xy]
  apply ENNReal.ofReal_le_ofReal
  unfold X Y
  exact le_of_eq (by ring)

theorem slab_of_sections (K : Launch S) (G : Grid)
    (cover : ∀ᶠ W : ℝ in atTop, ∀ B : Box, event S K W B ⊆
      (D.early W B ∪ D.first W B) ∪ D.wide W B)
    (early : EarlyInputs S D E) (first : Charge D D.first (fun V => cost S V 1))
    (wide : WideInputs S D G) : Claim S K :=
  main_of_inputs S K D ⟨cover, stops_of_parts S D E early, first, expansion_of_bins S D G wide⟩

end Planar
#print axioms Planar.slab_of_sections
