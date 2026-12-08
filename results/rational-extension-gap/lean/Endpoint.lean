import Factors
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

namespace FieldGap

variable {F J : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Fintype J]

/-- A convex combination of base points lifts to a combination of their two
endpoint columns at every requested height in its fiber. The two weights at
each vertex sum to its original weight, even when a width vanishes. -/
theorem endpoint_weights (c w : J → F) (hc : ∀ j, 0 ≤ c j) (hw : ∀ j, 0 ≤ w j)
    (y : F) (lo : 0 ≤ y) (hi : y ≤ ∑ j, c j * w j) :
    ∃ l u : J → F, (∀ j, 0 ≤ l j ∧ 0 ≤ u j ∧ l j + u j = c j) ∧
      (∑ j, u j * w j) = y := by
  let width := ∑ j, c j * w j
  have nn : 0 ≤ width := Finset.sum_nonneg (fun j _ => mul_nonneg (hc j) (hw j))
  rcases nn.eq_or_lt with hz | hp
  · have zy : y = 0 := le_antisymm (hi.trans hz.ge) lo
    exact ⟨c,fun _ => 0,fun j => by simp [hc j],by simp [zy]⟩
  · let θ := y / width
    have hn : 0 ≤ θ := div_nonneg lo hp.le
    have hu : θ ≤ 1 := (div_le_one hp).mpr hi
    refine ⟨fun j => (1-θ)*c j,fun j => θ*c j,
      fun j => ⟨mul_nonneg (sub_nonneg.mpr hu) (hc j),mul_nonneg hn (hc j),by change (1-θ)*c j + θ*c j = c j; rw [sub_mul,one_mul,sub_add_cancel]⟩,?_⟩
    simp only [mul_assoc,← Finset.mul_sum]
    exact div_mul_cancel₀ y hp.ne'

end FieldGap
