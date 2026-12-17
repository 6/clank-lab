import Mathlib.Algebra.Group.Center
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Field.Defs

/-!
# Extending a ring hom through a central localization

`f : R →+* D` is injective into a division ring and every element of `D`
is a central fraction `(f z)⁻¹ * f a` with `z` central and nonzero.
If `g : R →+* B` sends nonzero central elements to central units, then
`g` extends along `f`.  `φ x` is the unique `y` with `g z * y = g a`.
-/

namespace ExtendHom

variable {R B D : Type*} [Ring R] [Ring B] [DivisionRing D]

theorem extend_hom (f : R →+* D) (hf : Function.Injective f)
    (hfrac : ∀ x : D, ∃ a z : R, z ∈ Set.center R ∧ z ≠ 0 ∧ f a = f z * x)
    (g : R →+* B)
    (hg : ∀ z : R, z ∈ Set.center R → z ≠ 0 → g z ∈ Set.center B ∧ IsUnit (g z)) :
    ∃ φ : D →+* B, ∀ a : R, φ (f a) = g a := by
  classical
  -- basic facts
  have comm : ∀ {z : R}, z ∈ Set.center R → ∀ a : R, z * a = a * z :=
    fun hz a => ((Set.mem_center_iff.mp hz).comm a).eq
  have commB : ∀ {z : R}, z ∈ Set.center R → z ≠ 0 → ∀ b : B, g z * b = b * g z :=
    fun hz hz0 b => ((Set.mem_center_iff.mp (hg _ hz hz0).1).comm b).eq
  have fne : ∀ {z : R}, z ≠ 0 → f z ≠ 0 := fun hz h =>
    hz (hf (by rw [h, map_zero]))
  have cancelB : ∀ {z : R}, z ∈ Set.center R → z ≠ 0 → ∀ {b c : B},
      g z * b = g z * c → b = c := fun hz hz0 _ _ h =>
    (hg _ hz hz0).2.mul_left_cancel h
  have mulC : ∀ {z w : R}, z ∈ Set.center R → w ∈ Set.center R →
      z * w ∈ Set.center R := fun hz hw => Set.mul_mem_center hz hw
  have mulNZ : ∀ {z w : R}, z ≠ 0 → w ≠ 0 → z * w ≠ 0 := fun hz hw h => by
    have := congrArg f h
    rw [map_mul, map_zero] at this
    exact mul_ne_zero (fne hz) (fne hw) this
  -- f z is central in D
  have fcomm : ∀ {z : R}, z ∈ Set.center R → z ≠ 0 → ∀ x : D, f z * x = x * f z := by
    intro z hz hz0 x
    obtain ⟨a, w, hw, hw0, hx⟩ := hfrac x
    apply mul_left_cancel₀ (fne hw0)
    calc f w * (f z * x) = f z * (f w * x) := by
            rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, comm hz]
      _ = f (z * a) := by rw [← hx, map_mul]
      _ = f (a * z) := by rw [comm hz]
      _ = f w * (x * f z) := by rw [map_mul, hx, mul_assoc]
  -- the chosen value
  choose a z hz hz0 hx using hfrac
  obtain ⟨φ, hφ0⟩ : ∃ φ : D → B, ∀ x, g (z x) * φ x = g (a x) := by
    refine ⟨fun x => ↑((hg _ (hz x) (hz0 x)).2.unit⁻¹) * g (a x), fun x => ?_⟩
    rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]
  -- any representation determines φ x
  have key : ∀ (x : D) (b w : R), w ∈ Set.center R → w ≠ 0 → f b = f w * x →
      g w * φ x = g b := by
    intro x b w hw hw0 hb
    have hrel : z x * b = w * a x := by
      apply hf
      rw [map_mul, map_mul, hb, hx x, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
        comm (hz x)]
    apply cancelB (hz x) (hz0 x)
    calc g (z x) * (g w * φ x) = g w * (g (z x) * φ x) := by
            rw [← mul_assoc, commB (hz x) (hz0 x) (g w), mul_assoc]
      _ = g (z x) * g b := by rw [hφ0, ← map_mul, ← map_mul, hrel]
  have one_ne : (1 : R) ≠ 0 := fun h => one_ne_zero (by rw [← map_one f, h, map_zero] : (1 : D) = 0)
  have c1 : (1 : R) ∈ Set.center R := Set.one_mem_center
  refine ⟨{ toFun := φ, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, ?_⟩
  · have := key 1 1 1 c1 one_ne (by simp)
    simpa using this
  · intro x y
    have hxy : f (a x * a y) = f (z x * z y) * (x * y) := by
      rw [map_mul, map_mul, hx x, hx y, mul_assoc, mul_assoc, ← mul_assoc x,
        ← fcomm (hz y) (hz0 y) x, mul_assoc]
    have h := key (x * y) _ _ (mulC (hz x) (hz y)) (mulNZ (hz0 x) (hz0 y)) hxy
    apply cancelB (mulC (hz x) (hz y)) (mulNZ (hz0 x) (hz0 y))
    rw [h]
    symm
    calc g (z x * z y) * (φ x * φ y) = g (z x) * (g (z y) * φ x) * φ y := by
            rw [map_mul]; simp only [mul_assoc]
      _ = g (z x) * (φ x * g (z y)) * φ y := by rw [commB (hz y) (hz0 y) (φ x)]
      _ = (g (z x) * φ x) * (g (z y) * φ y) := by simp only [mul_assoc]
      _ = g (a x * a y) := by rw [hφ0, hφ0, map_mul]
  · have := key 0 0 1 c1 one_ne (by simp)
    simpa using this
  · intro x y
    have hxy : f (z y * a x + z x * a y) = f (z x * z y) * (x + y) := by
      rw [map_add, map_mul, map_mul, map_mul, hx x, hx y, mul_add, ← mul_assoc,
        ← mul_assoc, ← map_mul, ← map_mul, comm (hz x) (z y)]
    have h := key (x + y) _ _ (mulC (hz x) (hz y)) (mulNZ (hz0 x) (hz0 y)) hxy
    apply cancelB (mulC (hz x) (hz y)) (mulNZ (hz0 x) (hz0 y))
    rw [h]
    symm
    calc g (z x * z y) * (φ x + φ y)
          = g (z x) * g (z y) * φ x + g (z x) * g (z y) * φ y := by rw [map_mul, mul_add]
      _ = g (z y) * (g (z x) * φ x) + g (z x) * (g (z y) * φ y) := by
            congr 1
            · rw [commB (hz x) (hz0 x) (g (z y)), mul_assoc]
            · rw [mul_assoc]
      _ = g (z y * a x + z x * a y) := by rw [hφ0, hφ0, map_add, map_mul, map_mul]
  · intro b
    have := key (f b) b 1 c1 one_ne (by simp)
    simpa using this

end ExtendHom

#print axioms ExtendHom.extend_hom
