import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Group.Center
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Basic.Complex.Basic

namespace Width.Division

variable {R D : Type*} [Ring R] [Algebra ℂ R] [DivisionRing D] [Algebra ℂ D]

/-- Membership in the center of R is detected by the image in D. -/
theorem mem_center_iff_image (ι : R →ₐ[ℂ] D) (hι : Function.Injective ι)
    (hden : ∀ x : D, ∃ a z : R, z ∈ Set.center R ∧ z ≠ 0 ∧ ι a = ι z * x)
    (r : R) : r ∈ Set.center R ↔ ι r ∈ Set.center D := by
  constructor
  · intro hr
    rw [Semigroup.mem_center_iff] at hr ⊢
    intro x
    obtain ⟨a, z, hz, hz0, hax⟩ := hden x
    rw [Semigroup.mem_center_iff] at hz
    have hιz : ι z ≠ 0 := by
      intro h; exact hz0 (hι (by rw [h, map_zero]))
    have hx : x = (ι z)⁻¹ * ι a := by
      rw [hax, ← mul_assoc, inv_mul_cancel₀ hιz, one_mul]
    -- ι r commutes with ι z, hence with its inverse, and with ι a
    have hcz : ι r * ι z = ι z * ι r := by
      rw [← map_mul, ← map_mul, hz r]
    have hca : ι a * ι r = ι r * ι a := by
      rw [← map_mul, ← map_mul, hr a]
    have hczi : ι r * (ι z)⁻¹ = (ι z)⁻¹ * ι r := by
      have := (Commute.inv_right₀ (a := ι r) (b := ι z) hcz)
      exact this.eq
    rw [hx, mul_assoc, hca, ← mul_assoc, ← hczi, mul_assoc]
  · intro hr
    rw [Semigroup.mem_center_iff] at hr ⊢
    intro g
    apply hι
    rw [map_mul, map_mul, hr (ι g)]

/-- Clearing the central denominator of a noncentral element with
central square. -/
theorem exists_noncentral_sq_central (ι : R →ₐ[ℂ] D) (hι : Function.Injective ι)
    (hden : ∀ x : D, ∃ a z : R, z ∈ Set.center R ∧ z ≠ 0 ∧ ι a = ι z * x)
    (h : ∃ x : D, x ∉ Set.center D ∧ x ^ 2 ∈ Set.center D) :
    ∃ a : R, a ∉ Set.center R ∧ a ^ 2 ∈ Set.center R ∧ a ^ 2 ≠ 0 := by
  obtain ⟨x, hxc, hx2⟩ := h
  obtain ⟨a, z, hz, hz0, hax⟩ := hden x
  have hiff := mem_center_iff_image ι hι hden
  have hιzc : ι z ∈ Set.center D := (hiff z).1 hz
  have hιz : ι z ≠ 0 := by
    intro h; exact hz0 (hι (by rw [h, map_zero]))
  have hx0 : x ≠ 0 := by
    rintro rfl; exact hxc (Set.zero_mem_center)
  have hcomm : x * ι z = ι z * x := ((Semigroup.mem_center_iff.mp hιzc) x)
  have hsq : ι (a ^ 2) = ι (z ^ 2) * x ^ 2 := by
    rw [map_pow, map_pow, hax, pow_two, pow_two, pow_two, mul_assoc, ← mul_assoc x,
      hcomm, mul_assoc, ← mul_assoc]
  refine ⟨a, ?_, ?_, ?_⟩
  · intro ha
    apply hxc
    have hιa : ι a ∈ Set.center D := (hiff a).1 ha
    have hx : x = (ι z)⁻¹ * ι a := by
      rw [hax, ← mul_assoc, inv_mul_cancel₀ hιz, one_mul]
    rw [hx]
    exact Set.mul_mem_center (Set.inv_mem_center hιzc) hιa
  · rw [hiff, hsq]
    exact Set.mul_mem_center ((hiff _).1 (by rw [pow_two]; exact Set.mul_mem_center hz hz)) hx2
  · intro h0
    have : ι (a ^ 2) = 0 := by rw [h0, map_zero]
    rw [hsq, map_pow] at this
    exact (mul_ne_zero (pow_ne_zero 2 hιz) (pow_ne_zero 2 hx0)) this

end Width.Division
