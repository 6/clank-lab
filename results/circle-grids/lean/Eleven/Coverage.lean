import Eleven.Ends
import Eleven.Rigidity
import Deductions

/-! The statements about eleven disks as the paper prints them. -/
namespace Eleven
open Rectangle Rectangle.Deductions

/-- Positions of the centers in any packing no larger in area than the staggered one. -/
theorem near {a b : ℝ} (p : Box 11 a b) (sm : Small a b) (hab : a ≤ b) :
    ∃ e, Near p e :=
  localize p sm (le_of_not_ge fun h => thin p sm ((p.hx 0).1.trans (p.hx 0).2) h) hab

theorem optimalEleven : Claim :=
  main_of_inputs ⟨sharp, thin, localize, rigid⟩

/-- The largest covered fraction and all packings that attain it. -/
theorem coverage_eleven {r W H : ℝ} {x y : I → ℝ} (p : Packing r W H x y) :
    coveredFraction r W H x y ≤ 11 * Real.pi / (16 * (1 + √3)) ∧
    (coveredFraction r W H x y = 11 * Real.pi / (16 * (1 + √3)) ↔
      Staggered r W H x y ∨ Staggered r H W y x) := by
  have hr := p.radius
  obtain ⟨lower, only⟩ := (optimalEleven r hr).2 W H x y p
  have pa : 0 < area r := by unfold area; positivity
  have pw : 0 < W * H := pa.trans_le lower
  have num : 0 < 11 * Real.pi * r ^ 2 := by positivity
  have top : 11 * Real.pi / (16 * (1 + √3)) = 11 * Real.pi * r ^ 2 / area r := by
    unfold area
    field_simp
  have cov : coveredFraction r W H x y = 11 * Real.pi * r ^ 2 / (W * H) := by
    simpa using coverage_eq (by decide) p
  rw [top, cov]
  refine ⟨div_le_div_of_nonneg_left num.le pa lower, fun h => only ?_, fun h => ?_⟩
  · rw [div_eq_div_iff pw.ne' pa.ne'] at h
    exact (mul_left_cancel₀ num.ne' h).symm
  · have e : W * H = area r := by
      unfold area
      rcases h with ⟨w, h, _⟩ | ⟨h, w, _⟩ <;> rw [w, h] <;> ring
    rw [e]

end Eleven
