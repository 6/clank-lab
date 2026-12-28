import Flags

/-! Restrict only outside the resampled sites during the comparison.
The original sites can have a common law with zero-probability endpoints. -/
namespace Traffic.V2.Law
noncomputable section
open Finset

variable {ω α β γ : Type} (P : Law ω)

def live (x : ω) := x ∈ P.S ∧ 0 < P.μ x

theorem mono_live {f g : ω → ℝ} (h : ∀ x, P.live x → f x ≤ g x) :
    P.avg f ≤ P.avg g := by
  apply sum_le_sum
  intro x hx
  rcases (P.prob x hx).eq_or_lt with h0 | hp
  · simp [← h0]
  exact mul_le_mul_of_nonneg_left (h x ⟨hx, hp⟩) hp.le

def three (A : Law α) (B : Law β) (C : Law γ)
    (r : ω → α → β → γ → ω) (f : ω → ℝ) (x : ω) :=
  A.avg fun a => B.avg fun b => C.avg fun c => f (r x a b c)

theorem resample (A : Law α) (B : Law β) (C : Law γ)
    (r : ω → α → β → γ → ω) (F G : ω → ℝ) (W : ω → ℝ)
    (small outside large : ω → Prop)
    (hr : ∀ f, P.avg f = P.avg (three A B C r f))
    (hw : ∀ x, P.live x → 0 ≤ W x)
    (hf : ∀ x, P.live x → 0 ≤ F x)
    (hg : ∀ x, P.live x → 0 ≤ G x)
    (hs : ∀ x, P.live x → small x → outside x)
    (hl : ∀ x, P.live x → outside x → large x)
    (hfix : ∀ x, P.live x → ∀ a b c, W (r x a b c) = W x ∧
      (outside (r x a b c) ↔ outside x))
    (h : ∀ x, P.live x → outside x →
      three A B C r F x ≤ three A B C r G x) :
    P.avg (fun x => flag (small x) * (W x * F x)) ≤
      P.avg (fun x => flag (large x) * (W x * G x)) := by
  have go (f : ω → ℝ) :
      P.avg (fun x => flag (outside x) * (W x * f x)) =
      P.avg (fun x => flag (outside x) * (W x * three A B C r f x)) := by
    rw [hr (fun x => flag (outside x) * (W x * f x))]
    apply sum_congr rfl
    intro x hx
    rcases (P.prob x hx).eq_or_lt with h0 | hp
    · rw [← h0, zero_mul, zero_mul]
    have h' := hfix x ⟨hx,hp⟩
    have h₁ (a b c) := (h' a b c).1
    have h₂ (a b c) := propext (h' a b c).2
    simp only [three, h₁, h₂, scale]
  calc
    _ ≤ P.avg (fun x => flag (outside x) * (W x * F x)) := by
      apply P.mono_live
      intro x hx
      by_cases he : small x
      · rw [yes he, yes (hs x hx he)]
      rw [no he, zero_mul]
      exact mul_nonneg (nn _) (mul_nonneg (hw x hx) (hf x hx))
    _ ≤ P.avg (fun x => flag (outside x) * (W x * G x)) := by
      rw [go F, go G]
      apply P.mono_live
      intro x hx
      by_cases he : outside x
      · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h x hx he) (hw x hx))
          (nn _)
      rw [no he, zero_mul, zero_mul]
    _ ≤ _ := by
      apply P.mono_live
      intro x hx
      by_cases he : outside x
      · rw [yes he, yes (hl x hx he)]
      rw [no he, zero_mul]
      exact mul_nonneg (nn _) (mul_nonneg (hw x hx) (hg x hx))

end
end Traffic.V2.Law

#print axioms Traffic.V2.Law.mono_live
#print axioms Traffic.V2.Law.resample
