import Resample
import FarMean

/-! The first payment is signed. Average it over the prefix
before charging the exceptional event to a uniform bound. -/
namespace Traffic.V2.Law
noncomputable section
open scoped Classical

variable {α β : Type} (P : Law α) (Q : Law β)

theorem rate_mean (large light : α → Prop) (f : β → ℝ)
    (first loss : β → α → ℝ) (H : α → ℝ) {M C a B p W err : ℝ}
    (hM : 0 ≤ M) (hC : 0 ≤ C) (ha : 0 ≤ a) (hW : 0 ≤ W)
    (hf : ∀ z ∈ Q.S, f z ≤ P.avg fun x => flag (large x) *
      ((if light x then M else C) * first z x + (M+2*C) * loss z x))
    (ht : ∀ x, P.live x → large x → Q.avg (fun z => first z x) ≤ a * H x)
    (hl : ∀ z ∈ Q.S, P.avg (fun x => flag (large x) * loss z x) ≤ err)
    (hH : ∀ x, P.live x → 0 ≤ H x) (hb : P.avg H ≤ B)
    (hw : ∀ x, P.live x → large x → H x ≤ W)
    (hp : P.chance (fun x => ¬light x) ≤ p) :
    Q.avg f ≤ a*(M*B + C*p*W) + (M+2*C)*err := by
  let g := fun z x => (flag (large x) * (if light x then M else C)) * first z x
  have hmc : 0 ≤ M + 2*C := by positivity
  have step : ∀ z ∈ Q.S, f z ≤ P.avg (g z) + (M+2*C)*err := by
    intro z hz
    refine (hf z hz).trans (le_trans ?_ (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hl z hz) hmc)))
    rw [← P.scale, ← P.add]
    apply P.mono
    intro x _
    dsimp [g]
    exact le_of_eq (by ring)
  refine (Q.mono step).trans ?_
  rw [Q.add, Q.const, Q.exchange P g]
  apply add_le_add_left
  let j := fun x => a * (M * H x + (C * W) * flag (¬light x))
  have step' : ∀ x, P.live x → Q.avg (fun z => g z x) ≤ j x := by
    intro x hx
    dsimp [g, j]
    rw [Q.scale]
    have hh := hH x hx
    by_cases he : large x
    · rw [yes he, one_mul]
      have hm := ht x hx he
      by_cases ok : light x
      · rw [ite_eq_left ok, no (not_not.mpr ok), mul_zero, add_zero, mul_left_comm]
        exact mul_le_mul_of_nonneg_left hm hM
      · rw [ite_eq_right ok, yes ok, mul_one]
        calc
          _ ≤ C*(a*W) := mul_le_mul_of_nonneg_left
            (hm.trans (mul_le_mul_of_nonneg_left (hw x hx he) ha)) hC
          _ ≤ _ := by rw [mul_left_comm]; gcongr; exact le_add_of_nonneg_left (by positivity)
    · rw [no he, zero_mul, zero_mul]
      have := nn (¬light x)
      positivity
  refine (P.mono_live step').trans ?_
  dsimp [j]
  rw [P.scale, P.add, P.scale, P.scale]
  rw [mul_right_comm C p W]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hb hM)
    (mul_le_mul_of_nonneg_left hp (mul_nonneg hC hW))) ha

end
end Traffic.V2.Law

#print axioms Traffic.V2.Law.rate_mean
