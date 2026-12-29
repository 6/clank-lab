import Scottish115.Maps

/-! Small path conditions from the core of a tube. -/

noncomputable section
namespace Scottish115.Tubes

variable {X Z : Type*} [MetricSpace X] [TopologicalSpace Z]
    {T B : X ≃ₜ X} {P a : ℝ} {A : Tubes T P Z}

def Marked (A : Tubes T P Z) (p : X) : Prop :=
  ∃ z, A.weight z = 1 ∧ A.ψ 0 z = p

theorem core_arc (hP : 32 < P) (ha : 0 < a) (ha' : a < 1/4) (hB : A.Slow B a)
    {z : Z} (hz : A.weight z = 1) {t : ℝ} (ht : |t| ≤ 2) :
    ∃ u, |u| ≤ a ∧ B.symm (A.ψ t z) = A.ψ u z := by
  obtain ⟨u, hu, he⟩ := clock_core hP ha ht
  have hu' := abs_le.mpr hu
  refine ⟨u, hu', B.symm_apply_eq.mpr ?_⟩
  rw [hB.2 u z (Window.of_abs (by linarith)), hz, he]

private theorem advance_core (A : Tubes T P Z) (B : X ≃ₜ X) (s : ℝ) (z : Z) (b : Bool) :
    move (conjugate T B) b (B.symm (A.ψ s z)) = B.symm (A.ψ (s + sign b) z) := by
  rw [move_conjugate, B.apply_symm_apply, A.shift]

/-- This bound precedes the choice of B. It works for every smaller width. -/
theorem Marked.small_path {p : X} (hp : A.Marked p) (hP : 32 < P)
    {r : ℝ} (hr : 0 < r) :
    ∃ d : ℝ, 0 < d ∧ ∀ a : ℝ, 0 < a → a < 1/4 → a < d →
      ∀ B, A.Slow B a → ShortPath (conjugate T B) p r := by
  obtain ⟨z, hz, rfl⟩ := hp
  obtain ⟨d, hd, hb⟩ := Metric.continuousAt_iff.mp
    ((A.time_cont z).continuousAt (x := 0)) r hr
  refine ⟨d, hd, fun a ha ha' had B hB => ?_⟩
  have h₀ : B.symm (A.ψ 0 z) = A.ψ 0 z := by
    apply B.symm_apply_eq.mpr
    rw [hB.2 0 z ⟨by linarith, by linarith⟩, clock_zero]
  have h₁ : B.symm (A.ψ 1 z) = conjugate T B (A.ψ 0 z) := by
    have h := advance_core A B 0 z true
    change conjugate T B _ = B.symm (A.ψ (0+1) z) at h
    rw [h₀, zero_add] at h
    exact h.symm
  let c : Path (A.ψ 0 z) (conjugate T B (A.ψ 0 z)) :=
    { toFun := fun t => B.symm (A.ψ t.val z)
      continuous_toFun := B.symm.continuous.comp ((A.time_cont z).comp continuous_subtype_val)
      source' := h₀
      target' := h₁ }
  have small (t : ℝ) (ht : |t| ≤ 2) : dist (B.symm (A.ψ t z)) (A.ψ 0 z) < r := by
    obtain ⟨u, hu, he⟩ := core_arc hP ha ha' hB hz ht
    rw [he]
    exact hb (show dist u 0 < d by simpa [Real.dist_eq] using hu.trans_lt had)
  refine ⟨c, fun t => ?_⟩
  have hlow := t.property.1
  have hhigh := t.property.2
  have plus (t : ℝ) : conjugate T B (B.symm (A.ψ t z)) = B.symm (A.ψ (t + 1) z) :=
    advance_core A B t z true
  have minus (t : ℝ) : (conjugate T B).symm (B.symm (A.ψ t z)) = B.symm (A.ψ (t + -1) z) :=
    advance_core A B t z false
  rw [show c t = B.symm (A.ψ t.val z) from rfl, plus, minus, minus]
  refine ⟨small _ ?_, small _ ?_, small _ ?_, small _ ?_⟩ <;>
    rw [abs_le] <;> constructor <;> linarith

end Scottish115.Tubes
