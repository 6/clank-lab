import Clean

/-!
The statements of the paper, written with Mathlib's definitions. Products of
endomorphisms are compositions, the right-hand factor acting first.
-/

namespace Challenge
open Module
universe u v

/-- Every element is the sum of an idempotent and a unit that commute. -/
def StronglyClean (S : Type*) [Ring S] : Prop :=
  ∀ a : S, ∃ e w : S, e * e = e ∧ IsUnit w ∧ e * w = w * e ∧ a = e + w

/-- The vectors killed by some power of `T`. -/
def nilpotentPart {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    (T : End K V) : Submodule K V := Clean.primary T

example {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    (T : End K V) (x : V) : x ∈ nilpotentPart T ↔ ∃ n : ℕ, (T ^ n) x = 0 := Iff.rfl

/-- The restriction of `T` to that subspace. -/
def restriction {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    (T : End K V) : End K (nilpotentPart T) := Clean.onPrimary T

example {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    (T : End K V) (x : nilpotentPart T) : (restriction T x : V) = T x := rfl

/-- Stable range one for right generating pairs, asking only for a right inverse. -/
def RightStable (S : Type*) [Ring S] : Prop :=
  ∀ a b p q : S, a * p + b * q = 1 → ∃ c d : S, (a + b * c) * d = 1

/-- Stable range one for left generating pairs, asking only for a left inverse. -/
def LeftStable (S : Type*) [Ring S] : Prop :=
  ∀ a b p q : S, p * a + q * b = 1 → ∃ c d : S, d * (a + c * b) = 1

/-- Stable range one for right generating pairs, asking for a unit. -/
def UnitStable (S : Type*) [Ring S] : Prop :=
  ∀ a b p q : S, a * p + b * q = 1 → ∃ c : S, IsUnit (a + b * c)

/-- Theorem 1. -/
theorem extension (K : Type u) [Field K] (R : Type v) [Ring R] [Algebra K R] :
    ∃ (S : Type (max u v)) (_ : Ring S) (_ : Algebra K S) (f : R →ₐ[K] S),
      Function.Injective f ∧ StronglyClean S := by
  obtain ⟨S, r, a, f, hf, h⟩ := Clean.bergman K R
  exact ⟨S, r, a, f, hf, fun z => (Clean.sc_iff z).mp (h z)⟩

/-- Lemma 5. The section `s` extends each form, and commutes with the transposes. -/
theorem lifting {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    (T : End K V) :
    ∃ s : Dual K (nilpotentPart T) →ₗ[K] Dual K V,
      (∀ (f : Dual K (nilpotentPart T)) (x : nilpotentPart T), s f (x : V) = f x) ∧ ∀ f, s f ∘ₗ T = s (f ∘ₗ restriction T) := by
  obtain ⟨s, h, h'⟩ := Clean.sectionDual T (Clean.onPrimary T) (Clean.primary T).subtype
    (Clean.primary T).subtype_injective (fun _ => rfl)
    (fun x hx => by
      rw [Submodule.range_subtype] at hx ⊢
      exact Clean.primary_pre T x hx) (Clean.nilPrimary T)
  exact ⟨s, fun f x => LinearMap.congr_fun (h f) x, h'⟩

/-- Proposition 2. -/
theorem transpose {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    (T : End K V) :
    ∃ e w : End K (Dual K V), e * e = e ∧ IsUnit w ∧ e * w = w * e ∧ T.dualMap = e + w :=
  (Clean.sc_iff _).mp (Clean.dual_clean K V T)

/-- A one-sided inverse obstructs each form of stable range one. -/
theorem obstruction {S : Type*} [Ring S] {x y : S} (h : x * y = 1) (hn : y * x ≠ 1) :
    ¬RightStable S ∧ ¬LeftStable S ∧ ¬UnitStable S := by
  have right : ¬RightStable S := Clean.notStable h hn
  refine ⟨right, fun l => ?_, fun w => right fun a b p q e => ?_⟩
  · obtain ⟨c, d, hd⟩ := l x (1 - y * x) y 1 (by rw [one_mul, add_sub_cancel])
    have zy : (x + c * (1 - y * x)) * y = 1 := by
      rw [add_mul, h, mul_assoc, sub_mul, one_mul, mul_assoc, h, mul_one, sub_self,
        mul_zero, add_zero]
    have dy : d = y := by
      calc
        d = d * ((x + c * (1 - y * x)) * y) := by rw [zy, mul_one]
        _ = y := by rw [← mul_assoc, hd, one_mul]
    rw [dy] at hd
    have xz : x = x + c * (1 - y * x) := by
      calc
        x = x * (y * (x + c * (1 - y * x))) := by rw [hd, mul_one]
        _ = _ := by rw [← mul_assoc, h, one_mul]
    exact hn (by rw [← xz] at hd; exact hd)
  · obtain ⟨c, hc⟩ := w a b p q e
    obtain ⟨d, hd⟩ := hc.exists_right_inv
    exact ⟨c, d, hd⟩

/-- Corollaries 3 and 4, for one algebra over each field. -/
theorem counterexample (K : Type u) [Field K] :
    ∃ (S : Type u) (_ : Ring S) (_ : Algebra K S),
      StronglyClean S ∧ (∃ x y : S, x * y = 1 ∧ y * x ≠ 1) ∧
        ¬RightStable S ∧ ¬LeftStable S ∧ ¬UnitStable S := by
  obtain ⟨S, r, a, h, ⟨x, y, hxy, hyx⟩, _⟩ := Clean.nicholson K
  exact ⟨S, r, a, fun z => (Clean.sc_iff z).mp (h z), ⟨x, y, hxy, hyx⟩, obstruction hxy hyx⟩

end Challenge

/-- info: 'Challenge.extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.extension
/-- info: 'Challenge.lifting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.lifting
/-- info: 'Challenge.transpose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.transpose
/-- info: 'Challenge.counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.counterexample
