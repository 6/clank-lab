import Scottish115.Tags

/-! Relating integer shifts of the curves to the marked orbits of the model. -/

noncomputable section
namespace Scottish115.Ribbon
open Hopf

structure Base (p q : S3) (T : S3 ≃ₜ S3) (Q : ℕ) where
  H : M ≃ₜ S3
  θ : ℝ
  law : ∀ x, H.symm (T x) = rot θ (H.symm x)
  prim : Primitive T Q
  sep : Separated T p q
  pos : 0 < Q

variable {p q : S3} {T : S3 ≃ₜ S3} {Q : ℕ}

theorem base_exists (hq : 0 < Q) (ht : Model T) (pr : Primitive T Q) (sp : Separated T p q) :
    Nonempty (Base p q T Q) := by
  obtain ⟨H, u, ⟨k, hk, hu⟩, hf⟩ := ht
  obtain ⟨a, _, he⟩ := rational_phase hk hu
  refine ⟨H, a/(k:ℝ), ?_, pr, sp, hq⟩
  intro x
  obtain ⟨z, rfl⟩ := H.surjective x
  apply Subtype.ext
  rw [H.symm_apply_apply, rot_val, he, hf]

namespace Base
variable (B : Base p q T Q)

theorem pow (x : S3) (j : ℕ) :
    B.H.symm (T^[j] x) = rot (B.θ*j) (B.H.symm x) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', B.law, ih, ← rot_add, Nat.cast_succ]
    congr 1
    ring

theorem per (j : ℤ) : phase (B.θ * (j * Q)) = 1 := by
  have h := B.pow p Q
  rw [(B.prim p Q).mpr (dvd_refl _)] at h
  obtain ⟨k,hk⟩ := rot_free h.symm
  rw [show B.θ * (j * Q) = j * (B.θ * Q) by ring, hk, ← Int.cast_mul]
  exact phase_int _

include B in
theorem marks {m n : Mark p q} (j : ℕ) (he : T^[j] m.val = n.val) :
    m = n ∧ Q ∣ j := by
  have hm : m = n := by
    by_contra h
    have h' : m.val ≠ n.val := fun e => h (Subtype.ext e)
    rcases m.prop with h₁|h₁ <;> rcases n.prop with h₂|h₂ <;>
      rw [h₁,h₂] at he h' <;> try exact h' rfl
    · exact B.sep h' j he
    · have hl : j ≤ Q*j := Nat.le_mul_of_pos_left j B.pos
      apply B.sep (Ne.symm h') (Q*j-j)
      rw [← he, ← Function.iterate_add_apply, Nat.sub_add_cancel hl]
      exact (B.prim _ _).mpr (dvd_mul_right _ _)
  exact ⟨hm, (B.prim _ _).mp (by rw [he, hm])⟩

theorem mark_shift {m n : Mark p q} {j : ℤ}
    (h : phase (B.θ*j) • (B.H.symm m.val).val = (B.H.symm n.val).val) :
    m = n ∧ ∃ k : ℤ, (j:ℝ) = k * (Q:ℝ) := by
  have H (a b : Mark p q) (r : ℕ)
      (e : rot (B.θ*r) (B.H.symm a.val) = B.H.symm b.val) :
      a = b ∧ Q ∣ r :=
    B.marks r (B.H.symm.injective ((B.pow a.val r).trans e))
  have hj : rot (B.θ*j) (B.H.symm m.val) = B.H.symm n.val :=
    Subtype.ext (by rw [rot_val, h])
  obtain ⟨r, rfl|rfl⟩ := Int.eq_nat_or_neg j
  · rw [Int.cast_natCast] at hj
    obtain ⟨e,k,hk⟩ := H _ _ _ hj
    exact ⟨e,k,by rw [hk]; push_cast; ring⟩
  · rw [Int.cast_neg, Int.cast_natCast, mul_neg] at hj
    obtain ⟨e,k,hk⟩ := H n m r (by rw [← hj, ← rot_add, add_neg_cancel, rot_zero])
    exact ⟨e.symm,-(k:ℤ),by rw [hk]; push_cast; ring⟩

end Base
end Scottish115.Ribbon
