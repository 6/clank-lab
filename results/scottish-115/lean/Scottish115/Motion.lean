import Scottish115.Preparation

/-! Separate the two uses of topology from the estimates.  The circle action
is fixed before the choice of a prime.  Thin tubes need only approximate
individual paths for a *single* cyclic action and a *single* tolerance. -/

noncomputable section
open Set
namespace Scottish115

structure Motion where
  R : ℝ → S3 ≃ₜ S3
  cont : Continuous (fun v : ℝ × S3 => R v.1 v.2)
  zero : ∀ x, R 0 x = x
  add : ∀ s t x, R (s+t) x = R s (R t x)
  integer : ∀ k : ℤ, ∀ x, R k x = x
  free : ∀ s x, R s x = x → ∃ k : ℤ, s = k
  model : ∀ a k : ℕ, 0 < k → Model (R (a / (k:ℝ)))

def FibreMotion : Prop :=
  ∀ f, Model f → ∀ η : ℝ, 0 < η →
    ∃ (U : Motion) (a k : ℕ), 0 < k ∧ a < k ∧ U.R (a / (k:ℝ)) = f ∧
      ∀ x y, ∃ t ∈ Icc (0:ℝ) 1, dist (U.R t x) y < η

def Primitive (T : S3 ≃ₜ S3) (Q : ℕ) : Prop :=
  ∀ x n, T^[n] x = x ↔ Q ∣ n

def Separated (T : S3 ≃ₜ S3) (p q : S3) : Prop :=
  p ≠ q → ∀ j : ℕ, T^[j] p ≠ q

def ThinTubes : Prop :=
  ∀ (p q : S3) (T : S3 ≃ₜ S3) (Q : ℕ), Q.Prime → Model T → Primitive T Q →
    Separated T p q → ∀ (c : ∀ m : Mark p q, Path m.val (T m.val)) (τ : ℝ), 0 < τ →
      ∃ A : Tubes T Q (Slice p q), A.Marked p ∧ A.Marked q ∧
        ∀ (t : unitInterval) (z : Slice p q), dist (A.ψ t.val z) (c z.1 t) < τ

namespace Motion
variable (U : Motion)

theorem neg (t : ℝ) (x : S3) : U.R (-t) x = (U.R t).symm x := by
  apply (U.R t).injective
  rw [← U.add, add_neg_cancel, U.zero, Homeomorph.apply_symm_apply]

theorem signed (t : ℝ) (b : Bool) (x : S3) :
    move (U.R t) b x = U.R (sign b * t) x := by
  cases b <;> simp [move, sign, U.neg]

theorem powers (t : ℝ) (x : S3) (n : ℕ) :
    (U.R t)^[n] x = U.R (n * t) x := by
  induction n with
  | zero => simp [U.zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, ← U.add, Nat.cast_succ]
    ring_nf

theorem signed_powers (t : ℝ) (b : Bool) (x : S3) (n : ℕ) :
    (move (U.R t) b)^[n] x = U.R (sign b * (n * t)) x := by
  rw [show move (U.R t) b = U.R (sign b * t) from funext (U.signed t b), U.powers,
    mul_left_comm]

theorem eq_mod {s t : ℝ} (h : Modulo 1 s t) (x : S3) : U.R s x = U.R t x := by
  obtain ⟨k, rfl⟩ := h
  rw [mul_one, U.add, U.integer]

theorem modulus {η : ℝ} (hη : 0 < η) :
    ∃ d > 0, ∀ s t x y, |s-t| < d → dist x y < d → dist (U.R s x) (U.R t y) < η := by
  obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuousOn_iff.mp
    (((isCompact_Icc (a := (-1:ℝ)) (b := 2)).prod isCompact_univ).uniformContinuousOn_of_continuous
      U.cont.continuousOn) η hη
  refine ⟨min 1 δ, lt_min one_pos hδ, fun s t x y hst hxy => ?_⟩
  obtain ⟨a, ⟨ha, ha'⟩, hm⟩ := modulo_rep zero_lt_one s 0
  have h := abs_lt.mp (lt_min_iff.mp hst).1
  have hb : a+(t-s) ∈ Icc (-1:ℝ) 2 := ⟨by linarith, by linarith⟩
  have hn : Modulo 1 t (a+(t-s)) := by
    convert hm.add (t-s) using 1
    ring
  rw [U.eq_mod hm, U.eq_mod hn]
  apply H (a, x) ⟨⟨by linarith, by linarith⟩, mem_univ _⟩ (_, y) ⟨hb, mem_univ _⟩
  rw [Prod.dist_eq, Real.dist_eq]
  change max |a-(a+(t-s))| (dist x y) < δ
  rw [show a-(a+(t-s)) = s-t by ring]
  exact max_lt (lt_min_iff.mp hst).2 (lt_min_iff.mp hxy).2

end Motion
end Scottish115
