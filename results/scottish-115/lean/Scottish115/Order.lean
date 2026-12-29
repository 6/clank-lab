import Scottish115.Motion

/-! Freeness of the circle action and a prime denominator separate two marks. -/
noncomputable section
namespace Scottish115.Motion

variable (U : Motion)

theorem prime_order {a Q : ℕ} (hQ : Q.Prime) (ha : 0 < a) (ha' : a < Q) :
    Primitive (U.R (a / (Q:ℝ))) Q := by
  have hp : (0:ℝ) < Q := by exact_mod_cast hQ.pos
  intro x n
  rw [U.powers, ← mul_div_assoc]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := U.free _ x h
    have hpos : (0:ℝ) ≤ k := hk ▸ (by positivity : (0:ℝ) ≤ n * a / (Q:ℝ))
    lift k to ℕ using (by exact_mod_cast hpos : 0 ≤ k)
    have he : n * a = k * Q := by exact_mod_cast (div_eq_iff hp.ne').mp hk
    exact (hQ.dvd_mul.mp (he ▸ Nat.dvd_mul_left Q k)).resolve_right
      (Nat.not_dvd_of_pos_of_lt ha ha')
  · rintro ⟨d, rfl⟩
    rw [show ((Q * d : ℕ) : ℝ) * a / Q = ((d * a : ℤ) : ℝ) by
      push_cast
      field_simp, U.integer]

/-- If a pair collides at one prime order, it cannot collide at any larger one. -/
theorem separated_after (p q : S3) :
    ∃ B : ℕ, ∀ (Q : ℕ) (t : ℝ), B < Q → Q.Prime → Primitive (U.R t) Q →
      Separated (U.R t) p q := by
  by_cases h : ∃ (b : ℕ) (s : ℝ), b.Prime ∧ Primitive (U.R s) b ∧ ¬Separated (U.R s) p q
  · obtain ⟨b, s, hb, hs, he⟩ := h
    unfold Separated at he
    push Not at he
    obtain ⟨_, i, hi⟩ := he
    refine ⟨b, fun Q t hlt hQ ht hpq j hj => ?_⟩
    have same : U.R (j * t) p = U.R (i * s) p := by rw [← U.powers, ← U.powers, hj, hi]
    have many (n : ℕ) : U.R (n * (j * t)) p = U.R (n * (i * s)) p := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ, add_mul, one_mul, U.add, same, add_mul, one_mul,
          ← U.add, add_comm, U.add, ih, ← U.add, add_comm]
    have fixes : (U.R t)^[b*j] p = p := by
      rw [U.powers, Nat.cast_mul, mul_assoc, many, ← mul_assoc, ← Nat.cast_mul, ← U.powers]
      exact (hs p (b*i)).mpr (Nat.dvd_mul_right _ _)
    have hj' := (hQ.dvd_mul.mp ((ht p _).mp fixes)).resolve_left
      (Nat.not_dvd_of_pos_of_lt hb.pos hlt)
    exact hpq (((ht p j).mpr hj').symm.trans hj)
  · exact ⟨0, fun Q t _ hQ ht => by_contra fun hn => h ⟨Q, t, hQ, ht, hn⟩⟩

end Scottish115.Motion
