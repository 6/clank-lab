import Reflections
import Evolution

/-! Each order field Ψ†(x) (D ⊗ τⱼ) Ψ(x) with j = 1, 2 is a sum of four terms
c a* b + c̄ b* a with a ≠ b and |c| = 1, so its norm is at most four. -/
namespace NJL.Model
noncomputable section

/-- A self-adjoint element with h³ = h has norm at most one. -/
theorem norm_cube {A : Type} [CStarAlgebra A] {h : A} (sa : star h = h) (cube : h * h * h = h) :
    ‖h‖ ≤ 1 := by
  have e : ‖h * h‖ = ‖h‖ * ‖h‖ := by
    have := CStarRing.norm_star_mul_self (x := h)
    rwa [sa] at this
  have e2 : ‖h * h * (h * h)‖ = ‖h * h‖ * ‖h * h‖ := by
    have := CStarRing.norm_star_mul_self (x := h * h)
    rwa [star_mul, sa] at this
  rw [← mul_assoc, cube, e] at e2
  by_contra hn
  push Not at hn
  have h1 : 1 < ‖h‖ * ‖h‖ := one_lt_mul_of_lt_of_le hn hn.le
  have h2 := mul_lt_mul_of_pos_right h1 (lt_trans one_pos h1)
  rw [one_mul] at h2
  exact h2.ne e2

/-- The term of the pair a, b with the phase c. -/
def hop (c : ℂ) (a b : Mode) : CAR :=
  c • (star (field a) * field b) + star c • (star (field b) * field a)

theorem hop_norm {c : ℂ} (hc : star c * c = 1) {a b : Mode} (ne : a ≠ b) : ‖hop c a b‖ ≤ 1 := by
  have triple (k : Mode) : field k * star (field k) * field k = field k := by
    have := congrArg (· * field k) (cross k k)
    simpa [add_mul, mul_assoc, Reflections.square] using this
  have key {a b : Mode} (ne : a ≠ b) : star (field a) * field b * (star (field b) * field a) *
      (star (field a) * field b) = star (field a) * field b := by
    have c1 : field a * star (field a) = 1 - star (field a) * field a :=
      eq_sub_of_add_eq (by simpa using cross a a)
    have z : star (field a) * field b * star (field b) * star (field a) = 0 := by
      have h1 : star (field b) * star (field a) = -(star (field a) * star (field b)) :=
        Reflections.star_anti b a
      have h2 : field b * star (field a) = -(star (field a) * field b) := cross_ne ne.symm
      have h3 : star (field a) * star (field a) = 0 := by
        rw [← star_mul, Reflections.square, star_zero]
      rw [mul_assoc, h1, mul_neg, ← mul_assoc, mul_assoc (star (field a)), h2, mul_neg, neg_mul,
        neg_neg, ← mul_assoc, h3, zero_mul, zero_mul]
    calc _ = star (field a) * field b * star (field b) * (field a * star (field a)) * field b := by
          simp only [mul_assoc]
      _ = star (field a) * (field b * star (field b) * field b) -
          star (field a) * field b * star (field b) * star (field a) * field a * field b := by
          rw [c1]; simp only [mul_sub, sub_mul, mul_one, mul_assoc]
      _ = _ := by rw [triple, z, zero_mul, zero_mul, sub_zero]
  have zero {a b : Mode} (ne : a ≠ b) : star (field a) * field b * (star (field a) * field b) = 0 := by
    rw [mul_assoc, ← mul_assoc (field b), cross_ne ne.symm, neg_mul, mul_assoc, Reflections.square]
    simp
  have hc' : c * star c = 1 := by rw [mul_comm, hc]
  have k1 := key ne
  have k2 := key ne.symm
  have z1 := zero ne
  have z2 := zero ne.symm
  refine norm_cube ?_ ?_
  · rw [hop, star_add, star_smul, star_smul, star_mul, star_mul, star_star, star_star, star_star,
      add_comm]
  · unfold hop
    generalize star (field a) * field b = u at *
    generalize star (field b) * field a = v at *
    have sq : (c • u + star c • v) * (c • u + star c • v) = u * v + v * u := by
      simp only [add_mul, mul_add, smul_mul_smul_comm, z1, z2, hc, hc', smul_zero, one_smul,
        zero_add, add_zero]
      abel
    rw [sq, add_mul, mul_add, mul_add]
    simp only [mul_smul_comm, k1, k2]
    rw [mul_assoc u v v, z2, mul_assoc v u u, z1]
    simp

/-- The nonzero entries of the four matrices, in any module. -/
theorem entries {M : Type} [AddCommGroup M] [Module ℂ M] (q : Fin 4 → Fin 2 → Fin 4 → Fin 2 → M) :
    let sum := fun (D : Dirac) (T : Flavour) =>
      ∑ d, ∑ e, ∑ f, ∑ h, (D d e * T f h) • q d f e h
    let pair := fun (c : ℂ) (d : Fin 4) (f : Fin 2) (e : Fin 4) (h : Fin 2) =>
      c • q d f e h + star c • q e h d f
    sum γ₀ (τ 1) = pair 1 0 0 0 1 + pair 1 1 0 1 1 + pair (-1) 2 0 2 1 + pair (-1) 3 0 3 1 ∧
    sum γ₀ (τ 2) = pair (-Complex.I) 0 0 0 1 + pair (-Complex.I) 1 0 1 1 +
      pair Complex.I 2 0 2 1 + pair Complex.I 3 0 3 1 ∧
    sum (Complex.I • (γ₀ * γ₅)) (τ 1) = pair Complex.I 0 0 2 1 + pair Complex.I 0 1 2 0 +
      pair Complex.I 1 0 3 1 + pair Complex.I 1 1 3 0 ∧
    sum (Complex.I • (γ₀ * γ₅)) (τ 2) = pair 1 0 0 2 1 + pair (-1) 0 1 2 0 +
      pair 1 1 0 3 1 + pair (-1) 1 1 3 0 := by
  intro sum pair
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp [sum, pair, γ₀, γ₅, τ, Fin.sum_univ_four]
    try abel

/-- The four order fields of the paper. -/
theorem order_norm (x : Site) :
    ‖S 1 x‖ ≤ 4 ∧ ‖S 2 x‖ ≤ 4 ∧ ‖P 1 x‖ ≤ 4 ∧ ‖P 2 x‖ ≤ 4 := by
  have ph : star (1:ℂ) * 1 = 1 ∧ star (-1:ℂ) * (-1) = 1 ∧ star Complex.I * Complex.I = 1 ∧
      star (-Complex.I) * (-Complex.I) = 1 := by simp
  have four {a b c d : CAR} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
      ‖a + b + c + d‖ ≤ 4 := by
    linarith [norm_add_le (a + b + c) d, norm_add_le (a + b) c, norm_add_le a b]
  let m (d : Fin 4) (f : Fin 2) : Mode := ⟨x, d, f⟩
  have ne {d e : Fin 4} {f h : Fin 2} (k : d ≠ e ∨ f ≠ h) : m d f ≠ m e h := by
    simp only [m, ne_eq, Mode.mk.injEq, true_and, not_and_or]; exact k
  obtain ⟨e1, e2, e3, e4⟩ := entries fun d f e h => star (field (m d f)) * field (m e h)
  change S 1 x = hop _ _ _ + hop _ _ _ + hop _ _ _ + hop _ _ _ at e1
  change S 2 x = hop _ _ _ + hop _ _ _ + hop _ _ _ + hop _ _ _ at e2
  change P 1 x = hop _ _ _ + hop _ _ _ + hop _ _ _ + hop _ _ _ at e3
  change P 2 x = hop _ _ _ + hop _ _ _ + hop _ _ _ + hop _ _ _ at e4
  obtain ⟨p1, p2, p3, p4⟩ := ph
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1]; exact four (hop_norm p1 (ne (by decide))) (hop_norm p1 (ne (by decide)))
      (hop_norm p2 (ne (by decide))) (hop_norm p2 (ne (by decide)))
  · rw [e2]; exact four (hop_norm p4 (ne (by decide))) (hop_norm p4 (ne (by decide)))
      (hop_norm p3 (ne (by decide))) (hop_norm p3 (ne (by decide)))
  · rw [e3]; exact four (hop_norm p3 (ne (by decide))) (hop_norm p3 (ne (by decide)))
      (hop_norm p3 (ne (by decide))) (hop_norm p3 (ne (by decide)))
  · rw [e4]; exact four (hop_norm p1 (ne (by decide))) (hop_norm p2 (ne (by decide)))
      (hop_norm p1 (ne (by decide))) (hop_norm p2 (ne (by decide)))

#print axioms order_norm
end
end NJL.Model
