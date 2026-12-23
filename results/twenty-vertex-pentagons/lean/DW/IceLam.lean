import DW.Defs

/-! # The coefficient functional on polynomials in infinitely many slots -/

open PowerSeries

namespace DW.IceP

abbrev P := MvPolynomial (ℕ × Bool) ℚ

noncomputable abbrev s (j : ℕ) : P := MvPolynomial.X (j, false)
noncomputable abbrev z (j : ℕ) : P := MvPolynomial.X (j, true)

/-- What is used about the moments. -/
structure Mom (F : ℕ → ℚ⟦X⟧) : Prop where
  zero : F 0 = 0
  coeff : ∀ a, coeff 0 (F a) = if a = 0 then 0 else 1
  rec' : ∀ a, F (a + 2) = (1 - X) * F (a + 1) - X * F a

theorem mom_of_roots {x t : ℚ⟦X⟧} (h : Roots x t) : Mom (fun a => x ^ a - t ^ a) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by simp, fun a => ?_, fun a => ?_⟩
  · rw [coeff_zero_eq_constantCoeff_apply, map_sub, map_pow, map_pow, h3, h4]
    rcases a with _ | a <;> simp
  · linear_combination (x ^ (a + 1) - t ^ (a + 1)) * h1 - (x ^ a - t ^ a) * h2

/-- The matrix entry. -/
noncomputable def ent (F : ℕ → ℚ⟦X⟧) (b a r : ℕ) : ℚ := coeff r (X ^ b * F a)

/-- Determinant functional on the first `n` slots, rows `c, …, c + n - 1`. -/
noncomputable def Lam (F : ℕ → ℚ⟦X⟧) (c n : ℕ) : P →ₗ[ℚ] ℚ :=
  (MvPolynomial.basisMonomials (ℕ × Bool) ℚ).constr ℚ fun m =>
    Matrix.det (Matrix.of fun r j : Fin n => ent F (m ((j : ℕ), false)) (m ((j : ℕ), true)) (r + c))

variable {F : ℕ → ℚ⟦X⟧}

theorem Lam_mono (c n : ℕ) (m : ℕ × Bool →₀ ℕ) :
    Lam F c n (MvPolynomial.monomial m 1) = Matrix.det (Matrix.of fun r j : Fin n =>
      ent F (m ((j : ℕ), false)) (m ((j : ℕ), true)) (r + c)) := by
  have := (MvPolynomial.basisMonomials (ℕ × Bool) ℚ).constr_basis ℚ (fun m =>
    Matrix.det (Matrix.of fun r j : Fin n =>
      ent F (m ((j : ℕ), false)) (m ((j : ℕ), true)) (r + c))) m
  simpa [Lam] using this

/-- Linear maps agreeing on monomials agree. -/
theorem lin_ext {M : Type*} [AddCommMonoid M] [Module ℚ M] {f g : P →ₗ[ℚ] M}
    (h : ∀ m, f (MvPolynomial.monomial m 1) = g (MvPolynomial.monomial m 1)) (p : P) :
    f p = g p := by
  have : f = g := (MvPolynomial.basisMonomials (ℕ × Bool) ℚ).ext fun m => by simpa using h m
  rw [this]

/-- `z j ^ 2 - (1 - s j) z j + s j`. -/
noncomputable def rel (j : ℕ) : P := z j ^ 2 - (1 - s j) * z j + s j

theorem Lam_rel (hF : Mom F) (c n j : ℕ) (hj : j < n) (p : P) : Lam F c n (p * rel j) = 0 := by
  suffices h : (Lam F c n ∘ₗ LinearMap.mulRight ℚ (rel j)) p = (0 : P →ₗ[ℚ] ℚ) p by simpa using h
  refine lin_ext (fun m => ?_) p
  have e : MvPolynomial.monomial m (1 : ℚ) * rel j =
      MvPolynomial.monomial (m + Finsupp.single (j, true) 2) 1
      - MvPolynomial.monomial (m + Finsupp.single (j, true) 1) 1
      + MvPolynomial.monomial (m + Finsupp.single (j, true) 1 + Finsupp.single (j, false) 1) 1
      + MvPolynomial.monomial (m + Finsupp.single (j, false) 1) 1 := by
    simp only [rel, s, z, MvPolynomial.monomial_add_single]
    ring
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.zero_apply]
  rw [e, map_add, map_add, map_sub]
  simp only [Lam_mono]
  let i : Fin n := ⟨j, hj⟩
  let A : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun r l : Fin n =>
      ent F (m ((l : ℕ), false)) (m ((l : ℕ), true)) (r + c)
  have key : ∀ m' : ℕ × Bool →₀ ℕ, (∀ l b, l ≠ j → m' (l, b) = m (l, b)) →
      (Matrix.of fun r l : Fin n => ent F (m' ((l : ℕ), false)) (m' ((l : ℕ), true)) (r + c)) =
      A.updateCol i fun r => ent F (m' (j, false)) (m' (j, true)) (r + c) := by
    intro m' hm
    ext r l
    by_cases hl : l = i
    · subst hl; simp [i]
    · have : (l : ℕ) ≠ j := fun h => hl (Fin.ext h)
      simp [Matrix.updateCol_ne hl, A, hm _ _ this]
  rw [key (m + Finsupp.single (j, true) 2), key (m + Finsupp.single (j, true) 1),
    key (m + Finsupp.single (j, true) 1 + Finsupp.single (j, false) 1),
    key (m + Finsupp.single (j, false) 1)]
  · have lin : ∀ u v w x : Fin n → ℚ, Matrix.cramer A u i - Matrix.cramer A v i +
        Matrix.cramer A w i + Matrix.cramer A x i = Matrix.cramer A (u - v + w + x) i := by
      intros; simp
    simp only [← Matrix.cramer_apply]
    rw [lin]
    suffices h : ∀ u : Fin n → ℚ, u = 0 → Matrix.cramer A u i = 0 by
      refine h _ ?_
      ext r
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Finsupp.add_apply, ent, ← map_add,
        ← map_sub]
      convert map_zero (coeff (R := ℚ) ((r : ℕ) + c))
      have := hF.rec' (m (j, true))
      simp only [Finsupp.single_apply, Prod.mk.injEq, true_and, reduceCtorEq, ite_true, ite_false,
        add_zero]
      rw [this]
      ring
    rintro u rfl; simp
  all_goals
    intro l b hl
    simp [Ne.symm hl]

end DW.IceP
