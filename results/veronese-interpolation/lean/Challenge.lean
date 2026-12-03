import MonomialTangent
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# The tangent theorem, stated with Mathlib's polynomials

`A` indexes the coordinates of the vector space `U`, `B` the monomials of degree `d`
(listed by the bijection `e`), and `I` the points `x i`. In monomial coordinates the
Veronese map sends a point `v` to `(v ^ e b)_b`. The conclusion says that the
differential at `(identity, x)` of `(C, v) ↦ (C (v_i ^ e b)_b)_i` is onto: every target
`y` is reached by some matrix `C` and point directions `h`. The hypotheses are the
injectivity of evaluation on degree-`d` forms (`hun`), the description of the kernel of
the evaluation map by weighted linear forms (`hker`), and nonzero weights (`hw`).
-/

open MvPolynomial

/-- The monomial `X ^ β` with exponent vector `β`. -/
noncomputable def monomialOf {A : Type*} [Finite A] (β : A → ℕ) : MvPolynomial A ℚ :=
  monomial (Finsupp.equivFunOnFinite.symm β) 1

theorem veronese_tangent_surjective {A B I : Type*} [Fintype A] [DecidableEq A]
    [Nonempty A] [Fintype B] [DecidableEq B] [Fintype I]
    (d : ℕ) (hd : d ≠ 0) (e : B ≃ {β : A → ℕ // ∑ a, β a = d})
    (x : I → A → ℚ) (w : I → ℚ) (hw : ∀ i, w i ≠ 0)
    (hun : ∀ g : B → ℚ, (∀ i, ∑ b, g b * eval (x i) (monomialOf (e b).1) = 0) →
      ∀ b, g b = 0)
    (hker : ∀ u : I → ℚ, (∀ b, ∑ i, u i * eval (x i) (monomialOf (e b).1) = 0) →
      ∃ f : A → ℚ, ∀ i, u i = w i * ∑ a, f a * x i a)
    (y : I → B → ℚ) :
    ∃ (C : B → B → ℚ) (h : I → A → ℚ), ∀ i b,
      (∑ c, C b c * eval (x i) (monomialOf (e c).1)) +
        ∑ j, h i j * eval (x i) (pderiv j (monomialOf (e b).1)) = y i b := by
  classical
  obtain ⟨a0⟩ := ‹Nonempty A›
  let β0 : {β : A → ℕ // ∑ a, β a = d} := ⟨fun a => if a = a0 then d else 0, by simp⟩
  let m : VeroneseConfig.Monomials A B d :=
    { exp := fun b => (e b).1
      index := fun β => if hβ : ∑ a, β a = d then e.symm ⟨β, hβ⟩ else e.symm β0
      degree := fun b => (e b).2
      index_exp := fun b => by simp [(e b).2]
      exp_index := fun β hβ => by simp [hβ] }
  have hval : ∀ (v : A → ℚ) (β : A → ℕ),
      eval v (monomialOf β) = VeroneseConfig.monomialValue v β := by
    intro v β
    simp [monomialOf, eval_monomial, VeroneseConfig.monomialValue,
      Finsupp.prod_fintype _ _ (fun k => pow_zero (v k))]
  have hpd : ∀ (v : A → ℚ) (j : A) (β : A → ℕ),
      eval v (pderiv j (monomialOf β)) = VeroneseConfig.partialValue v j β := by
    intro v j β
    rw [monomialOf, pderiv_monomial, eval_monomial,
      Finsupp.prod_fintype _ _ (fun k => pow_zero (v k))]
    simp [VeroneseConfig.partialValue, VeroneseConfig.monomialValue,
      VeroneseEuler.predecessor, Finsupp.single_apply]
  have hun' : ∀ g : B → ℚ,
      (∀ i, ∑ b, VeroneseConfig.monomialValue (x i) (m.exp b) * g b = 0) → ∀ b, g b = 0 := by
    intro g hg
    apply hun g
    intro i
    simpa [hval, mul_comm, m] using hg i
  have hker' : ∀ u : I → ℚ,
      (∀ c, ∑ i, VeroneseConfig.monomialValue (x i) (m.exp c) * u i = 0) →
        ∃ f : A → ℚ, ∀ i, u i = w i * ∑ a, x i a * f a := by
    intro u hu
    obtain ⟨f, hf⟩ := hker u (fun b => by simpa [hval, mul_comm, m] using hu b)
    exact ⟨f, fun i => by rw [hf i]; simp [mul_comm]⟩
  obtain ⟨⟨C, h⟩, hCh⟩ :=
    VeroneseConfig.monomial_tangent_surjective m hd x w hw hun' hker' (fun p => y p.1 p.2)
  refine ⟨C, h, fun i b => ?_⟩
  have hib := congrFun hCh (i, b)
  simp only [VeroneseConfig.tangent, LinearMap.coe_mk, AddHom.coe_mk] at hib
  rw [← hib]
  simp [hval, hpd, m]

/-- info: 'veronese_tangent_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms veronese_tangent_surjective

/-- info: 'VeroneseConfig.monomial_tangent_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VeroneseConfig.monomial_tangent_surjective

/-- info: 'VeroneseEuler.all_coefficients_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VeroneseEuler.all_coefficients_zero
