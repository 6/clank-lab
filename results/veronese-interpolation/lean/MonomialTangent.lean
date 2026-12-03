import ConfigurationTangent

/-! The finite coefficient check in the tangent bridge holds identically for
ordinary monomial evaluation and its coordinate derivatives. -/

namespace VeroneseConfig

variable {A B I : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable {d : ℕ}

def monomialValue (x : A → ℚ) (γ : A → ℕ) : ℚ := ∏ k, x k ^ γ k

def partialValue (x : A → ℚ) (j : A) (γ : A → ℕ) : ℚ :=
  (γ j : ℚ) * monomialValue x (VeroneseEuler.predecessor γ j)

private theorem value_raise (x : A → ℚ) (γ : A → ℕ) (a : A) :
    monomialValue x (raiseAt γ a) = x a * monomialValue x γ := by
  have hp (k : A) : x k ^ (if a = k then 1 else 0 : ℕ) =
      if a = k then x k else 1 := by split <;> simp
  simp only [monomialValue, raiseAt, pow_add, hp, Finset.prod_mul_distrib]
  simp [mul_comm]

omit [Fintype A] in
private theorem pred_raise (γ : A → ℕ) (k : A) :
    VeroneseEuler.predecessor (raiseAt γ k) k = γ := by
  funext a
  simp [VeroneseEuler.predecessor, raiseAt]

omit [Fintype A] in
private theorem raise_pred (γ : A → ℕ) (k : A) (hk : 0 < γ k) :
    raiseAt (VeroneseEuler.predecessor γ k) k = γ := by
  funext a
  by_cases ha : k = a
  · subst a
    simpa [raiseAt, VeroneseEuler.predecessor] using Nat.sub_add_cancel hk
  · simp [raiseAt, VeroneseEuler.predecessor, ha]

private theorem degree_pred (α : A → ℕ) (a : A) (ha : 0 < α a)
    (hd : (∑ k, α k) = d + 1) : (∑ k, VeroneseEuler.predecessor α a k) = d := by
  have hh : (∑ k, raiseAt (VeroneseEuler.predecessor α a) a k) =
      (∑ k, VeroneseEuler.predecessor α a k) + 1 := by simp [raiseAt, Finset.sum_add_distrib]
  rw [raise_pred α a ha, hd] at hh
  omega

omit [Fintype B] [DecidableEq B] in
private theorem degree_raise (m : Monomials A B d) (b : B) (j : A) :
    (∑ k, raiseAt (m.exp b) j k) = d + 1 := by
  simp [raiseAt, Finset.sum_add_distrib, m.degree]

omit [Fintype B] [DecidableEq B] in
/-- If a reverse lookup selects c, the raised indices of target and source agree. -/
private theorem compatible_indices (m : Monomials A B d) (j : A) (b : B) (a : A) (c : B)
    (h : 0 < raiseAt (m.exp b) j a ∧
      m.index (VeroneseEuler.predecessor (raiseAt (m.exp b) j) a) = c) :
    raiseAt (m.exp b) j = raiseAt (m.exp c) a := by
  have hdeg := degree_pred _ a h.1 (degree_raise m b j)
  have he := m.exp_index _ hdeg
  rw [h.2] at he
  rw [he, raise_pred _ a h.1]

theorem monomial_compatibility (m : Monomials A B d) (x : A → ℚ) (j a : A) (c : B) :
    ∑ b, monomialValue x (m.exp b) * entry m j b a c = x a * partialValue x j (m.exp c) := by
  classical
  let γ := m.exp c
  let α := raiseAt γ a
  by_cases hj : 0 < γ j
  · let β := VeroneseEuler.predecessor α j
    have hjα : 0 < α j := by
      dsimp [α, raiseAt]
      omega
    have hβ : m.exp (m.index β) = β :=
      m.exp_index β (degree_pred α j hjα (degree_raise m c a))
    have ht : raiseAt (m.exp (m.index β)) j = α := by
      rw [hβ, raise_pred α j hjα]
    have hαa : 0 < α a := by simp [α, raiseAt]
    have hpred : VeroneseEuler.predecessor α a = γ := pred_raise γ a
    have heq : entry m j (m.index β) a c = (γ j : ℚ) := by
      simp [entry, ht, hαa, hpred, γ, m.index_exp]
    have hz (b : B) (hb : b ≠ m.index β) : entry m j b a c = 0 := by
      dsimp only [entry]
      split <;> rename_i h
      · exfalso
        have hraised := compatible_indices m j b a c h
        have he : m.exp b = β := by
          change m.exp b = VeroneseEuler.predecessor (raiseAt (m.exp c) a) j
          rw [← hraised, pred_raise]
        exact hb (by rw [← he, m.index_exp])
      · rfl
    have hβform : β = raiseAt (VeroneseEuler.predecessor γ j) a := by
      have hcomm (v : A → ℕ) : raiseAt (raiseAt v a) j = raiseAt (raiseAt v j) a := by
        funext k
        simp [raiseAt, Nat.add_right_comm]
      have hh : raiseAt (raiseAt (VeroneseEuler.predecessor γ j) a) j = α := by
        rw [hcomm, raise_pred γ j hj]
      change VeroneseEuler.predecessor α j = _
      rw [← hh, pred_raise]
    rw [Finset.sum_eq_single (m.index β), heq, hβ, hβform, value_raise]
    · change _ = x a * ((γ j : ℚ) * monomialValue x (VeroneseEuler.predecessor γ j))
      ring
    · intro b _ hb
      simp [hz b hb]
    · simp
  · have hj0 : γ j = 0 := Nat.eq_zero_of_not_pos hj
    have hz (b : B) : entry m j b a c = 0 := by
      dsimp only [entry]
      split <;> rename_i h
      · have hr := compatible_indices m j b a c h
        rw [hr, pred_raise]
        exact_mod_cast hj0
      · rfl
    simp [hz, partialValue, show m.exp c j = 0 from hj0]

/-- Standard monomial evaluation and its partial derivatives. The input checks concern
    only full support of the weights, interpolation, and the evaluation matrix's kernel. -/
theorem monomial_tangent_surjective [Fintype I] (m : Monomials A B d) (hd : d ≠ 0)
    (x : I → A → ℚ) (w : I → ℚ) (hw : ∀ i, w i ≠ 0)
    (hun : ∀ g : B → ℚ, (∀ i, ∑ b, monomialValue (x i) (m.exp b) * g b = 0) →
      ∀ b, g b = 0)
    (hker : ∀ u : I → ℚ, (∀ c, ∑ i, monomialValue (x i) (m.exp c) * u i = 0) →
      ∃ f : A → ℚ, ∀ i, u i = w i * ∑ a, x i a * f a) :
    Function.Surjective (tangent (fun i b => monomialValue (x i) (m.exp b))
      (fun i j b => partialValue (x i) j (m.exp b))) :=
  tangent_surjective m hd x w _ _ hw hun hker (fun i => monomial_compatibility m (x i))

#print axioms monomial_compatibility
#print axioms monomial_tangent_surjective

end VeroneseConfig
