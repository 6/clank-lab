import PCD.Density

/-! # Below 3: complete graphs -/

namespace PCD

lemma complete_chromatic (n : ℕ) :
    IsChromaticPolynomial (⊤ : SimpleGraph (Fin n)) (descPochhammer ℝ n) := by
  intro q
  rw [descPochhammer_eval_eq_descFactorial, card_coloring]
  have e : {c : Fin n → Fin q // Proper ⊤ c} ≃ (Fin n ↪ Fin q) :=
    { toFun := fun c => ⟨c.1, fun a b hab => by
        by_contra hne; exact c.2 a b hne hab⟩
      invFun := fun f => ⟨f, fun a b hab h => hab (f.injective h)⟩
      left_inv := fun c => rfl
      right_inv := fun f => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_embedding_eq]
  simp

lemma complete_planar {n : ℕ} (hn : n ≤ 4) : IsPlanar (⊤ : SimpleGraph (Fin n)) := by
  have hi := Fin.castLE_injective hn
  refine Straight.isPlanar (p := fun i => toP (k4pos (Fin.castLE hn i)))
    ⟨fun a b h => hi (k4_straight.inj h), fun u v w huv hw => ?_, fun u v u' v' h h' a b c d => ?_⟩
  · rcases k4_straight.vertex _ _ (Fin.castLE hn w) (fun e => huv (hi e)) hw with e | e
    · exact Or.inl (hi e)
    · exact Or.inr (hi e)
  · exact k4_straight.edge _ _ _ _ (fun e => h (hi e)) (fun e => h' (hi e)) (fun e => a (hi e))
      (fun e => b (hi e)) (fun e => c (hi e)) (fun e => d (hi e))

/-- Below 4 every point other than `τ + 2` has a planar graph that is not positive there. -/
theorem not_positive {x : ℝ} (h : x < 4) (hx : x ≠ (5 + √5) / 2) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V) (P : Polynomial ℝ),
      IsPlanar G ∧ IsChromaticPolynomial G P ∧ P.eval x ≤ 0 := by
  have K : ∀ n : ℕ, n ≤ 4 → (descPochhammer ℝ n).eval x ≤ 0 →
      ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V) (P : Polynomial ℝ),
        IsPlanar G ∧ IsChromaticPolynomial G P ∧ P.eval x ≤ 0 := fun n hn hv =>
    ⟨Fin n, inferInstance, ⊤, _, complete_planar hn, complete_chromatic n, hv⟩
  rcases lt_or_ge 3 x with h3 | h3
  · obtain ⟨V, hV, G, p, P, hG, hP, hv⟩ := neg_of_ne h3 h hx
    exact ⟨V, hV, G, P, hG.isPlanar, hP, hv.le⟩
  rcases le_or_gt x 0 with h0 | h0
  · refine K 1 (by norm_num) ?_; simpa using h0
  rcases le_or_gt x 1 with h1 | h1
  · refine K 2 (by norm_num) ?_
    simp only [descPochhammer_succ_eval, descPochhammer_zero, Polynomial.eval_one]
    push_cast; nlinarith
  rcases le_or_gt x 2 with h2 | h2
  · refine K 3 (by norm_num) ?_
    simp only [descPochhammer_succ_eval, descPochhammer_zero, Polynomial.eval_one]
    push_cast
    have : 0 < x * (x - 1) := mul_pos h0 (by linarith)
    nlinarith
  · refine K 4 le_rfl ?_
    simp only [descPochhammer_succ_eval, descPochhammer_zero, Polynomial.eval_one]
    push_cast
    have : 0 < x * (x - 1) * (x - 2) := mul_pos (mul_pos h0 (by linarith)) (by linarith)
    nlinarith

end PCD
