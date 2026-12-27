import BKP.Algebra

/-! Reparametrize and/or negate to reach the normal form (★). -/

open Set

namespace BKP

/-- Case `r < s`: `h₃ - h₂` of the triple `(r, s, t)` is `φ_{s,t}(v r)`. -/
theorem det4_sub_cyc (x y p q w : V4) : det4 (x - y) q w p = det4 x p q w - det4 y p q w := by
  simp only [det4_eq, Pi.sub_apply]; ring

/-- Case `s < r < t`: `h₃ - h₁` of the triple `(s, r, t)` is `-φ_{s,t}(v r)`. -/
theorem det4_sub_mid (x y p q w : V4) :
    det4 (x - y) p w q = -(det4 x p q w - det4 y p q w) := by
  simp only [det4_eq, Pi.sub_apply]; ring

/-- Case `t < r`: `h₂ - h₁` of the triple `(s, t, r)` is `φ_{s,t}(v r)`. -/
theorem det4_sub (x y p q w : V4) : det4 (x - y) p q w = det4 x p q w - det4 y p q w := by
  simp only [det4_eq, Pi.sub_apply]; ring

theorem det4_neg (x p q w : V4) : det4 (-x) p q w = -det4 x p q w := by
  simp only [det4_eq, Pi.neg_apply]; ring

theorem det4_swap24 (x p q w : V4) : det4 x w q p = -det4 x p q w := by
  rw [det4_eq, det4_eq]; ring

theorem rev_zero : Fin.rev (0 : Fin 3) = 2 := by decide
theorem rev_one : Fin.rev (1 : Fin 3) = 1 := by decide
theorem rev_two : Fin.rev (2 : Fin 3) = 0 := by decide

/-- Negating `a` negates every height and reverses the type. -/
theorem universal_neg {I : Set ℝ} {a v : ℝ → V4} {σ : Equiv.Perm (Fin 3)}
    (hU : Universal I a v σ) : Universal I (fun t => -a t) v (σ * Fin.revPerm) := by
  intro t₁ h₁ t₂ h₂ t₃ h₃ h12 h23
  obtain ⟨H1, H2⟩ := hU t₁ h₁ t₂ h₂ t₃ h₃ h12 h23
  have e : heights (fun t => -a t) v t₁ t₂ t₃ = fun i => -heights a v t₁ t₂ t₃ i := by
    funext i; exact det4_neg _ _ _ _
  rw [e]
  simp only [HasType, Equiv.Perm.mul_apply, Fin.revPerm_apply, rev_zero, rev_one, rev_two]
  constructor <;> linarith

/-- Reversing the parameter: the new heights are `h̃ᵢ = -h_{4-i}`. -/
theorem universal_rev {l r : ℝ} {a v : ℝ → V4} {σ : Equiv.Perm (Fin 3)}
    (hU : Universal (Ioo l r) a v σ) :
    Universal (Ioo (-r) (-l)) (fun t => a (-t)) (fun t => v (-t))
      (Fin.revPerm * σ * Fin.revPerm) := by
  intro t₁ h₁ t₂ h₂ t₃ h₃ h12 h23
  have m : ∀ t ∈ Ioo (-r) (-l), -t ∈ Ioo l r := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨H1, H2⟩ := hU (-t₃) (m _ h₃) (-t₂) (m _ h₂) (-t₁) (m _ h₁) (by linarith) (by linarith)
  have e : heights (fun t => a (-t)) (fun t => v (-t)) t₁ t₂ t₃ =
      fun i => -heights a v (-t₃) (-t₂) (-t₁) (Fin.rev i) := by
    funext i
    fin_cases i <;> simp only [heights] <;> simp [rev_one, rev_two] <;> rw [det4_swap24]
  rw [e]
  have hr : ∀ i : Fin 3, Fin.rev (Fin.rev i) = i := Fin.rev_rev
  simp only [HasType, Equiv.Perm.mul_apply, Fin.revPerm_apply, hr, rev_zero, rev_one,
    rev_two]
  constructor <;> linarith

/-- Type `h₂ < h₃ < h₁` gives (★). -/
theorem star_of_type {I : Set ℝ} {a v : ℝ → V4} {σ : Equiv.Perm (Fin 3)}
    (hU : Universal I a v σ) (h0 : σ 0 = 1) (h1 : σ 1 = 2) (h2 : σ 2 = 0) : Star I a v := by
  intro s hs t ht r hr hst hrs hrt
  constructor
  · intro hrt'
    rcases lt_or_gt_of_ne hrs with hrs' | hrs'
    · obtain ⟨H, _⟩ := hU r hr s hs t ht hrs' hst
      simp only [heights, h0, h1, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at H
      rw [phi, det4_sub_cyc]; linarith
    · obtain ⟨_, H⟩ := hU s hs r hr t ht hrs' hrt'
      simp only [heights, h1, h2, Matrix.cons_val_zero,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at H
      rw [phi, det4_sub_mid]; linarith
  · intro htr
    obtain ⟨H, H'⟩ := hU s hs t ht r hr hst htr
    simp only [heights, h0, h1, h2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at H H'
    rw [phi, det4_sub]; linarith

theorem not_trivial_of_zero {τ : Equiv.Perm (Fin 3)} (h0 : τ 0 = 1) : ¬ IsTrivialType τ := by
  rintro (h | h) <;> subst h <;> revert h0 <;> decide

theorem normalForm {l r : ℝ} (hlr : l < r) {a v : ℝ → V4}
    (ha : ContinuousOn a (Ioo l r)) (hv : ContinuousOn v (Ioo l r))
    {σ : Equiv.Perm (Fin 3)} (hU : Universal (Ioo l r) a v σ) (hσ : ¬ IsTrivialType σ) :
    ∃ (l' r' : ℝ) (a' v' : ℝ → V4), l' < r' ∧ ContinuousOn a' (Ioo l' r') ∧
      ContinuousOn v' (Ioo l' r') ∧ FourIndep (Ioo l' r') v' ∧ Star (Ioo l' r') a' v' := by
  suffices key : ∃ (l' r' : ℝ) (a' v' : ℝ → V4) (τ : Equiv.Perm (Fin 3)), l' < r' ∧
      ContinuousOn a' (Ioo l' r') ∧ ContinuousOn v' (Ioo l' r') ∧
      Universal (Ioo l' r') a' v' τ ∧ τ 0 = 1 ∧ τ 1 = 2 ∧ τ 2 = 0 by
    obtain ⟨l', r', a', v', τ, hlr', ha', hv', hU', h0, h1, h2⟩ := key
    exact ⟨l', r', a', v', hlr', ha', hv', fourIndep_of_universal hU' (not_trivial_of_zero h0),
      star_of_type hU' h0 h1 h2⟩
  have m : MapsTo (fun t : ℝ => -t) (Ioo (-r) (-l)) (Ioo l r) :=
    fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have ha' : ContinuousOn (fun t => a (-t)) (Ioo (-r) (-l)) := ha.comp continuous_neg.continuousOn m
  have hv' : ContinuousOn (fun t => v (-t)) (Ioo (-r) (-l)) := hv.comp continuous_neg.continuousOn m
  have hlr' : -r < -l := by linarith
  rcases perm_cases σ with h | h | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · exact absurd (Or.inl h) hσ
  · exact absurd (Or.inr h) hσ
  · -- `h₂ < h₁ < h₃`: right case with `ε₁₂ = -1`; reverse, then negate
    refine ⟨-r, -l, fun t => -a (-t), fun t => v (-t), Fin.revPerm * σ * Fin.revPerm *
      Fin.revPerm, hlr', ha'.neg, hv', universal_neg (universal_rev hU), ?_⟩
    simp [Equiv.Perm.mul_apply, Fin.revPerm_apply, h0, h1, h2, rev_one, rev_two]
  · -- `h₂ < h₃ < h₁`: already (★)
    exact ⟨l, r, a, v, σ, hlr, ha, hv, hU, h0, h1, h2⟩
  · -- `h₁ < h₃ < h₂`: left case with `ε₂₃ = -1`; negate
    refine ⟨l, r, fun t => -a t, v, σ * Fin.revPerm, hlr, ha.neg, hv, universal_neg hU, ?_⟩
    simp [Equiv.Perm.mul_apply, Fin.revPerm_apply, h0, h1, h2, rev_one, rev_two]
  · -- `h₃ < h₁ < h₂`: right case with `ε₁₂ = +1`; reverse
    refine ⟨-r, -l, fun t => a (-t), fun t => v (-t), Fin.revPerm * σ * Fin.revPerm, hlr', ha',
      hv', universal_rev hU, ?_⟩
    simp [Equiv.Perm.mul_apply, Fin.revPerm_apply, h0, h1, h2, rev_one, rev_two]

end BKP
