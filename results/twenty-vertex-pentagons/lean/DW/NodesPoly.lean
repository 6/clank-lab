import DW.NodesBasic

/-!
# Polynomial facts about the nodes, and first consequences of the degree bounds
-/

open Polynomial

namespace DW

section
variable {K : Type} [Field K]

theorem PT_monic (a : ℕ → K) (T : Finset ℕ) : (PT a T).Monic :=
  monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C (a i))

theorem PT_natDegree (a : ℕ → K) (T : Finset ℕ) : (PT a T).natDegree = T.card := by
  rw [PT, natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (a i))]
  simp

theorem PT_eval {a : ℕ → K} {T : Finset ℕ} {i : ℕ} (hi : i ∈ T) : (PT a T).eval (a i) = 0 := by
  rw [PT, eval_prod]
  exact Finset.prod_eq_zero hi (by simp)

theorem PT_coeff_zero (a : ℕ → K) (T : Finset ℕ) : (PT a T).coeff 0 = ∏ i ∈ T, -a i := by
  rw [coeff_zero_eq_eval_zero, PT, eval_prod]
  simp

theorem PT_coeff_pred (a : ℕ → K) {T : Finset ℕ} (hT : 0 < T.card) :
    (PT a T).coeff (T.card - 1) = -∑ i ∈ T, a i :=
  prod_X_sub_C_coeff_card_pred T a hT

theorem PT_coeff_card (a : ℕ → K) (T : Finset ℕ) : (PT a T).coeff T.card = 1 := by
  have h := (PT_monic a T).leadingCoeff
  rwa [leadingCoeff, PT_natDegree] at h

theorem PT_coeff_gt (a : ℕ → K) (T : Finset ℕ) {k : ℕ} (hk : T.card < k) :
    (PT a T).coeff k = 0 :=
  coeff_eq_zero_of_natDegree_lt (by rw [PT_natDegree]; exact hk)

theorem PT_erase (a : ℕ → K) {T : Finset ℕ} {b : ℕ} (hb : b ∈ T) :
    PT a T = (X - C (a b)) * PT a (T.erase b) := by
  rw [PT, PT, Finset.mul_prod_erase T (fun i => X - C (a i)) hb]

theorem PT_ne_zero_at_zero {a : ℕ → K} (ha : ∀ i, a i ≠ 0) (T : Finset ℕ) :
    (PT a T).coeff 0 ≠ 0 := by
  rw [PT_coeff_zero]
  exact Finset.prod_ne_zero_iff.2 fun i _ => neg_ne_zero.2 (ha i)

theorem dvd_of_vanish {a : ℕ → K} (ha : Function.Injective a) {T : Finset ℕ} {f : K[X]}
    (hf : ∀ i ∈ T, f.eval (a i) = 0) : PT a T ∣ f := by
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ hij
    exact pairwise_coprime_X_sub_C ha hij
  · intro i hi
    exact dvd_iff_isRoot.2 (hf i hi)

theorem eq_zero_of_vanish {a : ℕ → K} (ha : Function.Injective a) {T : Finset ℕ} {f : K[X]}
    (hdeg : f.natDegree < T.card) (hf : ∀ i ∈ T, f.eval (a i) = 0) : f = 0 := by
  classical
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' f (T.image a)
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    exact hf i hi
  · rwa [Finset.card_image_of_injective _ ha]

theorem vanish_eq_mul {a : ℕ → K} (ha : Function.Injective a) {T : Finset ℕ} {f : K[X]} {k : ℕ}
    (hdeg : f.natDegree ≤ T.card + k) (hf : ∀ i ∈ T, f.eval (a i) = 0) :
    ∃ Q : K[X], f = PT a T * Q ∧ Q.natDegree ≤ k := by
  obtain ⟨Q, hQ⟩ := dvd_of_vanish ha hf
  refine ⟨Q, hQ, ?_⟩
  by_cases h0 : Q = 0
  · simp [h0]
  · have := (PT_monic a T).natDegree_mul' h0
    rw [← hQ, PT_natDegree] at this
    omega

/-- A polynomial of degree at most one. -/
theorem vanish_eq_mul_one {a : ℕ → K} (ha : Function.Injective a) {T : Finset ℕ} {f : K[X]}
    (hdeg : f.natDegree ≤ T.card + 1) (hf : ∀ i ∈ T, f.eval (a i) = 0) :
    ∃ α β : K, f = PT a T * (C β * X + C α) := by
  obtain ⟨Q, hQ, hd⟩ := vanish_eq_mul ha hdeg hf
  exact ⟨Q.coeff 0, Q.coeff 1, by rw [hQ, ← eq_X_add_C_of_natDegree_le_one hd]⟩

theorem vanish_eq_C {a : ℕ → K} (ha : Function.Injective a) {T : Finset ℕ} {f : K[X]}
    (hdeg : f.natDegree ≤ T.card) (hf : ∀ i ∈ T, f.eval (a i) = 0) :
    ∃ α : K, f = PT a T * C α := by
  obtain ⟨Q, hQ, hd⟩ := vanish_eq_mul (k := 0) ha (by simpa using hdeg) hf
  exact ⟨Q.coeff 0, by rw [hQ, ← eq_C_of_natDegree_le_zero hd]⟩

theorem coeff_PT_mul_lin (a : ℕ → K) (T : Finset ℕ) (α β : K) (k : ℕ) :
    (PT a T * (C β * X + C α)).coeff (k + 1) =
      β * (PT a T).coeff k + α * (PT a T).coeff (k + 1) := by
  rw [mul_add, coeff_add, ← mul_assoc, coeff_mul_X, coeff_mul_C, coeff_mul_C]
  ring

theorem coeff_PT_mul_lin_zero (a : ℕ → K) (T : Finset ℕ) (α β : K) :
    (PT a T * (C β * X + C α)).coeff 0 = α * (PT a T).coeff 0 := by
  rw [mul_add, coeff_add, ← mul_assoc, coeff_mul_X_zero, coeff_mul_C]
  ring

/-! ## Consequences of the degree bounds -/

variable {a : ℕ → K}

/-- A member of the space vanishing on all nodes but one is zero. -/
theorem eq_zero_of_deg (hinj : Function.Injective a) {T : Finset ℕ} (hT : 2 ≤ T.card)
    {g : ℕ → K × K} (hs : g ∈ suppOn T) (hd : DegOK a T g) {b : ℕ} (hb : b ∈ T)
    (hz : ∀ i ∈ T, i ≠ b → g i = 0) : g = 0 := by
  obtain ⟨p, q, hp, hq, hg, h0⟩ := hd
  have hcard : (T.erase b).card = T.card - 1 := Finset.card_erase_of_mem hb
  have hp0 : p = 0 := by
    apply eq_zero_of_vanish hinj (T := T.erase b) (by omega)
    intro i hi
    obtain ⟨hib, hiT⟩ := Finset.mem_erase.1 hi
    have := hg i hiT
    rw [hz i hiT hib] at this
    exact (Prod.mk.inj this).1.symm
  have hq0 : q = 0 := by
    apply eq_zero_of_vanish hinj (T := T.erase b) (by omega)
    intro i hi
    obtain ⟨hib, hiT⟩ := Finset.mem_erase.1 hi
    have := hg i hiT
    rw [hz i hiT hib] at this
    exact (Prod.mk.inj this).2.symm
  funext i
  by_cases hi : i ∈ T
  · rw [hg i hi, hp0, hq0]; simp
  · exact hs i hi

/-- The constant is not in a space with the degree bounds. -/
theorem oneOn_not_of_deg (hinj : Function.Injective a) {T : Finset ℕ} (hT : 2 ≤ T.card)
    (hd : DegOK a T (oneOn T)) : False := by
  obtain ⟨p, q, hp, hq, hg, h0⟩ := hd
  have hp0 : p = 0 := by
    apply eq_zero_of_vanish hinj (T := T) (by omega)
    intro i hi
    have := hg i hi
    simp only [oneOn, hi, ↓reduceIte] at this
    exact (Prod.mk.inj this).1.symm
  have hq1 : q - 1 = 0 := by
    apply eq_zero_of_vanish hinj (T := T)
    · calc (q - 1).natDegree ≤ max q.natDegree (1 : K[X]).natDegree := natDegree_sub_le _ _
        _ < T.card := by simp; omega
    intro i hi
    have := hg i hi
    simp only [oneOn, hi, ↓reduceIte] at this
    simp [← (Prod.mk.inj this).2]
  rw [hp0, coeff_zero, mul_zero, sub_eq_zero.1 hq1, coeff_one_zero] at h0
  exact one_ne_zero h0

theorem finrank_AS {G : Finset ℕ → Submodule K (ℕ → K × K)} {T : Finset ℕ}
    (hs : G T ≤ suppOn T) (hone : oneOn T ∉ G T) (hne : oneOn (K := K) T ≠ 0) :
    Module.finrank K (AS G T) = Module.finrank K (G T) + 1 := by
  have : FiniteDimensional K (G T) := Submodule.finiteDimensional_of_le hs
  have h := Submodule.finrank_sup_add_finrank_inf_eq (G T) (K ∙ oneOn T)
  have hd : G T ⊓ (K ∙ oneOn T) = ⊥ :=
    (Submodule.disjoint_span_singleton.2 fun h => absurd h hone).eq_bot
  rw [hd, finrank_bot, add_zero, finrank_span_singleton hne] at h
  exact h

theorem oneOn_ne_zero {T : Finset ℕ} (hT : T.Nonempty) : oneOn (K := K) T ≠ 0 := by
  obtain ⟨i, hi⟩ := hT
  intro h
  have := congrFun h i
  simp [oneOn, hi] at this

/-- `v` is not in `A_T`. -/
theorem vOn_not_mem (hne : ∀ i, a i ≠ 0) (hinj : Function.Injective a)
    {G : Finset ℕ → Submodule K (ℕ → K × K)} {T : Finset ℕ} (hG : GoodAt a G T)
    (hT : T.Nonempty) : vOn a T ∉ AS G T := by
  intro hv
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hv
  obtain ⟨κ, rfl⟩ := Submodule.mem_span_singleton.1 hz
  by_cases h1 : T.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h1
    have : FiniteDimensional K (G {i}) := Submodule.finiteDimensional_of_le hG.supp
    have hfr := hG.dim hT
    rw [h1, Nat.add_eq_right, Submodule.finrank_eq_zero] at hfr
    rw [hfr, Submodule.mem_bot] at hy
    have := congrFun hyz i
    simp [hy, vOn, oneOn, act, hne i] at this
  · have h2 : 2 ≤ T.card := by
      have := hT.card_pos; omega
    obtain ⟨p, q, hp, hq, hg, h0⟩ := hG.deg h2 y hy
    have hf : X * p + 1 = 0 := by
      apply eq_zero_of_vanish hinj (T := T)
      · calc (X * p + 1).natDegree ≤ max (X * p).natDegree (1 : K[X]).natDegree :=
              natDegree_add_le _ _
          _ ≤ max (p.natDegree + 1) 0 := by
              gcongr
              · exact natDegree_mul_le.trans (by rw [natDegree_X]; omega)
              · simp
          _ < T.card := by omega
      intro i hi
      have := congrFun hyz i
      simp only [Pi.add_apply, Pi.smul_apply, hg i hi, vOn, oneOn, hi, ↓reduceIte, act,
        Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq] at this
      simp only [eval_add, eval_mul, eval_X, eval_one]
      have e : eval (a i) p = -(a i)⁻¹ := by linear_combination this.1
      rw [e, mul_neg, mul_inv_cancel₀ (hne i)]; ring
    have := congrArg (fun f => f.coeff 0) hf
    simp at this

end

end DW
