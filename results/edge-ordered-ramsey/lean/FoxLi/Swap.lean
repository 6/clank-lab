import FoxLi.Cut

set_option linter.unusedSectionVars false

/-! Many factors driven by one random choice: replace them one at a time. -/

namespace FoxLi
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma prod_le_pow_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) (n : ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, f i ≤ n) : ∏ i ∈ s, f i ≤ n ^ s.card := by
  rw [← prod_const]; exact prod_le_prod₀ h0 h

/-- `s` is one special factor and the `g j` are factors whose deviation from the constant `z j`
is nearly uncorrelated with every bounded nonnegative function of the common choice. Then the
average of the product is nearly at most the product of the separate bounds. -/
theorem average_prod_le {ι : Type*} [DecidableEq ι] (J : Finset ι) (ρ s : V → ℝ)
    (g : ι → V → ℝ) (z : ι → ℝ) {Q G e s0 : ℝ}
    (s1 : ∀ x, 0 ≤ s x) (s2 : ∀ x, s x ≤ Q)
    (hs : ∑ x, ρ x * s x ≤ s0) (hG : 1 ≤ G)
    (g0 : ∀ j ∈ J, ∀ x, 0 ≤ g j x) (g1 : ∀ j ∈ J, ∀ x, g j x ≤ G)
    (z0 : ∀ j ∈ J, 0 ≤ z j) (z1 : ∀ j ∈ J, z j ≤ G)
    (dev : ∀ j ∈ J, ∀ H : V → ℝ, (∀ x, 0 ≤ H x) → (∀ x, H x ≤ Q * G ^ J.card) →
      ∑ x, ρ x * H x * (g j x - z j) ≤ e) :
    ∑ x, ρ x * (s x * ∏ j ∈ J, g j x) ≤ s0 * ∏ j ∈ J, z j + J.card * e := by
  have G0 : 0 ≤ G := zero_le_one.trans hG
  -- replace the factors indexed by `K ⊆ J`
  have key : ∀ K ⊆ J, ∑ x, ρ x * (s x * ∏ j ∈ J, g j x)
      ≤ ∑ x, ρ x * (s x * ((∏ j ∈ J \ K, g j x) * ∏ j ∈ K, z j)) + K.card * e := by
    intro K
    induction K using Finset.induction_on with
    | empty => intro _; simp
    | insert a K ha ih =>
      intro hK
      have haJ : a ∈ J := hK (mem_insert_self _ _)
      have hKJ : K ⊆ J := fun x hx => hK (mem_insert_of_mem hx)
      refine (ih hKJ).trans ?_
      have hmem : a ∈ J \ K := mem_sdiff.mpr ⟨haJ, ha⟩
      have e1 : J \ insert a K = (J \ K).erase a := by
        ext t; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
      let H : V → ℝ := fun x => s x * ((∏ j ∈ (J \ K).erase a, g j x) * ∏ j ∈ K, z j)
      have sub : (J \ K).erase a ⊆ J := fun t ht => (mem_sdiff.mp (mem_of_mem_erase ht)).1
      have H0 : ∀ x, 0 ≤ H x := fun x => mul_nonneg (s1 x)
        (mul_nonneg (prod_nonneg fun j hj => g0 j (sub hj) x)
          (prod_nonneg fun j hj => z0 j (hKJ hj)))
      have H1 : ∀ x, H x ≤ Q * G ^ J.card := by
        intro x
        have p1 : ∏ j ∈ (J \ K).erase a, g j x ≤ G ^ ((J \ K).erase a).card :=
          prod_le_pow_real _ _ _ (fun j hj => g0 j (sub hj) x) fun j hj => g1 j (sub hj) x
        have p2 : ∏ j ∈ K, z j ≤ G ^ K.card :=
          prod_le_pow_real _ _ _ (fun j hj => z0 j (hKJ hj)) fun j hj => z1 j (hKJ hj)
        have p3 : G ^ ((J \ K).erase a).card * G ^ K.card ≤ G ^ J.card := by
          rw [← pow_add]
          refine pow_le_pow_right₀ hG ?_
          have c1 := card_erase_of_mem hmem
          have c2 := card_sdiff_add_card_eq_card hKJ
          omega
        refine mul_le_mul (s2 x) ?_ ?_ ((s1 x).trans (s2 x))
        · exact (mul_le_mul p1 p2 (prod_nonneg fun j hj => z0 j (hKJ hj)) (by positivity)).trans p3
        · exact mul_nonneg (prod_nonneg fun j hj => g0 j (sub hj) x)
            (prod_nonneg fun j hj => z0 j (hKJ hj))
      have hd := dev a haJ H H0 H1
      have eq : ∑ x, ρ x * (s x * ((∏ j ∈ J \ K, g j x) * ∏ j ∈ K, z j))
          = ∑ x, ρ x * (s x * ((∏ j ∈ J \ insert a K, g j x) * ∏ j ∈ insert a K, z j))
            + ∑ x, ρ x * H x * (g a x - z a) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun x _ => ?_
        rw [← mul_prod_erase _ _ hmem, prod_insert ha, e1]
        simp only [H]; ring
      rw [eq, card_insert_of_notMem ha]
      push_cast
      linarith
  have := key J (Subset.refl J)
  rw [Finset.sdiff_self] at this
  simp only [prod_empty, one_mul] at this
  refine this.trans (add_le_add ?_ le_rfl)
  calc _ = (∑ x, ρ x * s x) * ∏ j ∈ J, z j := by
        rw [sum_mul]; exact sum_congr rfl fun x _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (prod_nonneg z0)

/-- Avoiding a small set costs a factor `1/(1-τ)` in an average. -/
theorem exists_good {ρ Φ : V → ℝ} (ρ0 : ∀ x, 0 ≤ ρ x) (ρs : ∑ x, ρ x = 1)
    (Φ0 : ∀ x, 0 ≤ Φ x) {c τ : ℝ} (hτ : τ < 1) (h : ∑ x, ρ x * Φ x ≤ c)
    (Bad : Finset V) (hB : ∑ x ∈ Bad, ρ x ≤ τ) :
    ∃ x, x ∉ Bad ∧ 0 < ρ x ∧ Φ x ≤ c / (1 - τ) := by
  by_contra hcon
  push Not at hcon
  have tot : ∑ x ∈ Badᶜ, ρ x = 1 - ∑ x ∈ Bad, ρ x := by
    rw [← ρs, ← sum_add_sum_compl Bad]; ring
  have pos : 0 < 1 - τ := by linarith
  have : c / (1 - τ) * ∑ x ∈ Badᶜ, ρ x < ∑ x ∈ Badᶜ, ρ x * Φ x := by
    rw [mul_sum]
    have ex : ∃ x ∈ Badᶜ, 0 < ρ x := by
      by_contra h0
      push Not at h0
      have : ∑ x ∈ Badᶜ, ρ x ≤ 0 := sum_nonpos h0
      linarith
    obtain ⟨x, hx, hx0⟩ := ex
    refine sum_lt_sum (fun y hy => ?_) ⟨x, hx, ?_⟩
    · rcases (ρ0 y).eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hcon y (mem_compl.mp hy) h0).le (ρ0 y)
    · rw [mul_comm]; exact mul_lt_mul_of_pos_left (hcon x (mem_compl.mp hx) hx0) hx0
  have c0 : 0 ≤ c := (sum_nonneg fun x _ => mul_nonneg (ρ0 x) (Φ0 x)).trans h
  have h1 : c ≤ c / (1 - τ) * ∑ x ∈ Badᶜ, ρ x := by
    rw [tot, div_mul_eq_mul_div, le_div_iff₀ pos]
    exact mul_le_mul_of_nonneg_left (by linarith) c0
  have h2 : ∑ x ∈ Badᶜ, ρ x * Φ x ≤ ∑ x, ρ x * Φ x :=
    sum_le_univ_sum_of_nonneg fun x => mul_nonneg (ρ0 x) (Φ0 x)
  linarith

end FoxLi
