import BoundedTreewidth.Facts

/-!
# Splitting a vertex set into light parts
-/

namespace BTW

variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} {t : ℕ}

/-- A bounded separator and two parts of at most three quarters of the weight. -/
theorem halve (hK : WidthLE K t) (μ : V → ℝ) (hμ : ∀ v, 0 ≤ μ v) (U : Finset V) :
    ∃ S A : Finset V, S ⊆ U ∧ S.card ≤ t + 1 ∧ A ⊆ U \ S ∧
      (∀ a ∈ A, ∀ b ∈ U \ S, K.Adj a b → b ∈ A) ∧
      4 * ∑ v ∈ A, μ v ≤ 3 * ∑ v ∈ U, μ v ∧ 4 * ∑ v ∈ (U \ S) \ A, μ v ≤ 3 * ∑ v ∈ U, μ v := by
  classical
  let K' : SimpleGraph V :=
    { Adj := fun a b => K.Adj a b ∧ a ∈ U ∧ b ∈ U
      symm := ⟨fun a b h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun a h => K.loopless.irrefl a h.1⟩ }
  have hK' : WidthLE K' t := hK.of_embed (Function.Embedding.refl _) fun a b h => h.1
  let μ' : V → ℝ := fun v => if v ∈ U then μ v else 0
  obtain ⟨S', hS', -, hbal⟩ := balancedBag t V K' hK' μ' fun v => by
    simp only [μ']; split_ifs; exacts [hμ v, le_rfl]
  set W := ∑ v ∈ U, μ v with hW
  have hW' : ∑ v, μ' v = W := by
    simp only [μ', Finset.sum_ite_mem, Finset.univ_inter, hW]
  have hμA : ∀ A ⊆ U, ∑ v ∈ A, μ' v = ∑ v ∈ A, μ v := fun A hA =>
    Finset.sum_congr rfl fun v hv => ite_eq_left (hA hv)
  let S := S' ∩ U
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun v _ => hμ v
  have hUS : ∀ v, v ∈ U \ S ↔ v ∈ U ∧ v ∉ S' := fun v => by simp [S]
  -- unions of components with at most half of the weight
  let ok : Finset V → Prop := fun T => T ⊆ U \ S ∧
    (∀ a ∈ T, ∀ b ∈ U \ S, K.Adj a b → b ∈ T) ∧ 2 * ∑ v ∈ T, μ v ≤ W
  obtain ⟨T, hT, hmax⟩ : ∃ T, ok T ∧ ∀ T', ok T' → ∑ v ∈ T', μ v ≤ ∑ v ∈ T, μ v := by
    obtain ⟨T, hT, h⟩ := Finset.exists_max_image (Finset.univ.filter ok) (fun T => ∑ v ∈ T, μ v)
      ⟨∅, by simp [ok, hW0]⟩
    exact ⟨T, (Finset.mem_filter.1 hT).2, fun T' h' => h T' (by simp [h'])⟩
  refine ⟨S, T, Finset.inter_subset_right,
    (Finset.card_le_card Finset.inter_subset_left).trans hS', hT.1, hT.2.1, by
      have := hT.2.2; linarith, ?_⟩
  by_cases h4 : W ≤ 4 * ∑ v ∈ T, μ v
  · have h1 : ∑ v ∈ (U \ S) \ T, μ v + ∑ v ∈ T, μ v = ∑ v ∈ U \ S, μ v :=
      Finset.sum_sdiff hT.1
    have h2 : ∑ v ∈ U \ S, μ v ≤ W :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun v _ _ => hμ v
    linarith
  · -- all other vertices have weight zero
    have hz : ∀ v ∈ (U \ S) \ T, μ v = 0 := by
      intro v hv
      rw [Finset.mem_sdiff] at hv
      let R : V → V → Prop := fun a b => K.Adj a b ∧ a ∈ U \ S ∧ b ∈ U \ S
      let A : Finset V := Finset.univ.filter fun u => Relation.ReflTransGen R v u
      have hA : ∀ u, u ∈ A ↔ Relation.ReflTransGen R v u := fun u => by simp [A]
      have hAU : A ⊆ U \ S := by
        intro u hu
        rw [hA] at hu
        rcases hu.cases_tail with rfl | ⟨w, -, h⟩
        · exact hv.1
        · exact h.2.2
      have hAc : ∀ a ∈ A, ∀ b ∈ U \ S, K.Adj a b → b ∈ A := fun a ha b hb hab =>
        (hA b).2 (((hA a).1 ha).tail ⟨hab, hAU ha, hb⟩)
      have hvA : v ∈ A := (hA v).2 .refl
      have hpre : (K'.induce (A : Set V)).Preconnected := by
        have h1 : ∀ u, Relation.ReflTransGen R v u → ∃ hu : u ∈ (A : Set V),
            (K'.induce (A : Set V)).Reachable ⟨v, hvA⟩ ⟨u, hu⟩ := by
          intro u hu
          induction hu with
          | refl => exact ⟨hvA, .refl _⟩
          | tail h0 hs ih =>
            obtain ⟨hy, ih⟩ := ih
            have hz := (hA _).2 (h0.tail hs)
            exact ⟨hz, ih.trans (SimpleGraph.Adj.reachable
              ⟨hs.1, (Finset.mem_sdiff.1 hs.2.1).1, (Finset.mem_sdiff.1 hs.2.2).1⟩)⟩
        rintro ⟨a, ha⟩ ⟨b, hb⟩
        obtain ⟨_, h2⟩ := h1 a ((hA a).1 ha)
        obtain ⟨_, h3⟩ := h1 b ((hA b).1 hb)
        exact h2.symm.trans h3
      have hAW := hbal A (fun a ha => ((hUS a).1 (hAU ha)).2) hpre
      rw [hW', hμA A (hAU.trans Finset.sdiff_subset)] at hAW
      have h1 := hmax A ⟨hAU, hAc, by linarith⟩
      have h2 : ∑ v ∈ T ∪ A, μ v ≤ ∑ v ∈ T, μ v + ∑ v ∈ A, μ v := by
        have := Finset.sum_union_inter (s₁ := T) (s₂ := A) (f := μ)
        have h0 : 0 ≤ ∑ v ∈ T ∩ A, μ v := Finset.sum_nonneg fun v _ => hμ v
        linarith
      have h3 := hmax (T ∪ A) ⟨Finset.union_subset hT.1 hAU, fun a ha b hb hab =>
        Finset.mem_union.2 ((Finset.mem_union.1 ha).imp (fun h => hT.2.1 a h b hb hab)
          fun h => hAc a h b hb hab), by push Not at h4; linarith⟩
      have h5 : ∑ x ∈ insert v T, μ x ≤ ∑ x ∈ T ∪ A, μ x := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ => hμ v
        exact Finset.insert_subset (Finset.mem_union_right _ hvA) Finset.subset_union_left
      rw [Finset.sum_insert hv.2] at h5
      exact le_antisymm (by linarith) (hμ v)
    rw [Finset.sum_eq_zero hz]
    linarith

/-- **Partition into light parts**, after `n` rounds. -/
theorem partition (hK : WidthLE K t) (μ : V → ℝ) (hμ : ∀ v, 0 ≤ μ v) (n : ℕ) : ∀ U : Finset V,
    ∃ (S : Finset V) (π : V → Fin n → Bool), S ⊆ U ∧ S.card + (t + 1) ≤ 2 ^ n * (t + 1) ∧
      (∀ a ∈ U \ S, ∀ b ∈ U \ S, K.Adj a b → π a = π b) ∧
      ∀ i, 4 ^ n * ∑ v ∈ (U \ S).filter (fun v => π v = i), μ v ≤ 3 ^ n * ∑ v ∈ U, μ v := by
  induction n with
  | zero =>
    intro U
    refine ⟨∅, fun _ => Fin.elim0, by simp, by simp, fun _ _ _ _ _ => rfl, fun i => ?_⟩
    simp only [pow_zero, one_mul]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      ((Finset.filter_subset _ _).trans Finset.sdiff_subset) fun v _ _ => hμ v
  | succ n ih =>
    intro U
    obtain ⟨S₀, A, h1, h2, h3, h4, h5, h6⟩ := halve hK μ hμ U
    obtain ⟨S₁, π₁, a1, a2, a3, a4⟩ := ih A
    obtain ⟨S₂, π₂, b1, b2, b3, b4⟩ := ih ((U \ S₀) \ A)
    have hU : ∀ v, v ∈ U \ (S₀ ∪ S₁ ∪ S₂) → (v ∈ A ∧ v ∈ A \ S₁) ∨
        (v ∉ A ∧ v ∈ ((U \ S₀) \ A) \ S₂) := by
      intro v hv
      simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hv ⊢
      by_cases h : v ∈ A
      · exact .inl ⟨h, h, hv.2.1.2⟩
      · exact .inr ⟨h, ⟨⟨hv.1, hv.2.1.1⟩, h⟩, hv.2.2⟩
    refine ⟨S₀ ∪ S₁ ∪ S₂, fun v => Fin.cons (decide (v ∈ A)) (if v ∈ A then π₁ v else π₂ v),
      ?_, ?_, ?_, ?_⟩
    · refine Finset.union_subset (Finset.union_subset h1 (a1.trans (h3.trans
        Finset.sdiff_subset))) (b1.trans (Finset.sdiff_subset.trans Finset.sdiff_subset))
    · have := Finset.card_union_le (S₀ ∪ S₁) S₂
      have := Finset.card_union_le S₀ S₁
      rw [pow_succ]
      linarith
    · intro a ha b hb hab
      have hbU : b ∈ U \ S₀ := by
        simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hb ⊢
        exact ⟨hb.1, hb.2.1.1⟩
      have haU : a ∈ U \ S₀ := by
        simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at ha ⊢
        exact ⟨ha.1, ha.2.1.1⟩
      rcases hU a ha with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;> rcases hU b hb with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
      · simp only [ha1, hb1, ite_true, a3 a ha2 b hb2 hab]
      · exact (hb1 (h4 a ha1 b hbU hab)).elim
      · exact (ha1 (h4 b hb1 a haU hab.symm)).elim
      · simp only [ha1, hb1, ite_false, b3 a ha2 b hb2 hab]
    · intro i
      have hs : ∀ v, (Fin.cons (decide (v ∈ A)) (if v ∈ A then π₁ v else π₂ v) :
          Fin (n + 1) → Bool) = i → decide (v ∈ A) = i 0 ∧
            (if v ∈ A then π₁ v else π₂ v) = Fin.tail i := by
        rintro v rfl
        exact ⟨rfl, by rw [Fin.tail_cons]⟩
      cases hi : i 0 with
      | true =>
        have hsub : (U \ (S₀ ∪ S₁ ∪ S₂)).filter (fun v => (Fin.cons (decide (v ∈ A))
            (if v ∈ A then π₁ v else π₂ v) : Fin (n + 1) → Bool) = i) ⊆
            (A \ S₁).filter fun v => π₁ v = Fin.tail i := by
          intro v hv
          rw [Finset.mem_filter] at hv ⊢
          obtain ⟨h7, h8⟩ := hs v hv.2
          have hvA : v ∈ A := of_decide_eq_true (h7.trans hi)
          rw [ite_eq_left hvA] at h8
          exact ⟨((hU v hv.1).resolve_right fun h => h.1 hvA).2, h8⟩
        have h7 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => hμ v
        have h8 := a4 (Fin.tail i)
        have h9 : (0 : ℝ) < 4 ^ n := by positivity
        have h10 : (0 : ℝ) < 3 ^ n := by positivity
        calc _ ≤ 4 ^ (n + 1) * ∑ v ∈ (A \ S₁).filter (fun v => π₁ v = Fin.tail i), μ v := by gcongr
          _ = 4 * (4 ^ n * ∑ v ∈ (A \ S₁).filter (fun v => π₁ v = Fin.tail i), μ v) := by ring
          _ ≤ 4 * (3 ^ n * ∑ v ∈ A, μ v) := by gcongr
          _ = 3 ^ n * (4 * ∑ v ∈ A, μ v) := by ring
          _ ≤ 3 ^ n * (3 * ∑ v ∈ U, μ v) := by gcongr
          _ = _ := by ring
      | false =>
        have hsub : (U \ (S₀ ∪ S₁ ∪ S₂)).filter (fun v => (Fin.cons (decide (v ∈ A))
            (if v ∈ A then π₁ v else π₂ v) : Fin (n + 1) → Bool) = i) ⊆
            (((U \ S₀) \ A) \ S₂).filter fun v => π₂ v = Fin.tail i := by
          intro v hv
          rw [Finset.mem_filter] at hv ⊢
          obtain ⟨h7, h8⟩ := hs v hv.2
          have hvA : v ∉ A := of_decide_eq_false (h7.trans hi)
          rw [ite_eq_right hvA] at h8
          exact ⟨((hU v hv.1).resolve_left fun h => hvA h.1).2, h8⟩
        have h7 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => hμ v
        have h8 := b4 (Fin.tail i)
        have h9 : (0 : ℝ) < 4 ^ n := by positivity
        have h10 : (0 : ℝ) < 3 ^ n := by positivity
        calc _ ≤ 4 ^ (n + 1) * ∑ v ∈ (((U \ S₀) \ A) \ S₂).filter
                (fun v => π₂ v = Fin.tail i), μ v := by gcongr
          _ = 4 * (4 ^ n * ∑ v ∈ (((U \ S₀) \ A) \ S₂).filter
                (fun v => π₂ v = Fin.tail i), μ v) := by ring
          _ ≤ 4 * (3 ^ n * ∑ v ∈ (U \ S₀) \ A, μ v) := by gcongr
          _ = 3 ^ n * (4 * ∑ v ∈ (U \ S₀) \ A, μ v) := by ring
          _ ≤ 3 ^ n * (3 * ∑ v ∈ U, μ v) := by gcongr
          _ = _ := by ring

/-- **A sparse separator.** There is a set `Z` of at most `(t + 1) |U| / M` vertices, up to a
constant factor, such that the components of `K[U] - Z` have at most `M` vertices. Here `C` is a
function that is constant on them. -/
theorem sparse (hK : WidthLE K t) (M : ℕ) (hM : 1 ≤ M) : ∀ (n : ℕ) (U : Finset V), U.card = n →
    ∃ (Z : Finset V) (C : V → Finset V), Z ⊆ U ∧ M * Z.card + (if M < n then M * (t + 1) else 0) ≤
        8 * (t + 1) * n ∧ (n ≤ M → Z = ∅) ∧
      (∀ a ∈ U \ Z, a ∈ C a ∧ C a ⊆ U ∧ (C a).card ≤ M) ∧
      ∀ a ∈ U \ Z, ∀ b ∈ U \ Z, K.Adj a b → C a = C b := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U hU
  by_cases hn : M < n
  · obtain ⟨S, A, h1, h2, h3, h4, h5, h6⟩ := halve hK (fun _ => 1) (fun _ => zero_le_one) U
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h5 h6
    rw [hU] at h5 h6
    have h5' : 4 * A.card ≤ 3 * n := by exact_mod_cast h5
    have h6' : 4 * ((U \ S) \ A).card ≤ 3 * n := by exact_mod_cast h6
    obtain ⟨Z₁, C₁, a1, a2, a0, a3, a4⟩ := ih A.card (by omega) A rfl
    obtain ⟨Z₂, C₂, b1, b2, b0, b3, b4⟩ := ih ((U \ S) \ A).card (by omega) _ rfl
    have hU' : ∀ v, v ∈ U \ (S ∪ Z₁ ∪ Z₂) → (v ∈ A ∧ v ∈ A \ Z₁) ∨
        (v ∉ A ∧ v ∈ ((U \ S) \ A) \ Z₂) := by
      intro v hv
      simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hv ⊢
      by_cases h : v ∈ A
      · exact .inl ⟨h, h, hv.2.1.2⟩
      · exact .inr ⟨h, ⟨⟨hv.1, hv.2.1.1⟩, h⟩, hv.2.2⟩
    have hAU : A ⊆ U := h3.trans Finset.sdiff_subset
    have hBU : (U \ S) \ A ⊆ U := Finset.sdiff_subset.trans Finset.sdiff_subset
    refine ⟨S ∪ Z₁ ∪ Z₂, fun v => if v ∈ A then C₁ v else C₂ v, ?_, ?_, fun h => absurd hn (not_lt.2 h),
      ?_, ?_⟩
    · exact Finset.union_subset (Finset.union_subset h1 (a1.trans hAU)) (b1.trans hBU)
    · rw [ite_eq_left hn]
      have e1 := Finset.card_union_le (S ∪ Z₁) Z₂
      have e2 := Finset.card_union_le S Z₁
      have e3 : A.card + ((U \ S) \ A).card = (U \ S).card := by
        rw [Finset.card_sdiff_of_subset h3]
        have := Finset.card_le_card h3
        omega
      have e4 : (U \ S).card ≤ n := hU ▸ Finset.card_le_card Finset.sdiff_subset
      have e5 : M * (S ∪ Z₁ ∪ Z₂).card ≤ M * S.card + M * Z₁.card + M * Z₂.card := by
        rw [← mul_add, ← mul_add]
        exact Nat.mul_le_mul_left _ (by omega)
      have e6 : M * S.card ≤ M * (t + 1) := Nat.mul_le_mul_left _ h2
      have e7 : M * (t + 1) ≤ n * (t + 1) := Nat.mul_le_mul_right _ hn.le
      set x := A.card
      set y := ((U \ S) \ A).card
      set T := t + 1
      have e8 : M * Z₁.card ≤ 8 * T * x - (if M < x then M * T else 0) := by omega
      have e9 : M * Z₂.card ≤ 8 * T * y - (if M < y then M * T else 0) := by omega
      have e10 : 8 * T * x + 8 * T * y ≤ 8 * T * n := by
        rw [← mul_add]; exact Nat.mul_le_mul_left _ (e3.trans_le e4)
      have e11 : 4 * (8 * T * x) ≤ 3 * (8 * T * n) := by
        calc 4 * (8 * T * x) = 8 * T * (4 * x) := by ring
          _ ≤ 8 * T * (3 * n) := Nat.mul_le_mul_left _ h5'
          _ = _ := by ring
      have e12 : 4 * (8 * T * y) ≤ 3 * (8 * T * n) := by
        calc 4 * (8 * T * y) = 8 * T * (4 * y) := by ring
          _ ≤ 8 * T * (3 * n) := Nat.mul_le_mul_left _ h6'
          _ = _ := by ring
      have e13 : 8 * (M * T) ≤ 8 * T * n := by
        calc 8 * (M * T) ≤ 8 * (n * T) := Nat.mul_le_mul_left _ e7
          _ = _ := by ring
      by_cases c1 : M < x <;> by_cases c2 : M < y
      · simp only [c1, c2, ite_true] at a2 b2
        omega
      · rw [b0 (not_lt.1 c2), Finset.card_empty, mul_zero] at e5
        simp only [c1, ite_true] at a2
        rw [b0 (not_lt.1 c2)]
        omega
      · rw [a0 (not_lt.1 c1), Finset.card_empty, mul_zero] at e5
        simp only [c2, ite_true] at b2
        rw [a0 (not_lt.1 c1)]
        omega
      · rw [a0 (not_lt.1 c1), b0 (not_lt.1 c2), Finset.card_empty, mul_zero] at e5
        rw [a0 (not_lt.1 c1), b0 (not_lt.1 c2)]
        omega
    · intro a ha
      rcases hU' a ha with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
      · simp only [ha1, ite_true]
        exact ⟨(a3 a ha2).1, (a3 a ha2).2.1.trans hAU, (a3 a ha2).2.2⟩
      · simp only [ha1, ite_false]
        exact ⟨(b3 a ha2).1, (b3 a ha2).2.1.trans hBU, (b3 a ha2).2.2⟩
    · intro a ha b hb hab
      have hbU : b ∈ U \ S := by
        simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hb ⊢
        exact ⟨hb.1, hb.2.1.1⟩
      have haU : a ∈ U \ S := by
        simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at ha ⊢
        exact ⟨ha.1, ha.2.1.1⟩
      rcases hU' a ha with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;>
        rcases hU' b hb with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
      · simp only [ha1, hb1, ite_true, a4 a ha2 b hb2 hab]
      · exact (hb1 (h4 a ha1 b hbU hab)).elim
      · exact (ha1 (h4 b hb1 a haU hab.symm)).elim
      · simp only [ha1, hb1, ite_false, b4 a ha2 b hb2 hab]
  · refine ⟨∅, fun _ => U, Finset.empty_subset _, by simp [hn], fun _ => rfl, fun a ha => ?_, fun _ _ _ _ _ => rfl⟩
    exact ⟨(Finset.mem_sdiff.1 ha).1, subset_rfl, by change U.card ≤ M; omega⟩

end BTW
