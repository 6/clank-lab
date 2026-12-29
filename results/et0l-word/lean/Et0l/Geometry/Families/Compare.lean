import Et0l.Geometry.Families.NewFamily

/-!
# Comparison of the new family with the earlier ones
-/

namespace Et0l.Families

open Pointwise

variable {G : Type} [Group G] {q : ℕ} {φ : Fin q → G} {P m : ℕ} {F : Fin m → Fam G P} {N : Set ℕ}

/-! ### Lists of families -/

theorem exists_map_castSucc (l : List (Fin (m + 1))) (h : Fin.last m ∉ l) :
    ∃ l' : List (Fin m), l = l'.map Fin.castSucc := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons c l ih =>
    simp only [List.mem_cons, not_or] at h
    obtain ⟨l', rfl⟩ := ih h.2
    obtain ⟨c', rfl⟩ := Fin.exists_castSucc_eq.2 (Ne.symm h.1)
    exact ⟨c' :: l', rfl⟩

theorem admits3_castSucc : ∀ {l : List (Fin m)}, Admits3 (l.map Fin.castSucc) → Admits3 l
  | [], h => h
  | [_], _ => trivial
  | [_, _], h => fun h' => h (congrArg _ h')
  | [_, _, _], h => ⟨fun h' => h.1 (congrArg _ h'), fun h' => h.2.1 (congrArg _ h'),
      fun h' => h.2.2.1 (congrArg _ h'), h.2.2.2⟩
  | _ :: _ :: _ :: _ :: _, h => h

theorem admits4_castSucc : ∀ {l : List (Fin m)}, Admits4 (l.map Fin.castSucc) → Admits4 l
  | [], h => h
  | [_], h => h
  | [_, _], h => h
  | [_, _, _], h => h
  | [a, b, c, d], h => by
      obtain ⟨h1, h2, h3⟩ := h
      refine ⟨List.Nodup.of_map Fin.castSucc h1, ?_, ?_⟩
      · simp only [max_lt_iff, lt_min_iff, Fin.castSucc_lt_castSucc_iff] at h2 ⊢; exact h2
      · simp only [max_lt_iff, lt_min_iff, Fin.castSucc_lt_castSucc_iff] at h3 ⊢; exact h3
  | _ :: _ :: _ :: _ :: _ :: _, h => h

/-- The latest family stands first or last in an admitted sequence, and the rest is admitted. -/
theorem admits3_last {l : List (Fin (m + 1))} (h : Admits3 l) (hl : Fin.last m ∈ l) :
    ∃ l' : List (Fin m), (l' = [] ∨ Admits3 l') ∧
      (l = Fin.last m :: l'.map Fin.castSucc ∨ l = l'.map Fin.castSucc ++ [Fin.last m]) := by
  match l, h, hl with
  | [x], _, hl =>
    simp only [List.mem_singleton] at hl
    exact ⟨[], Or.inl rfl, Or.inl (by simp [hl])⟩
  | [x, y], h, hl =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · obtain ⟨y', rfl⟩ := Fin.exists_castSucc_eq.2 (Ne.symm h)
      exact ⟨[y'], Or.inr trivial, Or.inl rfl⟩
    · obtain ⟨x', rfl⟩ := Fin.exists_castSucc_eq.2 h
      exact ⟨[x'], Or.inr trivial, Or.inr rfl⟩
  | [x, y, z], ⟨h1, h2, h3, h4⟩, hl =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    have hy : y ≠ Fin.last m := by
      rintro rfl
      rcases h4 with h4 | h4 <;> exact absurd (Fin.le_last _) (not_le.2 h4)
    obtain ⟨y', rfl⟩ := Fin.exists_castSucc_eq.2 hy
    rcases hl with rfl | h5 | rfl
    · obtain ⟨z', rfl⟩ := Fin.exists_castSucc_eq.2 (Ne.symm h3)
      exact ⟨[y', z'], Or.inr fun h => h2 (congrArg _ h), Or.inl rfl⟩
    · exact absurd h5.symm hy
    · obtain ⟨x', rfl⟩ := Fin.exists_castSucc_eq.2 h3
      exact ⟨[x', y'], Or.inr fun h => h1 (congrArg _ h), Or.inr rfl⟩

/-- When four admitted families are rotated so that the latest stands at the end, the other
three are admitted. -/
theorem admits4_last {l : List (Fin (m + 1))} (h : Admits4 l) (hl : Fin.last m ∈ l) :
    ∃ l₁ l₂ : List (Fin m), Admits3 (l₂ ++ l₁) ∧
      l = l₁.map Fin.castSucc ++ Fin.last m :: l₂.map Fin.castSucc := by
  match l, h, hl with
  | [x, y, z, w], ⟨h1, h2, h3⟩, hl =>
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h1
    obtain ⟨⟨h4, h5, h6⟩, ⟨h7, h8⟩, h9, -⟩ := h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · obtain ⟨y, rfl⟩ := Fin.exists_castSucc_eq.2 (Ne.symm h4)
      obtain ⟨z, rfl⟩ := Fin.exists_castSucc_eq.2 (Ne.symm h5)
      obtain ⟨w, rfl⟩ := Fin.exists_castSucc_eq.2 (Ne.symm h6)
      refine ⟨[], [y, z, w], ?_, rfl⟩
      simp only [max_lt_iff, lt_min_iff, Fin.lt_def, Fin.ext_iff, Fin.val_castSucc,
        Fin.val_last] at *
      simp only [List.append_nil, Admits3, Fin.lt_def, ne_eq, Fin.ext_iff]
      omega
    · obtain ⟨x, rfl⟩ := Fin.exists_castSucc_eq.2 h4
      obtain ⟨z, rfl⟩ := Fin.exists_castSucc_eq.2 (Ne.symm h7)
      obtain ⟨w, rfl⟩ := Fin.exists_castSucc_eq.2 (Ne.symm h8)
      refine ⟨[x], [z, w], ?_, rfl⟩
      simp only [max_lt_iff, lt_min_iff, Fin.lt_def, Fin.ext_iff, Fin.val_castSucc,
        Fin.val_last] at *
      simp only [List.cons_append, List.nil_append, Admits3, Fin.lt_def, ne_eq, Fin.ext_iff]
      omega
    · obtain ⟨x, rfl⟩ := Fin.exists_castSucc_eq.2 h5
      obtain ⟨y, rfl⟩ := Fin.exists_castSucc_eq.2 h7
      obtain ⟨w, rfl⟩ := Fin.exists_castSucc_eq.2 (Ne.symm h9)
      refine ⟨[x, y], [w], ?_, rfl⟩
      simp only [max_lt_iff, lt_min_iff, Fin.lt_def, Fin.ext_iff, Fin.val_castSucc,
        Fin.val_last] at *
      simp only [List.cons_append, List.nil_append, Admits3, Fin.lt_def, ne_eq, Fin.ext_iff]
      omega
    · obtain ⟨x, rfl⟩ := Fin.exists_castSucc_eq.2 h6
      obtain ⟨y, rfl⟩ := Fin.exists_castSucc_eq.2 h8
      obtain ⟨z, rfl⟩ := Fin.exists_castSucc_eq.2 h9
      refine ⟨[x, y, z], [], ?_, rfl⟩
      simp only [max_lt_iff, lt_min_iff, Fin.lt_def, Fin.ext_iff, Fin.val_castSucc,
        Fin.val_last] at *
      simp only [List.nil_append, Admits3, Fin.lt_def, ne_eq, Fin.ext_iff]
      omega

/-- The earlier families followed by a new one. -/
abbrev add (F : Fin m → Fam G P) (f : Fam G P) : Fin (m + 1) → Fam G P :=
  Fin.snoc (α := fun _ => Fam G P) F f

theorem IsProd.old {f : Fam G P} {N' : Set ℕ} (hN : N' ⊆ N) {ρ : ℕ} :
    ∀ {l : List (Fin m)} {s : ℕ} {g : G}, IsProd φ (add F f) N' ρ (l.map Fin.castSucc) s g →
      IsProd φ F N ρ l s g
  | [], _, _, hp => hp
  | c :: _, _, _, ⟨b, t, g', s₁, s₂, h1, h2, h3, h4⟩ => by
      have h5 : add F f c.castSucc = F c := Fin.snoc_castSucc _ _ _
      rw [h5] at h2
      obtain ⟨n, hn, h2⟩ := h2
      exact ⟨b, t, g', s₁, s₂, h1, ⟨n, hN hn, h2⟩, IsProd.old hN h3, h4⟩

/-- A product with bounded sizes lies in a power of a finite set. -/
theorem IsProd.mem_pow [DecidableEq G] {Y : Finset G} {ρ S : ℕ} (hb : ∀ g, wlen φ g ≤ ρ → g ∈ Y)
    (ht : ∀ c s g, s ≤ S → (F c).Term N s g → g ∈ Y) :
    ∀ {l : List (Fin m)} {s : ℕ} {g : G}, s ≤ S → IsProd φ F N ρ l s g →
      g ∈ Y ^ (2 * l.length + 1)
  | [], _, _, _, hp => by simpa using hb _ hp.2
  | c :: l, _, _, hs, ⟨b, t, g', s₁, s₂, h1, h2, h3, h4, h5⟩ => by
      have h6 := IsProd.mem_pow hb ht (by omega) h3
      have h7 : 2 * (c :: l).length + 1 = 1 + 1 + (2 * l.length + 1) := by
        rw [List.length_cons]; ring
      rw [h5, h7, pow_add, pow_add, pow_one]
      exact Finset.mul_mem_mul (Finset.mul_mem_mul (hb _ h1) (ht c s₁ t (by omega) h2)) h6

/-! ### Numbers -/

theorem numeric_long (C e ρ σ : ℕ) : ∃ C', ∀ L s s', s ^ (2 * e + 1) < s' →
    s' ≤ C * (L + ρ + σ * s + 1) ^ e → s' ≤ C' * (L + 1) ^ (2 * e) := by
  set A := 2 * (ρ + σ + 1) with hA
  set B := C * A ^ e with hB
  refine ⟨B * B, fun L s s' h1 h2 => ?_⟩
  have hL : (L + 1) ^ e ≤ (L + 1) ^ (2 * e) := Nat.pow_le_pow_right (by omega) (by omega)
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have h3 : s' ≤ B * (L + 1) ^ e := by
      refine h2.trans ?_
      rw [hB, mul_assoc, ← mul_pow]
      refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
      rw [hA]; nlinarith [Nat.zero_le (ρ * L), Nat.zero_le (σ * L)]
    calc s' ≤ B * (L + 1) ^ e := h3
      _ ≤ (B * B) * (L + 1) ^ (2 * e) := Nat.mul_le_mul (Nat.le_mul_self B) hL
  · have h3 : s' ≤ B * (L + 1) ^ e * s ^ e := by
      refine h2.trans ?_
      rw [hB, mul_assoc, mul_assoc, ← mul_pow, ← mul_pow]
      refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
      have h4 : L + ρ + σ * s + 1 ≤ (ρ + σ + 1) * ((L + 1) * s) := by
        have h5 : L + 1 ≤ (L + 1) * s := Nat.le_mul_of_pos_right _ hs
        have h6 : s ≤ (L + 1) * s := Nat.le_mul_of_pos_left _ (by omega)
        have h7 : ρ ≤ ρ * ((L + 1) * s) := Nat.le_mul_of_pos_right _ (by positivity)
        have h8 : σ * s ≤ σ * ((L + 1) * s) := Nat.mul_le_mul_left _ h6
        calc L + ρ + σ * s + 1 ≤ ρ * ((L + 1) * s) + σ * ((L + 1) * s) + (L + 1) * s := by omega
          _ = _ := by ring
      calc _ ≤ (ρ + σ + 1) * ((L + 1) * s) := h4
        _ ≤ A * ((L + 1) * s) := Nat.mul_le_mul_right _ (by omega)
    have h4 : s ^ e * s ^ (e + 1) < s ^ e * (B * (L + 1) ^ e) := by
      calc s ^ e * s ^ (e + 1) = s ^ (2 * e + 1) := by rw [← pow_add]; congr 1; ring
        _ < s' := h1
        _ ≤ _ := h3.trans (le_of_eq (by ring))
    have h5 : s ^ e ≤ B * (L + 1) ^ e :=
      (Nat.pow_le_pow_right hs (by omega)).trans (Nat.lt_of_mul_lt_mul_left h4).le
    calc s' ≤ B * (L + 1) ^ e * s ^ e := h3
      _ ≤ B * (L + 1) ^ e * (B * (L + 1) ^ e) := Nat.mul_le_mul_left _ h5
      _ = _ := by rw [two_mul e, pow_add]; ring

theorem numeric_card {q m D K s : ℕ} (hs : 2 + m * D * 2 ^ D ≤ s) :
    (q + 1) ^ Nat.log 2 s + m * (D * (s ^ K + 1) ^ D) ≤ s ^ (q + K * D + 2) := by
  have hs2 : 2 ≤ s := by omega
  have hs0 : s ≠ 0 := by omega
  have h1 : (q + 1) ^ Nat.log 2 s ≤ s ^ (q + K * D) := by
    calc (q + 1) ^ Nat.log 2 s ≤ (2 ^ q) ^ Nat.log 2 s :=
          Nat.pow_le_pow_left Nat.lt_two_pow_self _
      _ = (2 ^ Nat.log 2 s) ^ q := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ s ^ q := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hs0) _
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : m * (D * (s ^ K + 1) ^ D) ≤ s * s ^ (q + K * D) := by
    have h3 : s ^ K + 1 ≤ 2 * s ^ K := by have := Nat.one_le_pow K s (by omega); omega
    calc m * (D * (s ^ K + 1) ^ D) ≤ m * (D * (2 * s ^ K) ^ D) := by gcongr
      _ = m * D * 2 ^ D * s ^ (K * D) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ s * s ^ (q + K * D) :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
  calc _ ≤ s ^ (q + K * D) + s * s ^ (q + K * D) := Nat.add_le_add h1 h2
    _ = (1 + s) * s ^ (q + K * D) := by ring
    _ ≤ s ^ 2 * s ^ (q + K * D) := Nat.mul_le_mul_right _ (by nlinarith)
    _ = _ := by ring

/-! ### The forbidden sets -/

open Classical in
/-- Pairs of factors around a new term of size `s`: products of up to nine elements that are
short or terms of earlier families of size at most `s ^ K`. -/
theorem exists_forbidden (hφ : IsSymmGen φ) (hF : Good φ F N) (K : ℕ) :
    ∃ (H : ℕ → Finset G) (E s₀ : ℕ), (∀ s, s₀ ≤ s → (H s ×ˢ H s).card ≤ s ^ E) ∧
      (∀ s, ∀ g ∈ H s, g⁻¹ ∈ H s) ∧
      ∀ s ρ l s' g, ρ ≤ Nat.log 2 s → l.length ≤ 4 → s' ≤ s ^ K → IsProd φ F N ρ l s' g →
        g ∈ H s := by
  obtain ⟨D, hD⟩ := hF.count
  have hT : ∀ c S, ∃ T : Finset G, (∀ g, g ∈ T ↔ ∃ s ≤ S, (F c).Term N s g) ∧
      T.card ≤ D * (S + 1) ^ D := by
    intro c S
    have h1 := hD c S
    have h2 := Set.finite_of_encard_le_coe h1
    refine ⟨h2.toFinset, fun g => by simp, ?_⟩
    rw [h2.encard_eq_coe_toFinset_card] at h1
    exact_mod_cast h1
  choose T hT hTc using hT
  let Y : ℕ → Finset G := fun s =>
    ball φ (Nat.log 2 s) ∪ Finset.univ.biUnion fun c => T c (s ^ K)
  have hY1 : ∀ s, (1 : G) ∈ Y s := fun s => Finset.mem_union_left _ (one_mem_ball hφ _)
  have hYinv : ∀ s, (Y s)⁻¹ = Y s := by
    intro s
    have h1 : ∀ g ∈ Y s, g⁻¹ ∈ Y s := by
      intro g hg
      rcases Finset.mem_union.1 hg with h | h
      · exact Finset.mem_union_left _ ((mem_ball hφ).2 (by
          rw [wlen_inv hφ]; exact (mem_ball hφ).1 h))
      · obtain ⟨c, hc, h⟩ := Finset.mem_biUnion.1 h
        obtain ⟨s', hs', h⟩ := (hT _ _ _).1 h
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨c, hc, (hT _ _ _).2 ⟨s', hs', h.inv⟩⟩)
    ext g
    rw [Finset.mem_inv']
    exact ⟨fun h => by simpa using h1 _ h, h1 g⟩
  have hYc : ∀ s, 2 + m * D * 2 ^ D ≤ s → (Y s).card ≤ s ^ (q + K * D + 2) := by
    intro s hs
    refine le_trans ?_ (numeric_card hs)
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add (card_ball_le φ _) ?_)
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun c _ => hTc c (s ^ K)).trans ?_)
    simp
  refine ⟨fun s => Y s ^ 9, (q + K * D + 2) * 18, 2 + m * D * 2 ^ D, ?_, ?_, ?_⟩
  · intro s hs
    rw [Finset.card_product]
    have h1 : (Y s ^ 9).card ≤ (s ^ (q + K * D + 2)) ^ 9 :=
      Finset.card_pow_le.trans (Nat.pow_le_pow_left (hYc s hs) 9)
    calc _ ≤ (s ^ (q + K * D + 2)) ^ 9 * (s ^ (q + K * D + 2)) ^ 9 := Nat.mul_le_mul h1 h1
      _ = _ := by rw [← pow_add, ← pow_mul]
  · intro s g hg
    have h1 : (Y s ^ 9)⁻¹ = Y s ^ 9 := by rw [← inv_pow, hYinv]
    change g ∈ Y s ^ 9 at hg
    change g⁻¹ ∈ Y s ^ 9
    rw [← h1, Finset.mem_inv']
    simpa using hg
  · intro s ρ l s' g hρ hl hs' h
    have h1 := h.mem_pow (Y := Y s) (S := s ^ K)
      (fun g hg => Finset.mem_union_left _ ((mem_ball hφ).2 (hg.trans hρ)))
      (fun c r g hr hg => Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨c, Finset.mem_univ _, (hT _ _ _).2 ⟨r, hr, hg⟩⟩)) hs'
    exact Finset.pow_subset_pow_right (hY1 s) (by omega) h1

/-! ### The step -/

/-- Adding a family. -/
theorem stepStatement (hD : DoublingInput) : StepStatement := by
  classical
  intro G _ q φ hφ P m F N hNinf hNr hF a st hA
  obtain ⟨e, he⟩ := hF.long
  set K := 2 * e + 1 with hK
  obtain ⟨H, E, s₀, hH1, hH2, hH3⟩ := exists_forbidden hφ hF K
  obtain ⟨w, T₀, hw⟩ := new_family hD hφ hA P E s₀ (fun s => H s ×ˢ H s) hH1 (by
    intro t u hu
    have := Finset.mem_product.1 hu
    exact Finset.mem_product.2 ⟨hH2 _ _ this.2, hH2 _ _ this.1⟩)
  set f : Fam G P := ⟨a, st, w⟩ with hf
  obtain ⟨σ, hσ⟩ := f.exists_step hφ
  set N' := N ∩ {n | T₀ ≤ n} with hN'
  have hN'inf : N'.Infinite := by
    have h1 : N' = N \ {n | n < T₀} := by ext n; simp [hN']
    rw [h1]
    exact hNinf.sdiff (Set.finite_lt_nat T₀)
  have hsub : N' ⊆ N := Set.inter_subset_left
  obtain ⟨hw1, hw2, hw3, hw4⟩ := hw N' (hsub.trans hNr) fun n hn => hn.2
  -- a new term next to a product over earlier families
  have core : ∀ ρ, ∃ C, ∀ (l' : List (Fin m)) (s s' : ℕ) (b z g' g : G), (l' = [] ∨ Admits3 l') →
      IsProd φ F N ρ l' s' g' → wlen φ b ≤ ρ → f.Term N' s z →
      (g = b * z * g' ∨ g = g' * z * b) →
      max s s' ≤ C * (wlen φ g + 1) ^ (100 * K + 2 * e) := by
    intro ρ
    obtain ⟨C₀, hC₀⟩ := he ρ
    obtain ⟨C₁, hC₁⟩ := numeric_long C₀ e ρ σ
    refine ⟨(T₀ + 2 ^ ρ) ^ K + 1 + C₁, fun l' s s' b z g' g hl' hg' hb hz hg => ?_⟩
    have hW : 1 ≤ wlen φ g + 1 := by omega
    have hsK : s ≤ s ^ K := Nat.le_self_pow (by omega) s
    by_cases h1 : s' ≤ s ^ K
    · have h2 : max s s' ≤ s ^ K := max_le hsK h1
      by_cases h3 : T₀ + 2 ^ ρ ≤ s
      · have h9 : T₀ ≤ s := (Nat.le_add_right _ _).trans h3
        have h4 : ρ ≤ Nat.log 2 s :=
          Nat.le_log_of_pow_le (by norm_num) ((Nat.le_add_left _ _).trans h3)
        have hl4 : l'.length ≤ 4 := by
          rcases hl' with rfl | h
          · simp
          · match l', h with
            | [_], _ => simp
            | [_, _], _ => simp
            | [_, _, _], _ => simp
        have h5 : b ∈ H s := hH3 s ρ [] 0 b h4 (by simp) (Nat.zero_le _) (IsProd.of_ball hb)
        have h6 : g' ∈ H s := hH3 s ρ l' s' g' h4 hl4 h1 hg'
        have h7 : rad s < wlen φ g := by
          rcases hg with rfl | rfl
          · exact hw1 s z h9 hz (b, g') (Finset.mem_product.2 ⟨h5, h6⟩)
          · exact hw1 s z h9 hz (g', b) (Finset.mem_product.2 ⟨h6, h5⟩)
        have h8 : s ≤ (wlen φ g + 1) ^ 100 :=
          (lt_rad_succ s).le.trans (Nat.pow_le_pow_left (by omega) _)
        calc max s s' ≤ s ^ K := h2
          _ ≤ ((wlen φ g + 1) ^ 100) ^ K := Nat.pow_le_pow_left h8 K
          _ = 1 * (wlen φ g + 1) ^ (100 * K) := by rw [← pow_mul, one_mul]
          _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hW (by omega))
      · have h4 : s ^ K ≤ (T₀ + 2 ^ ρ) ^ K := Nat.pow_le_pow_left (by omega) K
        calc max s s' ≤ (T₀ + 2 ^ ρ) ^ K * 1 := by omega
          _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.one_le_pow _ _ hW)
    · have h1 := not_le.1 h1
      have h2 : Admits3 l' := by
        rcases hl' with rfl | h
        · have : s' = 0 := hg'.1
          omega
        · exact h
      have h3 := hC₀ l' h2 s' g' hg'
      have h4 : wlen φ g' ≤ wlen φ g + ρ + σ * s := by
        have h5 := hσ N' s z hz
        have h6 := wlen_inv hφ b
        have h7 := wlen_inv hφ z
        rcases hg with rfl | rfl
        · have h8 : g' = z⁻¹ * b⁻¹ * (b * z * g') := by group
          have h9 := wlen_mul hφ (z⁻¹ * b⁻¹) (b * z * g')
          rw [← h8] at h9
          have h10 := wlen_mul hφ z⁻¹ b⁻¹
          omega
        · have h8 : g' = g' * z * b * (b⁻¹ * z⁻¹) := by group
          have h9 := wlen_mul hφ (g' * z * b) (b⁻¹ * z⁻¹)
          rw [← h8] at h9
          have h10 := wlen_mul hφ b⁻¹ z⁻¹
          omega
      have h5 := hC₁ (wlen φ g) s s' h1 (h3.trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by omega) _)))
      calc max s s' ≤ C₁ * (wlen φ g + 1) ^ (2 * e) := by omega
        _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hW (by omega))
  have hlast : add F f (Fin.last m) = f := Fin.snoc_last _ _
  refine ⟨w, N', hN'inf, hsub, ⟨?_, ?_, ?_⟩, hw3, hw4⟩
  · -- the count
    obtain ⟨D₁, hD₁⟩ := hF.count
    obtain ⟨D₂, hD₂⟩ := hw2
    have hmono : ∀ D D' t : ℕ, D ≤ D' → D * (t + 1) ^ D ≤ D' * (t + 1) ^ D' := fun D D' t h =>
      Nat.mul_le_mul h (Nat.pow_le_pow_right (by omega) h)
    refine ⟨D₁ + D₂, fun c t => ?_⟩
    change {g | ∃ s ≤ t, (add F f c).Term N' s g}.encard ≤ _
    induction c using Fin.lastCases with
    | last =>
      rw [hlast]
      exact (hD₂ t).trans (by exact_mod_cast hmono _ _ t (Nat.le_add_left _ _))
    | cast c =>
      have h1 : add F f c.castSucc = F c := Fin.snoc_castSucc _ _ _
      rw [h1]
      refine (Set.encard_le_encard ?_).trans ((hD₁ c t).trans
        (by exact_mod_cast hmono _ _ t (Nat.le_add_right _ _)))
      rintro g ⟨s, hs, n, hn, h⟩
      exact ⟨s, hs, n, hsub hn, h⟩
  · -- (i) and (ii)
    refine ⟨100 * K + 2 * e, fun ρ => ?_⟩
    obtain ⟨C₀, hC₀⟩ := he ρ
    obtain ⟨C, hC⟩ := core (2 * ρ)
    refine ⟨C₀ + C, fun l hl s g h => ?_⟩
    change IsProd φ (add F f) N' ρ l s g at h
    by_cases hmem : Fin.last m ∈ l
    · obtain ⟨l', hl', rfl | rfl⟩ := admits3_last hl hmem
      · obtain ⟨b, z, g', s₁, s₂, h1, h2, h3, rfl, h5⟩ := h
        rw [hlast] at h2
        refine (hC l' s₁ s₂ b z g' g hl' ((IsProd.old hsub h3).mono_rho (by omega)) (by omega) h2
          (Or.inl h5)).trans (Nat.mul_le_mul_right _ (by omega))
      · obtain ⟨g₁, g₂, s₁, s₂, h1, h2, rfl, rfl⟩ := h.split
        obtain ⟨b, z, g', s₃, s₄, h3, h4, h5, rfl, rfl⟩ := h2
        rw [hlast] at h4
        have h0 : s₄ = 0 := h5.1
        subst h0
        have h6 := IsProd.append hφ (IsProd.of_ball h3) (IsProd.old hsub h1)
        rw [List.append_nil, ← two_mul, Nat.max_zero] at h6
        have h7 := hC l' s₃ s₁ g' z (g₁ * b) (g₁ * (b * z * g')) hl' h6 (h5.2.trans (by omega)) h4
          (Or.inr (by group))
        rw [Nat.max_zero, max_comm]
        exact h7.trans (Nat.mul_le_mul_right _ (by omega))
    · obtain ⟨l', rfl⟩ := exists_map_castSucc l hmem
      refine (hC₀ l' (admits3_castSucc hl) s g (IsProd.old hsub h)).trans ?_
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
  · -- (iii)
    intro ρ
    obtain ⟨C₀, hC₀⟩ := hF.cyclic ρ
    obtain ⟨C, hC⟩ := core (2 * ρ)
    refine ⟨C₀ + C, fun l hl s h => ?_⟩
    change IsProd φ (add F f) N' ρ l s 1 at h
    by_cases hmem : Fin.last m ∈ l
    · obtain ⟨l₁, l₂, hl', rfl⟩ := admits4_last hl hmem
      obtain ⟨g₁, g₂, s₁, s₂, h1, h2, rfl, h0⟩ := h.split
      obtain ⟨b, z, g', s₃, s₄, h3, h4, h5, rfl, rfl⟩ := h2
      rw [hlast] at h4
      have h6 := IsProd.append hφ (IsProd.old hsub h1) (IsProd.old hsub h5)
      rw [← two_mul] at h6
      have h7 : (1 : G) = b * z * (g' * g₁) := by
        have h8 : b * z * (g' * g₁) = g₁⁻¹ * (g₁ * (b * z * g')) * g₁ := by group
        rw [h8, ← h0]; group
      have h8 := hC (l₂ ++ l₁) s₃ (max s₄ s₁) b z (g' * g₁) 1 (Or.inr hl') h6 (by omega) h4
        (Or.inl h7)
      rw [wlen_one] at h8
      simp only [zero_add, one_pow, mul_one] at h8
      omega
    · obtain ⟨l', rfl⟩ := exists_map_castSucc l hmem
      exact (hC₀ l' (admits4_castSucc hl) s (IsProd.old hsub h)).trans (by omega)

end Et0l.Families
