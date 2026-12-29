import Et0l.Geometry.Families.Steps

/-!
# Choosing all letters at once

Letters sit at the places of an index set `ι`. Events that depend on finitely many letters and
are rare for the uniform choice can all be avoided at the same time.
-/

namespace Et0l.Families

variable {ι : Type} {a : ℕ}

open Classical in
/-- Extension of a choice on a finite set by the first letter. -/
noncomputable def ext (ha : 0 < a) (D : Finset ι) (z : D → Fin a) : ι → Fin a :=
  fun i => if h : i ∈ D then z ⟨i, h⟩ else ⟨0, ha⟩

open Classical in
/-- The event depends on finitely many letters and has probability at most `1 / K`. -/
def Rare (ha : 0 < a) (E : Set (ι → Fin a)) (K : ℕ) : Prop :=
  ∃ D : Finset ι, (∀ x y : ι → Fin a, (∀ d ∈ D, x d = y d) → x ∈ E → y ∈ E) ∧
    ∀ D' : Finset ι, D ⊆ D' →
      (Finset.univ.filter fun z : D' → Fin a => ext ha D' z ∈ E).card * K ≤ a ^ D'.card

theorem Rare.isOpen {ha : 0 < a} {E : Set (ι → Fin a)} {K : ℕ} (h : Rare ha E K) : IsOpen E := by
  obtain ⟨D, hD, -⟩ := h
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have h1 : (⋂ d ∈ D, {y : ι → Fin a | y d = x d}) ∈ nhds x := by
    refine (Filter.biInter_finset_mem D).2 fun d _ => ?_
    exact (continuous_apply d).continuousAt.preimage_mem_nhds
      (t := {x d}) (by simp [nhds_discrete])
  refine Filter.mem_of_superset h1 fun y hy => hD x y (fun d hd => ?_) hx
  exact (Set.mem_iInter₂.1 hy d hd).symm

theorem sum_inv_sq_lt (T₀ : ℕ) (h : 3 ≤ T₀) (T : ℕ) :
    ∑ t ∈ Finset.Ico T₀ T, (1 : ℝ) / (t : ℝ) ^ 2 < 1 := by
  have h0 : (3 : ℝ) ≤ T₀ := by exact_mod_cast h
  have key : ∀ T, T₀ ≤ T → ∑ t ∈ Finset.Ico T₀ T, (1 : ℝ) / (t : ℝ) ^ 2 ≤
      1 / ((T₀ : ℝ) - 1) - 1 / ((T : ℝ) - 1) := by
    intro T hT
    induction T, hT using Nat.le_induction with
    | base => simp
    | succ T hT ih =>
      rw [Finset.sum_Ico_succ_top hT]
      have h1 : (3 : ℝ) ≤ T := h0.trans (by exact_mod_cast hT)
      have h2 : (1 : ℝ) / (T : ℝ) ^ 2 ≤ 1 / ((T : ℝ) - 1) - 1 / (((T + 1 : ℕ) : ℝ) - 1) := by
        push_cast
        rw [add_sub_cancel_right, div_sub_div _ _ (by linarith) (by linarith),
          div_le_div_iff₀ (by positivity) (by nlinarith)]
        nlinarith
      linarith
  rcases le_total T₀ T with hT | hT
  · have h1 : (3 : ℝ) ≤ T := h0.trans (by exact_mod_cast hT)
    have h2 : 0 < 1 / ((T : ℝ) - 1) := by apply one_div_pos.2; linarith
    have h3 : 1 / ((T₀ : ℝ) - 1) ≤ 1 := by rw [div_le_one] <;> linarith
    linarith [key T hT]
  · simp [Finset.Ico_eq_empty_of_le hT]

/-- All rare events can be avoided at once if those of size `t` have total probability at most
`1 / t ^ 2`. -/
theorem exists_avoid (ha : 0 < a) {κ : Type} (E : ℕ → κ → Set (ι → Fin a)) (I : ℕ → Finset κ)
    {T₀ : ℕ} (hT : 3 ≤ T₀)
    (h : ∀ t, T₀ ≤ t → ∀ k ∈ I t, Rare ha (E t k) ((I t).card * t ^ 2)) :
    ∃ x : ι → Fin a, ∀ t, T₀ ≤ t → ∀ k ∈ I t, x ∉ E t k := by
  classical
  let C : ℕ → Set (ι → Fin a) := fun T => {x | ∀ t, T₀ ≤ t → t < T → ∀ k ∈ I t, x ∉ E t k}
  have hclosed : ∀ T, IsClosed (C T) := by
    intro T
    have : C T = ⋂ t, ⋂ (_ : T₀ ≤ t), ⋂ (_ : t < T), ⋂ k, ⋂ (_ : k ∈ I t), (E t k)ᶜ := by
      ext x; simp [C]
    rw [this]
    exact isClosed_iInter fun t => isClosed_iInter fun h1 => isClosed_iInter fun _ =>
      isClosed_iInter fun k => isClosed_iInter fun hk => ((h t h1 k hk).isOpen).isClosed_compl
  have hanti : Antitone C := fun S T hST x hx t h1 h2 => hx t h1 (h2.trans_le hST)
  have hne : ∀ T, (C T).Nonempty := by
    intro T
    have h' : ∀ t : ℕ, ∀ k : κ, ∃ D : Finset ι, T₀ ≤ t → k ∈ I t → ∀ D' : Finset ι, D ⊆ D' →
        (Finset.univ.filter fun z : D' → Fin a => ext ha D' z ∈ E t k).card *
          ((I t).card * t ^ 2) ≤ a ^ D'.card := by
      intro t k
      by_cases h1 : T₀ ≤ t ∧ k ∈ I t
      · obtain ⟨D, -, hD⟩ := h t h1.1 k h1.2
        exact ⟨D, fun _ _ => hD⟩
      · exact ⟨∅, fun h2 h3 => absurd ⟨h2, h3⟩ h1⟩
    choose D hD using h'
    let D' := (Finset.Ico T₀ T).biUnion fun t => (I t).biUnion (D t)
    have hsub : ∀ t ∈ Finset.Ico T₀ T, ∀ k ∈ I t, D t k ⊆ D' := fun t ht k hk i hi =>
      Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_biUnion.2 ⟨k, hk, hi⟩⟩
    by_contra hempty
    have hall : ∀ z : D' → Fin a, ∃ t ∈ Finset.Ico T₀ T, ∃ k ∈ I t, ext ha D' z ∈ E t k := by
      intro z
      by_contra hz
      push Not at hz
      exact hempty ⟨ext ha D' z, fun t h1 h2 k hk => hz t (Finset.mem_Ico.2 ⟨h1, h2⟩) k hk⟩
    have hcover : (Finset.univ : Finset (D' → Fin a)) ⊆ (Finset.Ico T₀ T).biUnion fun t =>
        (I t).biUnion fun k => Finset.univ.filter fun z => ext ha D' z ∈ E t k := by
      intro z _
      obtain ⟨t, ht, k, hk, hz⟩ := hall z
      exact Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_biUnion.2 ⟨k, hk, by simpa using hz⟩⟩
    have hN : (0 : ℝ) < (a : ℝ) ^ D'.card := by positivity
    have h1 : (a : ℝ) ^ D'.card ≤ ∑ t ∈ Finset.Ico T₀ T, ∑ k ∈ I t,
        ((Finset.univ.filter fun z : D' → Fin a => ext ha D' z ∈ E t k).card : ℝ) := by
      have := (Finset.card_le_card hcover).trans (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun t _ => Finset.card_biUnion_le))
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at this
      exact_mod_cast this
    have h2 : ∀ t ∈ Finset.Ico T₀ T, ∑ k ∈ I t,
        ((Finset.univ.filter fun z : D' → Fin a => ext ha D' z ∈ E t k).card : ℝ) ≤
        (a : ℝ) ^ D'.card * (1 / (t : ℝ) ^ 2) := by
      intro t ht
      have ht0 : 0 < t := by have := (Finset.mem_Ico.1 ht).1; omega
      rcases (I t).eq_empty_or_nonempty with h0 | h0
      · rw [h0, Finset.sum_empty]; positivity
      have hc : (0 : ℝ) < (I t).card := by exact_mod_cast Finset.card_pos.2 h0
      have h3 : ∀ k ∈ I t,
          ((Finset.univ.filter fun z : D' → Fin a => ext ha D' z ∈ E t k).card : ℝ) ≤
          (a : ℝ) ^ D'.card / ((I t).card * (t : ℝ) ^ 2) := by
        intro k hk
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast hD t k (Finset.mem_Ico.1 ht).1 hk D' (hsub t ht k hk)
      refine (Finset.sum_le_sum h3).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      apply le_of_eq
      field_simp
    have h3 := h1.trans (Finset.sum_le_sum h2)
    rw [← Finset.mul_sum] at h3
    nlinarith [sum_inv_sq_lt T₀ hT T]
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    (fun T => hanti (Nat.le_succ T)) hne (hclosed 0).isCompact hclosed
  exact ⟨x, fun t ht k hk => Set.mem_iInter.1 hx (t + 1) t ht (Nat.lt_succ_self t) k hk⟩

section window

variable {G : Type} [Group G] {q : ℕ} {φ : Fin q → G} {st : Fin a → G}

/-- The letter that a code names: a chosen one or a fixed one. -/
def letter (x : ι → Fin a) (c : ι ⊕ Fin a) : Fin a := Sum.elim x id c

/-- The value of a list of codes. -/
def cval (st : Fin a → G) {t : ℕ} (code : Fin t → ι ⊕ Fin a) (x : ι → Fin a) : G :=
  (List.ofFn fun r => st (letter x (code r))).prod

open Classical in
/-- New letters at the places in `U`. -/
noncomputable def mix {t : ℕ} (code : Fin t → ι ⊕ Fin a) (U : Finset (Fin t)) (x : ι → Fin a)
    (y : Fin t → Fin a) : ι → Fin a :=
  fun i => if h : ∃ r ∈ U, code r = Sum.inl i then y h.choose else x i

/-- The places in `U` carry chosen letters that occur nowhere else. -/
structure Single {t : ℕ} (code : Fin t → ι ⊕ Fin a) (U : Finset (Fin t)) : Prop where
  isLeft : ∀ r ∈ U, ∃ i, code r = Sum.inl i
  uniq : ∀ r ∈ U, ∀ r', code r' = code r → r' = r

variable {t : ℕ} {code : Fin t → ι ⊕ Fin a} {U : Finset (Fin t)}

theorem mix_of_mem (hU : Single code U) {r : Fin t} (hr : r ∈ U) {i : ι}
    (hi : code r = Sum.inl i) (x : ι → Fin a) (y : Fin t → Fin a) : mix code U x y i = y r := by
  have h : ∃ r ∈ U, code r = Sum.inl i := ⟨r, hr, hi⟩
  rw [mix, dite_eq_left h]
  congr 1
  exact hU.uniq r hr _ (h.choose_spec.2.trans hi.symm)

theorem mix_of_not {i : ι} (h : ¬ ∃ r ∈ U, code r = Sum.inl i) (x : ι → Fin a)
    (y : Fin t → Fin a) : mix code U x y i = x i := by
  rw [mix, dite_eq_right h]

open Classical in
/-- The pattern that remains when the letters outside `U` are kept. -/
noncomputable def patt (code : Fin t → ι ⊕ Fin a) (U : Finset (Fin t)) (x : ι → Fin a) :
    Fin t → Option (Fin a) :=
  fun r => if r ∈ U then none else some (letter x (code r))

theorem free_patt (x : ι → Fin a) : free (patt code U x) = U.card := by
  classical
  unfold free patt
  congr 1
  ext r
  simp

theorem letter_mix (hU : Single code U) (x : ι → Fin a) (y : Fin t → Fin a) (r : Fin t) :
    letter (mix code U x y) (code r) = fill (patt code U x) y r := by
  classical
  unfold fill patt
  split_ifs with hr
  · obtain ⟨i, hi⟩ := hU.isLeft r hr
    rw [hi]
    exact mix_of_mem hU hr hi x y
  · rcases hc : code r with i | c
    · refine mix_of_not ?_ x y
      rintro ⟨r', hr', h⟩
      exact hr (hU.uniq r' hr' r (hc.trans h.symm) ▸ hr')
    · rfl

theorem cval_mix (hU : Single code U) (x : ι → Fin a) (y : Fin t → Fin a) :
    cval st code (mix code U x y) = val st (patt code U x) y := by
  unfold cval val
  simp only [letter_mix hU]

open Classical in
/-- An event about the value of a list of codes is rare if new letters at the single places
rarely realize it. -/
theorem rare_of_mix (ha : 0 < a) (hU : Single code U) {E : Set (ι → Fin a)} {K : ℕ}
    (D : Finset ι) (hD : ∀ x y : ι → Fin a, (∀ d ∈ D, x d = y d) → x ∈ E → y ∈ E)
    (hcode : ∀ r ∈ U, ∀ i, code r = Sum.inl i → i ∈ D)
    (h : ∀ x, (Finset.univ.filter fun y => mix code U x y ∈ E).card * K ≤ a ^ t) :
    Rare ha E K := by
  refine ⟨D, hD, fun D' hD' => ?_⟩
  let m : (D' → Fin a) → (Fin t → Fin a) → (D' → Fin a) := fun z y i => mix code U (ext ha D' z) y i
  have hext : ∀ (z : D' → Fin a) (i : D'), ext ha D' z i = z i := fun z i => by
    simp [ext]
  have hm : ∀ z y, ext ha D' (m z y) = mix code U (ext ha D' z) y := by
    intro z y
    funext i
    by_cases hi : i ∈ D'
    · exact hext (m z y) ⟨i, hi⟩
    · rw [mix_of_not]
      · simp [ext, hi]
      · rintro ⟨r, hr, hri⟩
        exact hi (hD' (hcode r hr i hri))
  let old : (D' → Fin a) → (Fin t → Fin a) → (Fin t → Fin a) := fun z y r =>
    if r ∈ U then letter (ext ha D' z) (code r) else y r
  have hback : ∀ z y, m (m z y) (old z y) = z := by
    intro z y
    funext i
    change mix code U (ext ha D' (m z y)) (old z y) i = z i
    by_cases h1 : ∃ r ∈ U, code r = Sum.inl (i : ι)
    · obtain ⟨r, hr, hri⟩ := h1
      rw [mix_of_mem hU hr hri]
      simp only [old, ite_eq_left hr, hri, letter, Sum.elim_inl]
      exact hext z i
    · rw [mix_of_not h1, hm, mix_of_not h1]
      exact hext z i
  have hold : ∀ z y, old (m z y) (old z y) = y := by
    intro z y
    funext r
    by_cases hr : r ∈ U
    · simp only [old, ite_eq_left hr, hm]
      obtain ⟨i, hi⟩ := hU.isLeft r hr
      rw [hi]
      exact mix_of_mem hU hr hi _ _
    · simp only [old, ite_eq_right hr]
  have hinj : Function.Injective fun w : (D' → Fin a) × (Fin t → Fin a) =>
      (m w.1 w.2, old w.1 w.2) := by
    refine Function.LeftInverse.injective (g := fun w => (m w.1 w.2, old w.1 w.2)) ?_
    rintro ⟨z, y⟩
    simp only [hback, hold]
  set S := Finset.univ.filter fun z : D' → Fin a => ext ha D' z ∈ E with hS
  have h1 : (S ×ˢ (Finset.univ : Finset (Fin t → Fin a))).card ≤
      (Finset.univ.filter fun w : (D' → Fin a) × (Fin t → Fin a) =>
        mix code U (ext ha D' w.1) w.2 ∈ E).card := by
    refine Finset.card_le_card_of_injOn _ ?_ hinj.injOn
    rintro ⟨z, y⟩ hw
    simp only [hS, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, and_true] at hw
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    rw [← hm, hback]
    exact hw
  have h2 : (Finset.univ.filter fun w : (D' → Fin a) × (Fin t → Fin a) =>
        mix code U (ext ha D' w.1) w.2 ∈ E).card =
      ∑ z : D' → Fin a, (Finset.univ.filter fun y => mix code U (ext ha D' z) y ∈ E).card := by
    simp only [Finset.card_filter]
    rw [Fintype.sum_prod_type]
  have h3 : S.card * a ^ t * K ≤ a ^ D'.card * a ^ t := by
    have h4 : (S ×ˢ (Finset.univ : Finset (Fin t → Fin a))).card = S.card * a ^ t := by
      simp [Finset.card_product]
    rw [← h4]
    refine (Nat.mul_le_mul_right K (h1.trans h2.le)).trans ?_
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum fun z _ => h (ext ha D' z)).trans ?_
    simp
  have h5 : 0 < a ^ t := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ h5
  calc S.card * K * a ^ t = S.card * a ^ t * K := by ring
    _ ≤ _ := h3

open Classical in
/-- The places named by a list of codes. -/
noncomputable def places (code : Fin t → ι ⊕ Fin a) : Finset ι :=
  Finset.univ.biUnion fun r => Sum.elim (fun i => {i}) (fun _ => ∅) (code r)

theorem mem_places {r : Fin t} {i : ι} (h : code r = Sum.inl i) : i ∈ places code := by
  classical
  exact Finset.mem_biUnion.2 ⟨r, Finset.mem_univ _, by simp [h]⟩

theorem cval_congr {x y : ι → Fin a} (h : ∀ d ∈ places code, x d = y d) :
    cval st code x = cval st code y := by
  unfold cval
  congr 2
  funext r
  congr 1
  rcases hc : code r with i | c
  · exact h i (mem_places hc)
  · rfl

open Classical in
/-- The event that the value of a list of codes, between two factors, is short. The factors may
depend on letters that are not at single places. -/
theorem rare_window (ha : 0 < a) {n Q K : ℕ}
    (hR : ∀ (t : ℕ) (p : Fin t → Option (Fin a)), n ^ 6 ≤ free p → ∀ u u' : G,
      (Finset.univ.filter fun y => wlen φ (u * val st p y * u') ≤ n).card * n ^ Q ≤ a ^ t)
    (hU : Single code U) (hn : n ^ 6 ≤ U.card) (hK : K ≤ n ^ Q)
    (u : G) {t' : ℕ} (code' : Fin t' → ι ⊕ Fin a)
    (hcode' : ∀ r ∈ U, ∀ r', code' r' ≠ code r) (u' : G → G) :
    Rare ha {x | wlen φ (u * cval st code x * u' (cval st code' x)) ≤ n} K := by
  refine rare_of_mix ha hU (places code ∪ places code') ?_ ?_ ?_
  · intro x y hxy hx
    rw [Set.mem_ofPred_eq] at hx ⊢
    rwa [← cval_congr (fun d hd => hxy d (Finset.mem_union_left _ hd)),
      ← cval_congr (code := code') (fun d hd => hxy d (Finset.mem_union_right _ hd))]
  · exact fun r _ i hi => Finset.mem_union_left _ (mem_places hi)
  · intro x
    have h1 : ∀ y, cval st code' (mix code U x y) = cval st code' x := by
      intro y
      refine cval_congr fun d hd => mix_of_not ?_ x y
      rintro ⟨r, hr, hrd⟩
      obtain ⟨r', -, hr'⟩ := Finset.mem_biUnion.1 hd
      refine hcode' r hr r' ?_
      rw [hrd]
      rcases hc : code' r' with i | c
      · rw [hc] at hr'; simp only [Sum.elim_inl, Finset.mem_singleton] at hr'; rw [hr']
      · rw [hc] at hr'; simp at hr'
    have h2 := hR t (patt code U x) (by rw [free_patt]; exact hn) u (u' (cval st code' x))
    refine le_trans (Nat.mul_le_mul (le_of_eq ?_) hK) h2
    congr 1
    ext y
    simp [cval_mix hU, h1]

end window

end Et0l.Families
