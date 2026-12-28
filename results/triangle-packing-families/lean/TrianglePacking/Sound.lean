import TrianglePacking.Layer
/-! The checker is sound: a list that passes is a layer. -/
namespace TrianglePacking

theorem far_sound {V : ℤ} (hV : 0 < V) (a : Pt) : ∀ l : List Pt,
    l.Pairwise (fun a b => a.1 + a.2 ≤ b.1 + b.2) → far V a l = true → ∀ b ∈ l, 4 * (V * V) ≤ d2 a b
  | [], _, _ => by simp
  | b :: l, hs, h => by
    rw [List.pairwise_cons] at hs
    rw [far] at h
    split_ifs at h with h1
    · intro b' hb'
      have h2 : a.1 + a.2 + 2 * V ≤ b'.1 + b'.2 := by
        rcases List.mem_cons.1 hb' with rfl | h3
        · exact h1
        · exact h1.trans (hs.1 b' h3)
      have h4 : 2 * V * (2 * V) ≤ (b'.1 + b'.2 - (a.1 + a.2)) * (b'.1 + b'.2 - (a.1 + a.2)) :=
        mul_self_le_mul_self (by linarith) (by linarith)
      unfold d2
      nlinarith [mul_self_nonneg (a.2 - b'.2)]
    · rw [Bool.and_eq_true, decide_eq_true_eq] at h
      intro b' hb'
      rcases List.mem_cons.1 hb' with rfl | h3
      · exact h.1
      · exact far_sound hV a l hs.2 h.2 b' h3

theorem sorted_sound : ∀ l : List Pt, sortedB l = true →
    l.Pairwise (fun a b => a.1 + a.2 ≤ b.1 + b.2)
  | [], _ => List.Pairwise.nil
  | [a], _ => List.pairwise_singleton _ _
  | a :: b :: l, h => by
    rw [sortedB, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := sorted_sound (b :: l) h.2
    refine List.pairwise_cons.2 ⟨?_, ih⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | h3
    · exact h.1
    · exact h.1.trans ((List.pairwise_cons.1 ih).1 x h3)

theorem sweep_sound {V : ℤ} (hV : 0 < V) : ∀ l : List Pt,
    l.Pairwise (fun a b => a.1 + a.2 ≤ b.1 + b.2) → sweep V l = true →
    l.Pairwise (fun a b => 4 * (V * V) ≤ d2 a b)
  | [], _, _ => List.Pairwise.nil
  | a :: l, hs, h => by
    rw [sweep, Bool.and_eq_true] at h
    rw [List.pairwise_cons] at hs
    exact List.pairwise_cons.2 ⟨far_sound hV a l hs.2 h.1, sweep_sound hV l hs.2 h.2⟩

theorem forall_of_pairwise {V : ℤ} : ∀ l : List Pt, l.Pairwise (fun a b => 4 * (V * V) ≤ d2 a b) →
    ∀ a ∈ l, ∀ b ∈ l, a ≠ b → 4 * (V * V) ≤ d2 a b
  | [], _, a, ha, _, _, _ => by simp at ha
  | x :: l, h, a, ha, b, hb, hab => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · exact absurd rfl hab
    · exact h.1 b hb'
    · rw [d2_comm]; exact h.1 a ha'
    · exact forall_of_pairwise l h.2 a ha' b hb' hab

theorem latB_sound {V M r F : ℤ} (hV : 0 < V) {a : Pt} (h : latB V M r F a = true) (i : ℤ)
    (hi : 0 ≤ i) (hi' : i ≤ M - 1 - r) : 4 * (V * V) ≤ d2 a (2 * V * i, r * V + F) := by
  have h1 := Int.emod_nonneg a.1 (by positivity : 2 * V ≠ 0)
  have h2 := Int.emod_lt_of_pos a.1 (by positivity : 0 < 2 * V)
  have h3 := Int.mul_ediv_add_emod a.1 (2 * V)
  set k := a.1 / (2 * V)
  have key : ∀ j : ℤ, (j = -1 ∨ j = 0 ∨ j = 1 ∨ j = 2) → i = k + j →
      4 * (V * V) ≤ d2 a (2 * V * i, r * V + F) := by
    intro j hj e
    unfold latB at h
    rw [List.all_eq_true] at h
    have := h j (by simpa using hj)
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
      decide_eq_true_eq] at this
    rw [show a.1 / (2 * V) + j = i from e.symm] at this
    rcases this with (h | h) | h
    · exact absurd hi h
    · exact absurd hi' h
    · exact h
  by_cases c1 : i ≤ k - 2
  · apply d2_of_col hV
    refine le_trans ?_ (le_abs_self _)
    simp only; nlinarith
  by_cases c2 : k + 3 ≤ i
  · apply d2_of_col hV
    rw [abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    simp only; nlinarith
  exact key (i - k) (by omega) (by ring)

theorem mem_flats {V c : ℤ} {R : ℕ} {a : Pt} : a ∈ flats V c R ↔
    ∃ i r : ℤ, 0 ≤ i ∧ i ≤ 7 ∧ 0 ≤ r ∧ r < R ∧ a = (c + 2 * V * i, r * V) := by
  simp only [flats, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, r, hr, rfl⟩
    exact ⟨i, r, by omega, by omega, by omega, by omega, rfl⟩
  · rintro ⟨i, r, h1, h2, h3, h4, rfl⟩
    exact ⟨i.toNat, by omega, r.toNat, by omega, by
      rw [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h3]⟩

theorem check_sound {V : ℤ} {M R : ℕ} {F c : ℤ} {N : ℕ} {l : List Pt}
    (h : check V M R F c N l = true) :
    Layer V M R F c l.toFinset ∧ l.toFinset.card = N := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hV, hF⟩, hF'⟩, hR⟩, hM⟩, hN⟩, hso⟩, hsw⟩, hpt⟩, hfl, hfl'⟩ := h
  have hs := sorted_sound l hso
  have hp := sweep_sound hV l hs hsw
  have hcomm : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → 4 * (V * V) ≤ d2 a b := by
    intro a ha b hb hab
    exact forall_of_pairwise l hp a ha b hb hab
  have hnd : l.Nodup := by
    refine hp.imp ?_
    rintro a _ h rfl
    simp only [d2, sub_self] at h
    nlinarith
  have hw : ∀ a ∈ l, _ := fun a ha => by
    have := hpt a ha
    simp only [pointB, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this
  refine ⟨⟨hV, hF, by linarith, hR, hM, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨⟨⟨⟨⟨w1, w2⟩, w3⟩, -⟩, -⟩, -⟩ := hw a (List.mem_toFinset.1 ha)
    exact ⟨w1, w2, w3⟩
  · intro a ha
    exact (hw a (List.mem_toFinset.1 ha)).1.1.2
  · intro a ha b hb hab
    exact hcomm a (List.mem_toFinset.1 ha) b (List.mem_toFinset.1 hb) hab
  · intro a ha r hr i hi hi'
    have := hw a (List.mem_toFinset.1 ha)
    rcases hr with rfl | rfl
    · exact latB_sound hV this.1.2 i hi hi'
    · exact latB_sound hV this.2 i hi hi'
  · intro i r h1 h2 h3 h4
    have := hfl' _ (mem_flats.2 ⟨i, r, h1, h2, h3, h4, rfl⟩)
    rw [List.contains_iff_mem, List.mem_filter] at this
    exact List.mem_toFinset.2 this.1
  · intro a ha h1 h2
    have := hfl a (List.mem_filter.2 ⟨List.mem_toFinset.1 ha, by simp [h1, h2]⟩)
    rw [List.contains_iff_mem] at this
    exact mem_flats.1 this
  · rw [List.toFinset_card_of_nodup hnd, hN]

end TrianglePacking
