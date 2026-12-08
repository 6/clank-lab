import Factors

namespace FieldGap

variable {F I J K : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {A : I → J → F} {w : J → F}

def Wedge (A : I → J → F) (w : J → F) : I ⊕ Bool → J × Bool → F
  | .inl i, (j, _) => A i j
  | .inr a, (j, b) => if a = b then w j else 0

private theorem wedge_upper {r} (hw : ∀ j, 0 ≤ w j) (h : HasSize A r) :
    HasSize (Wedge A w) (r+2) := by
  classical
  obtain ⟨K, s, hs, ⟨f⟩⟩ := h
  let U : I ⊕ Bool → K ⊕ Bool → F
    | .inl i, .inl k => f.left i k
    | .inr b, .inr c => if b = c then 1 else 0
    | _, _ => 0
  let V : K ⊕ Bool → J × Bool → F
    | .inl k, (j, _) => f.right k j
    | .inr c, (j, b) => if c = b then w j else 0
  refine ⟨_, s.disjSum (Finset.univ : Finset Bool), by simp [hs],
    ⟨⟨U, V, ?_, ?_, ?_⟩⟩⟩
  · intro i k
    cases i <;> cases k <;> simp [U, f.left_nn]
    split <;> simp
  · rintro (k|c) ⟨j,b⟩
    · exact f.right_nn k j
    · simp only [V]; split <;> simp [hw]
  · rintro (i|a) ⟨j,b⟩
    · simp [Finset.sum_disj_sum, U, V, Wedge, f.eval]
    · cases a <;> cases b <;>
        simp [Finset.sum_disj_sum, U, V, Wedge, Fintype.univ_bool]

private theorem wedge_lower {r m : ℕ} (lower : ∀ n, HasSize A n → r ≤ n)
    (positive : ∃ j, w j ≠ 0) (expose : ∀ i, ∃ j, A i j = 0 ∧ w j ≠ 0)
    (hf : HasSize (Wedge A w) m) : r+2 ≤ m := by
  classical
  obtain ⟨K, s, rfl, ⟨f⟩⟩ := hf
  by_contra! small
  let side (b : Bool) := s.filter (fun k => f.left (.inr b) k ≠ 0)
  have sub (b) : side b ⊆ s := Finset.filter_subset _ _
  have within (b : Bool) {k} (h : k ∈ side b) : f.left (.inr b) k ≠ 0 :=
    (Finset.mem_filter.mp h).2
  have opposite (b : Bool) {k} (hk : k ∈ side b) (j : J) :
      f.right k (j, !b) = 0 := by
    have z : Wedge A w (.inr b) (j, !b) = 0 := by cases b <;> rfl
    exact (mul_eq_zero.mp (f.term_zero (sub b hk) z)).resolve_left (within b hk)
  have hit (b : Bool) (j : J) (hj : w j ≠ 0) :
      ∃ k ∈ side b, f.right k (j,b) ≠ 0 := by
    have z : Wedge A w (.inr b) (j,b) ≠ 0 := by simpa [Wedge] using hj
    obtain ⟨k, hk, h⟩ := f.some_term z
    exact ⟨k, Finset.mem_filter.mpr ⟨hk, left_ne_zero_of_mul h⟩, right_ne_zero_of_mul h⟩
  have singleton (b : Bool) : ∃ k, side b = {k} := by
    have g : Factor A (s \ side b) :=
      f.restrict Sum.inl (fun j => (j,!b)) _ Finset.sdiff_subset
        (by intro i j k hk h; have hb : k ∈ side b := by simpa [hk] using h
            rw [opposite b hb, mul_zero])
    have lo := lower _ g.hasSize
    rw [Finset.card_sdiff (sub b)] at lo
    obtain ⟨j, hj⟩ := positive
    obtain ⟨k, hk, _⟩ := hit b j hj
    have nz := Finset.card_pos.mpr ⟨k,hk⟩
    have le := Finset.card_le_card (sub b)
    exact Finset.card_eq_one.mp (by omega)
  choose key side_eq using singleton
  have own (b : Bool) : key b ∈ side b := by rw [side_eq]; simp
  have active (b : Bool) {j} (hj : w j ≠ 0) : f.right (key b) (j,b) ≠ 0 := by
    obtain ⟨k,hk,h⟩ := hit b j hj
    rw [side_eq, Finset.mem_singleton] at hk
    simpa [hk] using h
  have pure (b : Bool) (i : I) : f.left (.inl i) (key b) = 0 := by
    obtain ⟨j,hz,hj⟩ := expose i
    have z : Wedge A w (.inl i) (j,b) = 0 := hz
    exact (mul_eq_zero.mp (f.term_zero (sub b (own b)) z)).resolve_right (active b hj)
  have distinct : key false ≠ key true := by
    obtain ⟨j,hj⟩ := positive
    intro e
    have z := opposite false (own false) j
    exact active true hj (by simpa [e] using z)
  let pair : Finset K := {key false, key true}
  have pair_sub : pair ⊆ s := by
    intro k hk
    rcases (show k = key false ∨ k = key true by simpa [pair] using hk) with rfl | rfl
    · exact sub false (own false)
    · exact sub true (own true)
  have g : Factor A (s \ pair) :=
    f.restrict Sum.inl (fun j => (j,false)) _ Finset.sdiff_subset (by
      intro i j k hk h
      have hp : k ∈ pair := by simpa [hk] using h
      rcases (show k = key false ∨ k = key true by simpa [pair] using hp) with rfl | rfl
      · rw [pure, zero_mul]
      · rw [pure, zero_mul])
  have lo := lower _ g.hasSize
  have two : pair.card = 2 := by simp [pair,distinct]
  have le := Finset.card_le_card pair_sub
  rw [Finset.card_sdiff pair_sub, two] at lo
  omega

/-- Splitting a missing nonnegative row adds exactly two factors, over either field. -/
theorem wedge_rank {r} (h : ExactRank A r) (hw : ∀ j, 0 ≤ w j)
    (positive : ∃ j, w j ≠ 0) (expose : ∀ i, ∃ j, A i j = 0 ∧ w j ≠ 0) :
    ExactRank (Wedge A w) (r+2) :=
  ⟨wedge_upper hw h.1, fun _ => wedge_lower h.2 positive expose⟩

end FieldGap
