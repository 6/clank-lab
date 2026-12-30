/-
Copyright (c) 2026. Released under the Apache 2.0 license.

The assumptions of the main theorem can be met: a graph with four vertices, two of them not
adjacent, whose finite families all have drawings. When the guide is `0` or `1`, the other of
the two crosses it twice and is cut into the vertices `2` and `3`. When the guide is `2` or
`3`, the vertices `0` and `1` cross each other twice.
-/
import Rule

namespace DiskGraphs.Example

open DiskGraphs Drawing

/-- All pairs of different vertices are adjacent, except `0` and `1`. -/
def G₄ : SimpleGraph (Fin 4) where
  Adj a b := a ≠ b ∧ ¬ (a = 0 ∧ b = 1) ∧ ¬ (a = 1 ∧ b = 0)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun k => h.2.2 ⟨k.2, k.1⟩, fun k => h.2.1 ⟨k.2, k.1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The curve that crosses the guide `x`. -/
def opp (x : Fin 4) : Fin 4 := if x = 0 then 1 else 0

open Classical in
/-- The drawing of the family `A` with guide `x`. -/
noncomputable def pic (A : Finset (Fin 4)) (x : Fin 4) : Drawing (Fin 4) PUnit where
  N := if (x = 0 ∨ x = 1) ∧ opp x ∈ A then 2 else 0
  own _ := opp x
  pl u := 4 * (u + 1)
  up u := u = 0
  H _ _ := 1
  Cr v w s t := (x ≠ 0 ∧ x ≠ 1) ∧ ((v = 0 ∧ w = 1) ∨ (v = 1 ∧ w = 0)) ∧ s = t ∧
    (s = 2 ∨ s = 6)
  cls v C z := if (0, 1) ∈ C ∧ v = opp x ∧ (x = 0 ∨ x = 1) then
    (if 4 < z ∧ z < 8 then some 2 else some 3) else some v

variable {A : Finset (Fin 4)} {x v w : Fin 4} {C : Finset (ℕ × ℕ)}

theorem hit_iff {u : ℕ} : (pic A x).Hit v u ↔
    u < 2 ∧ (x = 0 ∨ x = 1) ∧ opp x ∈ A ∧ v = opp x := by
  unfold Drawing.Hit pic
  by_cases h : (x = 0 ∨ x = 1) ∧ opp x ∈ A
  · simp only [h, and_self, ite_true, true_and]
    exact ⟨fun k => ⟨k.1, k.2.symm⟩, fun k => ⟨k.1, k.2.symm⟩⟩
  · simp only [h, ite_false, Nat.not_lt_zero, false_and, false_iff]
    tauto

theorem chord_eq (h : (pic A x).Ok C v) {c : ℕ × ℕ} (hc : c ∈ C) (e : opp x = v) :
    c = (0, 1) ∧ (x = 0 ∨ x = 1) ∧ opp x ∈ A := by
  obtain ⟨h1, h2, h3, -⟩ := h.chord c hc e
  rw [hit_iff] at h2 h3
  exact ⟨Prod.ext (by simp only; omega) (by simp only; omega), h2.2.1, h2.2.2.1⟩

theorem near_iff {a b : Fin 4} : Near G₄ a b ↔ ¬ (a = 0 ∧ b = 1) ∧ ¬ (a = 1 ∧ b = 0) := by
  unfold Near G₄
  revert a b; decide

theorem cls_of_not (h : ¬ ((0, 1) ∈ C ∧ v = opp x ∧ (x = 0 ∨ x = 1))) (z : ℕ) :
    (pic A x).cls v C z = some v := by simp only [pic, ite_eq_right h]

theorem cls_of (h : (0, 1) ∈ C ∧ v = opp x ∧ (x = 0 ∨ x = 1)) (z : ℕ) :
    (pic A x).cls v C z = if 4 < z ∧ z < 8 then some 2 else some 3 := by
  simp only [pic, ite_eq_left h]

theorem cls_cases {z : ℕ} {a : Fin 4} (h : (pic A x).cls v C z = some a) :
    a = v ∧ ¬ ((0, 1) ∈ C ∧ v = opp x ∧ (x = 0 ∨ x = 1)) ∨ a = 2 ∨ a = 3 := by
  by_cases k : (0, 1) ∈ C ∧ v = opp x ∧ (x = 0 ∨ x = 1)
  · rw [cls_of k] at h
    split_ifs at h <;> simp at h <;> simp [← h]
  · rw [cls_of_not k] at h
    exact Or.inl ⟨(Option.some.inj h).symm, k⟩

theorem ne_none {z : ℕ} : (pic A x).cls v C z ≠ none := by
  by_cases k : (0, 1) ∈ C ∧ v = opp x ∧ (x = 0 ∨ x = 1)
  · rw [cls_of k]; split_ifs <;> simp
  · rw [cls_of_not k]; simp

theorem opp_ne : x ≠ opp x := by unfold opp; revert x; decide

theorem near_two (a : Fin 4) : Near G₄ a 2 ∧ Near G₄ a 3 ∧ Near G₄ 2 a ∧ Near G₄ 3 a := by
  simp only [near_iff]; revert a; decide

theorem near_self (a : Fin 4) : Near G₄ a a := Or.inl rfl

theorem picture (hx : x ∈ A) : Picture G₄ x A (pic A x) where
  own_mem u hu := by
    have : (pic A x).Hit (opp x) u := ⟨hu, rfl⟩
    exact (hit_iff.1 this).2.2.1
  guide_free u _ := opp_ne.symm
  pl_inj u u' _ _ _ h := by simp only [pic] at h; omega
  pl_mod u _ := by simp only [pic]; omega
  cr_mod v w s t h := by obtain ⟨-, -, h1, h2⟩ := h; omega
  cr_symm v w s t h := by
    obtain ⟨h0, h1, h2, h3⟩ := h
    exact ⟨h0, h1.symm.imp And.symm And.symm, h2.symm, by omega⟩
  cr_inj v w s t s' t' h h' := by
    obtain ⟨-, -, h1, -⟩ := h
    obtain ⟨-, -, h2, -⟩ := h'
    rw [h1, h2]
  cr_adj v w h s t k := by
    rcases k.2.1 with k | k
    · exact h.2.1 k
    · exact h.2.2 k
  guide_adj u hu h := by
    have : (pic A x).Hit (opp x) u := ⟨hu, rfl⟩
    have h1 := (hit_iff.1 this).2.1
    have h2 : G₄.Adj x (opp x) := h
    rcases h1 with rfl | rfl
    · exact h2.2.1 ⟨rfl, by simp [opp]⟩
    · exact h2.2.2 ⟨rfl, by simp [opp]⟩
  congr v C C' z z' h h' _ _ h1 h2 := by
    have key : ∀ {C z}, (pic A x).Ok C v → (v = opp x ∧ (x = 0 ∨ x = 1)) → (0, 1) ∈ C →
        (pic A x).Cap C v z (0, 1) := fun h k m =>
      ⟨m, k.1.symm, fun c' h' _ n => absurd (chord_eq h h' k.1.symm).1 n⟩
    by_cases k : v = opp x ∧ (x = 0 ∨ x = 1)
    · by_cases m : (0, 1) ∈ C
      · have a := key (z := z) h k m
        have b := (h1 _).1 a
        have c := h2 _ a
        rw [cls_of ⟨m, k⟩, cls_of ⟨b.1, k⟩]
        simp only [Drawing.Ins, pic] at c
        have : (4 < z ∧ z < 8) ↔ (4 < z' ∧ z' < 8) := by omega
        simp only [this]
      · have m' : (0, 1) ∉ C' := fun q => m ((h1 _).2 (key (z := z') h' k q)).1
        rw [cls_of_not (fun q => m q.1), cls_of_not (fun q => m' q.1)]
    · rw [cls_of_not (fun q => k q.2), cls_of_not (fun q => k q.2)]
  whole v _ C z h := cls_of_not (fun k => h _ k.1 k.2.1.symm) z
  leaf v C z c _ _ _ := ne_none
  cut v C c z z' _ _ _ _ _ _ _ _ _ h := absurd h ne_none
  system v C z z' a b _ _ _ h h' := by
    rcases cls_cases h with ⟨rfl, k⟩ | rfl | rfl <;> rcases cls_cases h' with ⟨rfl, k'⟩ | rfl | rfl
    all_goals first
      | exact near_self _ | exact (near_two _).1 | exact (near_two _).2.1
      | exact (near_two _).2.2.1 | exact (near_two _).2.2.2
  parent v C c z z' a b _ _ _ _ _ h h' := by
    rcases cls_cases h with ⟨rfl, k⟩ | rfl | rfl <;> rcases cls_cases h' with ⟨rfl, k'⟩ | rfl | rfl
    all_goals first
      | exact near_self _ | exact (near_two _).1 | exact (near_two _).2.1
      | exact (near_two _).2.2.1 | exact (near_two _).2.2.2
  disjoint v _ w _ C z z' a b hv hw hvw o o' _ _ hD h h' := by
    rcases cls_cases h with ⟨rfl, k⟩ | rfl | rfl <;> rcases cls_cases h' with ⟨rfl, k'⟩ | rfl | rfl
    any_goals first
      | exact (near_two _).1 | exact (near_two _).2.1
      | exact (near_two _).2.2.1 | exact (near_two _).2.2.2
    rw [near_iff]
    have key : ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) → False := by
      intro hab
      have hx' : x ≠ 0 ∧ x ≠ 1 := by
        constructor <;> rintro rfl <;> rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hv hw
      have same : ∀ {v z}, (pic A x).Ok C v → (pic A x).Same C v z 2 := fun h c hc e => by
        have := (chord_eq h hc e).2.1
        tauto
      exact hD.arcs 2 2 ⟨hx', hab, rfl, Or.inl rfl⟩ (same o) (same o')
    tauto
  off v hv C z a o _ hu h := by
    rcases cls_cases h with ⟨rfl, k⟩ | rfl | rfl
    · rw [near_iff]
      by_contra hcon
      have hax : (x = 0 ∨ x = 1) ∧ a = opp x := by
        have : (x = 0 ∧ a = 1) ∨ (x = 1 ∧ a = 0) := by tauto
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [opp]
      have hn : (0, 1) ∉ C := fun m => k ⟨m, hax.2, hax.1⟩
      have empty : ∀ c ∈ C, opp x ≠ a := fun c hc e => hn ((chord_eq o hc e).1 ▸ hc)
      refine hu 0 (hit_iff.2 ⟨by omega, hax.1, hax.2 ▸ hv, hax.2⟩) ?_ ?_
      · exact fun c hc e => absurd hax.2.symm (empty c hc)
      · exact fun c hc e => absurd hax.2.symm (empty c hc)
    · exact (near_two _).1
    · exact (near_two _).2.1
  guide_pair v C u o hu hs := by
    obtain ⟨h1, h2, h3, h4⟩ := hit_iff.1 hu
    have empty : ∀ c ∈ C, False := by
      intro c hc
      obtain ⟨rfl, -⟩ := chord_eq o hc h4.symm
      have := hs (0, 1) hc rfl
      simp only at this; omega
    refine ⟨1 - u, by omega, hit_iff.2 ⟨by omega, h2, h3, h4⟩, fun c hc => (empty c hc).elim,
      fun c hc => (empty c hc).elim, rfl⟩
  guide_between v w C p q u _ _ hp hq hu _ _ _ _ _ h1 h2 := by
    have := (hit_iff.1 hq).1
    omega
  cross_pair v w C z z' q hvw o o' _ _ _ _ h := by
    rcases q with ⟨s, t⟩ | ⟨c, c'⟩
    · obtain ⟨h1, -, -⟩ := h
      obtain ⟨hx', hab, h2, h3⟩ := h1
      simp only at h2 h3
      subst h2
      have same : ∀ {v z z'}, (pic A x).Ok C v → (pic A x).Same C v z z' := fun h c hc e => by
        have := (chord_eq h hc e).2.1
        tauto
      refine ⟨Sum.inl (8 - s, 8 - s), ?_, ⟨⟨hx', hab, rfl, by simp only; omega⟩, same o,
        same o'⟩, rfl⟩
      intro k
      have := congrArg Prod.fst (Sum.inl.inj k)
      simp only at this; omega
    · exact absurd (h.1.2.1.symm.trans h.2.1.2.1) hvw
  arc_between v w C z' k s t s' t' s₁ t₁ _ _ _ _ _ h1 h2 h3 _ _ _ hb := by
    obtain ⟨-, -, -, h1⟩ := h1
    obtain ⟨-, -, -, h2⟩ := h2
    obtain ⟨-, -, -, h3⟩ := h3
    simp only [Drawing.Mid] at hb; omega
  dehn v w s t s' t' _ h _ _ _ _ := by
    refine ⟨2, fun m _ C z a hmx hmv hmw _ _ _ _ _ _ hc => ?_⟩
    exact (near_two a).2.2.1
  disk v C z _ _ h := absurd h ne_none

/-- Every finite family in this graph has a drawing. -/
theorem hasPictures : HasPictures G₄ := fun A x hx => ⟨PUnit, inferInstance, pic A x, picture hx⟩

/-- With guide `0` the curve `1` really is cut. -/
theorem really_cut : (pic {0, 1} 0).Ok {(0, 1)} 1 ∧
    (pic {0, 1} 0).cls 1 ∅ 5 = some 1 ∧ (pic {0, 1} 0).cls 1 {(0, 1)} 5 = some 2 ∧
    (pic {0, 1} 0).cls 1 {(0, 1)} 9 = some 3 := by
  have hit : ∀ u < 2, (pic {0, 1} 0).Hit 1 u := fun u hu =>
    hit_iff.2 ⟨hu, Or.inl rfl, by simp [opp], by simp [opp]⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, cls_of_not (by simp) 5, ?_, ?_⟩
  · rintro c hc -
    rw [Finset.mem_singleton] at hc; subst hc
    exact ⟨by norm_num, hit 0 (by norm_num), hit 1 (by norm_num), rfl⟩
  · intro c hc c' hc' _ _ n
    rw [Finset.mem_singleton] at hc hc'
    exact absurd (hc.trans hc'.symm) n
  · intro c hc c' hc' _ _
    rw [Finset.mem_singleton] at hc hc'; subst hc; subst hc'
    simp [Drawing.Ins]
  · intro c hc c' hc' _ _
    rw [Finset.mem_singleton] at hc hc'; subst hc; subst hc'
    simp [Link, Und]
  · intro c hc u _ _ hu
    rw [Finset.mem_singleton] at hc; subst hc
    simp only [Und] at hu; omega
  · rw [cls_of ⟨by simp, by simp [opp], Or.inl rfl⟩]; simp
  · rw [cls_of ⟨by simp, by simp [opp], Or.inl rfl⟩]; simp

/-- The main theorem applies to this graph. -/
example : ThinTriangles G₄ 1540000 := thin_of_pictures hasPictures.{0}

end DiskGraphs.Example
