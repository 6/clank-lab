import GridSlack
import GridHall

/-!
# Integral allocation after the square reservations

`Resolved O m u` gives a sequence of disjoint pairs of axes from O.
Each step consumes the actual square unit and one residual request on
each selected axis. The final allocation assigns each remaining unit an
axis in its support and doubles this assignment to recover the demand.
-/

namespace GridParity
open Finset
variable {I : Type*} [DecidableEq I] [Fintype I]
variable {m : Multiset I} {u : Multiset (Finset I)}

lemma halve (h : oddAxes m = ∅) : ∃ w, m = w + w := by
  let w := univ.val.bind (fun i : I => Multiset.replicate (m.count i / 2) i)
  refine ⟨w, ?_⟩
  ext i
  have he : m.count i % 2 ≠ 1 := by
    intro hi
    have := (mem_oddAxes m i).mpr hi
    simp [h] at this
  have hw : w.count i = m.count i / 2 := by
    unfold w
    rw [Multiset.count_bind]
    change (∑ j : I, Multiset.count i (Multiset.replicate (m.count j / 2) j)) = _
    rw [sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Multiset.count_replicate, hji]
    · simp
  rw [Multiset.count_add, hw]
  omega

inductive Resolved : Finset I → Multiset I → Multiset (Finset I) → Prop
  | even {w : Multiset I} {u : Multiset (Finset I)}
      (alloc : Multiset.Rel (fun s i => i ∈ s) u w) : Resolved ∅ (w + w) u
  | pair {O : Finset I} {i j : I} {m : Multiset I} {u : Multiset (Finset I)}
      (hi : i ∈ O) (hj : j ∈ O) (hne : i ≠ j)
      (rest : Resolved ((O.erase i).erase j) m u) :
      Resolved O (i ::ₘ j ::ₘ m) ({i,j} ::ₘ u)

omit [Fintype I] in
lemma allocate_even {w : Multiset I}
    (hn : ∀ A, 0 ≤ slack (w + w) u A) (ht : (w + w).card = 2 * u.card) :
    Multiset.Rel (fun s i => i ∈ s) u w := by
  have he : u.card = w.card := by rw [Multiset.card_add] at ht; omega
  have h := hall u w (fun i j => i = j) he (by
    intro A
    have hA := hn A
    rw [slack, Multiset.filter_add, Multiset.card_add] at hA
    simp only [exists_eq_right]
    omega)
  exact h.mono fun s _ i _ hi => by simpa using hi

omit [Fintype I] in
lemma slack_pair (i j : I) (A : Finset I) :
    slack (i ::ₘ j ::ₘ m) ({i,j} ::ₘ u) A - cut i j A = slack m u A := by
  by_cases a : i ∈ A <;> by_cases b : j ∈ A <;>
    simp [slack, cut, insert_subset_iff, a, b] <;> omega

theorem resolve_aux {O : Finset I} {F : Finset I → ℤ} (r : Repairs O F)
    (ho : oddAxes m = O) (hf : slack m u = F) (ht : m.card = 2 * u.card)
    (hs : ∀ i ∈ O, ∀ j ∈ O, i ≠ j → ({i,j} : Finset I) ∈ u) : Resolved O m u := by
  induction r generalizing m u with
  | done F hn =>
    obtain ⟨w, rfl⟩ := halve ho
    exact .even (allocate_even (hf.symm ▸ hn) ht)
  | @step O F i j _ hi hj hne _ ih =>
    have him : m.count i % 2 = 1 := (mem_oddAxes m i).mp (ho.symm ▸ hi)
    have hjm : m.count j % 2 = 1 := (mem_oddAxes m j).mp (ho.symm ▸ hj)
    obtain ⟨m', rfl⟩ := Multiset.exists_cons_of_mem
      (Multiset.count_pos.mp (show 0 < m.count i by omega))
    rw [Multiset.count_cons_of_ne hne.symm] at hjm
    obtain ⟨m, rfl⟩ := Multiset.exists_cons_of_mem
      (Multiset.count_pos.mp (show 0 < m'.count j by omega))
    obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem (hs i hi j hj hne)
    refine .pair hi hj hne (ih ?_ ?_ ?_ ?_)
    · rw [← ho]
      rw [Multiset.count_cons_self, Multiset.count_cons_of_ne hne] at him
      rw [Multiset.count_cons_self] at hjm
      ext x
      by_cases hxi : x = i
      · subst x
        simp
        omega
      by_cases hxj : x = j
      · subst x
        simp
        omega
      simp [hxi, hxj]
    · rw [← hf]
      exact funext fun A => (slack_pair i j A).symm
    · simp only [Multiset.card_cons] at ht
      omega
    · intro x hx y hy hxy
      obtain ⟨hxj, hx'⟩ := mem_erase.mp hx
      obtain ⟨hxi, hx⟩ := mem_erase.mp hx'
      have hy := (mem_erase.mp (mem_erase.mp hy).2).2
      have he : ({x,y} : Finset I) ≠ {i,j} := by
        intro he
        have : x ∈ ({i,j} : Finset I) := by rw [← he]; simp
        simp [hxi, hxj] at this
      exact (Multiset.mem_cons.mp (hs x hx y hy hxy)).resolve_left he

theorem resolve (hn : ∀ A, 0 ≤ slack m u A) (ht : m.card = 2 * u.card)
    (hs : ∀ i j, i ≠ j → ({i,j} : Finset I) ∈ u) : Resolved (oddAxes m) m u :=
  resolve_aux (repair (valid_slack m u hn ht hs)) rfl rfl ht fun i _ j _ => hs i j

#print axioms resolve

section Assignment

variable {Y : Type*} (ok : I → Y → Prop)
variable {v : Multiset Y}

omit [Fintype I] [DecidableEq I] in
lemma select (h : Multiset.Rel (fun s y => ∃ i ∈ s, ok i y) u v) :
    ∃ m : Multiset I, Multiset.Rel (fun s i => i ∈ s) u m ∧ Multiset.Rel ok m v := by
  induction h with
  | zero => exact ⟨0, .zero, .zero⟩
  | cons h _ ih =>
    obtain ⟨i, hi, hi'⟩ := h
    obtain ⟨m, h₁, h₂⟩ := ih
    exact ⟨i ::ₘ m, .cons hi h₁, .cons hi' h₂⟩

omit [Fintype I] in
lemma enough (h : Multiset.Rel (fun s i => i ∈ s) u m) (A : Finset I) :
    (u.filter (· ⊆ A)).card ≤ (m.filter (· ∈ A)).card := by
  induction h with
  | zero => simp
  | @cons s i _ _ hi _ ih =>
    rw [count_filter_cons, count_filter_cons]
    by_cases hs : s ⊆ A
    · simp [hs, hs hi, ih]
    · rw [ite_eq_right hs]
      omega

/-- An inventory contains one slot per singleton credit and two per unit. -/
def slots (b : Multiset I) (u : Multiset (Finset I)) : Multiset (Finset I) :=
  b.map (fun i => {i}) + (u + u)

theorem assign [DecidableRel ok] (b : Multiset I)
    (ht : (slots b u).card = v.card)
    (hh : ∀ A : Finset I, ((slots b u).filter (· ⊆ A)).card ≤
      (v.filter fun y => ∃ i ∈ A, ok i y).card)
    (hs : ∀ i j, i ≠ j → ({i,j} : Finset I) ∈ u) :
    ∃ m, Multiset.Rel ok (b + m) v ∧ Resolved (oddAxes m) m u := by
  obtain ⟨v₁, v₂, h₁, h₂, rfl⟩ :=
    Multiset.rel_add_left.mp (hall (slots b u) v ok ht hh)
  obtain ⟨m, ha, hm⟩ := select ok h₂
  have hb : Multiset.Rel ok b v₁ := by
    simpa using Multiset.rel_map_left.mp h₁
  refine ⟨m, hb.add hm, resolve ?_ ?_ hs⟩
  · intro A
    have hA := enough ha A
    rw [Multiset.filter_add, Multiset.card_add] at hA
    unfold slack
    omega
  · rw [← Multiset.card_eq_card_of_rel ha, Multiset.card_add]
    omega
end Assignment

#print axioms assign
end GridParity
