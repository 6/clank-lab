import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic
import Tour.Ham

/-! A cyclic list of distinct vertices is a Hamilton circuit. -/
namespace Alternating
set_option autoImplicit false
variable {V : Type} {S : V → Prop} {E : Rel V}

theorem ham_of_list (l : List V) (h3 : 3 ≤ l.length) (nd : l.Nodup)
    (mem : ∀ x, S x ↔ x ∈ l) (sym : ∀ ⦃x y⦄, E x y → E y x)
    (step : ∀ i (h : i + 1 < l.length), E l[i] l[i+1])
    (close : E (l[l.length-1]'(by omega)) (l[0]'(by omega))) : Ham S E := by
  set L := l.length with hL
  have Lpos : 0 < L := by omega
  let g : ℕ → V := fun i => l[i % L]'(Nat.mod_lt _ Lpos)
  have geq : ∀ i j, g i = g j ↔ i ≡ j [MOD L] := by
    intro i j
    exact nd.getElem_inj_iff
  have gE : ∀ i, E (g i) (g (i+1)) := by
    intro i
    have hi := Nat.mod_lt i Lpos
    by_cases c : i % L + 1 < L
    · have e : (i+1) % L = i % L + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < L by omega), Nat.mod_eq_of_lt c]
      have := step (i % L) c
      simpa only [g, e] using this
    · have e : (i+1) % L = 0 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < L by omega),
          show i % L + 1 = L by omega, Nat.mod_self]
      have e' : i % L = L - 1 := by omega
      simpa only [g, e, e'] using close
  have gmem : ∀ i, g i ∈ l := fun i => List.getElem_mem _
  have gsurj : ∀ x ∈ l, ∃ i, g i = x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact ⟨i, by simp only [g]; congr 1; exact Nat.mod_eq_of_lt hi⟩
  let R : Rel V := fun x y => ∃ i, (x = g i ∧ y = g (i+1)) ∨ (y = g i ∧ x = g (i+1))
  have small : ∀ a b : ℕ, a ≡ b [MOD L] → a < b → L ≤ b - a := by
    intro a b h lt
    exact Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' lt.le).mp h)
  refine ⟨R, ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · rintro x y ⟨i, h⟩; exact ⟨i, h.symm⟩
  · rintro x y ⟨i, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩ <;> exact (mem _).mpr (gmem _)
  · rintro x y ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ e
    · have := small _ _ ((geq _ _).mp e) (by omega); omega
    · have := small _ _ ((geq _ _).mp e.symm) (by omega); omega
  · intro x hx
    obtain ⟨i, rfl⟩ := gsurj x ((mem x).mp hx)
    refine ⟨g (i+1), g (i+(L-1)), ?_, ?_⟩
    · intro e
      have := small _ _ ((geq _ _).mp e) (by omega); omega
    · intro w
      constructor
      · rintro ⟨j, ⟨a, rfl⟩ | ⟨rfl, a⟩⟩
        · exact .inl ((geq _ _).mpr (((geq _ _).mp a).symm.add_right 1))
        · right
          refine (geq _ _).mpr ?_
          have h := ((geq _ _).mp a).add_right (L-1)
          have : j + 1 + (L-1) = j + L := by omega
          rw [this] at h
          exact (h.trans (by simp [Nat.ModEq])).symm
      · rintro (rfl | rfl)
        · exact ⟨i, .inl ⟨rfl, rfl⟩⟩
        · refine ⟨i+(L-1), .inr ⟨rfl, (geq _ _).mpr ?_⟩⟩
          rw [show i + (L-1) + 1 = i + L by omega]
          simp [Nat.ModEq]
  · have key : ∀ i p, Pure (Cut R (g i) (g (i+1))) p → p (g i) = p (g (i+1)) := by
      intro i p hp
      have walk : ∀ m, m ≤ L - 1 → p (g (i+1+m)) = p (g (i+1)) := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ih =>
          intro hm
          rw [← ih (by omega)]
          symm
          refine hp ⟨⟨i+1+m, .inl ⟨rfl, rfl⟩⟩, ?_⟩
          rintro (⟨a, _⟩ | ⟨a, b⟩)
          · have := small _ _ ((geq _ _).mp a.symm) (by omega); omega
          · have := small _ _ ((geq _ _).mp b.symm) (by omega)
            have hh := (geq _ _).mp a.symm
            rcases Nat.eq_zero_or_pos m with h0 | h0
            · omega
            · have := small _ _ hh (by omega); omega
      have h := walk (L-1) le_rfl
      rw [← h]
      congr 1
      refine (geq _ _).mpr ?_
      rw [show i + 1 + (L-1) = i + L by omega]
      simp [Nat.ModEq]
    rintro a b p ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ hp
    · exact key i p hp
    · symm
      refine key i p ?_
      intro x y h
      exact hp ⟨h.1, fun k => h.2 (by unfold Pair at *; tauto)⟩
  · intro p hp x y hx hy
    have all : ∀ i, p (g i) = p (g 0) := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih => rw [← ih]; exact (hp ⟨i, .inl ⟨rfl, rfl⟩⟩).symm
    obtain ⟨i, rfl⟩ := gsurj x ((mem x).mp hx)
    obtain ⟨j, rfl⟩ := gsurj y ((mem y).mp hy)
    rw [all, all j]
  · rintro x y ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact gE i
    · exact sym (gE i)

end Alternating
