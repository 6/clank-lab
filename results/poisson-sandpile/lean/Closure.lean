import Delay

/-! A full least closure for the one-wave rule supplies natural-number ranks. -/
namespace Sandpile.Delay
open Classical

variable {V : Type}

noncomputable def bit (U : V → Prop) (x : V) : Int := if U x then 1 else 0

theorem total_mono (L : List V) {f g : V → Int}
    (h : ∀ x ∈ L, f x ≤ g x) : total f L ≤ total g L := by
  induction L with
  | nil => exact Int.le_refl _
  | cons x L ih =>
    specialize ih (fun y hy => h y (by simp [hy]))
    specialize h x (by simp)
    simp only [total, List.map_cons, List.sum_cons] at *
    omega

theorem bit_mono (U W : V → Prop) (x : V) (le : U x → W x) :
    bit U x ≤ bit W x := by
  unfold bit
  split <;> split <;> first | omega | contradiction | grind

variable (nb : V → List V) (η : V → Int)

def Closed (U : V → Prop) : Prop :=
  ∀ x, (nb x).length ≤ η x + total (bit U) (nb x) → U x

def reach : Nat → V → Prop
  | 0 => fun _ => False
  | t+1 => fun x => (nb x).length ≤ η x + total (bit (reach t)) (nb x)

theorem reach_next (s : Nat) (x : V) (hx : reach nb η s x) :
    reach nb η (s+1) x := by
  induction s generalizing x with
  | zero => exact False.elim hx
  | succ s ih =>
    rw [reach] at hx ⊢
    have h := total_mono (nb x) (f := bit (reach nb η s))
      (g := bit (reach nb η (s+1))) (fun y _ => bit_mono _ _ y (ih y))
    omega

theorem reach_mono {s t : Nat} (le : s ≤ t) (x : V) (hx : reach nb η s x) :
    reach nb η t x := by
  induction le with
  | refl => exact hx
  | step _ ih => exact reach_next nb η _ _ ih

theorem union_closed : Closed nb η (fun x => ∃ t, reach nb η t x) := by
  intro x hx
  let U := fun y => ∃ t, reach nb η t y
  have bound (L : List V) : ∃ t, ∀ y ∈ L, U y → reach nb η t y := by
    induction L with
    | nil => exact ⟨0, by simp⟩
    | cons z L ih =>
      obtain ⟨t, ht⟩ := ih
      have one : ∃ s, U z → reach nb η s z := by
        by_cases hz : U z
        · obtain ⟨s, hs⟩ := hz
          exact ⟨s, fun _ => hs⟩
        · exact ⟨0, fun h => (hz h).elim⟩
      obtain ⟨s, hs⟩ := one
      refine ⟨max s t, ?_⟩
      intro y hy hu
      rcases List.mem_cons.mp hy with rfl|h
      · exact reach_mono nb η (Nat.le_max_left s t) _ (hs hu)
      · exact reach_mono nb η (Nat.le_max_right s t) _ (ht _ h hu)
  obtain ⟨t, ht⟩ := bound (nb x)
  have h := total_mono (nb x) (f := bit U) (g := bit (reach nb η t))
    (fun y hy => bit_mono _ _ y (ht y hy))
  refine ⟨t+1, ?_⟩
  rw [reach]
  change (nb x).length ≤ η x + total (bit U) (nb x) at hx
  omega

private theorem minimum (P : Nat → Prop) (ex : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  obtain ⟨n, h⟩ := ex
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases lower : ∃ m, m < n ∧ P m
    · obtain ⟨m, lt, hm⟩ := lower
      exact ih m lt hm
    · exact ⟨n, h, fun m hm => Nat.le_of_not_gt (fun lt => lower ⟨m,lt,hm⟩)⟩

theorem ranks (full : ∀ U, Closed nb η U → ∀ x, U x) :
    ∃ rank, ∀ x, (nb x).length ≤ η x + total (earlier rank x) (nb x) := by
  have first (x : V) := minimum (fun n => reach nb η n x) (full _ (union_closed nb η) x)
  let rank := fun x => Classical.choose (first x)
  have spec (x : V) : reach nb η (rank x) x ∧ ∀ m, reach nb η m x → rank x ≤ m :=
    Classical.choose_spec (first x)
  refine ⟨rank, ?_⟩
  intro x
  have entry := (spec x).1
  cases he : rank x with
  | zero => rw [he] at entry; exact False.elim entry
  | succ n =>
    rw [he, reach] at entry
    have cmp := total_mono (nb x) (f := bit (reach nb η n)) (g := earlier rank x)
      (by
        intro y _
        unfold bit earlier
        by_cases hy : reach nb η n y
        · have lt : rank y < rank x := by have := (spec y).2 n hy; omega
          simp [hy,lt]
        · simp only [hy, ↓reduceIte]
          split <;> omega)
    omega

theorem full_closure_infinite (A h : V → Nat)
    (full : ∀ U, Closed nb (fun x => (A x : Int) - lap nb h x) U → ∀ x, U x)
    (x : V) (k : Nat) : ∃ t, k ≤ count nb A t x := by
  obtain ⟨rank, act⟩ := ranks nb _ full
  exact infinite nb A h rank act x k

#print axioms full_closure_infinite
end Sandpile.Delay
