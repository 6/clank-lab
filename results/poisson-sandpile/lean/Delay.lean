import Std

/-!
For a locally finite graph (outgoing edges list the incoming neighbours),
a complete activation order for the shifted configuration suffices for
infinite parallel toppling. No spatial bound on delays or ranks is used.
-/

namespace Sandpile.Delay

variable {V : Type} (nb : V → List V) (A : V → Nat)

def total (f : V → Int) (xs : List V) : Int := (xs.map f).sum

def lap (h : V → Nat) (x : V) : Int :=
  total (fun y => (h y : Int) - h x) (nb x)

def earlier (rank : V → Nat) (x : V) (y : V) : Int :=
  if rank y < rank x then 1 else 0

def activated (h rank : V → Nat) : Prop :=
  ∀ x, (nb x).length ≤ (A x : Int) - lap nb h x + total (earlier rank x) (nb x)

def height (u : V → Nat) (x : V) : Int :=
  A x + total (fun y => (u y : Int) - u x) (nb x)

def count : Nat → V → Nat
  | 0 => fun _ => 0
  | t + 1 => fun x =>
    let u := count t
    u x + if (nb x).length ≤ height nb A u x then 1 else 0

theorem count_mono {s t : Nat} (le : s ≤ t) (x : V) :
    count nb A s x ≤ count nb A t x := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [count]
    exact Nat.le_trans ih (Nat.le_add_right _ _)

private theorem together (L : List V) (need : V → Int)
    (each : ∀ y ∈ L, ∃ t, need y ≤ count nb A t y) :
    ∃ t, ∀ y ∈ L, need y ≤ count nb A t y := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons z L ih =>
    obtain ⟨s, hz⟩ := each z (by simp)
    obtain ⟨t, ht⟩ := ih (fun y hy => each y (by simp [hy]))
    refine ⟨max s t, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with h|h
    · subst y
      have := count_mono nb A (Nat.le_max_left s t) z
      omega
    · have := count_mono nb A (Nat.le_max_right s t) y
      specialize ht y h
      omega

private theorem transfers (L : List V) (h rank u : V → Nat) (x : V)
    (pay : ∀ y ∈ L, (u x : Int) + h x + earlier rank x y - h y ≤ u y) :
    total (earlier rank x) L - total (fun y => (h y : Int) - h x) L ≤
      total (fun y => (u y : Int) - u x) L := by
  induction L with
  | nil => simp [total]
  | cons z L ih =>
    specialize ih (fun y hy => pay y (by simp [hy]))
    specialize pay z (by simp)
    simp only [total, List.map_cons, List.sum_cons] at *
    omega

theorem rounds (h rank : V → Nat) (full : activated nb A h rank)
    (r : Nat) (x : V) : ∃ t, r ≤ count nb A t x + h x := by
  induction r generalizing x with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ r last =>
    suffices ∀ k, ∀ z, rank z < k → ∃ t, r+1 ≤ count nb A t z + h z from
      this (rank x + 1) x (by omega)
    intro k
    induction k with
    | zero => intro z hz; omega
    | succ k prev =>
      intro z hz
      obtain ⟨s, hs⟩ := last z
      let need := fun y => (r : Int) + earlier rank z y - h y
      have each : ∀ y ∈ nb z, ∃ t, need y ≤ count nb A t y := by
        intro y _
        unfold need earlier
        split
        · obtain ⟨t, ht⟩ := prev y (by omega)
          exact ⟨t, by omega⟩
        · obtain ⟨t, ht⟩ := last y
          exact ⟨t, by omega⟩
      obtain ⟨t, ht⟩ := together nb A (nb z) need each
      let m := max s t
      have low := count_mono nb A (Nat.le_max_left s t) z
      change count nb A s z ≤ count nb A m z at low
      by_cases done : r+1 ≤ count nb A m z + h z
      · exact ⟨m, done⟩
      have tr := transfers (nb z) h rank (count nb A m) z (by
        intro y hy
        have iy := ht y hy
        unfold need at iy
        have inc : count nb A t y ≤ count nb A m y :=
          count_mono nb A (Nat.le_max_right s t) y
        omega)
      have fire : (nb z).length ≤ height nb A (count nb A m) z := by
        have good := full z
        unfold lap at good
        unfold height
        omega
      refine ⟨m+1, ?_⟩
      rw [count]
      simp only [ite_eq_left fire]
      omega

theorem infinite (h rank : V → Nat) (full : activated nb A h rank)
    (x : V) (k : Nat) : ∃ t, k ≤ count nb A t x := by
  obtain ⟨t, ht⟩ := rounds nb A h rank full (k + h x) x
  exact ⟨t, by omega⟩

#print axioms infinite
end Sandpile.Delay
