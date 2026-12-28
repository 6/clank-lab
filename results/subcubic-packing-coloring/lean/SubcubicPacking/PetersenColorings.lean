-- The Petersen graph and its colorings after deleting an edge.
import Mathlib
import Challenge

namespace SubcubicPacking

/-- The ten two-element subsets of a five-element set. -/
abbrev Pair := {s : Finset (Fin 5) // s.card = 2}

/-- Color `0` is independent, and equal positive colors are never at distance one or two. -/
def Good {V : Type} (G : SimpleGraph V) (c : V → Fin 6) : Prop :=
  (∀ u v, G.Adj u v → c u ≠ c v) ∧
  ∀ u v w, u ≠ w → G.Adj u v → G.Adj v w → c u ≠ 0 → c u ≠ c w

def pmask : Fin 10 → Nat := ![3,12,5,9,6,10,17,18,20,24]
def pet (i j : Fin 10) : Bool := pmask i &&& pmask j == 0
def pairs : Fin 10 → Pair :=
  ![⟨{0,1},rfl⟩,⟨{2,3},rfl⟩,⟨{0,2},rfl⟩,⟨{0,3},rfl⟩,⟨{1,2},rfl⟩,⟨{1,3},rfl⟩,
    ⟨{0,4},rfl⟩,⟨{1,4},rfl⟩,⟨{2,4},rfl⟩,⟨{3,4},rfl⟩]
theorem pairs_bij : Function.Bijective pairs := by decide +kernel
theorem pairs_adj : ∀ i j, petersen.Adj (pairs i) (pairs j) ↔ pet i j = true := by
  unfold petersen; decide +kernel

def tab1 : List Nat := [0, 53213766, 0, 0, 0, 0, 0, 0, 53213766, 19621446, 51578641, 0, 0, 0, 0, 0, 51578641, 50878801, 0, 0, 0, 0, 0, 0, 0, 57398556, 0, 57398556, 0, 19607196, 0, 0, 0, 0, 57411516, 0, 0, 57411516, 53212476, 0, 0, 0, 0, 57153936, 0, 0, 57153936, 0, 0, 18662736, 0, 0, 57154296, 0, 0, 0, 57154296, 0, 52255416, 0, 0, 57963606, 0, 0, 57963606, 57957126, 0, 0, 0, 0, 0, 57247386, 57247386, 57247206, 0, 0, 0, 0, 0, 0, 51663961, 0, 0, 51663961, 0, 51656401, 0, 0, 0, 0, 9660421, 0, 9660421, 0, 9659161, 0, 0, 0, 0, 0]
def tab2 : List Nat := [0, 44791, 0, 0, 0, 0, 0, 0, 3269881, 11687761, 44791, 0, 0, 0, 0, 0, 57154326, 57412806, 0, 0, 0, 0, 0, 0, 0, 15176, 0, 8868566, 0, 18663096, 0, 0, 0, 0, 40556, 0, 0, 50878586, 52255056, 0, 0, 0, 0, 40556, 0, 0, 9565886, 0, 0, 19620156, 0, 0, 15176, 0, 0, 0, 51563306, 0, 53199516, 0, 0, 57154326, 0, 0, 9565886, 51563306, 0, 0, 0, 0, 0, 57412806, 8868566, 50878586, 0, 0, 0, 0, 0, 0, 3269881, 0, 0, 52255056, 0, 53199516, 0, 0, 0, 0, 11687761, 0, 18663096, 0, 19620156, 0, 0, 0, 0, 0]
def wit (t : List Nat) (a b i : Fin 10) : Fin 6 :=
  ⟨(t.getD (10*a.val+b.val) 0 / 6^i.val) % 6, Nat.mod_lt _ (by decide)⟩
def cut (a b i j : Fin 10) : Bool := pet i j && !((i == a && j == b) || (i == b && j == a))

theorem check1 : ∀ a b, pet a b = true →
    wit tab1 a b a ≠ wit tab1 a b b ∧
    (∀ i j, cut a b i j = true → wit tab1 a b i ≠ wit tab1 a b j) ∧
    ∀ i j, cut a b i j = true → ∀ k, i ≠ k → cut a b j k = true →
      wit tab1 a b i ≠ 0 → wit tab1 a b i ≠ wit tab1 a b k := by decide +kernel
theorem check2 : ∀ a b, pet a b = true →
    (∀ i, (cut a b a i = true ∨ cut a b b i = true) → wit tab2 a b i = 0) ∧
    (∀ i j, cut a b i j = true → wit tab2 a b i ≠ wit tab2 a b j) ∧
    ∀ i j, cut a b i j = true → ∀ k, i ≠ k → cut a b j k = true →
      wit tab2 a b i ≠ 0 → wit tab2 a b i ≠ wit tab2 a b k := by decide +kernel

theorem pet_cubic : ∀ i, (Finset.univ.filter fun j => pet i j = true).card = 3 := by decide +kernel

variable {W : Type} {H : SimpleGraph W}

/-- Delete one edge. -/
def cutEdge (H : SimpleGraph W) (a b : W) : SimpleGraph W where
  Adj x y := H.Adj x y ∧ ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a))
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun k => h.2 (by tauto)⟩⟩
  loopless := ⟨fun _ h => H.loopless.irrefl _ h.1⟩

theorem toFin (e : Nonempty (H ≃g petersen)) :
    ∃ f : W ≃ Fin 10, ∀ x y, H.Adj x y ↔ pet (f x) (f y) = true := by
  obtain ⟨e⟩ := e
  let p := Equiv.ofBijective pairs pairs_bij
  refine ⟨e.toEquiv.trans p.symm, fun x y => ?_⟩
  rw [← pairs_adj]
  have h : ∀ z, pairs ((e.toEquiv.trans p.symm) z) = e z := fun z => p.apply_symm_apply _
  rw [h,h]
  exact e.map_adj_iff.symm

theorem cut_iff (f : W ≃ Fin 10) (h : ∀ x y, H.Adj x y ↔ pet (f x) (f y) = true) (a b x y : W) :
    (cutEdge H a b).Adj x y ↔ cut (f a) (f b) (f x) (f y) = true := by
  simp [cutEdge,cut,h]; tauto

theorem cutColor1 (e : Nonempty (H ≃g petersen)) {a b : W} (ab : H.Adj a b) :
    ∃ c, Good (cutEdge H a b) c ∧ c a ≠ c b := by
  obtain ⟨f,h⟩ := toFin e
  obtain ⟨n,s,t⟩ := check1 (f a) (f b) ((h a b).mp ab)
  refine ⟨fun x => wit tab1 (f a) (f b) (f x),⟨?_,?_⟩,n⟩
  · exact fun x y k => s _ _ ((cut_iff f h a b x y).mp k)
  · exact fun x y z n k l => t _ _ ((cut_iff f h a b x y).mp k) _ (fun q => n (f.injective q))
      ((cut_iff f h a b y z).mp l)

theorem cutColor2 (e : Nonempty (H ≃g petersen)) {a b : W} (ab : H.Adj a b) :
    ∃ c, Good (cutEdge H a b) c ∧
      ∀ t, (cutEdge H a b).Adj a t ∨ (cutEdge H a b).Adj b t → c t = 0 := by
  obtain ⟨f,h⟩ := toFin e
  obtain ⟨n,s,t⟩ := check2 (f a) (f b) ((h a b).mp ab)
  refine ⟨fun x => wit tab2 (f a) (f b) (f x),⟨?_,?_⟩,?_⟩
  · exact fun x y k => s _ _ ((cut_iff f h a b x y).mp k)
  · exact fun x y z n k l => t _ _ ((cut_iff f h a b x y).mp k) _ (fun q => n (f.injective q))
      ((cut_iff f h a b y z).mp l)
  · intro t k
    exact n _ (k.imp (cut_iff f h a b a t).mp (cut_iff f h a b b t).mp)

theorem iso_cubic [Fintype W] [DecidableRel H.Adj] (e : Nonempty (H ≃g petersen)) (x : W) :
    ∃ a b c, H.Adj x a ∧ H.Adj x b ∧ H.Adj x c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨f,h⟩ := toFin e
  obtain ⟨a,b,c,ab,ac,bc,s⟩ := Finset.card_eq_three.mp (pet_cubic (f x))
  have m : ∀ j, pet (f x) j = true ↔ j = a ∨ j = b ∨ j = c := by
    intro j
    have := congrArg (j ∈ ·) s
    simpa using this
  refine ⟨f.symm a,f.symm b,f.symm c,?_,?_,?_,?_,?_,?_⟩ <;>
    first
    | (rw [h]; simp [m])
    | (intro q; exact absurd (f.symm.injective q) (by assumption))

end SubcubicPacking
