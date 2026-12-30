import Simplex
namespace LV
variable {n : Nat} {A : Board n}

structure Labels (A : Board n) where
  point : Fin n → A.E
  index : A.E → Fin n
  left : ∀ i, index (point i) = i
  right : ∀ x, point (index x) = x
  order : ∀ x y, A.lt x y ↔ index x < index y
  empty : A.S
  none : ∀ x, ¬ A.has empty x
  zero : A.size empty = 0

def doubleLabels (w : Weight) (a : Labels A) : Labels (join A w) where
  point := Fin.addCases (motive := fun _ => A.E ⊕ A.E)
    (fun i => .inl (a.point i)) (fun i => .inr (a.point i))
  index := fun x => match x with
    | .inl x => (a.index x).castAdd n
    | .inr x => Fin.natAdd n (a.index x)
  left := by
    intro i
    induction i using Fin.addCases with
    | left i => simp only [Fin.addCases_left, a.left]
    | right i => simp only [Fin.addCases_right, a.left]
  right := by
    rintro (x|x) <;> simp only [Fin.addCases_left, Fin.addCases_right, a.right] <;> rfl
  order := by
    rintro (x|x) (y|y) <;> simp only [join, a.order, Fin.lt_def,
      Fin.val_castAdd, Fin.val_natAdd] <;> simp <;> omega
  empty := (a.empty, a.empty)
  none := by rintro (x|x) <;> exact a.none x
  zero := by simp [join, a.zero]

def seedLabels : Labels seed where
  point := id
  index := id
  left _ := rfl
  right _ := rfl
  order x y := by simp [seed, precedes, Fin.lt_def]
  empty := 0
  none := by intro x; change ¬ (0 : Nat).testBit x.val = true; simp
  zero := by rfl

def layout : Labels example96 := doubleLabels pos (doubleLabels w2 (doubleLabels w1 seedLabels))

abbrev Sub (n : Nat) := Fin n → Bool
def elements (s : Sub n) := (List.finRange n).filter s
def card (s : Sub n) := (elements s).length
def addPoint (s : Sub n) (i : Fin n) : Sub n := fun j => s j || decide (i = j)

namespace Labels
variable (a : Labels A)

def build : List (Fin n) → A.S
  | [] => a.empty
  | i :: l => A.ins (build l) (a.point i)

def encode (s : Sub n) := a.build (elements s)
noncomputable def decode (u : A.S) : Sub n := by
  classical
  exact fun i => decide (A.has u (a.point i))

theorem index_eq (x : A.E) (i : Fin n) : a.point i = x ↔ a.index x = i :=
  ⟨fun h => h ▸ a.left i, fun h => h ▸ a.right x⟩

variable (law : Laws A)
include law

theorem build_mem (l : List (Fin n)) (x : A.E) :
    A.has (a.build l) x ↔ a.index x ∈ l := by
  induction l with
  | nil => simp [build, a.none]
  | cons i l ih => rw [build, law.put, ih, List.mem_cons, a.index_eq, or_comm]

theorem mem (s : Sub n) (x : A.E) : A.has (a.encode s) x ↔ s (a.index x) := by
  simp [encode, elements, a.build_mem law, List.mem_filter, List.mem_finRange]

theorem counted (reg : Regular A) (s : Sub n) : A.size (a.encode s) = card s := by
  suffices ∀ l : List (Fin n), l.Nodup → A.size (a.build l) = l.length by
    exact this (elements s) (List.nodup_finRange n |>.sublist List.filter_sublist)
  intro l
  induction l with
  | nil => exact fun _ => a.zero
  | cons i l ih =>
    intro h
    obtain ⟨hne, nd⟩ := List.nodup_cons.mp h
    have hm : ¬ A.has (a.build l) (a.point i) := by rw [a.build_mem law, a.left]; exact hne
    rw [build, reg.outward _ _ hm, ih nd, List.length_cons]

theorem add (s : Sub n) (i : Fin n) :
    a.encode (addPoint s i) = A.ins (a.encode s) (a.point i) := by
  apply law.ext
  intro x
  rw [a.mem law, law.put, a.mem law, a.index_eq]
  unfold addPoint
  rw [Bool.or_eq_true, decide_eq_true_eq, eq_comm (a := i)]

theorem round (u : A.S) : a.encode (a.decode u) = u := by
  apply law.ext
  intro x
  simp [a.mem law, decode, a.right] <;> rfl

theorem unique (u v : Sub n) : a.encode u = a.encode v ↔ u = v := by
  refine ⟨fun e => ?_, congrArg _⟩
  funext i
  apply Bool.eq_iff_iff.mpr
  have h := a.mem law u (a.point i)
  rw [e, a.mem law, a.left] at h
  exact h.symm

end Labels
end LV
