import Lean

namespace KST

abbrev Kind := Fin 23

def size (k : Kind) : Nat :=
  if k.val < 10 then 1 else if k.val < 14 then 8 else 1000

abbrev Vertex := (k : Kind) × Fin (size k)
abbrev Digraph (V : Type) := V → V → Prop
abbrev Mask := Bool × Bool × Bool

-- 0–2: x,y,z. 3–9: bypass. 10–13: Sx,Sy,Tx,Ty.
-- 14–21: rank attachments. 22: common sink block.
def rank (k : Kind) : Nat :=
  if k.val < 3 then 1 else if k.val < 10 then k.val - 2
  else if k.val < 12 then 0 else 8

abbrev isA (k : Kind) : Prop := 14 ≤ k.val ∧ k.val < 22

def fixed (i j : Kind) : Bool :=
  decide (i.val = 10 ∧ (j.val = 0 ∨ j.val = 3) ∨
    i.val = 11 ∧ (j.val = 1 ∨ j.val = 3) ∨
    3 ≤ i.val ∧ i.val < 9 ∧ j.val = i.val + 1 ∨
    j.val = 12 ∧ (i.val = 0 ∨ i.val = 9) ∨
    j.val = 13 ∧ (i.val = 1 ∨ i.val = 9) ∨
    (14 ≤ i.val ∧ i.val < 22) ∧
      (j.val = 22 ∨ j.val < 14 ∧ i.val - 13 ≤ rank j))

def triangle (m : Mask) (i j : Kind) : Bool :=
  if i == 0 && j == 1 then m.1 else if i == 1 && j == 0 then !m.1
  else if i == 1 && j == 2 then m.2.1 else if i == 2 && j == 1 then !m.2.1
  else if i == 2 && j == 0 then m.2.2 else if i == 0 && j == 2 then !m.2.2
  else false

def classArc (m : Mask) (i j : Kind) : Bool := fixed i j || triangle m i j

def candidate (m : Mask) : Digraph Vertex :=
  fun u v => classArc m u.1 v.1 = true

def reverse {V : Type} (D : Digraph V) : Digraph V := fun u v => D v u

def graph (u v : Vertex) : Prop :=
  candidate (true, true, true) u v ∨ candidate (true, true, true) v u

structure Orientation (D : Digraph Vertex) : Prop where
  edge : ∀ u v, D u v → graph u v
  covers : ∀ u v, graph u v → D u v ∨ D v u
  anti : ∀ u v, D u v → ¬ D v u

inductive Walk {V : Type} (D : Digraph V) : V → V → Nat → Prop
  | nil (u : V) : Walk D u u 0
  | cons {u v w : V} {n : Nat} : D u v → Walk D v w n → Walk D u w (n + 1)

theorem exists_least {p : Nat → Prop} (h : ∃ n, p n) :
    ∃ n, p n ∧ ∀ k, p k → n ≤ k := by
  classical
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : ∃ k, k < n ∧ p k
    · obtain ⟨k, hk, hp⟩ := hlt
      exact ih k hk hp
    · exact ⟨n, hn, fun k hk => Nat.le_of_not_gt fun h => hlt ⟨k, h, hk⟩⟩

noncomputable def distance {V : Type} (D : Digraph V) (u v : V) : Nat :=
  open Classical in
  if h : ∃ n, Walk D u v n then (exists_least h).choose else 0

theorem distance_of_unreachable {V : Type} {D : Digraph V} {u v : V}
    (h : ¬ ∃ n, Walk D u v n) : distance D u v = 0 := by simp [distance, h]

theorem distance_spec {V : Type} {D : Digraph V} {u v : V} {n : Nat}
    (h : Walk D u v n) : Walk D u v (distance D u v) ∧ distance D u v ≤ n := by
  have hex : ∃ k, Walk D u v k := ⟨n, h⟩
  simpa only [distance, dite_eq_left hex] using
    And.intro (exists_least hex).choose_spec.1 ((exists_least hex).choose_spec.2 n h)

def acyclic {V : Type} (D : Digraph V) : Prop :=
  ∀ u n, 0 < n → ¬ Walk D u u n

def hasTriangle {V : Type} (D : Digraph V) : Prop :=
  ∃ u v w, u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ D u v ∧ D v w ∧ D w u

def kinds : List Kind := List.finRange 23

def block (k : Kind) : List Vertex :=
  (List.finRange (size k)).map fun i => ⟨k, i⟩

def vertices : List Vertex := kinds.flatMap block

def total {α : Type} (l : List α) (f : α → Nat) : Nat := (l.map f).sum

noncomputable def wiener (D : Digraph Vertex) : Nat :=
  total vertices fun u => total vertices fun v => distance D u v

def cycles (m : Mask) : Bool := (m.1 == m.2.1) && (m.2.1 == m.2.2)

def form (m : Mask) (rev : Bool) : Digraph Vertex :=
  if rev then reverse (candidate m) else candidate m

def Claim : Prop :=
  (∃ D, Orientation D ∧ wiener D = 8160857) ∧
  (∃ D, Orientation D ∧ acyclic D ∧ wiener D = 8161011) ∧
  ∀ D, Orientation D → 8160857 ≤ wiener D ∧
    (wiener D = 8160857 → hasTriangle D) ∧
    (acyclic D → 8161011 ≤ wiener D)

structure Inputs : Prop where
  cover : ∀ D, Orientation D → wiener D ≤ 8161011 → ∃ m r, D = form m r
  valid : ∀ m r, Orientation (form m r)
  values : ∀ m r, wiener (form m r) = if cycles m then 8160857 else 8161011
  triangleCase : ∀ m r, cycles m = true → hasTriangle (form m r)
  acyclicCase : ∀ m r, cycles m = false → acyclic (form m r)

theorem not_acyclic_of_triangle {V : Type} {D : Digraph V}
    (h : hasTriangle D) : ¬ acyclic D := by
  obtain ⟨u, v, w, _, _, _, huv, hvw, hwu⟩ := h
  intro ha
  exact ha u 3 (by decide) (.cons huv (.cons hvw (.cons hwu (.nil u))))

theorem main_of_inputs (h : Inputs) : Claim := by
  refine ⟨⟨form (true, true, true) false, h.valid _ _, ?_⟩,
    ⟨form (false, true, true) false, h.valid _ _, h.acyclicCase _ _ rfl, ?_⟩, ?_⟩
  · exact h.values _ _
  · exact h.values _ _
  intro D hd
  by_cases hv : wiener D ≤ 8161011
  · obtain ⟨m, r, rfl⟩ := h.cover D hd hv
    cases hm : cycles m
    · simp only [h.values, hm, Bool.false_eq_true, ite_false]
      exact ⟨by omega, fun he => by omega, fun _ => Nat.le_refl _⟩
    · have ht := h.triangleCase m r hm
      simp only [h.values, hm, ite_true]
      exact ⟨Nat.le_refl _, fun _ => ht, fun ha => (not_acyclic_of_triangle ht ha).elim⟩
  · omega

end KST
