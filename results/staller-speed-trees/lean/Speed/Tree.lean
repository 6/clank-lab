import Speed.Play

/-! The graph of a rooted tree, and the domination game on it. -/

namespace TreeGame
open T Forest

/-- The number of vertices, `1` for `tip` and `size a + size b` for `add a b`. -/
noncomputable def size (t : T) : Nat := T.rec (motive := fun _ => Nat) 1 (fun _ _ m n => m + n) t

theorem size_tip : size tip = 1 := rfl
theorem size_add (a b : T) : size (add a b) = size a + size b := rfl

theorem sizePos (t : T) : 0 < size t := by
  induction t <;> simp only [size_tip, size_add] <;> omega

/-- Two graphs side by side, the first on `0, ..., m-1` and the second from `m` on, with a
new edge between `0` and `m`. -/
def link (m : Nat) (e f : Nat → Nat → Bool) (i j : Nat) : Bool :=
  (decide (i < m) && decide (j < m) && e i j) ||
  (decide (m ≤ i) && decide (m ≤ j) && f (i - m) (j - m)) ||
  (i == 0 && j == m) || (i == m && j == 0)

/-- The vertices of `add a b` are those of `a`, then those of `b`. The roots, with labels
`0` and `size a`, are joined by the new edge. -/
noncomputable def edge (t : T) : Nat → Nat → Bool :=
  T.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => false)
    (fun a _ e f => link (size a) e f) t

theorem edge_tip (i j : Nat) : edge tip i j = false := rfl
theorem edge_add (a b : T) (i j : Nat) :
    edge (add a b) i j = link (size a) (edge a) (edge b) i j := rfl

theorem symm (t : T) : ∀ i j, edge t i j = edge t j i := by
  induction t with
  | tip => intros; rfl
  | add a b ia ib =>
    intro i j
    rw [Bool.eq_iff_iff]
    simp only [edge_add, link, ia i j, ib (i - size a), Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq]
    constructor <;> rintro (((⟨⟨p, q⟩, r⟩ | ⟨⟨p, q⟩, r⟩) | ⟨p, q⟩) | ⟨p, q⟩) <;> simp_all

theorem irrefl (t : T) : ∀ i, edge t i i = false := by
  induction t with
  | tip => intros; rfl
  | add a b ia ib =>
    intro i
    have := sizePos a
    simp only [edge_add, link, ia, ib, Bool.and_false, Bool.false_or, Bool.or_eq_false_iff,
      Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    omega

noncomputable def graph (t : T) : Graph := ⟨size t, edge t, symm t, irrefl t⟩

/-- Staller, moving first, owns a closed neighbourhood after at most `k` of her moves. -/
def wins (t : T) (k : Nat) : Prop := (graph t).StallerWins (fun _ => true) k

theorem mono {t : T} {j k : Nat} (h : wins t j) (l : j ≤ k) : wins t k := by
  have v : Available ((graph t).closedNbhdBoard fun _ => true) (· < (graph t).order) :=
    fun _ _ _ r => r.2.1
  exact (legal v k).mp (((legal v j).mpr h).mono l)

theorem zero (t : T) : ¬wins t 0 := by
  rintro ⟨i, h, e⟩
  exact e i ⟨h.1, h.1, .inl rfl⟩

/-- Staller, moving first, needs exactly `k` moves. -/
def speedIs (t : T) (k : Nat) : Prop := wins t k ∧ ∀ i, i < k → ¬wins t i

end TreeGame
