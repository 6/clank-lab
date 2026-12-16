import PositiveInvariant

namespace Marin

def rowShift (p : Row) : Row := (shift p.1, shift p.2.1, shift p.2.2.1, shift p.2.2.2)
def rowTail (p : Row) : Row := (tail p.1, tail p.2.1, tail p.2.2.1, tail p.2.2.2)

/-- Pointwise equality lets the entire argument avoid function extensionality. -/
structure RowEq (p r : Row) : Prop where
  x : ∀ i, p.1 i = r.1 i
  y : ∀ i, p.2.1 i = r.2.1 i
  z : ∀ i, p.2.2.1 i = r.2.2.1 i
  t : ∀ i, p.2.2.2 i = r.2.2.2 i

theorem rot_congr {p r : Row} (h : RowEq p r) : RowEq (rot p) (rot r) :=
  ⟨h.y, h.z, h.x, h.t⟩

theorem stepA_congr {p r : Row} (h : RowEq p r) : RowEq (stepA p) (stepA r) := by
  rcases p with ⟨x,y,z,t⟩
  rcases r with ⟨x',y',z',t'⟩
  obtain ⟨hx, hy, hz, ht⟩ := h
  change ∀ i, x i = x' i at hx
  change ∀ i, y i = y' i at hy
  change ∀ i, z i = z' i at hz
  change ∀ i, t i = t' i at ht
  refine ⟨hx, hy, hz, ?_⟩
  intro i
  cases i with
  | zero =>
    dsimp only [stepA, shift]
    rw [hx 0, hy 0, hz 0]
  | succ i =>
    cases i with
    | zero =>
      dsimp only [stepA, shift]
      rw [hx 1, hy 1, hz 1, hx 0, hy 0, hz 0]
    | succ i =>
      dsimp only [stepA, shift]
      rw [hx (i + 2), hy (i + 2), hz (i + 2), hx (i + 1), hy (i + 1), hz (i + 1), ht i]

theorem stepB_congr {p r : Row} (h : RowEq p r) : RowEq (stepB p) (stepB r) := by
  rcases p with ⟨x,y,z,t⟩
  rcases r with ⟨x',y',z',t'⟩
  obtain ⟨hx, hy, hz, ht⟩ := h
  change ∀ i, x i = x' i at hx
  change ∀ i, y i = y' i at hy
  change ∀ i, z i = z' i at hz
  change ∀ i, t i = t' i at ht
  refine ⟨?_, ?_, hx, ?_⟩
  · intro i
    cases i with
    | zero => rfl
    | succ i => exact ht i
  · intro i
    cases i with
    | zero => rfl
    | succ i => exact hz i
  · intro i
    cases i with
    | zero =>
      dsimp only [stepB, shift]
      rw [hx 0, hz 0]
    | succ i =>
      cases i with
      | zero =>
        dsimp only [stepB, shift]
        rw [hx 1, hx 0, hy 0, hz 1, ht 0]
      | succ i =>
        dsimp only [stepB, shift]
        rw [hx (i + 2), hx (i + 1), hx i, hy (i + 1), hz (i + 2), ht (i + 1)]

theorem rot_shift (p : Row) : RowEq (rot (rowShift p)) (rowShift (rot p)) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem stepA_shift (p : Row) : RowEq (stepA (rowShift p)) (rowShift (stepA p)) := by
  rcases p with ⟨x,y,z,t⟩
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_⟩
  intro i
  cases i with
  | zero => rfl
  | succ i => cases i <;> rfl

theorem stepB_shift (p : Row) : RowEq (stepB (rowShift p)) (rowShift (stepB p)) := by
  rcases p with ⟨x,y,z,t⟩
  refine ⟨?_, ?_, fun _ => rfl, ?_⟩
  · intro i
    rfl
  · intro i
    rfl
  · intro i
    cases i with
    | zero => rfl
    | succ i => cases i <;> rfl

theorem eq_shift_tail (p : Row)
    (hx : p.1 0 = 0) (hy : p.2.1 0 = 0) (hz : p.2.2.1 0 = 0) (ht : p.2.2.2 0 = 0) :
    RowEq p (rowShift (rowTail p)) := by
  constructor
  · intro i
    cases i
    · exact hx
    · rfl
  · intro i
    cases i
    · exact hy
    · rfl
  · intro i
    cases i
    · exact hz
    · rfl
  · intro i
    cases i
    · exact ht
    · rfl

inductive Lift : Row → Prop
  | normal {p} : Normal p → Lift p
  | shifted {p} : Lift p → Lift (rowShift p)
  | equiv {p r} : RowEq p r → Lift r → Lift p

theorem pos_congr {x y : Series} (h : ∀ i, x i = y i) (py : Pos y) : Pos x := by
  obtain ⟨n, hp, hz⟩ := py
  refine ⟨n, ?_, ?_⟩
  · rw [h n]
    exact hp
  · intro i hi
    exact (h i).trans (hz i hi)

theorem lift_pos {p : Row} (h : Lift p) :
    Pos p.1 ∧ Pos p.2.1 ∧ Pos p.2.2.1 ∧ Pos p.2.2.2 := by
  induction h with
  | normal h => exact ⟨h.px, h.py, h.pz, pos_unit h.unit⟩
  | shifted _ ih => exact ⟨pos_shift ih.1, pos_shift ih.2.1, pos_shift ih.2.2.1, pos_shift ih.2.2.2⟩
  | equiv eq _ ih =>
    exact ⟨pos_congr eq.x ih.1, pos_congr eq.y ih.2.1, pos_congr eq.z ih.2.2.1,
      pos_congr eq.t ih.2.2.2⟩

theorem lift_rot {p : Row} (h : Lift p) : Lift (rot p) := by
  induction h with
  | normal h => exact .normal (normalized_rot h)
  | shifted _ ih => exact .equiv (rot_shift _) (.shifted ih)
  | equiv eq _ ih => exact .equiv (rot_congr eq) ih

theorem lift_of_tail {p : Row} (hx : p.1 0 = 0) (hy : p.2.1 0 = 0)
    (hz : p.2.2.1 0 = 0) (ht : p.2.2.2 0 = 0) (h : Normal (rowTail p)) : Lift p :=
  .equiv (eq_shift_tail p hx hy hz ht) (.shifted (.normal h))

end Marin
