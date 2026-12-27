/-!
# Bumps, dents and one filler simulate edge rules

The third step of the proof.  Core Lean only.  A rectangle has spots on its sides, each a bump or a
dent; the filler is the 14-cell shape I.  `Copy`, `TilePlane`, `Grd`, `Grd.big`, `Grd.UT`, `Grd.tile_iff` and
`Prof.Ok.linked` are the statement: copies of the rectangle with its bumps and dents and of the filler tile the plane
exactly when unit rectangles tile it with no two bumps facing each other; and the rectangle with its bumps and dents is connected.

An isometry `g` in `K (g.X x y) (g.Y x y)` maps the plane to the coordinates of the tile `K`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Isometries, and the finite local claims -/

/-- A sign. -/
def sgn (e : Bool) (v : Int) : Int := if e then v else -v

/-- An isometry of the square grid, acting on cells. -/
structure Iso where
  sw : Bool
  ex : Bool
  ey : Bool
  tx : Int
  ty : Int

namespace Iso
def X (g : Iso) (x y : Int) : Int := g.tx + sgn g.ex (if g.sw then y else x)
def Y (g : Iso) (x y : Int) : Int := g.ty + sgn g.ey (if g.sw then x else y)

/-- `g` after `f`. -/
def comp (g f : Iso) : Iso where
  sw := g.sw != f.sw
  ex := g.ex == (if g.sw then f.ey else f.ex)
  ey := g.ey == (if g.sw then f.ex else f.ey)
  tx := g.tx + sgn g.ex (if g.sw then f.ty else f.tx)
  ty := g.ty + sgn g.ey (if g.sw then f.tx else f.ty)

theorem comp_X (g f : Iso) (x y) : (g.comp f).X x y = g.X (f.X x y) (f.Y x y) := by
  obtain ⟨a, b, c, _, _⟩ := g; obtain ⟨a', b', c', _, _⟩ := f
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;> simp [comp, X, Y, sgn] <;> omega

theorem comp_Y (g f : Iso) (x y) : (g.comp f).Y x y = g.Y (f.X x y) (f.Y x y) := by
  obtain ⟨a, b, c, _, _⟩ := g; obtain ⟨a', b', c', _, _⟩ := f
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;> simp [comp, X, Y, sgn] <;> omega

def inv (g : Iso) : Iso :=
  if g.sw then ⟨true, g.ey, g.ex, -sgn g.ey g.ty, -sgn g.ex g.tx⟩
  else ⟨false, g.ex, g.ey, -sgn g.ex g.tx, -sgn g.ey g.ty⟩

theorem inv_right (g : Iso) (x y) : g.X (g.inv.X x y) (g.inv.Y x y) = x ∧ g.Y (g.inv.X x y) (g.inv.Y x y) = y := by
  obtain ⟨a, b, c, _, _⟩ := g
  cases a <;> cases b <;> cases c <;> simp [inv, X, Y, sgn] <;> omega

theorem inv_left (g : Iso) (x y) : g.inv.X (g.X x y) (g.Y x y) = x ∧ g.inv.Y (g.X x y) (g.Y x y) = y := by
  obtain ⟨a, b, c, _, _⟩ := g
  cases a <;> cases b <;> cases c <;> simp [inv, X, Y, sgn] <;> omega
end Iso

/-- Upper half of the filler: a stem of two cells and a bar of five. -/
def hf (p q : Int) : Prop := (p = 0 ∧ 0 ≤ q ∧ q ≤ 1) ∨ (-2 ≤ p ∧ p ≤ 2 ∧ q = 2)
/-- The filler. -/
def full (p q : Int) : Prop := hf p q ∨ hf p (-1 - q)
/-- Local pictures of a side with a bump, with a dent. -/
def bmp (p q : Int) : Prop := q < 0 ∨ hf p q
def dnt (p q : Int) : Prop := q < 0 ∧ ¬ hf p (-1 - q)

/-- `g` keeps the stem's axis and either keeps or exchanges the two sides of the line. -/
def Iso.Std (g : Iso) (e : Bool) : Prop := g.sw = false ∧ g.tx = 0 ∧ g.ey = e ∧ g.ty = if e then 0 else -1


instance (p q) : Decidable (hf p q) := by unfold hf; infer_instance
instance (p q) : Decidable (full p q) := by unfold full; infer_instance
instance (p q) : Decidable (bmp p q) := by unfold bmp; infer_instance
instance (p q) : Decidable (dnt p q) := by unfold dnt; infer_instance
instance (g : Iso) (e) : Decidable (g.Std e) := by unfold Iso.Std; infer_instance

/-- A statement about isometries with small translation is a finite check. -/
theorem box (P : Iso → Prop) [DecidablePred P]
    (h : ∀ (a b c : Bool) (u v : Fin 24), P ⟨a, b, c, (u.val : Int) - 12, (v.val : Int) - 12⟩)
    (g : Iso) (h1 : -12 ≤ g.tx) (h2 : g.tx < 12) (h3 : -12 ≤ g.ty) (h4 : g.ty < 12) : P g := by
  obtain ⟨a, b, c, x, y⟩ := g
  simp only at h1 h2 h3 h4
  have := h a b c ⟨(x + 12).toNat, by omega⟩ ⟨(y + 12).toNat, by omega⟩
  simp only at this
  rwa [show (((x + 12).toNat : Nat) : Int) - 12 = x by omega,
    show (((y + 12).toNat : Nat) : Int) - 12 = y by omega] at this

theorem near (g : Iso) (p q : Int) (hp : -4 ≤ p ∧ p ≤ 4) (hq : -4 ≤ q ∧ q ≤ 4)
    (h : full (g.X p q) (g.Y p q)) : -12 ≤ g.tx ∧ g.tx < 12 ∧ -12 ≤ g.ty ∧ g.ty < 12 := by
  have h' : -3 ≤ g.X p q ∧ g.X p q ≤ 3 ∧ -4 ≤ g.Y p q ∧ g.Y p q ≤ 4 := by
    unfold full hf at h; omega
  obtain ⟨a, b, c, _, _⟩ := g
  cases a <;> cases b <;> cases c <;> simp [Iso.X, Iso.Y, sgn] at h' ⊢ <;> omega

/-- The tile `K` placed by `g` covers all cells of the list; none of them. -/
def Cov (K : Int → Int → Prop) (g : Iso) (l : List (Int × Int)) : Prop := ∀ c ∈ l, K (g.X c.1 c.2) (g.Y c.1 c.2)
def Out (K : Int → Int → Prop) (g : Iso) (l : List (Int × Int)) : Prop := ∀ c ∈ l, ¬ K (g.X c.1 c.2) (g.Y c.1 c.2)

instance (K) [∀ p q, Decidable (K p q)] (g l) : Decidable (Cov K g l) := by unfold Cov; infer_instance
instance (K) [∀ p q, Decidable (K p q)] (g l) : Decidable (Out K g l) := by unfold Out; infer_instance

/-- Small translation. -/
def Iso.Small (g : Iso) : Prop := -12 ≤ g.tx ∧ g.tx < 12 ∧ -12 ≤ g.ty ∧ g.ty < 12

/-- Cells around the end of a dent. -/
abbrev endD : List (Int × Int) := [(-2, -2), (-2, -4), (-3, -3), (0, -4)]
/-- Cells of the ground on both sides of a stem. -/
abbrev ground : List (Int × Int) := [(-5, -1), (-4, -1), (-3, -1), (-2, -1), (-1, -1), (1, -1), (-1, -2)]
/-- Cells above and to the right of the cell under a bar. -/
abbrev under : List (Int × Int) := [(-1, 2), (0, 1)]
/-- A bar beside the stem, one above the ground. -/
abbrev row : List (Int × Int) := [(-5, 1), (-4, 1), (-3, 1), (-2, 1), (-1, 1)]

/-- The end of a dent, filled by a filler. -/
theorem dent_I (g : Iso) (b : g.Small) : Cov full g [(-2, -3)] → Out full g endD → (g.Std true ∨ g.Std false) :=
  box (fun g => Cov full g [(-2, -3)] → Out full g endD → (g.Std true ∨ g.Std false))
    (by decide +kernel) g b.1 b.2.1 b.2.2.1 b.2.2.2

/-- The end of a dent, filled by a bump. -/
theorem dent_K (g : Iso) (b : g.Small) : Cov hf g [(-2, -3)] → Out bmp g endD → g.Std false :=
  box (fun g => Cov hf g [(-2, -3)] → Out bmp g endD → g.Std false)
    (by decide +kernel) g b.1 b.2.1 b.2.2.1 b.2.2.2

/-- The end of a dent is not filled from beside another dent. -/
theorem dent_D (g : Iso) (b : g.Small) : Cov dnt g [(-2, -3)] → Out dnt g endD → False :=
  box (fun g => Cov dnt g [(-2, -3)] → Out dnt g endD → False)
    (by decide +kernel) g b.1 b.2.1 b.2.2.1 b.2.2.2

/-- Beside a stem, above: a filler. -/
theorem knob_I (g : Iso) (b : g.Small) : Cov full g [(-1, 1)] → Out full g under → Out full g ground → (Cov full g row ∧ Out full g [(-1, 0)]) :=
  box (fun g => Cov full g [(-1, 1)] → Out full g under → Out full g ground → (Cov full g row ∧ Out full g [(-1, 0)]))
    (by decide +kernel) g b.1 b.2.1 b.2.2.1 b.2.2.2

/-- Beside a stem, above: a bump. -/
theorem knob_K (g : Iso) (b : g.Small) : Cov hf g [(-1, 1)] → Out bmp g under → Out bmp g ground → (Cov bmp g row ∧ Out bmp g [(-1, 0)]) :=
  box (fun g => Cov hf g [(-1, 1)] → Out bmp g under → Out bmp g ground → (Cov bmp g row ∧ Out bmp g [(-1, 0)]))
    (by decide +kernel) g b.1 b.2.1 b.2.2.1 b.2.2.2

/-- Beside a stem, above: a side with a dent. -/
theorem knob_D (g : Iso) (b : g.Small) : Cov dnt g [(-1, 1)] → Out dnt g under → Out dnt g ground → g.Std false :=
  box (fun g => Cov dnt g [(-1, 1)] → Out dnt g under → Out dnt g ground → g.Std false)
    (by decide +kernel) g b.1 b.2.1 b.2.2.1 b.2.2.2

/-- Beside a stem, below a bar: no filler. -/
theorem low_I (g : Iso) (b : g.Small) : Cov full g [(-1, 0)] → Out full g row → Out full g [(0, 0)] → Out full g ground → False :=
  box (fun g => Cov full g [(-1, 0)] → Out full g row → Out full g [(0, 0)] → Out full g ground → False)
    (by decide +kernel) g b.1 b.2.1 b.2.2.1 b.2.2.2

/-- Beside a stem, below a bar: no bump. -/
theorem low_K (g : Iso) (b : g.Small) : Cov hf g [(-1, 0)] → Out bmp g row → Out bmp g [(0, 0)] → Out bmp g ground → False :=
  box (fun g => Cov hf g [(-1, 0)] → Out bmp g row → Out bmp g [(0, 0)] → Out bmp g ground → False)
    (by decide +kernel) g b.1 b.2.1 b.2.2.1 b.2.2.2

/-- Beside a stem, below a bar: no dent. -/
theorem low_D (g : Iso) (b : g.Small) : Cov dnt g [(-1, 0)] → Out dnt g row → Out dnt g [(0, 0)] → Out dnt g ground → False :=
  box (fun g => Cov dnt g [(-1, 0)] → Out dnt g row → Out dnt g [(0, 0)] → Out dnt g ground → False)
    (by decide +kernel) g b.1 b.2.1 b.2.2.1 b.2.2.2

/-- Cells of a filler around the pocket on its left. -/
abbrev pocket : List (Int × Int) := [(-2, 2), (-1, 2), (0, 1), (0, 0), (0, -1), (0, -2), (-2, -3), (-1, -3)]
/-- A second bar in the pocket. -/
abbrev row0 : List (Int × Int) := [(-5, 0), (-4, 0), (-3, 0), (-2, 0), (-1, 0)]

/-- Fillers alone: the first cell of the pocket. -/
theorem lone1 (g : Iso) (b : g.Small) : Cov full g [(-1, 1)] → Out full g pocket → (Cov full g row ∧ Out full g [(-1, 0), (-1, -1)]) :=
  box (fun g => Cov full g [(-1, 1)] → Out full g pocket → (Cov full g row ∧ Out full g [(-1, 0), (-1, -1)]))
    (by decide +kernel) g b.1 b.2.1 b.2.2.1 b.2.2.2

/-- Fillers alone: the second cell. -/
theorem lone2 (g : Iso) (b : g.Small) : Cov full g [(-1, 0)] → Out full g pocket → Out full g row → (Cov full g (row0 ++ [(-3, -1)]) ∧ Out full g [(-1, -1)]) :=
  box (fun g => Cov full g [(-1, 0)] → Out full g pocket → Out full g row → (Cov full g (row0 ++ [(-3, -1)]) ∧ Out full g [(-1, -1)]))
    (by decide +kernel) g b.1 b.2.1 b.2.2.1 b.2.2.2

/-- Fillers alone: the third cell. -/
theorem lone3 (g : Iso) (b : g.Small) : Cov full g [(-1, -1)] → Out full g pocket → Out full g (row0 ++ [(-3, -1)]) → False :=
  box (fun g => Cov full g [(-1, -1)] → Out full g pocket → Out full g (row0 ++ [(-3, -1)]) → False)
    (by decide +kernel) g b.1 b.2.1 b.2.2.1 b.2.2.2

/-! ## A rectangle with bumps and dents -/

/-- The sides of the rectangle: top, right, bottom, left (clockwise). -/
inductive Side | t | r | b | l
deriving DecidableEq

/-- A rectangle with spots on its sides, each a bump or a dent. -/
structure Prof where
  W : Int
  H : Int
  sp : Side → Int → Prop
  bp : Side → Int → Prop

namespace Prof
variable (Q : Prof)

/-- Length of a side. -/
def len : Side → Int | .t | .b => Q.W | .r | .l => Q.H

/-- Position along the side `s`, clockwise, of a cell. -/
def U : Side → Int → Int → Int
  | .t, x, _ => x | .r, _, y => Q.H - 1 - y | .b, x, _ => Q.W - 1 - x | .l, _, y => y
/-- Height above the side `s`; negative inside. -/
def V : Side → Int → Int → Int
  | .t, _, y => y - Q.H | .r, x, _ => x - Q.W | .b, _, y => -1 - y | .l, x, _ => -1 - x

/-- From side coordinates, counted from position `u`, to cells. -/
def loc : Side → Int → Iso
  | .t, u => ⟨false, true, true, u, Q.H⟩ | .r, u => ⟨true, true, false, Q.W, Q.H - 1 - u⟩
  | .b, u => ⟨false, false, false, Q.W - 1 - u, -1⟩ | .l, u => ⟨true, false, true, -1, u⟩

def body (x y : Int) : Prop := 0 ≤ x ∧ x < Q.W ∧ 0 ≤ y ∧ y < Q.H
def hole (x y : Int) : Prop := ∃ s u, Q.sp s u ∧ ¬ Q.bp s u ∧ hf (Q.U s x y - u) (-1 - Q.V s x y)
def knob (x y : Int) : Prop := ∃ s u, Q.sp s u ∧ Q.bp s u ∧ hf (Q.U s x y - u) (Q.V s x y)
/-- The polyomino. -/
def P (x y : Int) : Prop := (Q.body x y ∧ ¬ Q.hole x y) ∨ Q.knob x y

/-- The spots are far from the corners and from each other. -/
structure Ok : Prop where
  hW : 100 ≤ Q.W
  hH : 100 ≤ Q.H
  rng : ∀ {s u}, Q.sp s u → 40 ≤ u ∧ u ≤ Q.len s - 41
  sep : ∀ {s u v}, Q.sp s u → Q.sp s v → -20 < u - v → u - v < 20 → u = v

variable {Q}

theorem U_loc (s u p q) : Q.U s ((Q.loc s u).X p q) ((Q.loc s u).Y p q) = u + p := by
  cases s <;> simp [U, loc, Iso.X, Iso.Y, sgn] <;> omega
theorem V_loc (s u p q) : Q.V s ((Q.loc s u).X p q) ((Q.loc s u).Y p q) = q := by
  cases s <;> simp [V, loc, Iso.X, Iso.Y, sgn] <;> omega
theorem loc_X (s u x y) : (Q.loc s u).X (Q.U s x y - u) (Q.V s x y) = x := by
  cases s <;> simp [U, V, loc, Iso.X, Iso.Y, sgn] <;> omega
theorem loc_Y (s u x y) : (Q.loc s u).Y (Q.U s x y - u) (Q.V s x y) = y := by
  cases s <;> simp [U, V, loc, Iso.X, Iso.Y, sgn] <;> omega

theorem hf_bd {p q : Int} (h : hf p q) : -2 ≤ p ∧ p ≤ 2 ∧ 0 ≤ q ∧ q ≤ 2 := by unfold hf at h; omega

/-- Two spots whose surroundings share a cell are equal. -/
theorem Ok.same (O : Q.Ok) {s u s' u' x y} (h : Q.sp s u) (h' : Q.sp s' u')
    (a : -10 ≤ Q.U s x y - u ∧ Q.U s x y - u ≤ 10 ∧ -10 ≤ Q.V s x y ∧ Q.V s x y ≤ 8)
    (a' : -5 ≤ Q.U s' x y - u' ∧ Q.U s' x y - u' ≤ 5 ∧ -10 ≤ Q.V s' x y ∧ Q.V s' x y ≤ 8) :
    s = s' ∧ u = u' := by
  have r := O.rng h; have r' := O.rng h'; have := O.hW; have := O.hH
  cases s <;> cases s' <;> simp only [U, V, len] at a a' r r' <;>
    first
    | exact ⟨rfl, O.sep h h' (by omega) (by omega)⟩
    | (exfalso; omega)

/-- Around a spot the polyomino looks like one of two pictures. -/
theorem Ok.at_dent (O : Q.Ok) {s u p q} (h : Q.sp s u) (n : ¬ Q.bp s u)
    (hp : -10 ≤ p ∧ p ≤ 10) (hq : -10 ≤ q ∧ q ≤ 8) :
    Q.P ((Q.loc s u).X p q) ((Q.loc s u).Y p q) ↔ dnt p q := by
  have eU := U_loc (Q := Q) s u p q
  have eV := V_loc (Q := Q) s u p q
  generalize (Q.loc s u).X p q = x at *
  generalize (Q.loc s u).Y p q = y at *
  have r := O.rng h; have := O.hW; have := O.hH
  have nb : ¬ Q.knob x y := by
    rintro ⟨s', u', h', b', k⟩
    have k' := hf_bd k
    obtain ⟨rfl, rfl⟩ := O.same h h' (x := x) (y := y) (by omega) (by omega)
    exact n b'
  have hh : Q.hole x y ↔ hf p (-1 - q) := by
    constructor
    · rintro ⟨s', u', h', b', k⟩
      have k' := hf_bd k
      obtain ⟨rfl, rfl⟩ := O.same h h' (x := x) (y := y) (by omega) (by omega)
      rwa [eU, eV, show u + p - u = p by omega] at k
    · intro k; exact ⟨s, u, h, n, by rwa [eU, eV, show u + p - u = p by omega]⟩
  have hb : Q.body x y ↔ q < 0 := by
    unfold body; cases s <;> simp only [U, V, len] at eU eV r <;> omega
  unfold P dnt; rw [hh, hb]; simp [nb]

theorem Ok.at_bump (O : Q.Ok) {s u p q} (h : Q.sp s u) (n : Q.bp s u)
    (hp : -10 ≤ p ∧ p ≤ 10) (hq : -10 ≤ q ∧ q ≤ 8) :
    Q.P ((Q.loc s u).X p q) ((Q.loc s u).Y p q) ↔ bmp p q := by
  have eU := U_loc (Q := Q) s u p q
  have eV := V_loc (Q := Q) s u p q
  generalize (Q.loc s u).X p q = x at *
  generalize (Q.loc s u).Y p q = y at *
  have r := O.rng h; have := O.hW; have := O.hH
  have hh : Q.knob x y ↔ hf p q := by
    constructor
    · rintro ⟨s', u', h', b', k⟩
      have k' := hf_bd k
      obtain ⟨rfl, rfl⟩ := O.same h h' (x := x) (y := y) (by omega) (by omega)
      rwa [eU, eV, show u + p - u = p by omega] at k
    · intro k; exact ⟨s, u, h, n, by rwa [eU, eV, show u + p - u = p by omega]⟩
  have nh : ¬ Q.hole x y := by
    rintro ⟨s', u', h', b', k⟩
    have k' := hf_bd k
    obtain ⟨rfl, rfl⟩ := O.same h h' (x := x) (y := y) (by omega) (by omega)
    exact b' n
  have hb : Q.body x y ↔ q < 0 := by
    unfold body; cases s <;> simp only [U, V, len] at eU eV r <;> omega
  unfold P bmp; rw [hh, hb]; simp [nh]

/-- Every cell of the polyomino is near a dent, in a full `3 x 3` block, or in a bump. -/
theorem Ok.cases (O : Q.Ok) {x y} (h : Q.P x y) :
    (∃ s u, Q.sp s u ∧ ¬ Q.bp s u ∧ -5 ≤ Q.U s x y - u ∧ Q.U s x y - u ≤ 5 ∧ -6 ≤ Q.V s x y ∧ Q.V s x y < 0) ∨
    (∃ a b : Bool, ∀ i j : Int, 0 ≤ i → i ≤ 2 → 0 ≤ j → j ≤ 2 → Q.P (x + sgn a i) (y + sgn b j)) ∨
    (∃ s u, Q.sp s u ∧ Q.bp s u ∧ hf (Q.U s x y - u) (Q.V s x y)) := by
  rcases h with ⟨hb, -⟩ | h
  · by_cases n : ∃ s u, Q.sp s u ∧ ¬ Q.bp s u ∧ -5 ≤ Q.U s x y - u ∧ Q.U s x y - u ≤ 5 ∧
        -6 ≤ Q.V s x y ∧ Q.V s x y < 0
    · exact Or.inl n
    · refine Or.inr (Or.inl ⟨decide (x + 2 < Q.W), decide (y + 2 < Q.H), ?_⟩)
      intro i j i0 i2 j0 j2
      have := O.hW; have := O.hH
      have e1 : (x + 2 < Q.W ∧ sgn (decide (x + 2 < Q.W)) i = i) ∨ (Q.W ≤ x + 2 ∧ sgn (decide (x + 2 < Q.W)) i = -i) := by
        by_cases c : x + 2 < Q.W <;> simp [c, sgn] <;> omega
      have e2 : (y + 2 < Q.H ∧ sgn (decide (y + 2 < Q.H)) j = j) ∨ (Q.H ≤ y + 2 ∧ sgn (decide (y + 2 < Q.H)) j = -j) := by
        by_cases c : y + 2 < Q.H <;> simp [c, sgn] <;> omega
      generalize sgn (decide (x + 2 < Q.W)) i = i' at *
      generalize sgn (decide (y + 2 < Q.H)) j = j' at *
      unfold body at hb
      refine Or.inl ⟨by unfold body; omega, ?_⟩
      rintro ⟨s, u, h, b, k⟩
      have k' := hf_bd k
      refine n ⟨s, u, h, b, ?_⟩
      cases s <;> simp only [U, V] at k' ⊢ <;> omega
  · exact Or.inr (Or.inr h)

end Prof

/-! ## Opposite every spot there is a spot of another copy -/

theorem Iso.bound (g : Iso) (p q p' q' : Int) (h : -4 ≤ p' - p ∧ p' - p ≤ 4) (h' : -4 ≤ q' - q ∧ q' - q ≤ 4) :
    -4 ≤ g.X p' q' - g.X p q ∧ g.X p' q' - g.X p q ≤ 4 ∧ -4 ≤ g.Y p' q' - g.Y p q ∧ g.Y p' q' - g.Y p q ≤ 4 := by
  obtain ⟨a, b, c, _, _⟩ := g
  cases a <;> cases b <;> cases c <;> simp [Iso.X, Iso.Y, sgn] <;> omega

theorem Iso.small (g : Iso) (p q : Int) (hp : -3 ≤ p ∧ p ≤ 3) (hq : -3 ≤ q ∧ q ≤ 3)
    (h : -5 ≤ g.X p q ∧ g.X p q ≤ 5) (h' : -6 ≤ g.Y p q ∧ g.Y p q ≤ 5) : g.Small := by
  obtain ⟨a, b, c, _, _⟩ := g
  cases a <;> cases b <;> cases c <;> simp [Iso.X, Iso.Y, sgn, Iso.Small] at h h' ⊢ <;> omega

/-- A block of cells seen from the plane is a block. -/
theorem Iso.block (g : Iso) (K : Int → Int → Prop) (p q : Int) (a b : Bool)
    (H : ∀ i j : Int, 0 ≤ i → i ≤ 2 → 0 ≤ j → j ≤ 2 → K (g.X p q + sgn a i) (g.Y p q + sgn b j)) :
    ∃ a' b' : Bool, ∀ i j : Int, 0 ≤ i → i ≤ 2 → 0 ≤ j → j ≤ 2 →
      K (g.X (p + sgn a' i) (q + sgn b' j)) (g.Y (p + sgn a' i) (q + sgn b' j)) := by
  obtain ⟨sw, ex, ey, tx, ty⟩ := g
  cases sw
  · refine ⟨a == ex, b == ey, fun i j i0 i2 j0 j2 => ?_⟩
    have h := H i j i0 i2 j0 j2
    have e1 : (⟨false, ex, ey, tx, ty⟩ : Iso).X (p + sgn (a == ex) i) (q + sgn (b == ey) j) =
      (⟨false, ex, ey, tx, ty⟩ : Iso).X p q + sgn a i := by cases a <;> cases ex <;> simp [Iso.X, sgn] <;> omega
    have e2 : (⟨false, ex, ey, tx, ty⟩ : Iso).Y (p + sgn (a == ex) i) (q + sgn (b == ey) j) =
      (⟨false, ex, ey, tx, ty⟩ : Iso).Y p q + sgn b j := by cases b <;> cases ey <;> simp [Iso.Y, sgn] <;> omega
    rwa [e1, e2]
  · refine ⟨b == ey, a == ex, fun i j i0 i2 j0 j2 => ?_⟩
    have h := H j i j0 j2 i0 i2
    have e1 : (⟨true, ex, ey, tx, ty⟩ : Iso).X (p + sgn (b == ey) i) (q + sgn (a == ex) j) =
      (⟨true, ex, ey, tx, ty⟩ : Iso).X p q + sgn a j := by cases a <;> cases ex <;> simp [Iso.X, sgn] <;> omega
    have e2 : (⟨true, ex, ey, tx, ty⟩ : Iso).Y (p + sgn (b == ey) i) (q + sgn (a == ex) j) =
      (⟨true, ex, ey, tx, ty⟩ : Iso).Y p q + sgn b i := by cases b <;> cases ey <;> simp [Iso.Y, sgn] <;> omega
    rwa [e1, e2]

namespace Prof
variable {Q : Prof}

/-- `k`, seen from the spot `u` of the side `s`. -/
def rel (Q : Prof) (s : Side) (u : Int) (k : Iso) : Iso := (Q.loc s u).inv.comp k

theorem rel_X (s u k p q) : (Q.loc s u).X ((Q.rel s u k).X p q) ((Q.rel s u k).Y p q) = k.X p q := by
  simp only [rel, Iso.comp_X, Iso.comp_Y, (Iso.inv_right _ _ _).1]
theorem rel_Y (s u k p q) : (Q.loc s u).Y ((Q.rel s u k).X p q) ((Q.rel s u k).Y p q) = k.Y p q := by
  simp only [rel, Iso.comp_X, Iso.comp_Y, (Iso.inv_right _ _ _).2]
theorem rel_U (s u k p q) : (Q.rel s u k).X p q = Q.U s (k.X p q) (k.Y p q) - u := by
  have := U_loc (Q := Q) s u ((Q.rel s u k).X p q) ((Q.rel s u k).Y p q); rw [rel_X, rel_Y] at this; omega
theorem rel_V (s u k p q) : (Q.rel s u k).Y p q = Q.V s (k.X p q) (k.Y p q) := by
  have := V_loc (Q := Q) s u ((Q.rel s u k).X p q) ((Q.rel s u k).Y p q); rw [rel_X, rel_Y] at this; omega

/-- Cells at distance at most 4 from the cell `c`. -/
def Close (c : Int × Int) (l : List (Int × Int)) : Prop :=
  ∀ d ∈ l, -4 ≤ d.1 - c.1 ∧ d.1 - c.1 ≤ 4 ∧ -4 ≤ d.2 - c.2 ∧ d.2 - c.2 ≤ 4
instance (c l) : Decidable (Close c l) := by unfold Close; infer_instance

section
variable (O : Q.Ok) {s : Side} {u : Int} {k : Iso} {p q : Int} (h : Q.sp s u)
  (a : -5 ≤ (Q.rel s u k).X p q ∧ (Q.rel s u k).X p q ≤ 5) (b : -6 ≤ (Q.rel s u k).Y p q ∧ (Q.rel s u k).Y p q ≤ 4)
include O h a b

theorem dent_eq (n : ¬ Q.bp s u) {l} (c : Close (p, q) l) :
    ∀ d ∈ l, (Q.P (k.X d.1 d.2) (k.Y d.1 d.2) ↔ dnt ((Q.rel s u k).X d.1 d.2) ((Q.rel s u k).Y d.1 d.2)) := by
  intro d hd
  have e := c d hd
  have := (Q.rel s u k).bound p q d.1 d.2 (by omega) (by omega)
  rw [← O.at_dent h n (by omega) (by omega), rel_X, rel_Y]
theorem bump_eq (n : Q.bp s u) {l} (c : Close (p, q) l) :
    ∀ d ∈ l, (Q.P (k.X d.1 d.2) (k.Y d.1 d.2) ↔ bmp ((Q.rel s u k).X d.1 d.2) ((Q.rel s u k).Y d.1 d.2)) := by
  intro d hd
  have e := c d hd
  have := (Q.rel s u k).bound p q d.1 d.2 (by omega) (by omega)
  rw [← O.at_bump h n (by omega) (by omega), rel_X, rel_Y]
end

theorem out_of {K K' : Int → Int → Prop} {k g : Iso} {l}
    (e : ∀ d ∈ l, (K (k.X d.1 d.2) (k.Y d.1 d.2) ↔ K' (g.X d.1 d.2) (g.Y d.1 d.2))) (o : Out K k l) : Out K' g l :=
  fun d hd h => o d hd ((e d hd).2 h)
theorem to_out {K K' : Int → Int → Prop} {k g : Iso} {l}
    (e : ∀ d ∈ l, (K (k.X d.1 d.2) (k.Y d.1 d.2) ↔ K' (g.X d.1 d.2) (g.Y d.1 d.2))) (o : Out K' g l) : Out K k l :=
  fun d hd h => o d hd ((e d hd).1 h)
theorem to_cov {K K' : Int → Int → Prop} {k g : Iso} {l}
    (e : ∀ d ∈ l, (K (k.X d.1 d.2) (k.Y d.1 d.2) ↔ K' (g.X d.1 d.2) (g.Y d.1 d.2))) (o : Cov K' g l) : Cov K k l :=
  fun d hd => (e d hd).2 (o d hd)
theorem cov1 {K : Int → Int → Prop} {g : Iso} {p q} (h : K (g.X p q) (g.Y p q)) : Cov K g [(p, q)] := by
  intro d hd; rw [List.mem_singleton] at hd; subst hd; exact h

/-- The three kinds of cells, seen from the plane. -/
theorem Ok.kinds (O : Q.Ok) (k : Iso) {p q} (h : Q.P (k.X p q) (k.Y p q)) (hp : -3 ≤ p ∧ p ≤ 3) (hq : -3 ≤ q ∧ q ≤ 3) :
    (∃ s u, Q.sp s u ∧ ¬ Q.bp s u ∧ (Q.rel s u k).Small ∧ dnt ((Q.rel s u k).X p q) ((Q.rel s u k).Y p q) ∧
      ∀ l, Close (p, q) l → ∀ d ∈ l,
        (Q.P (k.X d.1 d.2) (k.Y d.1 d.2) ↔ dnt ((Q.rel s u k).X d.1 d.2) ((Q.rel s u k).Y d.1 d.2))) ∨
    (∃ a b : Bool, ∀ i j : Int, 0 ≤ i → i ≤ 2 → 0 ≤ j → j ≤ 2 →
      Q.P (k.X (p + sgn a i) (q + sgn b j)) (k.Y (p + sgn a i) (q + sgn b j))) ∨
    (∃ s u, Q.sp s u ∧ Q.bp s u ∧ (Q.rel s u k).Small ∧ hf ((Q.rel s u k).X p q) ((Q.rel s u k).Y p q) ∧
      ∀ l, Close (p, q) l → ∀ d ∈ l,
        (Q.P (k.X d.1 d.2) (k.Y d.1 d.2) ↔ bmp ((Q.rel s u k).X d.1 d.2) ((Q.rel s u k).Y d.1 d.2))) := by
  rcases O.cases h with ⟨s, u, hs, n, h1, h2, h3, h4⟩ | ⟨a, b, H⟩ | ⟨s, u, hs, n, H⟩
  · left
    have eX := rel_U (Q := Q) s u k p q; have eY := rel_V (Q := Q) s u k p q
    have E := fun l => dent_eq O (k := k) (p := p) (q := q) hs (by omega) (by omega) n (l := l)
    refine ⟨s, u, hs, n, Iso.small _ p q hp hq (by omega) (by omega), ?_, E⟩
    exact (E [(p, q)] (by simp [Close]) (p, q) (by simp)).1 h
  · exact Or.inr (Or.inl (k.block Q.P p q a b H))
  · right; right
    have eX := rel_U (Q := Q) s u k p q; have eY := rel_V (Q := Q) s u k p q
    have hb := hf_bd H
    have E := fun l => bump_eq O (k := k) (p := p) (q := q) hs (by omega) (by omega) n (l := l)
    exact ⟨s, u, hs, n, Iso.small _ p q hp hq (by omega) (by omega), by rwa [eX, eY], E⟩

theorem Ok.dent_fill (O : Q.Ok) (k : Iso) (h : Q.P (k.X (-2) (-3)) (k.Y (-2) (-3))) (o : Out Q.P k endD) :
    ∃ s u, Q.sp s u ∧ Q.bp s u ∧ (Q.rel s u k).Std false := by
  rcases O.kinds k h (by omega) (by omega) with ⟨s, u, hs, n, sm, c, E⟩ | ⟨a, b, H⟩ | ⟨s, u, hs, n, sm, c, E⟩
  · exact (dent_D _ sm (cov1 c) (out_of (E _ (by decide)) o)).elim
  · exfalso
    have := H 0 1 (by omega) (by omega) (by omega) (by omega)
    cases a <;> cases b <;> simp [sgn] at this
    · exact o (-2, -4) (by simp) this
    · exact o (-2, -2) (by simp) this
    · exact o (-2, -4) (by simp) this
    · exact o (-2, -2) (by simp) this
  · exact ⟨s, u, hs, n, dent_K _ sm (cov1 c) (out_of (E _ (by decide)) o)⟩

theorem Ok.knob_fill (O : Q.Ok) (k : Iso) (h : Q.P (k.X (-1) 1) (k.Y (-1) 1)) (o : Out Q.P k under)
    (o' : Out Q.P k ground) :
    (∃ s u, Q.sp s u ∧ ¬ Q.bp s u ∧ (Q.rel s u k).Std false) ∨ (Cov Q.P k row ∧ Out Q.P k [(-1, 0)]) := by
  rcases O.kinds k h (by omega) (by omega) with ⟨s, u, hs, n, sm, c, E⟩ | ⟨a, b, H⟩ | ⟨s, u, hs, n, sm, c, E⟩
  · exact Or.inl ⟨s, u, hs, n, knob_D _ sm (cov1 c) (out_of (E _ (by decide)) o) (out_of (E _ (by decide)) o')⟩
  · exfalso
    have := H 0 1 (by omega) (by omega) (by omega) (by omega)
    have t := H 0 2 (by omega) (by omega) (by omega) (by omega)
    cases a <;> cases b <;> simp [sgn] at this t
    · exact o' (-1, -1) (by simp) t
    · exact o (-1, 2) (by simp) this
    · exact o' (-1, -1) (by simp) t
    · exact o (-1, 2) (by simp) this
  · have := knob_K _ sm (cov1 c) (out_of (E _ (by decide)) o) (out_of (E _ (by decide)) o')
    exact Or.inr ⟨to_cov (E _ (by decide)) this.1, to_out (E _ (by decide)) this.2⟩

theorem Ok.low (O : Q.Ok) (k : Iso) (h : Q.P (k.X (-1) 0) (k.Y (-1) 0)) (o : Out Q.P k row)
    (o' : Out Q.P k [(0, 0)]) (o'' : Out Q.P k ground) : False := by
  rcases O.kinds k h (by omega) (by omega) with ⟨s, u, hs, n, sm, c, E⟩ | ⟨a, b, H⟩ | ⟨s, u, hs, n, sm, c, E⟩
  · exact low_D _ sm (cov1 c) (out_of (E _ (by decide)) o) (out_of (E _ (by decide)) o') (out_of (E _ (by decide)) o'')
  · have := H 0 1 (by omega) (by omega) (by omega) (by omega)
    cases a <;> cases b <;> simp [sgn] at this
    · exact o'' (-1, -1) (by simp) this
    · exact o (-1, 1) (by simp) this
    · exact o'' (-1, -1) (by simp) this
    · exact o (-1, 1) (by simp) this
  · exact low_K _ sm (cov1 c) (out_of (E _ (by decide)) o) (out_of (E _ (by decide)) o') (out_of (E _ (by decide)) o'')

theorem full_small (k : Iso) {p q} (h : full (k.X p q) (k.Y p q)) (hp : -3 ≤ p ∧ p ≤ 3) (hq : -3 ≤ q ∧ q ≤ 3) :
    k.Small := near k p q (by omega) (by omega) h

/-! ### Tilings by copies of the polyomino and of the filler -/

/-- The cells of the two tiles. -/
def K (Q : Prof) : Bool → Int → Int → Prop | true => Q.P | false => full

/-- `R κ g`: a tile of the kind `κ` is placed so that `g` maps the plane to the coordinates of the tile.
Every cell of the plane is covered once. -/
structure Tl (Q : Prof) (R : Bool → Iso → Prop) : Prop where
  cov : ∀ x y, ∃ κ g, R κ g ∧ Q.K κ (g.X x y) (g.Y x y)
  uniq : ∀ {x y κ g κ' g'}, R κ g → Q.K κ (g.X x y) (g.Y x y) → R κ' g' → Q.K κ' (g'.X x y) (g'.Y x y) →
    κ = κ' ∧ g = g'

variable {R : Bool → Iso → Prop}

/-- Beside a stem and under a bar there is a dent of another copy, exactly in place.  `A`: tiles in place. -/
theorem Tl.above (T : Q.Tl R) (O : Q.Ok) (f : Iso) (A : Bool → Iso → Prop)
    (c : ∀ d ∈ under ++ ground ++ [(0, 0)], ∃ κ g, A κ g ∧ R κ g ∧ Q.K κ ((g.comp f).X d.1 d.2) ((g.comp f).Y d.1 d.2))
    (n : ∀ κ g, A κ g → Out (Q.K κ) (g.comp f) [(-1, 1), (-1, 0)]) :
    ∃ g s u, R true g ∧ Q.sp s u ∧ ¬ Q.bp s u ∧ (Q.rel s u (g.comp f)).Std false := by
  have free : ∀ {κ g}, R κ g → ¬ A κ g → Out (Q.K κ) (g.comp f) (under ++ ground ++ [(0, 0)]) := by
    intro κ g r a d hd h
    obtain ⟨κ', g', a', r', h'⟩ := c d hd
    rw [Iso.comp_X, Iso.comp_Y] at h h'
    obtain ⟨rfl, rfl⟩ := T.uniq r h r' h'
    exact a a'
  have sub : ∀ {κ g l l'}, Out (Q.K κ) g l → (∀ d ∈ l', d ∈ l) → Out (Q.K κ) g l' := fun o s d hd => o d (s d hd)
  obtain ⟨κ, g, r, h⟩ := T.cov (f.X (-1) 1) (f.Y (-1) 1)
  rw [← Iso.comp_X, ← Iso.comp_Y] at h
  have a : ¬ A κ g := fun a => n κ g a (-1, 1) (by simp) h
  have F := free r a
  have key : (∃ s u, κ = true ∧ Q.sp s u ∧ ¬ Q.bp s u ∧ (Q.rel s u (g.comp f)).Std false) ∨
      (Cov (Q.K κ) (g.comp f) row ∧ Out (Q.K κ) (g.comp f) [(-1, 0)]) := by
    cases κ
    · exact Or.inr (knob_I _ (full_small _ h (by omega) (by omega)) (cov1 h) (sub F (by decide)) (sub F (by decide)))
    · rcases O.knob_fill _ h (sub F (by decide)) (sub F (by decide)) with ⟨s, u, h⟩ | h
      · exact Or.inl ⟨s, u, rfl, h⟩
      · exact Or.inr h
  rcases key with ⟨s, u, rfl, h1, h2, h3⟩ | ⟨C, N⟩
  · exact ⟨g, s, u, r, h1, h2, h3⟩
  · exfalso
    obtain ⟨κ', g', r', h'⟩ := T.cov (f.X (-1) 0) (f.Y (-1) 0)
    rw [← Iso.comp_X, ← Iso.comp_Y] at h'
    have F' := free r' (fun a => n κ' g' a (-1, 0) (by simp) h')
    have o : Out (Q.K κ') (g'.comp f) row := by
      intro d hd k
      have k' := C d hd
      rw [Iso.comp_X, Iso.comp_Y] at k k'
      obtain ⟨rfl, rfl⟩ := T.uniq r k' r' k
      exact N (-1, 0) (by simp) h'
    cases κ'
    · exact low_I _ (full_small _ h' (by omega) (by omega)) (cov1 h') o (sub F' (by decide)) (sub F' (by decide))
    · exact O.low _ h' o (sub F' (by decide)) (sub F' (by decide))

/-- **Local claim.**  Opposite every spot of a copy there is a spot of a copy, exactly in place, and not both are bumps. -/
theorem Tl.opposite (T : Q.Tl R) (O : Q.Ok) {g s u} (r : R true g) (hs : Q.sp s u) :
    ∃ g' s' u', R true g' ∧ Q.sp s' u' ∧ ¬ (Q.bp s u ∧ Q.bp s' u') ∧
      (Q.rel s' u' (g'.comp (g.inv.comp (Q.loc s u)))).Std false := by
  have eq : ∀ p q, (g.comp (g.inv.comp (Q.loc s u))).X p q = (Q.loc s u).X p q ∧
      (g.comp (g.inv.comp (Q.loc s u))).Y p q = (Q.loc s u).Y p q := by
    intro p q; simp only [Iso.comp_X, Iso.comp_Y]; exact g.inv_right _ _
  generalize g.inv.comp (Q.loc s u) = f at *
  by_cases b : Q.bp s u
  · have E : ∀ p q, -10 ≤ p ∧ p ≤ 10 → -10 ≤ q ∧ q ≤ 8 →
        (Q.P ((g.comp f).X p q) ((g.comp f).Y p q) ↔ bmp p q) := by
      intro p q hp hq; rw [(eq p q).1, (eq p q).2]; exact O.at_bump hs b hp hq
    obtain ⟨g', s', u', r', h1, h2, h3⟩ := T.above O f (fun κ h => κ = true ∧ h = g)
      (by
        intro d hd
        refine ⟨true, g, ⟨rfl, rfl⟩, r, ?_⟩
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact (E _ _ (by omega) (by omega)).2 (by decide))
      (by
        rintro κ h ⟨rfl, rfl⟩ d hd k
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;> exact absurd ((E _ _ (by omega) (by omega)).1 k) (by decide))
    exact ⟨g', s', u', r', h1, fun h => h2 h.2, h3⟩
  · have E : ∀ p q, -10 ≤ p ∧ p ≤ 10 → -10 ≤ q ∧ q ≤ 8 →
        (Q.P ((g.comp f).X p q) ((g.comp f).Y p q) ↔ dnt p q) := by
      intro p q hp hq; rw [(eq p q).1, (eq p q).2]; exact O.at_dent hs b hp hq
    obtain ⟨κ, h, rh, c⟩ := T.cov (f.X (-2) (-3)) (f.Y (-2) (-3))
    have ne : ∀ {d : Int × Int}, Q.P ((g.comp f).X d.1 d.2) ((g.comp f).Y d.1 d.2) →
        Q.K κ ((h.comp f).X d.1 d.2) ((h.comp f).Y d.1 d.2) → False := by
      intro d a a'
      rw [Iso.comp_X, Iso.comp_Y] at a a'
      obtain ⟨rfl, rfl⟩ := T.uniq (κ := true) r a rh a'
      rw [← Iso.comp_X, ← Iso.comp_Y] at c
      exact absurd ((E _ _ (by omega) (by omega)).1 c) (by decide)
    rw [← Iso.comp_X, ← Iso.comp_Y] at c
    have o : Out (Q.K κ) (h.comp f) endD := by
      intro d hd
      refine ne ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> exact (E _ _ (by omega) (by omega)).2 (by decide)
    cases κ
    · have Ef : ∀ p q, full ((h.comp f).X p q) ((h.comp f).Y p q) ↔ full p q := by
        intro p q
        rcases dent_I _ (full_small _ c (by omega) (by omega)) (cov1 c) o with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
          simp only [Iso.X, Iso.Y, h1, h2, h3, h4] <;> cases (h.comp f).ex <;> simp [sgn, full, hf] <;> omega
      obtain ⟨g', s', u', r', h1, h2, h3⟩ := T.above O f (fun κ k => (κ = true ∧ k = g) ∨ (κ = false ∧ k = h))
        (by
          intro d hd
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first
            | exact ⟨true, g, Or.inl ⟨rfl, rfl⟩, r, (E _ _ (by omega) (by omega)).2 (by decide)⟩
            | exact ⟨false, h, Or.inr ⟨rfl, rfl⟩, rh, (Ef _ _).2 (by decide)⟩)
        (by
          rintro κ k (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) d hd c' <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          · rcases hd with rfl | rfl <;> exact absurd ((E _ _ (by omega) (by omega)).1 c') (by decide)
          · rcases hd with rfl | rfl <;> exact absurd ((Ef _ _).1 c') (by decide))
      exact ⟨g', s', u', r', h1, fun h => h2 h.2, h3⟩
    · obtain ⟨s', u', h1, h2, h3⟩ := O.dent_fill _ c o
      exact ⟨h, s', u', rh, h1, fun h => b h.1, h3⟩

end Prof

/-! ## Unit edges and the grid -/

namespace Iso
/-- Isometries with the same values are equal. -/
theorem ext' {g h : Iso} (H : ∀ x y, g.X x y = h.X x y ∧ g.Y x y = h.Y x y) : g = h := by
  obtain ⟨a, b, c, x, y⟩ := g; obtain ⟨a', b', c', x', y'⟩ := h
  have h0 := H 0 0; have h1 := H 1 0; have h2 := H 0 1
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;>
    simp [X, Y, sgn] at h0 h1 h2 ⊢ <;> omega

def one : Iso := ⟨false, true, true, 0, 0⟩
theorem one_X (x y) : one.X x y = x := by simp [one, X, sgn]
theorem one_Y (x y) : one.Y x y = y := by simp [one, Y, sgn]
theorem assoc (f g h : Iso) : (f.comp g).comp h = f.comp (g.comp h) :=
  ext' fun x y => by simp only [comp_X, comp_Y, and_self]
theorem comp_one (g : Iso) : g.comp one = g := ext' fun x y => by simp only [comp_X, comp_Y, one_X, one_Y, and_self]
theorem one_comp (g : Iso) : one.comp g = g := ext' fun x y => by simp only [comp_X, comp_Y, one_X, one_Y, and_self]
theorem comp_inv (g : Iso) : g.comp g.inv = one :=
  ext' fun x y => by simp only [comp_X, comp_Y, one_X, one_Y]; exact g.inv_right x y
theorem inv_comp (g : Iso) : g.inv.comp g = one :=
  ext' fun x y => by simp only [comp_X, comp_Y, one_X, one_Y]; exact g.inv_left x y
theorem cancel_right {f g h : Iso} (e : f.comp h = g.comp h) : f = g := by
  have := congrArg (fun k => k.comp h.inv) e
  simpa only [assoc, comp_inv, comp_one] using this
theorem cancel_left {f g h : Iso} (e : h.comp f = h.comp g) : f = g := by
  have := congrArg (fun k => h.inv.comp k) e
  simpa only [← assoc, inv_comp, one_comp] using this

/-- The isometry of the grid of `E x E` squares that moves the squares like `g`. -/
def scale (E : Int) (g : Iso) : Iso :=
  ⟨g.sw, g.ex, g.ey, E * g.tx + (if g.ex then 0 else E - 1), E * g.ty + (if g.ey then 0 else E - 1)⟩

theorem scale_X (E : Int) (g : Iso) (a b i j : Int) : (g.scale E).X (E * a + i) (E * b + j) =
    E * g.X a b + if g.ex then (if g.sw then j else i) else E - 1 - (if g.sw then j else i) := by
  obtain ⟨u, v, w, x, y⟩ := g
  cases u <;> cases v <;> cases w <;> simp [scale, X, sgn, Int.mul_add, Int.mul_neg] <;> omega
theorem scale_Y (E : Int) (g : Iso) (a b i j : Int) : (g.scale E).Y (E * a + i) (E * b + j) =
    E * g.Y a b + if g.ey then (if g.sw then i else j) else E - 1 - (if g.sw then i else j) := by
  obtain ⟨u, v, w, x, y⟩ := g
  cases u <;> cases v <;> cases w <;> simp [scale, Y, sgn, Int.mul_add, Int.mul_neg] <;> omega

theorem scale_comp (E : Int) (g h : Iso) : (g.comp h).scale E = (g.scale E).comp (h.scale E) := by
  obtain ⟨a, b, c, x, y⟩ := g; obtain ⟨a', b', c', x', y'⟩ := h
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;>
    simp [scale, comp, sgn, Int.mul_add, Int.mul_neg] <;> omega
theorem scale_one (E : Int) : one.scale E = one := by simp [one, scale]

theorem scale_inj {E : Int} (hE : 0 < E) {g h : Iso} (e : g.scale E = h.scale E) : g = h := by
  obtain ⟨a, b, c, x, y⟩ := g; obtain ⟨a', b', c', x', y'⟩ := h
  simp only [scale, Iso.mk.injEq] at e ⊢
  obtain ⟨rfl, rfl, rfl, h1, h2⟩ := e
  exact ⟨rfl, rfl, rfl, Int.eq_of_mul_eq_mul_left (by omega) (by omega : E * x = E * x'),
    Int.eq_of_mul_eq_mul_left (by omega) (by omega : E * y = E * y')⟩

/-- Laying an edge on an edge: `false` for copies of the same hand, `true` for opposite hands. -/
def fl (e : Bool) : Iso := ⟨false, e, false, 0, -1⟩
end Iso

/-- An abstract unit rectangle `w x h` with `N` spots on every unit edge;
`bm s p k`: the spot `k` of the unit edge `p` of the side `s` is a bump. -/
structure Grd where
  w : Int
  h : Int
  N : Int
  bm : Side → Int → Int → Prop

namespace Grd
variable (G : Grd)
/-- The length of a scaled unit edge. -/
def E : Int := 61 + 20 * G.N
/-- The unscaled rectangle. -/
def unit : Prof := ⟨G.w, G.h, fun _ _ => False, fun _ _ => False⟩
/-- `k` is a spot of the edge `p`. -/
def Spot (s : Side) (p k : Int) : Prop := 0 ≤ p ∧ p < G.unit.len s ∧ 0 ≤ k ∧ k < G.N
/-- The scaled rectangle with its bumps and dents. -/
def big : Prof where
  W := G.E * G.w
  H := G.E * G.h
  sp s u := ∃ p k, G.Spot s p k ∧ u = G.E * p + 40 + 20 * k
  bp s u := ∃ p k, G.Spot s p k ∧ G.bm s p k ∧ u = G.E * p + 40 + 20 * k

structure Ok : Prop where
  hw : 1 ≤ G.w
  hh : 1 ≤ G.h
  hN : 2 ≤ G.N

variable {G}

/-- Division by `E`, for `omega`. -/
theorem mul_cases (E p p' : Int) (h : 0 ≤ E) : p = p' ∨ E * p + E ≤ E * p' ∨ E * p' + E ≤ E * p := by
  rcases Int.lt_trichotomy p p' with c | c | c
  · have := Int.mul_le_mul_of_nonneg_left (show p + 1 ≤ p' by omega) h; rw [Int.mul_add] at this; omega
  · exact Or.inl c
  · have := Int.mul_le_mul_of_nonneg_left (show p' + 1 ≤ p by omega) h; rw [Int.mul_add] at this; omega

theorem len_big (s) : G.big.len s = G.E * G.unit.len s := by cases s <;> rfl

theorem Ok.E101 (O : G.Ok) : 101 ≤ G.E := by have := O.hN; unfold E; omega

theorem Ok.edge_range (O : G.Ok) {s p} (h0 : 0 ≤ p) (h1 : p < G.unit.len s) : 0 ≤ G.E * p ∧ G.E * p + G.E ≤ G.big.len s := by
  have e := O.E101
  have a := Int.mul_nonneg (show 0 ≤ G.E by omega) h0
  have b := Int.mul_le_mul_of_nonneg_left (show p + 1 ≤ G.unit.len s by omega) (show 0 ≤ G.E by omega)
  rw [Int.mul_add] at b; rw [len_big]; omega

theorem Ok.spot_inj (O : G.Ok) {p k p' k' : Int} (h : 0 ≤ k ∧ k < G.N) (h' : 0 ≤ k' ∧ k' < G.N)
    (a : -20 < (G.E * p + 40 + 20 * k) - (G.E * p' + 40 + 20 * k')) (b : (G.E * p + 40 + 20 * k) - (G.E * p' + 40 + 20 * k') < 20) :
    p = p' ∧ k = k' := by
  have e := O.E101
  have hE : G.E = 61 + 20 * G.N := rfl
  rcases mul_cases G.E p p' (by omega) with c | c | c
  · subst c; exact ⟨rfl, by omega⟩
  · omega
  · omega

theorem Ok.big (O : G.Ok) : G.big.Ok where
  hW := by
    have := O.E101; have := Int.mul_le_mul_of_nonneg_left O.hw (show 0 ≤ G.E by omega)
    show 100 ≤ G.E * G.w; omega
  hH := by
    have := O.E101; have := Int.mul_le_mul_of_nonneg_left O.hh (show 0 ≤ G.E by omega)
    show 100 ≤ G.E * G.h; omega
  rng := by
    rintro s u ⟨p, k, ⟨h1, h2, h3, h4⟩, rfl⟩
    have := O.edge_range h1 h2
    have hE : G.E = 61 + 20 * G.N := rfl
    omega
  sep := by
    rintro s u v ⟨p, k, ⟨_, _, h3, h4⟩, rfl⟩ ⟨p', k', ⟨_, _, h3', h4'⟩, rfl⟩ a b
    obtain ⟨rfl, rfl⟩ := O.spot_inj ⟨h3, h4⟩ ⟨h3', h4'⟩ a b; rfl

theorem Ok.bump_iff (O : G.Ok) {s p k} (h : G.Spot s p k) : G.big.bp s (G.E * p + 40 + 20 * k) ↔ G.bm s p k := by
  constructor
  · rintro ⟨p', k', h', b, e⟩
    obtain ⟨rfl, rfl⟩ := O.spot_inj (p := p) (p' := p') h.2.2 h'.2.2 (by omega) (by omega); exact b
  · intro b; exact ⟨p, k, h, b, rfl⟩

/-- The frames of the big rectangle at the corners of the unit edges are the scaled frames. -/
theorem loc_scale (s p) : (G.unit.loc s p).scale G.E = G.big.loc s (G.E * p) := by
  cases s <;> simp [Prof.loc, Iso.scale, unit, Grd.big, Int.mul_sub, Int.mul_neg] <;> omega

/-- A side seen in side coordinates `(c ± x, -1 - y)`. -/
def side (Q : Prof) (s : Side) (c : Int) (e : Bool) : Iso := (Q.loc s c).comp ⟨false, e, false, 0, -1⟩

theorem side_inj {Q : Prof} {s s' c c' e e'} (h : side Q s c e = side Q s' c' e') : s = s' ∧ c = c' ∧ e = e' := by
  cases s <;> cases s' <;> cases e <;> cases e' <;> simp [side, Prof.loc, Iso.comp, sgn] at h ⊢ <;> omega
end Grd

/-! ## Edges lie on edges -/

open Prof

namespace Grd
variable {G : Grd} {R : Bool → Iso → Prop}

theorem side_X (Q : Prof) (s c e x y) : (side Q s c e).X x y = (Q.loc s (c + sgn e x)).X 0 (-1 - y) := by
  cases s <;> cases e <;> simp [side, Prof.loc, Iso.X, Iso.comp, sgn] <;> omega
theorem side_Y (Q : Prof) (s c e x y) : (side Q s c e).Y x y = (Q.loc s (c + sgn e x)).Y 0 (-1 - y) := by
  cases s <;> cases e <;> simp [side, Prof.loc, Iso.Y, Iso.comp, sgn] <;> omega

/-- Opposite one spot, in coordinates of the whole side. -/
theorem spot_side {Q : Prof} (T : Q.Tl R) (O : Q.Ok) {g s u} (r : R true g) (hs : Q.sp s u) :
    ∃ g' s' c e, R true g' ∧ g'.comp (g.inv.comp (Q.loc s 0)) = side Q s' c e ∧ Q.sp s' (c + sgn e u) ∧
      ¬ (Q.bp s u ∧ Q.bp s' (c + sgn e u)) := by
  obtain ⟨g', s', u', r', h1, h2, h3⟩ := T.opposite O r hs
  refine ⟨g', s', u' - sgn (Q.rel s' u' (g'.comp (g.inv.comp (Q.loc s u)))).ex u,
    (Q.rel s' u' (g'.comp (g.inv.comp (Q.loc s u)))).ex, r', ?_, ?_, ?_⟩
  · have e : Q.loc s u = (Q.loc s 0).comp ⟨false, true, true, u, 0⟩ := by
      cases s <;> simp [Prof.loc, Iso.comp, sgn] <;> omega
    have k : (Q.loc s' u').comp (Q.rel s' u' (g'.comp (g.inv.comp (Q.loc s u)))) = g'.comp (g.inv.comp (Q.loc s u)) := by
      rw [Prof.rel, ← Iso.assoc, Iso.comp_inv, Iso.one_comp]
    generalize Q.rel s' u' (g'.comp (g.inv.comp (Q.loc s u))) = ρ at *
    obtain ⟨sw, ex, ey, tx, ty⟩ := ρ
    simp only [Iso.Std] at h3
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h3
    refine Iso.cancel_right (h := ⟨false, true, true, u, 0⟩) ?_
    rw [Iso.assoc, Iso.assoc, ← e, ← k]
    cases s' <;> cases ex <;> simp [side, Prof.loc, Iso.comp, sgn] <;> omega
  · rwa [show ∀ a b : Int, a - b + b = a by intros; omega]
  · rwa [show ∀ a b : Int, a - b + b = a by intros; omega]

/-- The copy opposite a spot contains the outside cells at distance 10 from it. -/
theorem side_cell {Q : Prof} (O : Q.Ok) {s c e u} (h : Q.sp s (c + sgn e u)) (d : Int) (hd : d = 10 ∨ d = -10) :
    Q.P ((side Q s c e).X (u + d) 0) ((side Q s c e).Y (u + d) 0) := by
  have : ∃ d', (d' = 10 ∨ d' = -10) ∧ (side Q s c e).X (u + d) 0 = (Q.loc s (c + sgn e u)).X d' (-1) ∧
      (side Q s c e).Y (u + d) 0 = (Q.loc s (c + sgn e u)).Y d' (-1) := by
    rw [side_X, side_Y]
    refine ⟨sgn e d, ?_, ?_⟩
    · cases e <;> simp [sgn] <;> omega
    · cases s <;> cases e <;> simp [Prof.loc, Iso.X, Iso.Y, sgn] <;> omega
  obtain ⟨d', h', e1, e2⟩ := this
  rw [e1, e2]
  by_cases b : Q.bp s (c + sgn e u)
  · exact (O.at_bump h b (by omega) (by omega)).2 (by unfold bmp; omega)
  · refine (O.at_dent h b (by omega) (by omega)).2 ?_
    rcases h' with rfl | rfl <;> decide

/-- One copy lies opposite all spots of a unit edge. -/
theorem all_spots (O : G.Ok) (T : G.big.Tl R) {g s p} (r : R true g) (h0 : 0 ≤ p) (h1 : p < G.unit.len s) :
    ∃ g' s' c e, R true g' ∧ g'.comp (g.inv.comp (G.big.loc s 0)) = side G.big s' c e ∧
      ∀ k : Int, 0 ≤ k → k < G.N → G.big.sp s' (c + sgn e (G.E * p + 40 + 20 * k)) ∧
        ¬ (G.big.bp s (G.E * p + 40 + 20 * k) ∧ G.big.bp s' (c + sgn e (G.E * p + 40 + 20 * k))) := by
  have sp : ∀ k : Int, 0 ≤ k → k < G.N → G.big.sp s (G.E * p + 40 + 20 * k) :=
    fun k k0 k1 => ⟨p, k, ⟨h0, h1, k0, k1⟩, rfl⟩
  have hN := O.hN
  obtain ⟨g', s', c, e, r', H, A⟩ := spot_side T O.big r (sp 0 (by omega) (by omega))
  refine ⟨g', s', c, e, r', H, ?_⟩
  have key : ∀ n : Nat, (n : Int) < G.N → G.big.sp s' (c + sgn e (G.E * p + 40 + 20 * (n : Int))) ∧
        ¬ (G.big.bp s (G.E * p + 40 + 20 * (n : Int)) ∧ G.big.bp s' (c + sgn e (G.E * p + 40 + 20 * (n : Int)))) := by
    intro n
    induction n with
    | zero => intro _; exact A
    | succ n ih =>
      intro hn
      have ih := ih (by omega)
      obtain ⟨g'', s'', c'', e'', r'', H', A'⟩ := spot_side T O.big r (sp ((n + 1 : Nat) : Int) (by omega) hn)
      have c1 := side_cell O.big ih.1 10 (Or.inl rfl)
      have c2 := side_cell O.big A'.1 (-10) (Or.inr rfl)
      rw [show G.E * p + 40 + 20 * ((n + 1 : Nat) : Int) + -10 = G.E * p + 40 + 20 * (n : Int) + 10 by omega] at c2
      rw [← H, Iso.comp_X g', Iso.comp_Y g'] at c1
      rw [← H', Iso.comp_X g'', Iso.comp_Y g''] at c2
      obtain ⟨-, rfl⟩ := T.uniq (κ := true) (κ' := true) r' c1 r'' c2
      obtain ⟨rfl, rfl, rfl⟩ := side_inj (H.symm.trans H')
      exact A'
  intro k k0 k1
  have := key k.toNat (by omega)
  rwa [show ((k.toNat : Nat) : Int) = k by omega] at this

/-- **Edges lie on edges.** -/
theorem edge (O : G.Ok) (T : G.big.Tl R) {g s p} (r : R true g) (h0 : 0 ≤ p) (h1 : p < G.unit.len s) :
    ∃ g' s' p' e, R true g' ∧ 0 ≤ p' ∧ p' < G.unit.len s' ∧
      g'.comp (g.inv.comp ((G.unit.loc s p).scale G.E)) = ((G.unit.loc s' p').comp (Iso.fl e)).scale G.E ∧
      ∀ k, 0 ≤ k → k < G.N → ¬ (G.bm s p k ∧ G.bm s' p' (if e then k else G.N - 1 - k)) := by
  obtain ⟨g', s', c, e, r', H, A⟩ := all_spots O T r h0 h1
  have hN := O.hN
  have hE : G.E = 61 + 20 * G.N := rfl
  have e101 := O.E101
  obtain ⟨⟨p', k0, S, eq⟩, -⟩ := A 0 (by omega) (by omega)
  have hS := S; obtain ⟨p0, p1, k1, k2⟩ := S
  have fr : (G.unit.loc s p).scale G.E = (G.big.loc s 0).comp ⟨false, true, true, G.E * p, 0⟩ := by
    rw [loc_scale]; cases s <;> simp [Prof.loc, Iso.comp, sgn] <;> omega
  cases e
  · have k0N : k0 = G.N - 1 := by
      refine Classical.byContradiction fun ne => ?_
      obtain ⟨⟨p'', k'', S', eq'⟩, -⟩ := A (k0 + 1) (by omega) (by omega)
      simp only [sgn] at eq eq'
      obtain ⟨_, _, _, _⟩ := S'
      rcases mul_cases G.E p' p'' (by omega) with c | c | c
      · subst c; simp at eq eq'; omega
      · simp at eq eq'; omega
      · simp at eq eq'; omega
    subst k0N
    simp only [sgn] at eq
    simp at eq
    refine ⟨g', s', p', false, r', p0, p1, ?_, ?_⟩
    · rw [fr, Iso.scale_comp, loc_scale, ← Iso.assoc, ← Iso.assoc, Iso.assoc g', H]
      cases s' <;> simp [side, Prof.loc, Iso.comp, sgn, Iso.fl, Iso.scale] <;> omega
    · intro k k0 k1 ⟨b1, b2⟩
      refine (A k k0 k1).2 ⟨(O.bump_iff ⟨h0, h1, k0, k1⟩).2 b1, ?_⟩
      have := (O.bump_iff (s := s') (p := p') (k := G.N - 1 - k) ⟨p0, p1, by omega, by omega⟩).2 (by simpa using b2)
      rwa [show c + sgn false (G.E * p + 40 + 20 * k) = G.E * p' + 40 + 20 * (G.N - 1 - k) by simp only [sgn]; simp; omega]
  · have k00 : k0 = 0 := by
      refine Classical.byContradiction fun ne => ?_
      obtain ⟨⟨p'', k'', S', eq'⟩, -⟩ := A (G.N - k0) (by omega) (by omega)
      simp only [sgn] at eq eq'
      obtain ⟨_, _, _, _⟩ := S'
      rcases mul_cases G.E p' p'' (by omega) with c | c | c
      · subst c; simp at eq eq'; omega
      · simp at eq eq'; omega
      · simp at eq eq'; omega
    subst k00
    simp only [sgn] at eq
    simp at eq
    refine ⟨g', s', p', true, r', p0, p1, ?_, ?_⟩
    · rw [fr, Iso.scale_comp, loc_scale, ← Iso.assoc, ← Iso.assoc, Iso.assoc g', H]
      cases s' <;> simp [side, Prof.loc, Iso.comp, sgn, Iso.fl, Iso.scale] <;> omega
    · intro k k0 k1 ⟨b1, b2⟩
      refine (A k k0 k1).2 ⟨(O.bump_iff ⟨h0, h1, k0, k1⟩).2 b1, ?_⟩
      have := (O.bump_iff (s := s') (p := p') (k := k) ⟨p0, p1, by omega, by omega⟩).2 (by simpa using b2)
      rwa [show c + sgn true (G.E * p + 40 + 20 * k) = G.E * p' + 40 + 20 * k by simp only [sgn]; simp; omega]
end Grd

/-! ## From the two tiles to unit rectangles -/

open Prof

namespace Grd
variable {G : Grd} {R : Bool → Iso → Prop}

/-- A tiling by unit rectangles, placed by isometries, in which no two bumps meet. -/
structure UT (G : Grd) (S : Iso → Prop) : Prop where
  cov : ∀ a b, ∃ c, S c ∧ G.unit.body (c.X a b) (c.Y a b)
  uniq : ∀ {a b c c'}, S c → G.unit.body (c.X a b) (c.Y a b) → S c' → G.unit.body (c'.X a b) (c'.Y a b) → c = c'
  ok : ∀ {c c' s p s' p' e}, S c → S c' → 0 ≤ p → p < G.unit.len s → 0 ≤ p' → p' < G.unit.len s' →
    c'.comp (c.inv.comp (G.unit.loc s p)) = (G.unit.loc s' p').comp (Iso.fl e) →
    ∀ k, 0 ≤ k → k < G.N → ¬ (G.bm s p k ∧ G.bm s' p' (if e then k else G.N - 1 - k))

/-! ### Fillers alone do not tile -/

theorem some_copy {Q : Prof} (T : Q.Tl R) : ∃ g, R true g := by
  refine Classical.byContradiction fun no => ?_
  have cov : ∀ x y, ∃ g, R false g ∧ full (g.X x y) (g.Y x y) := by
    intro x y
    obtain ⟨κ, g, r, h⟩ := T.cov x y
    cases κ
    · exact ⟨g, r, h⟩
    · exact (no ⟨g, r⟩).elim
  have un : ∀ {x y g g'}, R false g → full (g.X x y) (g.Y x y) → R false g' → full (g'.X x y) (g'.Y x y) → g = g' :=
    fun r h r' h' => (T.uniq (κ := false) (κ' := false) r h r' h').2
  obtain ⟨g0, r0, -⟩ := cov 0 0
  have covf : ∀ x y, ∃ g, R false g ∧ full ((g.comp g0.inv).X x y) ((g.comp g0.inv).Y x y) := by
    intro x y; obtain ⟨g, r, h⟩ := cov (g0.inv.X x y) (g0.inv.Y x y)
    exact ⟨g, r, by rwa [Iso.comp_X, Iso.comp_Y]⟩
  have unf : ∀ {x y g g'}, R false g → full ((g.comp g0.inv).X x y) ((g.comp g0.inv).Y x y) → R false g' →
      full ((g'.comp g0.inv).X x y) ((g'.comp g0.inv).Y x y) → g = g' := by
    intro x y g g' r h r' h'; rw [Iso.comp_X, Iso.comp_Y] at h h'; exact un r h r' h'
  have at0 : ∀ x y, full x y → full ((g0.comp g0.inv).X x y) ((g0.comp g0.inv).Y x y) := by
    intro x y h; rwa [Iso.comp_inv, Iso.one_X, Iso.one_Y]
  have pk : ∀ {g x y}, R false g → full ((g.comp g0.inv).X x y) ((g.comp g0.inv).Y x y) → ¬ full x y →
      Out full (g.comp g0.inv) pocket := by
    intro g x y r h n d hd h'
    have e := unf r h' r0 (at0 d.1 d.2 ((by decide : ∀ d ∈ pocket, full d.1 d.2) d hd))
    subst e
    rw [Iso.comp_inv, Iso.one_X, Iso.one_Y] at h; exact n h
  have sm : ∀ {k : Iso} {p q}, full (k.X p q) (k.Y p q) → (-3 ≤ p ∧ p ≤ 3) → (-3 ≤ q ∧ q ≤ 3) → k.Small :=
    fun h a b => full_small _ h a b
  have mv : ∀ {g g' x y l}, R false g → R false g' → Cov full (g.comp g0.inv) l →
      Out full (g.comp g0.inv) [(x, y)] → full ((g'.comp g0.inv).X x y) ((g'.comp g0.inv).Y x y) →
      Out full (g'.comp g0.inv) l := by
    intro g g' x y l r r' c o h d hd h'
    have e := unf r (c d hd) r' h'; subst e
    exact o (x, y) (by simp) h
  obtain ⟨g1, r1, h1⟩ := covf (-1) 1
  have L1 := lone1 _ (sm h1 (by omega) (by omega)) (cov1 h1) (pk r1 h1 (by decide))
  obtain ⟨g2, r2, h2⟩ := covf (-1) 0
  have L2 := lone2 _ (sm h2 (by omega) (by omega)) (cov1 h2) (pk r2 h2 (by decide))
    (mv r1 r2 L1.1 (fun d hd => L1.2 d (by simp at hd ⊢; exact Or.inl hd)) h2)
  obtain ⟨g3, r3, h3⟩ := covf (-1) (-1)
  exact lone3 _ (sm h3 (by omega) (by omega)) (cov1 h3) (pk r3 h3 (by decide)) (mv r2 r3 L2.1 L2.2 h3)

/-! ### Small facts about the grid -/

theorem mul_lt_iff {E X w r : Int} (hE : 0 < E) (h0 : 0 ≤ r) (h1 : r < E) :
    (0 ≤ E * X + r ↔ 0 ≤ X) ∧ (E * X + r < E * w ↔ X < w) := by
  have a := mul_cases E X 0 (by omega); have b := mul_cases E X w (by omega)
  rw [Int.mul_zero] at a
  have m : ∀ {u v : Int}, u ≤ v → E * u ≤ E * v := fun h => Int.mul_le_mul_of_nonneg_left h (by omega)
  constructor
  · constructor
    · intro h; refine Classical.byContradiction fun n => ?_
      have := m (show X + 1 ≤ 0 by omega); rw [Int.mul_add] at this; omega
    · intro h; have := m h; omega
  · constructor
    · intro h; refine Classical.byContradiction fun n => ?_
      have := m (show w ≤ X by omega); omega
    · intro h; have := m (show X + 1 ≤ w by omega); rw [Int.mul_add] at this; omega

/-- A cell lies in the big rectangle when its grid square lies in the unit rectangle. -/
theorem body_scale (O : G.Ok) (c : Iso) {a b i j : Int} (i0 : 0 ≤ i) (i1 : i < G.E) (j0 : 0 ≤ j) (j1 : j < G.E) :
    G.big.body ((c.scale G.E).X (G.E * a + i) (G.E * b + j)) ((c.scale G.E).Y (G.E * a + i) (G.E * b + j)) ↔
      G.unit.body (c.X a b) (c.Y a b) := by
  have e := O.E101
  rw [Iso.scale_X, Iso.scale_Y]
  have b1 : ∀ r : Bool, 0 ≤ (if r then (if c.sw then j else i) else G.E - 1 - (if c.sw then j else i)) ∧
      (if r then (if c.sw then j else i) else G.E - 1 - (if c.sw then j else i)) < G.E := by
    intro r; cases r <;> cases c.sw <;> simp <;> omega
  have b2 : ∀ r : Bool, 0 ≤ (if r then (if c.sw then i else j) else G.E - 1 - (if c.sw then i else j)) ∧
      (if r then (if c.sw then i else j) else G.E - 1 - (if c.sw then i else j)) < G.E := by
    intro r; cases r <;> cases c.sw <;> simp <;> omega
  have A := mul_lt_iff (X := c.X a b) (w := G.w) (by omega) (b1 c.ex).1 (b1 c.ex).2
  have B := mul_lt_iff (X := c.Y a b) (w := G.h) (by omega) (b2 c.ey).1 (b2 c.ey).2
  show (_ ∧ _ < G.E * G.w ∧ _ ∧ _ < G.E * G.h) ↔ _
  rw [A.1, A.2, B.1, B.2]; exact Iff.rfl

/-- Cells of the big rectangle at least 3 from its sides belong to the polyomino. -/
theorem deep {Q : Prof} {x y : Int} (h : 3 ≤ x ∧ x < Q.W - 3 ∧ 3 ≤ y ∧ y < Q.H - 3) : Q.P x y := by
  refine Or.inl ⟨by unfold Prof.body; omega, ?_⟩
  rintro ⟨s, u, -, -, k⟩
  have := hf_bd k
  cases s <;> simp only [Prof.V] at this <;> omega

/-- A cell at least 3 from the sides of its grid square belongs to the copy that has this square. -/
theorem deep_scale (O : G.Ok) (c : Iso) {a b i j : Int} (h : 3 ≤ i ∧ i < G.E - 3 ∧ 3 ≤ j ∧ j < G.E - 3)
    (hb : G.unit.body (c.X a b) (c.Y a b)) :
    G.big.P ((c.scale G.E).X (G.E * a + i) (G.E * b + j)) ((c.scale G.E).Y (G.E * a + i) (G.E * b + j)) := by
  have e := O.E101
  obtain ⟨h1, h2, h3, h4⟩ := hb
  have m : ∀ {u v : Int}, u ≤ v → G.E * u ≤ G.E * v := fun h => Int.mul_le_mul_of_nonneg_left h (by omega)
  have a1 := m h1; have a2 := m (show _ + 1 ≤ G.w from h2); have a3 := m h3; have a4 := m (show _ + 1 ≤ G.h from h4)
  rw [Int.mul_add] at a2 a4
  apply deep
  rw [Iso.scale_X, Iso.scale_Y]
  show _ ∧ _ < G.E * G.w - 3 ∧ _ ∧ _ < G.E * G.h - 3
  cases c.ex <;> cases c.ey <;> cases c.sw <;> simp <;> omega

/-- A neighbour of a cell of the unit rectangle is in it or across a unit edge. -/
theorem across {Q : Prof} {x y x' y' : Int} (h : Q.body x y)
    (n : (x' = x ∧ (y' = y + 1 ∨ y' = y - 1)) ∨ (y' = y ∧ (x' = x + 1 ∨ x' = x - 1))) :
    Q.body x' y' ∨ ∃ s p, 0 ≤ p ∧ p < Q.len s ∧ (Q.loc s p).X 0 (-1) = x ∧ (Q.loc s p).Y 0 (-1) = y ∧
      (Q.loc s p).X 0 0 = x' ∧ (Q.loc s p).Y 0 0 = y' := by
  by_cases c : Q.body x' y'
  · exact Or.inl c
  · right
    unfold Prof.body at h c
    have : (x' = x ∧ y' = y + 1 ∧ y' = Q.H) ∨ (x' = x ∧ y' = y - 1 ∧ y' = -1) ∨ (y' = y ∧ x' = x + 1 ∧ x' = Q.W) ∨
      (y' = y ∧ x' = x - 1 ∧ x' = -1) := by omega
    rcases this with h' | h' | h' | h'
    · exact ⟨.t, x, by simp [Prof.len, Prof.loc, Iso.X, Iso.Y, sgn]; omega⟩
    · exact ⟨.b, Q.W - 1 - x, by simp [Prof.len, Prof.loc, Iso.X, Iso.Y, sgn]; omega⟩
    · exact ⟨.r, Q.H - 1 - y, by simp [Prof.len, Prof.loc, Iso.X, Iso.Y, sgn]; omega⟩
    · exact ⟨.l, y, by simp [Prof.len, Prof.loc, Iso.X, Iso.Y, sgn]; omega⟩

theorem inside {Q : Prof} {s p} (h0 : 0 ≤ p) (h1 : p < Q.len s) (hW : 1 ≤ Q.W) (hH : 1 ≤ Q.H) :
    Q.body ((Q.loc s p).X 0 (-1)) ((Q.loc s p).Y 0 (-1)) := by
  cases s <;> simp only [Prof.len] at h1 <;> simp [Prof.body, Prof.loc, Iso.X, Iso.Y, sgn] <;> omega

theorem Iso.nb (g : Iso) {a b a' b' : Int}
    (n : (a' = a ∧ (b' = b + 1 ∨ b' = b - 1)) ∨ (b' = b ∧ (a' = a + 1 ∨ a' = a - 1))) :
    (g.X a' b' = g.X a b ∧ (g.Y a' b' = g.Y a b + 1 ∨ g.Y a' b' = g.Y a b - 1)) ∨
    (g.Y a' b' = g.Y a b ∧ (g.X a' b' = g.X a b + 1 ∨ g.X a' b' = g.X a b - 1)) := by
  obtain ⟨u, v, w, x, y⟩ := g
  cases u <;> cases v <;> cases w <;> simp [Iso.X, Iso.Y, sgn] <;> omega

theorem grid_ind {S : Int → Int → Prop} (h0 : S 0 0)
    (st : ∀ a b a' b', S a b → ((a' = a ∧ (b' = b + 1 ∨ b' = b - 1)) ∨ (b' = b ∧ (a' = a + 1 ∨ a' = a - 1))) → S a' b') :
    ∀ a b, S a b := by
  have : ∀ n : Nat, ∀ a b : Int, a.natAbs + b.natAbs = n → S a b := by
    intro n
    induction n with
    | zero => intro a b h; obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
              exact h0
    | succ n ih =>
      intro a b h
      rcases Int.lt_trichotomy a 0 with c | c | c
      · exact st (a + 1) b a b (ih _ _ (by omega)) (by omega)
      · rcases Int.lt_trichotomy b 0 with d | d | d
        · exact st a (b + 1) a b (ih _ _ (by omega)) (by omega)
        · omega
        · exact st a (b - 1) a b (ih _ _ (by omega)) (by omega)
      · exact st (a - 1) b a b (ih _ _ (by omega)) (by omega)
  exact fun a b => this _ a b rfl

/-! ### From copies of the polyomino to unit rectangles -/

/-- Change of coordinates of the plane. -/
theorem rebase {Q : Prof} (T : Q.Tl R) (g0 : Iso) : Q.Tl fun κ h => R κ (h.comp g0) where
  cov x y := by
    obtain ⟨κ, g, r, h⟩ := T.cov (g0.inv.X x y) (g0.inv.Y x y)
    refine ⟨κ, g.comp g0.inv, ?_, by rwa [Iso.comp_X, Iso.comp_Y]⟩
    rwa [Iso.assoc, Iso.inv_comp, Iso.comp_one]
  uniq := by
    intro x y κ g κ' g' r h r' h'
    have e := g0.inv_right x y
    have := T.uniq (x := g0.inv.X x y) (y := g0.inv.Y x y) r (by rwa [Iso.comp_X, Iso.comp_Y, e.1, e.2]) r'
      (by rwa [Iso.comp_X, Iso.comp_Y, e.1, e.2])
    exact ⟨this.1, Iso.cancel_right this.2⟩

theorem to_unit (O : G.Ok) (T : G.big.Tl R) (one : R true Iso.one) : G.UT fun c => R true (c.scale G.E) := by
  have e101 := O.E101
  have uni : ∀ {a b c c'}, R true (Iso.scale G.E c) → G.unit.body (c.X a b) (c.Y a b) →
      R true (Iso.scale G.E c') → G.unit.body (c'.X a b) (c'.Y a b) → c = c' := by
    intro a b c c' r h r' h'
    refine Iso.scale_inj (show 0 < G.E by omega) (T.uniq (κ := true) (κ' := true) r
      (deep_scale O c (i := 10) (j := 10) (by omega) h) r' (deep_scale O c' (by omega) h')).2
  have con : ∀ {c s p}, R true (Iso.scale G.E c) → 0 ≤ p → p < G.unit.len s →
      ∃ c' s' p' e, R true (Iso.scale G.E c') ∧ 0 ≤ p' ∧ p' < G.unit.len s' ∧
        c'.comp (c.inv.comp (G.unit.loc s p)) = (G.unit.loc s' p').comp (Iso.fl e) ∧
        ∀ k, 0 ≤ k → k < G.N → ¬ (G.bm s p k ∧ G.bm s' p' (if e then k else G.N - 1 - k)) := by
    intro c s p r h0 h1
    obtain ⟨g', s', p', e, r', p0, p1, H, A⟩ := edge O T r h0 h1
    have inv : (c.scale G.E).inv = c.inv.scale G.E := by
      refine Iso.cancel_left (h := c.scale G.E) ?_
      rw [Iso.comp_inv, ← Iso.scale_comp, Iso.comp_inv, Iso.scale_one]
    rw [inv, ← Iso.scale_comp] at H
    have : g' = ((G.unit.loc s' p').comp ((Iso.fl e).comp (c.inv.comp (G.unit.loc s p)).inv)).scale G.E := by
      refine Iso.cancel_right (h := (c.inv.comp (G.unit.loc s p)).scale G.E) ?_
      rw [H, ← Iso.scale_comp, Iso.assoc, Iso.assoc, Iso.inv_comp, Iso.comp_one]
    refine ⟨(G.unit.loc s' p').comp ((Iso.fl e).comp (c.inv.comp (G.unit.loc s p)).inv), s', p', e, this ▸ r',
      p0, p1, ?_, A⟩
    rw [Iso.assoc, Iso.assoc, Iso.inv_comp, Iso.comp_one]
  -- the outside cell of an edge
  have out : ∀ {c c' : Iso} {s p s' p' e}, 0 ≤ p' → p' < G.unit.len s' →
      c'.comp (c.inv.comp (G.unit.loc s p)) = (G.unit.loc s' p').comp (Iso.fl e) →
      G.unit.body (c'.X ((c.inv.comp (G.unit.loc s p)).X 0 0) ((c.inv.comp (G.unit.loc s p)).Y 0 0))
        (c'.Y ((c.inv.comp (G.unit.loc s p)).X 0 0) ((c.inv.comp (G.unit.loc s p)).Y 0 0)) := by
    intro c c' s p s' p' e p0 p1 H
    rw [← Iso.comp_X, ← Iso.comp_Y, H, Iso.comp_X, Iso.comp_Y]
    have : (Iso.fl e).X 0 0 = 0 ∧ (Iso.fl e).Y 0 0 = -1 := by cases e <;> decide
    rw [this.1, this.2]; exact inside p0 p1 O.hw O.hh
  refine ⟨?_, uni, ?_⟩
  · refine grid_ind ⟨Iso.one, by rwa [Iso.scale_one], ?_⟩ ?_
    · rw [Iso.one_X, Iso.one_Y]; exact ⟨by omega, O.hw, by omega, O.hh⟩
    · rintro a b a' b' ⟨c, r, h⟩ n
      rcases across h (Iso.nb c n) with h' | ⟨s, p, p0, p1, e1, e2, e3, e4⟩
      · exact ⟨c, r, h'⟩
      · obtain ⟨c', s', p', e, r', p0', p1', H, -⟩ := con r p0 p1
        refine ⟨c', r', ?_⟩
        have := out p0' p1' H
        rwa [Iso.comp_X, Iso.comp_Y, e3, e4, (c.inv_left a' b').1, (c.inv_left a' b').2] at this
  · intro c c' s p s' p' e r r' p0 p1 p0' p1' H k k0 k1
    obtain ⟨c'', s'', p'', e'', r'', q0, q1, H', A⟩ := con r p0 p1
    obtain rfl := uni r' (out p0' p1' H) r'' (out q0 q1 H')
    have := H.symm.trans H'
    have : s' = s'' ∧ p' = p'' ∧ e = e'' := side_inj this
    obtain ⟨rfl, rfl, rfl⟩ := this
    exact A k k0 k1

theorem tl_ut (O : G.Ok) (T : G.big.Tl R) : ∃ S, G.UT S := by
  obtain ⟨g0, r0⟩ := some_copy T
  exact ⟨_, to_unit O (rebase T g0) (by rwa [Iso.one_comp])⟩

end Grd

/-! ## From unit rectangles to the two tiles -/

open Prof

/-- A set of cells. -/
abbrev Cells := Int → Int → Prop

/-- `t` is the image of `K` under an isometry of the grid (translations, quarter turns, reflections). -/
def Copy (K t : Cells) : Prop := ∃ g : Iso, ∀ x y, t x y ↔ ∃ p q, K p q ∧ g.X p q = x ∧ g.Y p q = y

/-- Copies of `K` and `L` tile the plane: a family of copies covers every cell exactly once. -/
def TilePlane (K L : Cells) : Prop :=
  ∃ F : Cells → Prop, (∀ t, F t → Copy K t ∨ Copy L t) ∧ ∀ x y, ∃ t, (F t ∧ t x y) ∧ ∀ t', F t' → t' x y → t' = t

theorem copy_iff {K t : Cells} : Copy K t ↔ ∃ g : Iso, ∀ x y, t x y ↔ K (g.X x y) (g.Y x y) := by
  constructor
  · rintro ⟨g, h⟩
    refine ⟨g.inv, fun x y => (h x y).trans ⟨?_, fun k => ⟨_, _, k, g.inv_right x y⟩⟩⟩
    rintro ⟨p, q, k, rfl, rfl⟩
    rwa [(g.inv_left p q).1, (g.inv_left p q).2]
  · rintro ⟨g, h⟩
    refine ⟨g.inv, fun x y => (h x y).trans ⟨fun k => ⟨_, _, k, g.inv_left x y⟩, ?_⟩⟩
    rintro ⟨p, q, k, rfl, rfl⟩
    rwa [(g.inv_right p q).1, (g.inv_right p q).2]

namespace Grd
variable {G : Grd}

theorem to_tl {Q : Prof} (h : TilePlane Q.P full) : ∃ R, Q.Tl R := by
  obtain ⟨F, hF, cov⟩ := h
  have pick : ∀ t : {t // F t}, ∃ c : Bool × Iso, ∀ x y, t.1 x y ↔ Q.K c.1 (c.2.X x y) (c.2.Y x y) := by
    rintro ⟨t, h⟩
    rcases hF t h with h | h
    · obtain ⟨g, h⟩ := copy_iff.1 h; exact ⟨(true, g), h⟩
    · obtain ⟨g, h⟩ := copy_iff.1 h; exact ⟨(false, g), h⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice pick
  refine ⟨fun κ g => ∃ t, f t = (κ, g), ?_, ?_⟩
  · intro x y
    obtain ⟨t, ⟨h, c⟩, -⟩ := cov x y
    exact ⟨_, _, ⟨⟨t, h⟩, rfl⟩, (hf ⟨t, h⟩ x y).1 c⟩
  · rintro x y κ g κ' g' ⟨t, e⟩ h ⟨t', e'⟩ h'
    obtain ⟨t0, -, u⟩ := cov x y
    have a := u t.1 t.2 ((hf t x y).2 (by rwa [e]))
    have a' := u t'.1 t'.2 ((hf t' x y).2 (by rwa [e']))
    have : t = t' := Subtype.ext (a.trans a'.symm)
    subst this
    rw [e] at e'; exact ⟨congrArg Prod.fst e', congrArg Prod.snd e'⟩

variable {S : Iso → Prop}

/-- The spot `k'` of the edge `p'` of `c'` lies on the spot `k` of the edge `p` of `c`. -/
def Con (G : Grd) (S : Iso → Prop) (c : Iso) (s : Side) (p k : Int) (c' : Iso) (s' : Side) (p' k' : Int) : Prop :=
  S c ∧ S c' ∧ G.Spot s p k ∧ G.Spot s' p' k' ∧ ∃ e, k' = (if e then k else G.N - 1 - k) ∧
    c'.comp (c.inv.comp (G.unit.loc s p)) = (G.unit.loc s' p').comp (Iso.fl e)

/-- The spot in side coordinates, from the plane. -/
def fr (G : Grd) (c : Iso) (s : Side) (p k : Int) : Iso := G.big.rel s (G.E * p + 40 + 20 * k) (c.scale G.E)

theorem fl_fl (e : Bool) : (Iso.fl e).comp (Iso.fl e) = Iso.one := by cases e <;> rfl

theorem Con.symm {c s p k c' s' p' k'} (C : G.Con S c s p k c' s' p' k') : G.Con S c' s' p' k' c s p k := by
  obtain ⟨h, h', a, a', e, ek, H⟩ := C
  refine ⟨h', h, a', a, e, by cases e <;> simp at ek ⊢ <;> omega, ?_⟩
  have h1 : G.unit.loc s' p' = c'.comp ((c.inv.comp (G.unit.loc s p)).comp (Iso.fl e)) := by
    rw [← Iso.assoc, H, Iso.assoc, fl_fl, Iso.comp_one]
  rw [h1, ← Iso.assoc c'.inv, Iso.inv_comp, Iso.one_comp, Iso.assoc, ← Iso.assoc c, Iso.comp_inv, Iso.one_comp]

/-- The two spots have the same centre, seen from opposite sides. -/
theorem Con.fr {c s p k c' s' p' k'} (C : G.Con S c s p k c' s' p' k') :
    ∃ e, G.fr c' s' p' k' = (⟨false, e, false, 0, -1⟩ : Iso).comp (G.fr c s p k) := by
  obtain ⟨h, h', a, a', e, ek, H⟩ := C
  refine ⟨e, ?_⟩
  have H' := congrArg (Iso.scale G.E) H
  have inv : (c.scale G.E).inv = c.inv.scale G.E := by
    refine Iso.cancel_left (h := c.scale G.E) ?_
    rw [Iso.comp_inv, ← Iso.scale_comp, Iso.comp_inv, Iso.scale_one]
  rw [Iso.scale_comp, Iso.scale_comp, Iso.scale_comp, loc_scale, loc_scale, ← inv] at H'
  have hE : G.E = 61 + 20 * G.N := rfl
  have m : ∀ (s : Side) (u r : Int), G.big.loc s (u + 40 + 20 * r) = (G.big.loc s u).comp ⟨false, true, true, 40 + 20 * r, 0⟩ := by
    intro s u r; cases s <;> simp [Prof.loc, Iso.comp, sgn] <;> omega
  unfold Grd.fr Prof.rel
  -- compare after composing with the frame of the first spot
  refine Iso.cancel_left (h := G.big.loc s' (G.E * p' + 40 + 20 * k')) ?_
  rw [← Iso.assoc, Iso.comp_inv, Iso.one_comp]
  refine Iso.cancel_right (h := (c.scale G.E).inv.comp (G.big.loc s (G.E * p + 40 + 20 * k))) ?_
  rw [Iso.assoc, Iso.assoc, Iso.assoc, ← Iso.assoc (c.scale G.E), Iso.comp_inv, Iso.one_comp, Iso.inv_comp, Iso.comp_one]
  rw [m s, ← Iso.assoc, ← Iso.assoc, Iso.assoc (c'.scale G.E), H', Iso.assoc, m s', Iso.assoc]
  congr 1
  subst ek
  cases e <;> simp [Iso.scale, Iso.fl, Iso.comp, sgn] <;> omega

theorem swap2 (g : Iso) (h0 : g.X 0 0 = 0 ∧ g.Y 0 0 = -1) (h1 : g.X 0 (-1) = 0 ∧ g.Y 0 (-1) = 0) : g = Iso.fl g.ex := by
  obtain ⟨a, b, c, x, y⟩ := g
  cases a <;> cases b <;> cases c <;> simp [Iso.X, Iso.Y, sgn, Iso.fl] at h0 h1 ⊢ <;> omega

/-- The two cells at an edge. -/
theorem outside {Q : Prof} {s p} (h : Q.body ((Q.loc s p).X 0 0) ((Q.loc s p).Y 0 0)) : False := by
  cases s <;> simp [Prof.body, Prof.loc, Iso.X, Iso.Y, sgn] at h <;> omega

theorem UT.con (U : G.UT S) (O : G.Ok) {c s p k} (h : S c) (a : G.Spot s p k) : ∃ c' s' p' k', G.Con S c s p k c' s' p' k' := by
  have hi : G.unit.body ((G.unit.loc s p).X 0 (-1)) ((G.unit.loc s p).Y 0 (-1)) := inside a.1 a.2.1 O.hw O.hh
  obtain ⟨c', h', b⟩ := U.cov ((c.inv.comp (G.unit.loc s p)).X 0 0) ((c.inv.comp (G.unit.loc s p)).Y 0 0)
  have co : ∀ x y, c.X ((c.inv.comp (G.unit.loc s p)).X x y) ((c.inv.comp (G.unit.loc s p)).Y x y) = (G.unit.loc s p).X x y ∧
      c.Y ((c.inv.comp (G.unit.loc s p)).X x y) ((c.inv.comp (G.unit.loc s p)).Y x y) = (G.unit.loc s p).Y x y := by
    intro x y; rw [Iso.comp_X, Iso.comp_Y]; exact c.inv_right _ _
  generalize hf : c.inv.comp (G.unit.loc s p) = f at *
  have nb := Iso.nb c' (Iso.nb f (a := 0) (b := 0) (a' := 0) (b' := -1) (by omega))
  rcases across b nb with h2 | ⟨s', p', p0, p1, e1, e2, e3, e4⟩
  · exfalso
    have := U.uniq h' h2 h (by rw [(co 0 (-1)).1, (co 0 (-1)).2]; exact hi)
    subst this
    rw [(co 0 0).1, (co 0 0).2] at b; exact outside b
  · rw [← Iso.comp_X c' f] at e1 e3; rw [← Iso.comp_Y c' f] at e2 e4
    obtain ⟨e, key⟩ : ∃ e, (G.unit.loc s' p').inv.comp (c'.comp f) = Iso.fl e := by
      refine ⟨_, swap2 _ ?_ ?_⟩
      · rw [Iso.comp_X (G.unit.loc s' p').inv, Iso.comp_Y (G.unit.loc s' p').inv, ← e1, ← e2]; exact Iso.inv_left _ _ _
      · rw [Iso.comp_X (G.unit.loc s' p').inv, Iso.comp_Y (G.unit.loc s' p').inv, ← e3, ← e4]; exact Iso.inv_left _ _ _
    have H : c'.comp f = (G.unit.loc s' p').comp (Iso.fl e) := by
      rw [← key, ← Iso.assoc, Iso.comp_inv, Iso.one_comp]
    obtain ⟨_, _, k0, k1⟩ := a
    refine ⟨c', s', p', _, h, h', ⟨by assumption, by assumption, k0, k1⟩, ⟨p0, p1, ?_, ?_⟩, e, rfl, ?_⟩
    · cases e <;> simp <;> omega
    · cases e <;> simp <;> omega
    · rw [hf]; exact H


theorem Con.eq {c s p k c1 s1 p1 k1 c2 s2 p2 k2} (U : G.UT S) (O : G.Ok) (A : G.Con S c s p k c1 s1 p1 k1)
    (B : G.Con S c s p k c2 s2 p2 k2) : c1 = c2 ∧ s1 = s2 ∧ p1 = p2 ∧ k1 = k2 := by
  obtain ⟨-, h1, -, a1, e1, ek1, H1⟩ := A
  obtain ⟨-, h2, -, a2, e2, ek2, H2⟩ := B
  have f0 : ∀ e, (Iso.fl e).X 0 0 = 0 ∧ (Iso.fl e).Y 0 0 = -1 := by intro e; cases e <;> decide
  have b1 := inside (Q := G.unit) a1.1 a1.2.1 O.hw O.hh
  have b2 := inside (Q := G.unit) a2.1 a2.2.1 O.hw O.hh
  rw [← (f0 e1).1, ← (f0 e1).2, ← Iso.comp_X, ← Iso.comp_Y, ← H1, Iso.comp_X c1, Iso.comp_Y c1] at b1
  rw [← (f0 e2).1, ← (f0 e2).2, ← Iso.comp_X, ← Iso.comp_Y, ← H2, Iso.comp_X c2, Iso.comp_Y c2] at b2
  obtain rfl := U.uniq h1 b1 h2 b2
  obtain ⟨rfl, rfl, rfl⟩ : s1 = s2 ∧ p1 = p2 ∧ e1 = e2 := side_inj (H1.symm.trans H2)
  exact ⟨rfl, rfl, rfl, ek1.trans ek2.symm⟩

theorem Con.ok {c s p k c' s' p' k'} (U : G.UT S) (C : G.Con S c s p k c' s' p' k') : ¬ (G.bm s p k ∧ G.bm s' p' k') := by
  obtain ⟨h, h', a, a', e, rfl, H⟩ := C
  exact U.ok h h' a.1 a.2.1 a'.1 a'.2.1 H k a.2.2.1 a.2.2.2

/-- The tile `t` fills the hole of the copy `c` at a spot. -/
def Fill (G : Grd) (S : Iso → Prop) (c : Iso) (s : Side) (p k : Int) (t : Cells) : Prop :=
  ∃ c' s' p' k', G.Con S c s p k c' s' p' k' ∧
    ((G.bm s' p' k' ∧ ∀ x y, t x y ↔ G.big.P ((c'.scale G.E).X x y) ((c'.scale G.E).Y x y)) ∨
     (¬ G.bm s' p' k' ∧ ∀ x y, t x y ↔ full ((G.fr c s p k).X x y) ((G.fr c s p k).Y x y)))

/-- The tiles: the scaled rectangles with bumps and dents, and fillers in the double holes. -/
def Fam (G : Grd) (S : Iso → Prop) (t : Cells) : Prop :=
  (∃ c, S c ∧ ∀ x y, t x y ↔ G.big.P ((c.scale G.E).X x y) ((c.scale G.E).Y x y)) ∨
  (∃ c s p k, S c ∧ G.Spot s p k ∧ ¬ G.bm s p k ∧ G.Fill S c s p k t ∧
    ∀ x y, t x y ↔ full ((G.fr c s p k).X x y) ((G.fr c s p k).Y x y))

/-- The hole of the copy `c` at a spot contains a cell of the plane. -/
def In (G : Grd) (c : Iso) (s : Side) (p k x y : Int) : Prop :=
  G.Spot s p k ∧ ¬ G.bm s p k ∧ hf ((G.fr c s p k).X x y) (-1 - (G.fr c s p k).Y x y)

theorem hole_iff (O : G.Ok) (c : Iso) (x y : Int) :
    G.big.hole ((c.scale G.E).X x y) ((c.scale G.E).Y x y) ↔ ∃ s p k, G.In c s p k x y := by
  constructor
  · rintro ⟨s, u, ⟨p, k, a, rfl⟩, n, h⟩
    refine ⟨s, p, k, a, fun b => n ((O.bump_iff a).2 b), ?_⟩
    unfold Grd.fr; rwa [rel_U, rel_V]
  · rintro ⟨s, p, k, a, n, h⟩
    refine ⟨s, _, ⟨p, k, a, rfl⟩, fun b => n ((O.bump_iff a).1 b), ?_⟩
    unfold Grd.fr at h; rwa [rel_U, rel_V] at h

theorem In.eq (O : G.Ok) {c s p k s' p' k' x y} (h : G.In c s p k x y) (h' : G.In c s' p' k' x y) : s = s' ∧ p = p' ∧ k = k' := by
  obtain ⟨a, -, h⟩ := h; obtain ⟨a', -, h'⟩ := h'
  have b := hf_bd h; have b' := hf_bd h'
  unfold Grd.fr at b b'; rw [rel_U, rel_V] at b b'
  obtain ⟨rfl, e⟩ := O.big.same (x := (c.scale G.E).X x y) (y := (c.scale G.E).Y x y) ⟨p, k, a, rfl⟩ ⟨p', k', a', rfl⟩ (by omega) (by omega)
  obtain ⟨rfl, rfl⟩ := O.spot_inj (p := p) (p' := p') a.2.2 a'.2.2 (by omega) (by omega)
  exact ⟨rfl, rfl, rfl⟩

/-- A cell in a hole lies in the big rectangle of the copy. -/
theorem In.body (O : G.Ok) {c s p k x y} (h : G.In c s p k x y) : G.big.body ((c.scale G.E).X x y) ((c.scale G.E).Y x y) := by
  obtain ⟨a, -, h⟩ := h
  have b := hf_bd h
  unfold Grd.fr at b; rw [rel_U, rel_V] at b
  have r := O.big.rng (s := s) ⟨p, k, a, rfl⟩
  have := O.big.hW; have := O.big.hH
  unfold Prof.body
  cases s <;> simp only [U, V, Prof.len] at b r <;> omega

theorem flip_fr {c s p k c' s' p' k'} (C : G.Con S c s p k c' s' p' k') (x y : Int) :
    ((G.fr c' s' p' k').X x y = (G.fr c s p k).X x y ∨ (G.fr c' s' p' k').X x y = -(G.fr c s p k).X x y) ∧
    (G.fr c' s' p' k').Y x y = -1 - (G.fr c s p k).Y x y := by
  obtain ⟨e, h⟩ := C.fr
  rw [h, Iso.comp_X, Iso.comp_Y]
  cases e <;> simp [Iso.X, Iso.Y, sgn] <;> omega

theorem hf_neg {p q p' : Int} (h : p' = p ∨ p' = -p) : hf p' q ↔ hf p q := by unfold hf; omega
theorem full_flip {p q p' q' : Int} (h : p' = p ∨ p' = -p) (h' : q' = -1 - q) : full p' q' ↔ full p q := by
  unfold full; rw [hf_neg h, hf_neg h, h', show -1 - (-1 - q) = q by omega]; exact Or.comm

/-- The copy whose big rectangle contains a cell is unique. -/
theorem UT.big (U : G.UT S) (O : G.Ok) (x y : Int) : ∃ c, S c ∧ G.big.body ((c.scale G.E).X x y) ((c.scale G.E).Y x y) ∧
    ∀ c', S c' → G.big.body ((c'.scale G.E).X x y) ((c'.scale G.E).Y x y) → c' = c := by
  have e := O.E101
  have hx := Int.mul_ediv_add_emod x G.E; have hy := Int.mul_ediv_add_emod y G.E
  have x0 := Int.emod_nonneg x (show G.E ≠ 0 by omega); have x1 := Int.emod_lt_of_pos x (show 0 < G.E by omega)
  have y0 := Int.emod_nonneg y (show G.E ≠ 0 by omega); have y1 := Int.emod_lt_of_pos y (show 0 < G.E by omega)
  have B := fun c => body_scale O c (a := x / G.E) (b := y / G.E) x0 x1 y0 y1
  rw [hx, hy] at B
  obtain ⟨c, h, b⟩ := U.cov (x / G.E) (y / G.E)
  exact ⟨c, h, (B c).2 b, fun c' h' b' => U.uniq h' ((B c').1 b') h b⟩

/-- Every tile at a cell is seen from the copy whose big rectangle contains the cell. -/
theorem Fam.see (U : G.UT S) (O : G.Ok) {t : Cells} {x y} (h : G.Fam S t) (m : t x y) :
    (∃ c, S c ∧ G.big.body ((c.scale G.E).X x y) ((c.scale G.E).Y x y) ∧
      ¬ G.big.hole ((c.scale G.E).X x y) ((c.scale G.E).Y x y) ∧
      ∀ x y, t x y ↔ G.big.P ((c.scale G.E).X x y) ((c.scale G.E).Y x y)) ∨
    (∃ c s p k, S c ∧ G.In c s p k x y ∧ G.Fill S c s p k t) := by
  rcases h with ⟨c, hc, ht⟩ | ⟨c, s, p, k, hc, a, n, F, ht⟩
  · rcases (ht x y).1 m with ⟨b, nh⟩ | ⟨s, u, ⟨p, k, a, rfl⟩, b, h⟩
    · exact Or.inl ⟨c, hc, b, nh, ht⟩
    · right
      have b := (O.bump_iff a).1 b
      obtain ⟨c', s', p', k', C⟩ := U.con O hc a
      have n' : ¬ G.bm s' p' k' := fun b' => C.ok U ⟨b, b'⟩
      refine ⟨c', s', p', k', C.2.1, ⟨C.2.2.2.1, n', ?_⟩, c, s, p, k, C.symm, Or.inl ⟨b, ht⟩⟩
      have f := flip_fr C x y
      rw [f.2, hf_neg f.1, show ∀ v : Int, -1 - (-1 - v) = v by intro v; omega]
      unfold Grd.fr; rwa [rel_U, rel_V]
  · right
    rcases (ht x y).1 m with h | h
    · obtain ⟨c', s', p', k', C, F⟩ := F
      have n' : ¬ G.bm s' p' k' := by
        rcases F with ⟨b, hb⟩ | ⟨n', -⟩
        · -- the filler is no copy of the other tile: its own hole would be filled by that copy's bump
          intro _
          have e : ∀ x y, full ((G.fr c s p k).X x y) ((G.fr c s p k).Y x y) ↔
              G.big.P ((c'.scale G.E).X x y) ((c'.scale G.E).Y x y) := fun x y => (ht x y).symm.trans (hb x y)
          have eq : c'.scale G.E = (G.big.loc s' (G.E * p' + 40 + 20 * k')).comp (G.fr c' s' p' k') := by
            unfold Grd.fr Prof.rel; rw [← Iso.assoc, Iso.comp_inv, Iso.one_comp]
          have iv := (G.fr c' s' p' k').inv_right 1 (-1)
          have e1 := e ((G.fr c' s' p' k').inv.X 1 (-1)) ((G.fr c' s' p' k').inv.Y 1 (-1))
          have f := flip_fr C.symm ((G.fr c' s' p' k').inv.X 1 (-1)) ((G.fr c' s' p' k').inv.Y 1 (-1))
          rw [full_flip f.1 f.2, eq, Iso.comp_X (G.big.loc _ _), Iso.comp_Y (G.big.loc _ _), iv.1, iv.2,
            O.big.at_bump ⟨p', k', C.2.2.2.1, rfl⟩ ((O.bump_iff C.2.2.2.1).2 b) (by omega) (by omega)] at e1
          exact absurd (e1.2 (by decide)) (by decide)
        · exact n'
      refine ⟨c', s', p', k', C.2.1, ⟨C.2.2.2.1, n', ?_⟩, c, s, p, k, C.symm, Or.inr ⟨n, fun x y => ?_⟩⟩
      · have f := flip_fr C x y
        rw [f.2, hf_neg f.1, show ∀ v : Int, -1 - (-1 - v) = v by intro v; omega]; exact h
      · have f := flip_fr C x y
        rw [ht, full_flip f.1 f.2]
    · exact ⟨c, s, p, k, hc, ⟨a, n, h⟩, F⟩

theorem Fill.eq (U : G.UT S) (O : G.Ok) {c s p k} {t t' : Cells} (h : G.Fill S c s p k t) (h' : G.Fill S c s p k t') : t = t' := by
  obtain ⟨c1, s1, p1, k1, C, F⟩ := h; obtain ⟨c2, s2, p2, k2, C', F'⟩ := h'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := Con.eq U O C C'
  funext x y; apply propext
  rcases F with ⟨b, h⟩ | ⟨n, h⟩ <;> rcases F' with ⟨b', h'⟩ | ⟨n', h'⟩
  · rw [h, h']
  · exact (n' b).elim
  · exact (n b').elim
  · rw [h, h']

/-- **From unit rectangles to the two tiles.** -/
theorem ut_tile (U : G.UT S) (O : G.Ok) : TilePlane G.big.P full := by
  refine ⟨G.Fam S, ?_, fun x y => ?_⟩
  · rintro t (⟨c, -, h⟩ | ⟨c, s, p, k, -, -, -, -, h⟩)
    · exact Or.inl (copy_iff.2 ⟨_, h⟩)
    · exact Or.inr (copy_iff.2 ⟨_, h⟩)
  · obtain ⟨c, hc, b, un⟩ := U.big O x y
    by_cases hh : G.big.hole ((c.scale G.E).X x y) ((c.scale G.E).Y x y)
    · obtain ⟨s, p, k, hi⟩ := (hole_iff O c x y).1 hh
      obtain ⟨a, n, h⟩ := hi
      obtain ⟨c', s', p', k', C⟩ := U.con O hc a
      have : ∃ t, (G.Fam S t ∧ t x y) ∧ G.Fill S c s p k t := by
        by_cases b' : G.bm s' p' k'
        · refine ⟨fun x y => G.big.P ((c'.scale G.E).X x y) ((c'.scale G.E).Y x y),
            ⟨Or.inl ⟨c', C.2.1, fun _ _ => Iff.rfl⟩, ?_⟩, c', s', p', k', C, Or.inl ⟨b', fun _ _ => Iff.rfl⟩⟩
          refine Or.inr ⟨s', _, ⟨p', k', C.2.2.2.1, rfl⟩, (O.bump_iff C.2.2.2.1).2 b', ?_⟩
          have f := flip_fr C x y
          rw [← hf_neg f.1, ← f.2] at h
          unfold Grd.fr at h; rwa [rel_U, rel_V] at h
        · have F : G.Fill S c s p k fun x y => full ((G.fr c s p k).X x y) ((G.fr c s p k).Y x y) :=
            ⟨c', s', p', k', C, Or.inr ⟨b', fun _ _ => Iff.rfl⟩⟩
          exact ⟨_, ⟨Or.inr ⟨c, s, p, k, hc, a, n, F, fun _ _ => Iff.rfl⟩, Or.inr h⟩, F⟩
      obtain ⟨t, ht, F⟩ := this
      refine ⟨t, ht, fun t' h1 h2 => ?_⟩
      rcases h1.see U O h2 with ⟨c1, hc1, b1, n1, -⟩ | ⟨c1, s1, p1, k1, hc1, i1, F1⟩
      · obtain rfl := un c1 hc1 b1; exact (n1 hh).elim
      · obtain rfl := un c1 hc1 (i1.body O)
        obtain ⟨rfl, rfl, rfl⟩ := In.eq O i1 ⟨a, n, h⟩
        exact Fill.eq U O F1 F
    · refine ⟨fun x y => G.big.P ((c.scale G.E).X x y) ((c.scale G.E).Y x y),
        ⟨Or.inl ⟨c, hc, fun _ _ => Iff.rfl⟩, Or.inl ⟨b, hh⟩⟩, fun t' h1 h2 => ?_⟩
      rcases h1.see U O h2 with ⟨c1, hc1, b1, n1, h⟩ | ⟨c1, s1, p1, k1, hc1, i1, F1⟩
      · obtain rfl := un c1 hc1 b1; funext x y; exact propext (h x y)
      · obtain rfl := un c1 hc1 (i1.body O)
        exact (hh ((hole_iff O _ x y).2 ⟨_, _, _, i1⟩)).elim

/-- **Bumps, dents and one filler simulate the edge rules.** -/
theorem tile_iff (O : G.Ok) : TilePlane G.big.P full ↔ ∃ S, G.UT S :=
  ⟨fun h => (to_tl h).elim fun _ T => tl_ut O T, fun ⟨_, U⟩ => ut_tile U O⟩

end Grd

/-! ## The polyomino is connected -/

open Prof

/-- The cells `(x, y)` and `(x', y')` share an edge. -/
def Nbr (x y x' y' : Int) : Prop :=
  (x' = x ∧ (y' = y + 1 ∨ y' = y - 1)) ∨ (y' = y ∧ (x' = x + 1 ∨ x' = x - 1))

/-- Linked by a path of cells of `K`. -/
inductive Lk (K : Cells) (x y : Int) : Int → Int → Prop
  | refl : K x y → Lk K x y x y
  | step {a b a' b'} : Lk K x y a b → K a' b' → Nbr a b a' b' → Lk K x y a' b'

namespace Lk
variable {K : Cells}
theorem right_mem {x y a b} (h : Lk K x y a b) : K a b := by cases h <;> assumption
theorem trans {x y a b c d} (h : Lk K x y a b) (h' : Lk K a b c d) : Lk K x y c d := by
  induction h' with
  | refl => exact h
  | step _ k n ih => exact .step ih k n
theorem single {a b a' b'} (h : K a b) (h' : K a' b') (n : Nbr a b a' b') : Lk K a b a' b' := .step (.refl h) h' n
theorem symm {x y a b} (h : Lk K x y a b) : Lk K a b x y := by
  induction h with
  | refl k => exact .refl k
  | step p k n ih => exact (single k p.right_mem (by unfold Nbr at *; omega)).trans ih

theorem hor {y : Int} : ∀ (n : Nat) (x x' : Int), (x' - x).natAbs = n →
    (∀ i, (x ≤ i ∧ i ≤ x') ∨ (x' ≤ i ∧ i ≤ x) → K i y) → Lk K x y x' y := by
  intro n
  induction n with
  | zero => intro x x' e h; obtain rfl : x' = x := by omega
            exact .refl (h _ (by omega))
  | succ n ih =>
    intro x x' e h
    by_cases c : x < x'
    · exact .step (ih x (x' - 1) (by omega) fun i hi => h i (by omega)) (h _ (by omega)) (by unfold Nbr; omega)
    · exact .step (ih x (x' + 1) (by omega) fun i hi => h i (by omega)) (h _ (by omega)) (by unfold Nbr; omega)
theorem ver {x : Int} : ∀ (n : Nat) (y y' : Int), (y' - y).natAbs = n →
    (∀ i, (y ≤ i ∧ i ≤ y') ∨ (y' ≤ i ∧ i ≤ y) → K x i) → Lk K x y x y' := by
  intro n
  induction n with
  | zero => intro y y' e h; obtain rfl : y' = y := by omega
            exact .refl (h _ (by omega))
  | succ n ih =>
    intro y y' e h
    by_cases c : y < y'
    · exact .step (ih y (y' - 1) (by omega) fun i hi => h i (by omega)) (h _ (by omega)) (by unfold Nbr; omega)
    · exact .step (ih y (y' + 1) (by omega) fun i hi => h i (by omega)) (h _ (by omega)) (by unfold Nbr; omega)

/-- Paths may be drawn in other coordinates. -/
theorem iso {K' : Cells} (g : Iso) (H : ∀ p q, K' p q → K (g.X p q) (g.Y p q)) {p q p' q'} (h : Lk K' p q p' q') :
    Lk K (g.X p q) (g.Y p q) (g.X p' q') (g.Y p' q') := by
  induction h with
  | refl k => exact .refl (H _ _ k)
  | step _ k n ih => exact .step ih (H _ _ k) (Grd.Iso.nb g n)
end Lk

namespace Prof
variable {Q : Prof}

def Deep (Q : Prof) (x y : Int) : Prop := 3 ≤ x ∧ x < Q.W - 3 ∧ 3 ≤ y ∧ y < Q.H - 3

theorem bmp_down {p q : Int} (h : hf p q) : Lk (fun p q => bmp p q ∧ -10 ≤ p ∧ p ≤ 10 ∧ -10 ≤ q ∧ q ≤ 8) p q 0 (-4) := by
  have b := hf_bd h
  refine (Lk.hor _ p 0 rfl ?_).trans (Lk.ver _ q (-4) rfl ?_)
  · intro i hi; refine ⟨Or.inr ?_, by omega⟩; unfold hf at *; omega
  · intro i hi; refine ⟨?_, by omega⟩; unfold bmp hf at *; omega

theorem dnt_down {p q : Int} (h : dnt p q) (hp : -5 ≤ p ∧ p ≤ 5) (hq : -3 ≤ q) :
    ∃ p', -5 ≤ p' ∧ p' ≤ 5 ∧ Lk (fun p q => dnt p q ∧ -10 ≤ p ∧ p ≤ 10 ∧ -10 ≤ q ∧ q ≤ 8) p q p' (-4) := by
  refine ⟨if 0 ≤ p then (if p ≤ 3 then 3 else p) else (if -3 ≤ p then -3 else p), by split <;> split <;> omega,
    by split <;> split <;> omega, (Lk.hor _ p _ rfl ?_).trans (Lk.ver _ q (-4) rfl ?_)⟩
  · intro i hi; refine ⟨?_, ?_⟩ <;> unfold dnt hf at * <;> split at hi <;> split at hi <;> omega
  · intro i hi; refine ⟨?_, ?_⟩ <;> unfold dnt hf at * <;> split <;> split <;> omega

theorem Ok.deep_link (O : Q.Ok) {x y x' y'} (h : Q.Deep x y) (h' : Q.Deep x' y') : Lk Q.P x y x' y' := by
  unfold Deep at h h'
  exact (Lk.hor _ x x' rfl fun i hi => Grd.deep (by omega)).trans (Lk.ver _ y y' rfl fun i hi => Grd.deep (by omega))

theorem Ok.to_deep (O : Q.Ok) {x y} (h : Q.P x y) : ∃ x' y', Q.Deep x' y' ∧ Lk Q.P x y x' y' := by
  have hW := O.hW; have hH := O.hH
  have loc_deep : ∀ {s u p}, Q.sp s u → -5 ≤ p ∧ p ≤ 5 → Q.Deep ((Q.loc s u).X p (-4)) ((Q.loc s u).Y p (-4)) := by
    intro s u p hs hp
    have r := O.rng hs
    cases s <;> simp only [Prof.len] at r <;> simp [Deep, loc, Iso.X, Iso.Y, sgn] <;> omega
  rcases h with ⟨hb, hh⟩ | ⟨s, u, hs, b, h⟩
  · by_cases n : ∃ s u, Q.sp s u ∧ ¬ Q.bp s u ∧ -5 ≤ Q.U s x y - u ∧ Q.U s x y - u ≤ 5 ∧
        -3 ≤ Q.V s x y ∧ Q.V s x y < 0
    · obtain ⟨s, u, hs, b, h1, h2, h3, h4⟩ := n
      have hd : dnt (Q.U s x y - u) (Q.V s x y) := by
        rw [← O.at_dent hs b (by omega) (by omega), loc_X, loc_Y]; exact Or.inl ⟨hb, hh⟩
      obtain ⟨p', p0, p1, L⟩ := dnt_down hd ⟨h1, h2⟩ h3
      have := L.iso (K := Q.P) (Q.loc s u) fun p q k => (O.at_dent hs b ⟨k.2.1, k.2.2.1⟩ ⟨k.2.2.2.1, k.2.2.2.2⟩).2 k.1
      rw [loc_X, loc_Y] at this
      exact ⟨_, _, loc_deep hs ⟨p0, p1⟩, this⟩
    · -- no dent near: first up or down, then sideways
      have far : ∀ s u, Q.sp s u → ¬ Q.bp s u → -3 ≤ Q.V s x y → -2 ≤ Q.U s x y - u → Q.U s x y - u ≤ 2 → False := by
        intro s u hs b h1 h2 h3
        refine n ⟨s, u, hs, b, by omega, by omega, h1, ?_⟩
        unfold body at hb; cases s <;> simp only [V] <;> omega
      unfold body at hb
      have free : ∀ a b, Q.body a b → (∀ s u, Q.sp s u → ¬ Q.bp s u → 40 ≤ u → u ≤ Q.len s - 41 →
          -3 ≤ Q.V s a b → -2 ≤ Q.U s a b - u → Q.U s a b - u ≤ 2 → False) → Q.P a b := by
        intro a b h f
        refine Or.inl ⟨h, ?_⟩
        rintro ⟨s, u, hs, b, k⟩
        have := hf_bd k; have := O.rng hs
        exact f s u hs b (by omega) (by omega) (by omega) (by omega) (by omega)
      obtain ⟨y1, h1, h2, h3, L1⟩ : ∃ y1, 3 ≤ y1 ∧ y1 < Q.H - 3 ∧ (y1 = y ∨ y1 = 3 ∨ y1 = Q.H - 4) ∧ Lk Q.P x y x y1 := by
        refine ⟨if y < 3 then 3 else if Q.H - 3 ≤ y then Q.H - 4 else y, by split <;> (try split) <;> omega,
          by split <;> (try split) <;> omega, by split <;> (try split) <;> omega, Lk.ver _ y _ rfl fun i hi => ?_⟩
        refine free x i ?_ ?_
        · unfold body; split at hi <;> (try split at hi) <;> omega
        · intro s u hs b r1 r2 v1 v2 v3
          have f := far s u hs b
          cases s <;> simp only [V, U, len] at * <;> split at hi <;> (try split at hi) <;> first | omega | exact f (by omega) (by omega) (by omega)
      refine ⟨if x < 3 then 3 else if Q.W - 3 ≤ x then Q.W - 4 else x, y1, ?_, L1.trans (Lk.hor _ x _ rfl fun i hi => ?_)⟩
      · unfold Deep; split <;> (try split) <;> omega
      · refine free i y1 ?_ ?_
        · unfold body; split at hi <;> (try split at hi) <;> omega
        · intro s u hs b r1 r2 v1 v2 v3
          have f := far s u hs b
          cases s <;> simp only [V, U, len] at * <;> split at hi <;> (try split at hi) <;> first | omega | exact f (by omega) (by omega) (by omega)
  · have L := (bmp_down h).iso (K := Q.P) (Q.loc s u) fun p q k => (O.at_bump hs b ⟨k.2.1, k.2.2.1⟩ ⟨k.2.2.2.1, k.2.2.2.2⟩).2 k.1
    rw [loc_X, loc_Y] at L
    exact ⟨_, _, loc_deep hs (by omega), L⟩

/-- **The polyomino is connected.** -/
theorem Ok.linked (O : Q.Ok) {x y x' y'} (h : Q.P x y) (h' : Q.P x' y') : Lk Q.P x y x' y' := by
  obtain ⟨a, b, d, L⟩ := O.to_deep h; obtain ⟨a', b', d', L'⟩ := O.to_deep h'
  exact (L.trans (O.deep_link d d')).trans L'.symm
end Prof
