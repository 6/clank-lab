/-
  Pure-kernel Lean 4 proof (zero `sorry`, zero `native_decide`, zero external
  dependencies, standard axioms only) that the 38-cell staircase polyomino P38
  has rectangular order exactly 6 (tiling 12×19 with 6 pure rotations and
  admitting no k-copy tiling of any rectangle for 1 ≤ k ≤ 5, reflections allowed).
-/

namespace Order6

abbrev Cell := Int × Int

/-- Edge adjacency on the square lattice ℤ². -/
def Adj (u v : Cell) : Prop :=
  (u.1 = v.1 ∧ (u.2 - v.2 = 1 ∨ v.2 - u.2 = 1)) ∨
  (u.2 = v.2 ∧ (u.1 - v.1 = 1 ∨ v.1 - u.1 = 1))

/-- Edge-connectedness inside a finite cell list S. -/
inductive Reachable (S : List Cell) : Cell → Cell → Prop
  | refl {u} : u ∈ S → Reachable S u u
  | step {u v w} : u ∈ S → v ∈ S → Adj u v → Reachable S v w → Reachable S u w

theorem Reachable.trans {S : List Cell} {u v w : Cell}
    (h1 : Reachable S u v) (h2 : Reachable S v w) : Reachable S u w := by
  induction h1 with
  | refl _ => exact h2
  | step hu hv hadj _ ih => exact Reachable.step hu hv hadj (ih h2)

theorem Adj.symm {u v : Cell} (h : Adj u v) : Adj v u := by
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · exact Or.inl ⟨h1.symm, Or.inr h2⟩
  · exact Or.inl ⟨h1.symm, Or.inl h2⟩
  · exact Or.inr ⟨h1.symm, Or.inr h2⟩
  · exact Or.inr ⟨h1.symm, Or.inl h2⟩

theorem Reachable.symm {S : List Cell} {u v : Cell} (h : Reachable S u v) : Reachable S v u := by
  induction h with
  | refl hu => exact Reachable.refl hu
  | step hu hv hadj _ ih =>
    exact ih.trans (Reachable.step hv hu hadj.symm (Reachable.refl hu))

def Connected (S : List Cell) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, Reachable S u v

/-- Edge-reachability inside the complement `ℤ² \ S`. -/
inductive ComplReachable (S : List Cell) : Cell → Cell → Prop
  | refl {u} : u ∉ S → ComplReachable S u u
  | step {u v w} : u ∉ S → v ∉ S → Adj u v → ComplReachable S v w → ComplReachable S u w

theorem ComplReachable.trans {S : List Cell} {u v w : Cell}
    (h1 : ComplReachable S u v) (h2 : ComplReachable S v w) : ComplReachable S u w := by
  induction h1 with
  | refl _ => exact h2
  | step hu hv hadj _ ih => exact ComplReachable.step hu hv hadj (ih h2)

theorem ComplReachable.symm {S : List Cell} {u v : Cell} (h : ComplReachable S u v) :
    ComplReachable S v u := by
  induction h with
  | refl hu => exact ComplReachable.refl hu
  | step hu hv hadj _ ih =>
    exact ih.trans (ComplReachable.step hv hu hadj.symm (ComplReachable.refl hu))

/-- A polyomino is hole-free (simply connected) when its complement `ℤ² \ S` is edge-connected. -/
def HoleFree (S : List Cell) : Prop :=
  ∀ u v : Cell, u ∉ S → v ∉ S → ComplReachable S u v

/-- Exact axis-aligned bounding box `[0, w) × [0, h)`. -/
def BoundingBox (S : List Cell) (w h : Nat) : Prop :=
  (∀ c ∈ S, 0 ≤ c.1 ∧ c.1 < (w : Int) ∧ 0 ≤ c.2 ∧ c.2 < (h : Int)) ∧
  (∃ c ∈ S, c.1 = 0) ∧ (∃ c ∈ S, c.1 = (w : Int) - 1) ∧
  (∃ c ∈ S, c.2 = 0) ∧ (∃ c ∈ S, c.2 = (h : Int) - 1)

/-- The 8 linear symmetries of the square (D₄). -/
inductive Sym where
  | r0 | r90 | r180 | r270
  | f0 | f90 | f180 | f270
  deriving DecidableEq, Repr

def Sym.isRotation : Sym → Prop
  | .r0 | .r90 | .r180 | .r270 => True
  | .f0 | .f90 | .f180 | .f270 => False

def Sym.apply : Sym → Cell → Cell
  | .r0,   (x, y) => ( x,  y)
  | .r90,  (x, y) => (-y,  x)
  | .r180, (x, y) => (-x, -y)
  | .r270, (x, y) => ( y, -x)
  | .f0,   (x, y) => (-x,  y)
  | .f90,  (x, y) => ( y,  x)
  | .f180, (x, y) => ( x, -y)
  | .f270, (x, y) => (-y, -x)

def Sym.swapAxes : Sym → Sym
  | .r0   => .f90
  | .r90  => .f180
  | .r180 => .f270
  | .r270 => .f0
  | .f0   => .r270
  | .f90  => .r0
  | .f180 => .r90
  | .f270 => .r180

theorem Sym.apply_swapAxes (s : Sym) (c : Cell) :
    s.swapAxes.apply c = ((s.apply c).2, (s.apply c).1) := by
  cases s <;> cases c <;> rfl

theorem Sym.apply_inj (s : Sym) {u v : Cell} (h : s.apply u = s.apply v) : u = v := by
  cases s <;> rcases u with ⟨ux, uy⟩ <;> rcases v with ⟨vx, vy⟩ <;>
    simp [Sym.apply] at h <;> exact Prod.ext (by omega) (by omega)

/-- A lattice isometry: linear D₄ symmetry followed by an integer translation. -/
structure GridIso where
  sym : Sym
  tx  : Int
  ty  : Int
  deriving DecidableEq, Repr

def GridIso.apply (g : GridIso) (c : Cell) : Cell :=
  let p := g.sym.apply c
  (p.1 + g.tx, p.2 + g.ty)

def GridIso.swapAxes (g : GridIso) : GridIso :=
  ⟨g.sym.swapAxes, g.ty, g.tx⟩

theorem GridIso.apply_swapAxes (g : GridIso) (c : Cell) :
    g.swapAxes.apply c = ((g.apply c).2, (g.apply c).1) := by
  simp [GridIso.apply, GridIso.swapAxes, Sym.apply_swapAxes]

theorem GridIso.apply_inj (g : GridIso) {u v : Cell} (h : g.apply u = g.apply v) : u = v := by
  have h1 : (g.sym.apply u).1 = (g.sym.apply v).1 := by
    have := congrArg Prod.fst h; simp [GridIso.apply] at this; omega
  have h2 : (g.sym.apply u).2 = (g.sym.apply v).2 := by
    have := congrArg Prod.snd h; simp [GridIso.apply] at this; omega
  exact g.sym.apply_inj (Prod.ext h1 h2)

/-- Cells of the a × b rectangle [0, a) × [0, b). -/
def InRect (a b : Nat) (c : Cell) : Prop :=
  0 ≤ c.1 ∧ c.1 < (a : Int) ∧ 0 ≤ c.2 ∧ c.2 < (b : Int)

instance (a b : Nat) (c : Cell) : Decidable (InRect a b c) := by
  unfold InRect; infer_instance

/-- A k-copy tiling of R(a, b) by a polyomino P via isometries gs (with k = gs.length). -/
structure Tiling (P : List Cell) (a b : Nat) (gs : List GridIso) : Prop where
  inRect   : ∀ g ∈ gs, ∀ c ∈ P, InRect a b (g.apply c)
  disjoint : ∀ (i j : Nat) (hi : i < gs.length) (hj : j < gs.length), i ≠ j →
               ∀ c₁ ∈ P, ∀ c₂ ∈ P, (gs[i]).apply c₁ ≠ (gs[j]).apply c₂
  cover    : ∀ c : Cell, InRect a b c → ∃ g ∈ gs, ∃ p ∈ P, g.apply p = c

/-- Transpose a tiling of R(a, b) into a tiling of R(b, a). -/
theorem Tiling.transpose {P : List Cell} {a b : Nat} {gs : List GridIso}
    (ht : Tiling P a b gs) : Tiling P b a (gs.map GridIso.swapAxes) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g hg c hc
    rcases List.mem_map.mp hg with ⟨g0, hg0, rfl⟩
    have h0 := ht.inRect g0 hg0 c hc
    rw [GridIso.apply_swapAxes]
    exact ⟨h0.2.2.1, h0.2.2.2, h0.1, h0.2.1⟩
  · intro i j hi hj hne c₁ hc₁ c₂ hc₂ heq
    rw [List.length_map] at hi hj
    rw [List.getElem_map, List.getElem_map, GridIso.apply_swapAxes, GridIso.apply_swapAxes] at heq
    have hfst := congrArg Prod.fst heq
    have hsnd := congrArg Prod.snd heq
    exact ht.disjoint i j hi hj hne c₁ hc₁ c₂ hc₂ (Prod.ext hsnd hfst)
  · intro c hc
    have h0 : InRect a b (c.2, c.1) := ⟨hc.2.2.1, hc.2.2.2, hc.1, hc.2.1⟩
    rcases ht.cover (c.2, c.1) h0 with ⟨g, hg, p, hp, heq⟩
    refine ⟨g.swapAxes, List.mem_map.mpr ⟨g, hg, rfl⟩, p, hp, ?_⟩
    rw [GridIso.apply_swapAxes, heq]

/-- The 38-cell staircase polyomino P38 with column heights [5,4,4,4,4,4,3,2,2,2,2,2]. -/
def P38 : List Cell :=
  [ (0,0), (0,1), (0,2), (0,3), (0,4),
    (1,0), (1,1), (1,2), (1,3),
    (2,0), (2,1), (2,2), (2,3),
    (3,0), (3,1), (3,2), (3,3),
    (4,0), (4,1), (4,2), (4,3),
    (5,0), (5,1), (5,2), (5,3),
    (6,0), (6,1), (6,2),
    (7,0), (7,1),
    (8,0), (8,1),
    (9,0), (9,1),
    (10,0), (10,1),
    (11,0), (11,1) ]

theorem p38_length : P38.length = 38 := rfl

theorem p38_nodup : P38.Nodup := by decide

/-- Column heights `h = (5, 4, 4, 4, 4, 4, 3, 2, 2, 2, 2, 2)` of `P38`. -/
def colHeight (x : Int) : Int :=
  if x = 0 then 5
  else if 1 ≤ x ∧ x ≤ 5 then 4
  else if x = 6 then 3
  else if 7 ≤ x ∧ x ≤ 11 then 2
  else 0

private theorem p38_col_zero_mem (x : Nat) (hx : x < 12) : ((x : Int), (0 : Int)) ∈ P38 := by
  have : ∀ n : Fin 12, ((n.1 : Int), (0 : Int)) ∈ P38 := by decide
  exact this ⟨x, hx⟩

private theorem p38_reach_origin_row0 : ∀ x : Nat, x < 12 → Reachable P38 ((x : Int), 0) (0, 0)
  | 0, _ => Reachable.refl (by decide)
  | x + 1, hx =>
    have hx' : x < 12 := by omega
    have hmem1 : (((x + 1 : Nat) : Int), 0) ∈ P38 := p38_col_zero_mem (x + 1) hx
    have hmem0 : ((x : Int), 0) ∈ P38 := p38_col_zero_mem x hx'
    have hadj : Adj (((x + 1 : Nat) : Int), 0) ((x : Int), 0) := Or.inr ⟨rfl, Or.inl (by omega)⟩
    Reachable.step hmem1 hmem0 hadj (p38_reach_origin_row0 x hx')

private theorem p38_down_mem : ∀ c ∈ P38, c.2 > 0 → (c.1, c.2 - 1) ∈ P38 := by decide
theorem p38_bounds : ∀ c ∈ P38, 0 ≤ c.1 ∧ c.1 < 12 ∧ 0 ≤ c.2 ∧ c.2 < 5 := by decide

/-- `P38` equals `{(x, y) ∈ ℤ² : 0 ≤ x < 12, 0 ≤ y < h_x}`. -/
theorem p38_mem_iff (x y : Int) :
    (x, y) ∈ P38 ↔ 0 ≤ x ∧ x < 12 ∧ 0 ≤ y ∧ y < colHeight x := by
  by_cases hbox : 0 ≤ x ∧ x < 12 ∧ 0 ≤ y ∧ y < 5
  · rcases hbox with ⟨hx0, hx12, hy0, hy5⟩
    have hxnat : (x.toNat : Int) = x := Int.toNat_of_nonneg hx0
    have hynat : (y.toNat : Int) = y := Int.toNat_of_nonneg hy0
    have hxlt : x.toNat < 12 := by omega
    have hylt : y.toNat < 5 := by omega
    have hfin : ∀ (i : Fin 12) (j : Fin 5),
        (((i.1 : Int), (j.1 : Int)) ∈ P38 ↔ (j.1 : Int) < colHeight (i.1 : Int)) := by decide
    have hspec := hfin ⟨x.toNat, hxlt⟩ ⟨y.toNat, hylt⟩
    rw [hxnat, hynat] at hspec
    constructor
    · intro hmem
      exact ⟨hx0, hx12, hy0, hspec.mp hmem⟩
    · intro ⟨_, _, _, hyh⟩
      exact hspec.mpr hyh
  · constructor
    · intro hmem
      have hb := p38_bounds (x, y) hmem
      exact False.elim (hbox hb)
    · intro ⟨hx0, hx12, hy0, hyh⟩
      have hle5 : colHeight x ≤ 5 := by
        unfold colHeight
        by_cases h0 : x = 0
        · simp [h0]
        · by_cases h1 : 1 ≤ x ∧ x ≤ 5
          · simp [h0, h1]
          · by_cases h2 : x = 6
            · simp [h2]
            · by_cases h3 : 7 ≤ x ∧ x ≤ 11
              · simp [h0, h1, h2, h3]
              · simp [h0, h1, h2, h3]
      exact False.elim (hbox ⟨hx0, hx12, hy0, by omega⟩)

theorem p38_bounding_box : BoundingBox P38 12 5 :=
  ⟨p38_bounds,
   ⟨(0, 0), by decide, rfl⟩,
   ⟨(11, 0), by decide, rfl⟩,
   ⟨(0, 0), by decide, rfl⟩,
   ⟨(0, 4), by decide, rfl⟩⟩

private theorem p38_not_mem_outside (c : Cell)
    (h : c.1 < 0 ∨ 12 ≤ c.1 ∨ c.2 < 0 ∨ 5 ≤ c.2) : c ∉ P38 := by
  intro hm
  have hb := p38_bounds c hm
  omega

private theorem compl_horiz_right (y : Int) (hout : ∀ x : Int, (x, y) ∉ P38) (x : Int) :
    ∀ n : Nat, ComplReachable P38 (x, y) (x + (n : Int), y)
  | 0 => by simpa using ComplReachable.refl (hout x)
  | n + 1 =>
    have h1 : ComplReachable P38 (x, y) (x + (n : Int), y) := compl_horiz_right y hout x n
    have hadj : Adj (x + (n : Int), y) (x + ((n + 1 : Nat) : Int), y) :=
      Or.inr ⟨rfl, Or.inr (by omega)⟩
    h1.trans (ComplReachable.step (hout _) (hout _) hadj (ComplReachable.refl (hout _)))

private theorem compl_horiz (y : Int) (hout : ∀ x : Int, (x, y) ∉ P38) (x1 x2 : Int) :
    ComplReachable P38 (x1, y) (x2, y) := by
  by_cases h : x1 ≤ x2
  · have hnat : x1 + ((x2 - x1).toNat : Int) = x2 := by omega
    rw [← hnat]
    exact compl_horiz_right y hout x1 (x2 - x1).toNat
  · have hnat : x2 + ((x1 - x2).toNat : Int) = x1 := by omega
    have hr := compl_horiz_right y hout x2 (x1 - x2).toNat
    rw [hnat] at hr
    exact hr.symm

private theorem compl_vert_up (x : Int) (y : Int) :
    ∀ n : Nat, (∀ k : Nat, k ≤ n → (x, y + (k : Int)) ∉ P38) →
      ComplReachable P38 (x, y) (x, y + (n : Int))
  | 0, hout => by simpa using ComplReachable.refl (hout 0 (Nat.le_refl 0))
  | n + 1, hout =>
    have h1 := compl_vert_up x y n (fun k hk => hout k (Nat.le_succ_of_le hk))
    have hadj : Adj (x, y + (n : Int)) (x, y + ((n + 1 : Nat) : Int)) :=
      Or.inl ⟨rfl, Or.inr (by omega)⟩
    h1.trans (ComplReachable.step (hout n (Nat.le_succ n)) (hout (n + 1) (Nat.le_refl _)) hadj
      (ComplReachable.refl (hout (n + 1) (Nat.le_refl _))))

private theorem compl_vert (x : Int) (hout : ∀ y : Int, (x, y) ∉ P38) (y1 y2 : Int) :
    ComplReachable P38 (x, y1) (x, y2) := by
  by_cases h : y1 ≤ y2
  · have hnat : y1 + ((y2 - y1).toNat : Int) = y2 := by omega
    rw [← hnat]
    exact compl_vert_up x y1 (y2 - y1).toNat (fun _ _ => hout _)
  · have hnat : y2 + ((y1 - y2).toNat : Int) = y1 := by omega
    have hr := compl_vert_up x y2 (y1 - y2).toNat (fun _ _ => hout _)
    rw [hnat] at hr
    exact hr.symm

private theorem p38_reach_base (u : Cell) (hu : u ∉ P38) : ComplReachable P38 u (0, 5) := by
  rcases u with ⟨x, y⟩
  have hrow5 : ∀ x' : Int, (x', (5 : Int)) ∉ P38 := fun x' =>
    p38_not_mem_outside (x', 5) (Or.inr (Or.inr (Or.inr (by omega))))
  by_cases hy5 : 5 ≤ y
  · have hrow : ∀ x' : Int, (x', y) ∉ P38 := fun x' =>
      p38_not_mem_outside (x', y) (Or.inr (Or.inr (Or.inr hy5)))
    have h1 : ComplReachable P38 (x, y) (0, y) := compl_horiz y hrow x 0
    have hnat : (5 : Int) + ((y - 5).toNat : Int) = y := by omega
    have h2 : ComplReachable P38 (0, 5) (0, y) := by
      rw [← hnat]
      exact compl_vert_up 0 5 (y - 5).toNat (fun k _ =>
        p38_not_mem_outside (0, 5 + (k : Int)) (Or.inr (Or.inr (Or.inr (by omega)))))
    exact h1.trans h2.symm
  · by_cases hx0 : x < 0
    · have hcol : ∀ y' : Int, (x, y') ∉ P38 := fun y' =>
        p38_not_mem_outside (x, y') (Or.inl hx0)
      exact (compl_vert x hcol y 5).trans (compl_horiz 5 hrow5 x 0)
    · by_cases hx12 : 12 ≤ x
      · have hcol : ∀ y' : Int, (x, y') ∉ P38 := fun y' =>
          p38_not_mem_outside (x, y') (Or.inr (Or.inl hx12))
        exact (compl_vert x hcol y 5).trans (compl_horiz 5 hrow5 x 0)
      · by_cases hy0 : y < 0
        · have hrow : ∀ x' : Int, (x', y) ∉ P38 := fun x' =>
            p38_not_mem_outside (x', y) (Or.inr (Or.inr (Or.inl hy0)))
          have hcol : ∀ y' : Int, ((-1 : Int), y') ∉ P38 := fun y' =>
            p38_not_mem_outside (-1, y') (Or.inl (by omega))
          exact ((compl_horiz y hrow x (-1)).trans (compl_vert (-1) hcol y 5)).trans
            (compl_horiz 5 hrow5 (-1) 0)
        · -- Inside the 12 × 5 box: step straight upward to (x, 5)
          have hnot_ge : ∀ k : Nat, k ≤ (5 - y).toNat → (x, y + (k : Int)) ∉ P38 := by
            intro k _ hmem
            have hy_ge_h : colHeight x ≤ y := by
              by_cases hlt : y < colHeight x
              · exact False.elim (hu ((p38_mem_iff x y).mpr ⟨by omega, by omega, by omega, hlt⟩))
              · omega
            have hlt' := ((p38_mem_iff x (y + (k : Int))).mp hmem).2.2.2
            omega
          have hnat : y + ((5 - y).toNat : Int) = 5 := by omega
          have hup : ComplReachable P38 (x, y) (x, 5) := by
            rw [← hnat]
            exact compl_vert_up x y (5 - y).toNat hnot_ge
          exact hup.trans (compl_horiz 5 hrow5 x 0)

/-- `P38` is hole-free: its complement `ℤ² \ P38` is edge-connected. -/
theorem p38_hole_free : HoleFree P38 := fun u v hu hv =>
  (p38_reach_base u hu).trans (p38_reach_base v hv).symm

private theorem p38_reach_origin_y (y : Nat) :
    ∀ x : Int, (x, (y : Int)) ∈ P38 → Reachable P38 (x, (y : Int)) (0, 0) := by
  induction y with
  | zero =>
    intro x hx
    have hb := p38_bounds (x, 0) hx
    have hxnat : (x.toNat : Int) = x := Int.toNat_of_nonneg hb.1
    have hlt : x.toNat < 12 := by omega
    rw [← hxnat]
    exact p38_reach_origin_row0 x.toNat hlt
  | succ y ih =>
    intro x hx
    have hgt : ((y + 1 : Nat) : Int) > 0 := by omega
    have hdown := p38_down_mem (x, ((y + 1 : Nat) : Int)) hx hgt
    have heq : ((y + 1 : Nat) : Int) - 1 = (y : Int) := by omega
    rw [heq] at hdown
    have hadj : Adj (x, ((y + 1 : Nat) : Int)) (x, (y : Int)) := Or.inl ⟨rfl, Or.inl (by omega)⟩
    exact Reachable.step hx hdown hadj (ih x hdown)

theorem p38_connected : Connected P38 := by
  intro u hu v hv
  have hbu := p38_bounds u hu
  have hbv := p38_bounds v hv
  have ru : Reachable P38 u (0, 0) := by
    rcases u with ⟨ux, uy⟩
    have hyn : (uy.toNat : Int) = uy := Int.toNat_of_nonneg hbu.2.2.1
    rw [← hyn] at hu ⊢
    exact p38_reach_origin_y uy.toNat ux hu
  have rv : Reachable P38 v (0, 0) := by
    rcases v with ⟨vx, vy⟩
    have hyn : (vy.toNat : Int) = vy := Int.toNat_of_nonneg hbv.2.2.1
    rw [← hyn] at hv ⊢
    exact p38_reach_origin_y vy.toNat vx hv
  exact ru.trans rv.symm

/-! ### List counting & pigeonhole helpers (zero Mathlib) -/

def sumNat {α : Type} (l : List α) (f : α → Nat) : Nat :=
  (l.map f).sum

private theorem nodup_map_inj {α β : Type} (f : α → β) (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: tl, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_inj f hinj hnd.2⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨b, hb, hfb⟩
    exact hnd.1 (hinj b a hfb ▸ hb)

private theorem mem_le_sum {n : Nat} : ∀ {l : List Nat}, n ∈ l → n ≤ l.sum
  | [], h => by cases h
  | a :: tl, h => by
    simp only [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | htl
    · omega
    · have := mem_le_sum htl; omega

private theorem nodup_length_le {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ x, x ∈ l₁ → x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l₂, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l₂ := hsub a (by simp)
    have ht : ∀ x, x ∈ t → x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (by simp [hx]))
    have ih := nodup_length_le t (l₂.erase a) hnd.2 ht
    have her : (l₂.erase a).length + 1 = l₂.length := by
      have := List.length_erase_of_mem ha
      have hpos : 0 < l₂.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

private theorem nodup_length_eq {α : Type} [DecidableEq α] (l₁ l₂ : List α)
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hiff : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    l₁.length = l₂.length := by
  have hle1 := nodup_length_le l₁ l₂ h1 (fun x hx => (hiff x).mp hx)
  have hle2 := nodup_length_le l₂ l₁ h2 (fun x hx => (hiff x).mpr hx)
  omega

/-- Pigeonhole principle: if a Nodup list l₁ is a subset of l₂ of the same length,
    then l₂ is Nodup! -/
private theorem nodup_of_surj_eq_len {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ x, x ∈ l₁ → x ∈ l₂) → l₂.length ≤ l₁.length → l₂.Nodup
  | [], l₂, _, _, hlen => by
    cases l₂ with
    | nil => exact List.nodup_nil
    | cons _ _ => simp at hlen
  | a :: t, l₂, hnd, hsub, hlen => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l₂ := hsub a (by simp)
    have ht : ∀ x, x ∈ t → x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (by simp [hx]))
    have her_len : (l₂.erase a).length + 1 = l₂.length := by
      have := List.length_erase_of_mem ha
      have hpos : 0 < l₂.length := List.length_pos_of_mem ha
      omega
    have hnd_er : (l₂.erase a).Nodup :=
      nodup_of_surj_eq_len t (l₂.erase a) hnd.2 ht (by simp at hlen; omega)
    -- If a appeared again in l₂.erase a, then a ∈ l₂.erase a, impossible because t ⊆ l₂.erase a
    -- actually (l₂.erase a).length = t.length, and t.Nodup, t ⊆ l₂.erase a, so every elem of l₂.erase a is in t!
    have hnotmem : a ∉ l₂.erase a := by
      intro hmem
      have hsub_all : ∀ x, x ∈ a :: t → x ∈ l₂.erase a := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact hmem
        · exact ht x hxt
      have hle := nodup_length_le (a :: t) (l₂.erase a) (List.nodup_cons.mpr hnd) hsub_all
      simp at hle hlen
      omega
    -- Deduce l₂.Nodup from (l₂.erase a).Nodup and a ∉ l₂.erase a
    clear ht hnd hsub hlen her_len t
    induction l₂ with
    | nil => cases ha
    | cons b bs ih =>
      by_cases hba : b = a
      · subst hba
        simp only [List.erase_cons_head] at hnd_er hnotmem
        exact List.nodup_cons.mpr ⟨hnotmem, hnd_er⟩
      · have hbeq : (b == a) = false := beq_false_of_ne hba
        simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte] at hnd_er hnotmem
        rw [List.nodup_cons] at hnd_er
        have ha_bs : a ∈ bs := by
          rcases List.mem_cons.mp ha with rfl | habs
          · exact absurd rfl hba
          · exact habs
        have hnotmem_bs : a ∉ bs.erase a := fun hm => hnotmem (List.mem_cons_of_mem _ hm)
        have hb_not_bs : b ∉ bs := by
          intro hm
          exact hnd_er.1 ((List.mem_erase_of_ne hba).mpr hm)
        exact List.nodup_cons.mpr ⟨hb_not_bs, ih ha_bs hnd_er.2 hnotmem_bs⟩

def rectCells (a b : Nat) : List Cell :=
  (List.range a).flatMap fun (x : Nat) => (List.range b).map fun (y : Nat) => ((x : Int), (y : Int))

private theorem mem_rectCells_iff (a b : Nat) (c : Cell) :
    c ∈ rectCells a b ↔ InRect a b c := by
  simp only [rectCells, List.mem_flatMap, List.mem_map, List.mem_range, InRect]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨Int.natCast_nonneg x, Int.ofNat_lt.mpr hx, Int.natCast_nonneg y, Int.ofNat_lt.mpr hy⟩
  · rintro ⟨hx0, hxa, hy0, hyb⟩
    refine ⟨c.1.toNat, ?_, c.2.toNat, ?_, ?_⟩
    · omega
    · omega
    · exact Prod.ext (Int.toNat_of_nonneg hx0) (Int.toNat_of_nonneg hy0)

private theorem rectCells_length (a b : Nat) : (rectCells a b).length = a * b := by
  unfold rectCells
  have hlen : ∀ l : List Nat,
      (l.flatMap fun (x : Nat) => (List.range b).map fun (y : Nat) => ((x : Int), (y : Int))).length = l.length * b := by
    intro l
    induction l with
    | nil => simp
    | cons hd tl ih =>
      simp [List.flatMap_cons, ih, Nat.succ_mul, Nat.add_comm]
  rw [hlen, List.length_range]

private theorem rectCells_nodup (a b : Nat) : (rectCells a b).Nodup := by
  unfold rectCells
  have haux : ∀ l : List Nat, l.Nodup →
      (l.flatMap fun (x : Nat) => (List.range b).map fun (y : Nat) => ((x : Int), (y : Int))).Nodup := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons hd tl ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨?_, ih hnd.2, ?_⟩
      · exact nodup_map_inj (fun (y : Nat) => ((hd : Int), (y : Int)))
          (fun y1 y2 h => by have := congrArg Prod.snd h; omega) List.nodup_range
      · intro c₁ hc₁ c₂ hc₂ heq
        subst heq
        rcases List.mem_map.mp hc₁ with ⟨y1, _, rfl⟩
        rcases List.mem_flatMap.mp hc₂ with ⟨x2, hx2, hc2'⟩
        rcases List.mem_map.mp hc2' with ⟨y2, _, heq2⟩
        have hfst : (x2 : Int) = (hd : Int) := congrArg Prod.fst heq2
        have hnat : hd = x2 := by omega
        subst hnat
        exact hnd.1 hx2
  exact haux (List.range a) List.nodup_range

def allTileCells (P : List Cell) (gs : List GridIso) : List Cell :=
  gs.flatMap fun g => P.map g.apply

private theorem allTileCells_length (P : List Cell) (gs : List GridIso) :
    (allTileCells P gs).length = gs.length * P.length := by
  unfold allTileCells
  induction gs with
  | nil => simp
  | cons g tl ih =>
    simp [List.flatMap_cons, ih, Nat.succ_mul, Nat.add_comm]

/-! ### Part 1: Explicit 6-copy pure-rotation tiling of R(12, 19) -/

def witnessIsos : List GridIso :=
  [ ⟨.r0,    0,  0⟩,  -- A: (x, y)
    ⟨.r180, 11, 18⟩,  -- B: (11 - x, 18 - y)
    ⟨.r90,  11,  2⟩,  -- C: (11 - y, x + 2)
    ⟨.r90,   5,  4⟩,  -- D: (5 - y, x + 4)
    ⟨.r270,  6, 14⟩,  -- E: (y + 6, 14 - x)
    ⟨.r270,  0, 16⟩ ] -- F: (y, 16 - x)

private def witnessInRectB : Bool :=
  witnessIsos.all fun g => P38.all fun c =>
    let p := g.apply c
    decide (0 ≤ p.1 ∧ p.1 < 12 ∧ 0 ≤ p.2 ∧ p.2 < 19)

private def coverColB (x : Nat) : Bool :=
  (List.range 19).all fun (y : Nat) =>
    witnessIsos.any fun g => P38.any fun p => decide (g.apply p = ((x : Int), (y : Int)))

private theorem witness_inRect_ok : witnessInRectB = true := by decide
private theorem witness_col0 : coverColB 0 = true := by decide
private theorem witness_col1 : coverColB 1 = true := by decide
private theorem witness_col2 : coverColB 2 = true := by decide
private theorem witness_col3 : coverColB 3 = true := by decide
private theorem witness_col4 : coverColB 4 = true := by decide
private theorem witness_col5 : coverColB 5 = true := by decide
private theorem witness_col6 : coverColB 6 = true := by decide
private theorem witness_col7 : coverColB 7 = true := by decide
private theorem witness_col8 : coverColB 8 = true := by decide
private theorem witness_col9 : coverColB 9 = true := by decide
private theorem witness_col10 : coverColB 10 = true := by decide
private theorem witness_col11 : coverColB 11 = true := by decide

private theorem witness_cover_all (x : Nat) (hx : x < 12) : coverColB x = true := by
  have hx' : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨
             x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 := by omega
  rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact witness_col0
  · exact witness_col1
  · exact witness_col2
  · exact witness_col3
  · exact witness_col4
  · exact witness_col5
  · exact witness_col6
  · exact witness_col7
  · exact witness_col8
  · exact witness_col9
  · exact witness_col10
  · exact witness_col11

/-- If `allTileCells P gs` is Nodup, then distinct indices in `gs` have disjoint images. -/
private theorem disjoint_of_allTileCells_nodup {P : List Cell} :
    ∀ (gs : List GridIso), (allTileCells P gs).Nodup →
      ∀ (i j : Nat) (hi : i < gs.length) (hj : j < gs.length), i ≠ j →
        ∀ c₁ ∈ P, ∀ c₂ ∈ P, (gs[i]).apply c₁ ≠ (gs[j]).apply c₂
  | [], _, i, _, hi, _, _, _, _, _, _ => by cases hi
  | g :: tl, hnd, i, j, hi, hj, hne, c₁, hc₁, c₂, hc₂ => by
    simp only [allTileCells, List.flatMap_cons] at hnd
    rw [List.nodup_append] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j' =>
        intro heq
        have h1 : g.apply c₁ ∈ P.map g.apply := List.mem_map.mpr ⟨c₁, hc₁, rfl⟩
        have hj' : j' < tl.length := Nat.lt_of_succ_lt_succ hj
        have h2 : (tl[j']).apply c₂ ∈ allTileCells P tl :=
          List.mem_flatMap.mpr ⟨tl[j'], List.getElem_mem hj', List.mem_map.mpr ⟨c₂, hc₂, rfl⟩⟩
        exact hnd.2.2 _ h1 _ h2 heq
    | succ i' =>
      cases j with
      | zero =>
        intro heq
        have h1 : g.apply c₂ ∈ P.map g.apply := List.mem_map.mpr ⟨c₂, hc₂, rfl⟩
        have hi' : i' < tl.length := Nat.lt_of_succ_lt_succ hi
        have h2 : (tl[i']).apply c₁ ∈ allTileCells P tl :=
          List.mem_flatMap.mpr ⟨tl[i'], List.getElem_mem hi', List.mem_map.mpr ⟨c₁, hc₁, rfl⟩⟩
        exact hnd.2.2 _ h1 _ h2 heq.symm
      | succ j' =>
        exact disjoint_of_allTileCells_nodup tl hnd.2.1 i' j'
          (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (by omega) c₁ hc₁ c₂ hc₂

theorem p38_tiles_12x19_rotations :
    ∃ gs : List GridIso, gs.length = 6 ∧ (∀ g ∈ gs, g.sym.isRotation) ∧ Tiling P38 12 19 gs := by
  have hcover : ∀ c, InRect 12 19 c → ∃ g ∈ witnessIsos, ∃ p ∈ P38, g.apply p = c := by
    intro c hc
    have hxn : c.1.toNat < 12 := by unfold InRect at hc; omega
    have hyn : c.2.toNat < 19 := by unfold InRect at hc; omega
    have h1 := List.all_eq_true.mp (witness_cover_all c.1.toNat hxn) c.2.toNat (List.mem_range.mpr hyn)
    rcases List.any_eq_true.mp h1 with ⟨g, hg, h2⟩
    rcases List.any_eq_true.mp h2 with ⟨p, hp, h3⟩
    have hceq : ((c.1.toNat : Int), (c.2.toNat : Int)) = c :=
      Prod.ext (Int.toNat_of_nonneg hc.1) (Int.toNat_of_nonneg hc.2.2.1)
    exact ⟨g, hg, p, hp, (of_decide_eq_true h3).trans hceq⟩
  have hnd_all : (allTileCells P38 witnessIsos).Nodup := by
    apply nodup_of_surj_eq_len (rectCells 12 19) (allTileCells P38 witnessIsos) (rectCells_nodup 12 19)
    · intro c hc
      rcases hcover c ((mem_rectCells_iff 12 19 c).mp hc) with ⟨g, hg, p, hp, heq⟩
      exact List.mem_flatMap.mpr ⟨g, hg, List.mem_map.mpr ⟨p, hp, heq⟩⟩
    · rw [allTileCells_length, rectCells_length, p38_length]; decide
  refine ⟨witnessIsos, rfl, ?_, ?_, disjoint_of_allTileCells_nodup witnessIsos hnd_all, hcover⟩
  · intro g hg
    simp [witnessIsos] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  · intro g hg c hc
    have h := List.all_eq_true.mp witness_inRect_ok g hg
    have h2 := List.all_eq_true.mp h c hc
    exact of_decide_eq_true h2

/-! ### Part 2: Pure-kernel proof that no k-copy tiling exists for 1 ≤ k ≤ 5 (full D₄) -/

private theorem nodup_of_tiling {P : List Cell} {a b : Nat} {gs : List GridIso}
    (hp : P.Nodup) (ht : Tiling P a b gs) : (allTileCells P gs).Nodup := by
  suffices ∀ (L : List GridIso),
      (∀ (i j : Nat) (hi : i < L.length) (hj : j < L.length), i ≠ j →
         ∀ c₁ ∈ P, ∀ c₂ ∈ P, (L[i]).apply c₁ ≠ (L[j]).apply c₂) →
      (allTileCells P L).Nodup from this gs ht.disjoint
  intro L
  induction L with
  | nil => intro _; simp [allTileCells]
  | cons g tl ih =>
    intro hdisj
    simp only [allTileCells, List.flatMap_cons]
    rw [List.nodup_append]
    refine ⟨nodup_map_inj g.apply (fun _ _ h => g.apply_inj h) hp, ?_, ?_⟩
    · apply ih
      intro i j hi hj hne c₁ hc₁ c₂ hc₂
      exact hdisj (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (by omega) c₁ hc₁ c₂ hc₂
    · intro x hx y hy hxy
      subst hxy
      rcases List.mem_map.mp hx with ⟨c₁, hc₁, rfl⟩
      rcases List.mem_flatMap.mp hy with ⟨g', hg', hy'⟩
      rcases List.mem_map.mp hy' with ⟨c₂, hc₂, heq⟩
      rcases List.getElem_of_mem hg' with ⟨j, hj, rfl⟩
      exact hdisj 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) (by omega) c₁ hc₁ c₂ hc₂ heq.symm

theorem sumNat_eq_countP_flatMap {α β : Type} (L : List α) (F : α → List β) (Q : β → Bool) :
    (L.flatMap F).countP Q = sumNat L (fun x => (F x).countP Q) := by
  induction L with
  | nil => simp [sumNat]
  | cons a tl ih =>
    simp [List.flatMap_cons, List.countP_append, sumNat, ih]

theorem tiling_countP_eq {P : List Cell} {a b : Nat} {gs : List GridIso}
    (hp : P.Nodup) (ht : Tiling P a b gs) (Q : Cell → Bool) :
    sumNat gs (fun g => (P.map g.apply).countP Q) = (rectCells a b).countP Q := by
  rw [← sumNat_eq_countP_flatMap, List.countP_eq_length_filter, List.countP_eq_length_filter]
  apply nodup_length_eq
  · exact (nodup_of_tiling hp ht).filter Q
  · exact (rectCells_nodup a b).filter Q
  · intro c
    simp only [List.mem_filter, List.mem_flatMap, List.mem_map, mem_rectCells_iff]
    constructor
    · rintro ⟨⟨g, hg, p, hp', rfl⟩, hq⟩
      exact ⟨ht.inRect g hg p hp', hq⟩
    · rintro ⟨hrec, hq⟩
      rcases ht.cover c hrec with ⟨g, hg, p, hp', rfl⟩
      exact ⟨⟨g, hg, p, hp', rfl⟩, hq⟩

theorem tiling_area_eq {P : List Cell} {a b : Nat} {gs : List GridIso}
    (hp : P.Nodup) (ht : Tiling P a b gs) :
    gs.length * P.length = a * b := by
  rw [← allTileCells_length P gs, ← rectCells_length a b]
  apply nodup_length_eq
  · exact nodup_of_tiling hp ht
  · exact rectCells_nodup a b
  · intro c
    simp only [allTileCells, List.mem_flatMap, List.mem_map, mem_rectCells_iff]
    constructor
    · rintro ⟨g, hg, p, hp', rfl⟩; exact ht.inRect g hg p hp'
    · intro hrec; exact ht.cover c hrec

def Sym.isHorizontal : Sym → Prop
  | .r0 | .r180 | .f0 | .f180 => True
  | .r90 | .r270 | .f90 | .f270 => False

private theorem p38_mem_00 : ((0 : Int), (0 : Int)) ∈ P38 := by decide
private theorem p38_mem_11_0 : ((11 : Int), (0 : Int)) ∈ P38 := by decide
private theorem p38_mem_0_4 : ((0 : Int), (4 : Int)) ∈ P38 := by decide

theorem p38_box_bounds {a b : Nat} (g : GridIso)
    (hin : ∀ c ∈ P38, InRect a b (g.apply c)) :
    (g.sym.isHorizontal ∧ 12 ≤ a ∧ 5 ≤ b) ∨ (¬ g.sym.isHorizontal ∧ 5 ≤ a ∧ 12 ≤ b) := by
  have h00 := hin (0, 0) p38_mem_00
  have h11 := hin (11, 0) p38_mem_11_0
  have h04 := hin (0, 4) p38_mem_0_4
  rcases g with ⟨s, tx, ty⟩
  cases s <;>
    simp only [GridIso.apply, Sym.apply, InRect, Sym.isHorizontal] at h00 h11 h04 ⊢
  · left; exact ⟨trivial, by omega, by omega⟩
  · right; exact ⟨fun h => h, by omega, by omega⟩
  · left; exact ⟨trivial, by omega, by omega⟩
  · right; exact ⟨fun h => h, by omega, by omega⟩
  · left; exact ⟨trivial, by omega, by omega⟩
  · right; exact ⟨fun h => h, by omega, by omega⟩
  · left; exact ⟨trivial, by omega, by omega⟩
  · right; exact ⟨fun h => h, by omega, by omega⟩

def inMidBand (c : Cell) : Bool := decide (7 ≤ c.2 ∧ c.2 ≤ 11)
def inEndRows (c : Cell) : Bool := decide (c.2 = 0 ∨ c.2 = 18)

private theorem p38_vert_mid_check :
    ([Sym.r90, Sym.r270, Sym.f90, Sym.f270].all fun s =>
      (List.range 8).all fun (oy : Nat) =>
        let baseY : Int := match s with
          | .r90  | .f90  => (oy : Int)
          | .r270 | .f270 => (oy : Int) + 11
          | _ => 0
        let g : GridIso := ⟨s, 0, baseY⟩
        let mid := (P38.map g.apply).countP inMidBand
        let ends := (P38.map g.apply).countP inEndRows
        decide (10 ≤ mid ∧ (mid = 10 → ends = 5))) = true := by decide

private theorem countP_inMidBand_tx_indep (s : Sym) (tx ty : Int) :
    (P38.map (GridIso.mk s tx ty).apply).countP inMidBand =
    (P38.map (GridIso.mk s 0 ty).apply).countP inMidBand := by
  simp only [List.countP_map]
  rfl

private theorem countP_inEndRows_tx_indep (s : Sym) (tx ty : Int) :
    (P38.map (GridIso.mk s tx ty).apply).countP inEndRows =
    (P38.map (GridIso.mk s 0 ty).apply).countP inEndRows := by
  simp only [List.countP_map]
  rfl

private theorem p38_vert_mid_lemma {a : Nat} (ha : a ≤ 10) (g : GridIso)
    (hin : ∀ c ∈ P38, InRect a 19 (g.apply c)) :
    10 ≤ (P38.map g.apply).countP inMidBand ∧
    ((P38.map g.apply).countP inMidBand = 10 → (P38.map g.apply).countP inEndRows = 5) := by
  have hbox := p38_box_bounds g hin
  have hnotH : ¬ g.sym.isHorizontal := by
    rcases hbox with ⟨_, h12, _⟩ | ⟨hnh, _, _⟩
    · omega
    · exact hnh
  have h00 := hin (0, 0) p38_mem_00
  have h11 := hin (11, 0) p38_mem_11_0
  rcases g with ⟨s, tx, ty⟩
  rw [countP_inMidBand_tx_indep, countP_inEndRows_tx_indep]
  cases s with
  | r0 | r180 | f0 | f180 => exact absurd trivial hnotH
  | r90 =>
    simp only [GridIso.apply, Sym.apply, InRect] at h00 h11
    have hoy : ty.toNat < 8 := by omega
    have hty : (ty.toNat : Int) = ty := by omega
    have h1 := List.all_eq_true.mp p38_vert_mid_check Sym.r90 (by simp)
    have h2 := List.all_eq_true.mp h1 ty.toNat (List.mem_range.mpr hoy)
    have h3 := of_decide_eq_true h2
    dsimp only at h3
    rw [hty] at h3
    exact h3
  | f90 =>
    simp only [GridIso.apply, Sym.apply, InRect] at h00 h11
    have hoy : ty.toNat < 8 := by omega
    have hty : (ty.toNat : Int) = ty := by omega
    have h1 := List.all_eq_true.mp p38_vert_mid_check Sym.f90 (by simp)
    have h2 := List.all_eq_true.mp h1 ty.toNat (List.mem_range.mpr hoy)
    have h3 := of_decide_eq_true h2
    dsimp only at h3
    rw [hty] at h3
    exact h3
  | r270 =>
    simp only [GridIso.apply, Sym.apply, InRect] at h00 h11
    have hoy : (ty - 11).toNat < 8 := by omega
    have hty : ((ty - 11).toNat : Int) + 11 = ty := by omega
    have h1 := List.all_eq_true.mp p38_vert_mid_check Sym.r270 (by simp)
    have h2 := List.all_eq_true.mp h1 (ty - 11).toNat (List.mem_range.mpr hoy)
    have h3 := of_decide_eq_true h2
    dsimp only at h3
    rw [hty] at h3
    exact h3
  | f270 =>
    simp only [GridIso.apply, Sym.apply, InRect] at h00 h11
    have hoy : (ty - 11).toNat < 8 := by omega
    have hty : ((ty - 11).toNat : Int) + 11 = ty := by omega
    have h1 := List.all_eq_true.mp p38_vert_mid_check Sym.f270 (by simp)
    have h2 := List.all_eq_true.mp h1 (ty - 11).toNat (List.mem_range.mpr hoy)
    have h3 := of_decide_eq_true h2
    dsimp only at h3
    rw [hty] at h3
    exact h3

private theorem sumNat_ge_const {α : Type} (L : List α) (f : α → Nat) (c : Nat)
    (h : ∀ x ∈ L, c ≤ f x) : L.length * c ≤ sumNat L f := by
  induction L with
  | nil => simp [sumNat]
  | cons a tl ih =>
    have ha := h a (by simp)
    have htl := ih (fun x hx => h x (by simp [hx]))
    have hsp : sumNat (a :: tl) f = f a + sumNat tl f := by simp [sumNat]
    rw [hsp, List.length_cons, Nat.succ_mul]
    omega

private theorem sumNat_eq_const_imp {α : Type} (L : List α) (f : α → Nat) (c : Nat)
    (hge : ∀ x ∈ L, c ≤ f x) (heq : sumNat L f = L.length * c) :
    ∀ x ∈ L, f x = c := by
  induction L with
  | nil => intro x hx; cases hx
  | cons a tl ih =>
    have ha := hge a (by simp)
    have htl_ge := sumNat_ge_const tl f c (fun x hx => hge x (by simp [hx]))
    have hsp : sumNat (a :: tl) f = f a + sumNat tl f := by simp [sumNat]
    rw [hsp, List.length_cons, Nat.succ_mul] at heq
    have hfa : f a = c := by omega
    have htl_eq : sumNat tl f = tl.length * c := by omega
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact hfa
    · exact ih (fun y hy => hge y (by simp [hy])) htl_eq x hxt

private theorem sumNat_const {α : Type} (L : List α) (f : α → Nat) (c : Nat)
    (h : ∀ x ∈ L, f x = c) : sumNat L f = L.length * c := by
  induction L with
  | nil => simp [sumNat]
  | cons hd tl ih =>
    have hsp : sumNat (hd :: tl) f = f hd + sumNat tl f := by simp [sumNat]
    rw [hsp, h hd (by simp), ih (fun x hx => h x (by simp [hx])), List.length_cons, Nat.succ_mul]
    omega

private theorem rectCells_countP_mid' (a : Nat) :
    (rectCells a 19).countP inMidBand = a * 5 := by
  unfold rectCells
  rw [sumNat_eq_countP_flatMap, sumNat_const _ _ 5, List.length_range]
  intro (x : Nat) _
  have h0 : ((List.range 19).map fun (y : Nat) => ((0 : Int), (y : Int))).countP inMidBand = 5 := by decide
  have heq : ((List.range 19).map fun (y : Nat) => ((x : Int), (y : Int))).countP inMidBand =
             ((List.range 19).map fun (y : Nat) => ((0 : Int), (y : Int))).countP inMidBand := by
    simp only [List.countP_map]; congr 1
  rw [heq, h0]

private theorem rectCells_countP_ends (a : Nat) :
    (rectCells a 19).countP inEndRows = a * 2 := by
  unfold rectCells
  rw [sumNat_eq_countP_flatMap, sumNat_const _ _ 2, List.length_range]
  intro (x : Nat) _
  have h0 : ((List.range 19).map fun (y : Nat) => ((0 : Int), (y : Int))).countP inEndRows = 2 := by decide
  have heq : ((List.range 19).map fun (y : Nat) => ((x : Int), (y : Int))).countP inEndRows =
             ((List.range 19).map fun (y : Nat) => ((0 : Int), (y : Int))).countP inEndRows := by
    simp only [List.countP_map]; congr 1
  rw [heq, h0]

/-- Unified 4-line contradiction for R(2k, 19) with k ∈ {3, 4, 5}. -/
theorem no_tiling_2k_19 {k : Nat} (hk1 : 1 ≤ k) (hk5 : k ≤ 5) (gs : List GridIso)
    (hlen : gs.length = k) (ht : Tiling P38 (2 * k) 19 gs) : False := by
  have ha : 2 * k ≤ 10 := by omega
  have hmid_all : ∀ g ∈ gs, 10 ≤ (P38.map g.apply).countP inMidBand :=
    fun g hg => (p38_vert_mid_lemma ha g (ht.inRect g hg)).1
  have hmid_sum : sumNat gs (fun g => (P38.map g.apply).countP inMidBand) = gs.length * 10 := by
    rw [tiling_countP_eq p38_nodup ht inMidBand, rectCells_countP_mid', hlen]; omega
  have hmid_eq : ∀ g ∈ gs, (P38.map g.apply).countP inMidBand = 10 :=
    sumNat_eq_const_imp gs _ 10 hmid_all hmid_sum
  have hends_all : ∀ g ∈ gs, (P38.map g.apply).countP inEndRows = 5 :=
    fun g hg => (p38_vert_mid_lemma ha g (ht.inRect g hg)).2 (hmid_eq g hg)
  have hends_sum : sumNat gs (fun g => (P38.map g.apply).countP inEndRows) = gs.length * 5 :=
    sumNat_const gs _ 5 hends_all
  rw [tiling_countP_eq p38_nodup ht inEndRows, rectCells_countP_ends, hlen] at hends_sum
  omega

/-- Exclusion of R(5, 38) with k = 5. -/
def onRow (r : Int) (c : Cell) : Bool := decide (c.2 = r)

private theorem p38_vert_row0_check :
    ([Sym.r90, Sym.r270, Sym.f90, Sym.f270].all fun s =>
      (List.range 27).all fun (oy : Nat) =>
        let baseY : Int := match s with
          | .r90  | .f90  => (oy : Int)
          | .r270 | .f270 => (oy : Int) + 11
          | _ => 0
        let g : GridIso := ⟨s, 0, baseY⟩
        let r0 := (P38.map g.apply).countP (onRow 0)
        let r1 := (P38.map g.apply).countP (onRow 1)
        decide ((r0 = 0 ∨ r0 = 2 ∨ r0 = 5) ∧ (r0 = 5 → r1 = 4) ∧ (r0 = 0 → (r1 = 0 ∨ r1 = 2 ∨ r1 = 5)))) = true := by
  decide

private theorem countP_onRow_tx_indep (r : Int) (s : Sym) (tx ty : Int) :
    (P38.map (GridIso.mk s tx ty).apply).countP (onRow r) =
    (P38.map (GridIso.mk s 0 ty).apply).countP (onRow r) := by
  simp only [List.countP_map]
  rfl

private theorem p38_vert_row01_lemma (g : GridIso)
    (hin : ∀ c ∈ P38, InRect 5 38 (g.apply c)) :
    let r0 := (P38.map g.apply).countP (onRow 0)
    let r1 := (P38.map g.apply).countP (onRow 1)
    (r0 = 0 ∨ r0 = 2 ∨ r0 = 5) ∧ (r0 = 5 → r1 = 4) ∧ (r0 = 0 → (r1 = 0 ∨ r1 = 2 ∨ r1 = 5)) := by
  have hbox := p38_box_bounds g hin
  have hnotH : ¬ g.sym.isHorizontal := by
    rcases hbox with ⟨_, h12, _⟩ | ⟨hnh, _, _⟩
    · omega
    · exact hnh
  have h00 := hin (0, 0) p38_mem_00
  have h11 := hin (11, 0) p38_mem_11_0
  rcases g with ⟨s, tx, ty⟩
  dsimp only
  rw [countP_onRow_tx_indep 0, countP_onRow_tx_indep 1]
  cases s with
  | r0 | r180 | f0 | f180 => exact absurd trivial hnotH
  | r90 =>
    simp only [GridIso.apply, Sym.apply, InRect] at h00 h11
    have hoy : ty.toNat < 27 := by omega
    have hty : (ty.toNat : Int) = ty := by omega
    have h1 := List.all_eq_true.mp p38_vert_row0_check Sym.r90 (by simp)
    have h2 := List.all_eq_true.mp h1 ty.toNat (List.mem_range.mpr hoy)
    have h3 := of_decide_eq_true h2
    dsimp only at h3
    rw [hty] at h3
    exact h3
  | f90 =>
    simp only [GridIso.apply, Sym.apply, InRect] at h00 h11
    have hoy : ty.toNat < 27 := by omega
    have hty : (ty.toNat : Int) = ty := by omega
    have h1 := List.all_eq_true.mp p38_vert_row0_check Sym.f90 (by simp)
    have h2 := List.all_eq_true.mp h1 ty.toNat (List.mem_range.mpr hoy)
    have h3 := of_decide_eq_true h2
    dsimp only at h3
    rw [hty] at h3
    exact h3
  | r270 =>
    simp only [GridIso.apply, Sym.apply, InRect] at h00 h11
    have hoy : (ty - 11).toNat < 27 := by omega
    have hty : ((ty - 11).toNat : Int) + 11 = ty := by omega
    have h1 := List.all_eq_true.mp p38_vert_row0_check Sym.r270 (by simp)
    have h2 := List.all_eq_true.mp h1 (ty - 11).toNat (List.mem_range.mpr hoy)
    have h3 := of_decide_eq_true h2
    dsimp only at h3
    rw [hty] at h3
    exact h3
  | f270 =>
    simp only [GridIso.apply, Sym.apply, InRect] at h00 h11
    have hoy : (ty - 11).toNat < 27 := by omega
    have hty : ((ty - 11).toNat : Int) + 11 = ty := by omega
    have h1 := List.all_eq_true.mp p38_vert_row0_check Sym.f270 (by simp)
    have h2 := List.all_eq_true.mp h1 (ty - 11).toNat (List.mem_range.mpr hoy)
    have h3 := of_decide_eq_true h2
    dsimp only at h3
    rw [hty] at h3
    exact h3

private theorem rectCells_countP_row (r : Int) (hr0 : 0 ≤ r) (hr38 : r < 38) :
    (rectCells 5 38).countP (onRow r) = 5 := by
  unfold rectCells
  rw [sumNat_eq_countP_flatMap, sumNat_const _ _ 1, List.length_range]
  intro (x : Nat) _
  have hcol : ∀ r' : Fin 38, ((List.range 38).map fun (y : Nat) => ((0 : Int), (y : Int))).countP (onRow (r'.1 : Int)) = 1 := by
    decide
  have hrn : r.toNat < 38 := by omega
  have hreq : (r.toNat : Int) = r := Int.toNat_of_nonneg hr0
  have h0 := hcol ⟨r.toNat, hrn⟩
  rw [hreq] at h0
  have heq : ((List.range 38).map fun (y : Nat) => ((x : Int), (y : Int))).countP (onRow r) =
             ((List.range 38).map fun (y : Nat) => ((0 : Int), (y : Int))).countP (onRow r) := by
    simp only [List.countP_map]; congr 1
  rw [heq, h0]

private theorem sum_02_even {α : Type} (L : List α) (f : α → Nat)
    (h : ∀ x ∈ L, f x = 0 ∨ f x = 2) : sumNat L f % 2 = 0 := by
  induction L with
  | nil => simp [sumNat]
  | cons a tl ih =>
    have ha := h a (by simp)
    have htl := ih (fun x hx => h x (by simp [hx]))
    simp only [sumNat, List.map_cons, List.sum_cons] at htl ⊢
    omega

private theorem sum_025_ne_1 {α : Type} (L : List α) (f : α → Nat)
    (h : ∀ x ∈ L, f x = 0 ∨ f x = 2 ∨ f x = 5) : sumNat L f ≠ 1 := by
  induction L with
  | nil => simp [sumNat]
  | cons a tl ih =>
    have ha := h a (by simp)
    have htl := ih (fun x hx => h x (by simp [hx]))
    simp only [sumNat, List.map_cons, List.sum_cons] at htl ⊢
    omega

private theorem exists_5_of_sum_5 {α : Type} (L : List α) (f : α → Nat)
    (h : ∀ x ∈ L, f x = 0 ∨ f x = 2 ∨ f x = 5) (hsum : sumNat L f = 5) :
    ∃ L1 a L2, L = L1 ++ a :: L2 ∧ f a = 5 ∧ (∀ x ∈ L1, f x = 0) ∧ (∀ x ∈ L2, f x = 0) := by
  induction L with
  | nil => simp [sumNat] at hsum
  | cons a tl ih =>
    have ha := h a (by simp)
    have hsplit : sumNat (a :: tl) f = f a + sumNat tl f := by simp [sumNat]
    rw [hsplit] at hsum
    rcases ha with h0 | h2 | h5
    · have htl5 : sumNat tl f = 5 := by omega
      rcases ih (fun x hx => h x (by simp [hx])) htl5 with ⟨L1, b, L2, rfl, hb, h1, h2'⟩
      refine ⟨a :: L1, b, L2, rfl, hb, ?_, h2'⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx1
      · exact h0
      · exact h1 x hx1
    · have htl3 : sumNat tl f = 3 := by omega
      have htl02 : ∀ x ∈ tl, f x = 0 ∨ f x = 2 := by
        intro x hx
        rcases h x (by simp [hx]) with hx0 | hx2 | hx5
        · exact Or.inl hx0
        · exact Or.inr hx2
        · have hle : f x ≤ sumNat tl f := mem_le_sum (List.mem_map.mpr ⟨x, hx, rfl⟩)
          omega
      have hev := sum_02_even tl f htl02
      omega
    · have htl0 : sumNat tl f = 0 := by omega
      refine ⟨[], a, tl, rfl, h5, by simp, ?_⟩
      intro x hx
      have hle : f x ≤ sumNat tl f := mem_le_sum (List.mem_map.mpr ⟨x, hx, rfl⟩)
      omega

theorem no_tiling_5_38 (gs : List GridIso) (ht : Tiling P38 5 38 gs) : False := by
  have hsum0 : sumNat gs (fun g => (P38.map g.apply).countP (onRow 0)) = 5 := by
    rw [tiling_countP_eq p38_nodup ht (onRow 0), rectCells_countP_row 0 (by omega) (by omega)]
  have hall0 : ∀ g ∈ gs,
      (P38.map g.apply).countP (onRow 0) = 0 ∨
      (P38.map g.apply).countP (onRow 0) = 2 ∨
      (P38.map g.apply).countP (onRow 0) = 5 :=
    fun g hg => (p38_vert_row01_lemma g (ht.inRect g hg)).1
  rcases exists_5_of_sum_5 gs _ hall0 hsum0 with ⟨L1, gstar, L2, hgs, hgstar5, hL1, hL2⟩
  have hsum1 : sumNat gs (fun g => (P38.map g.apply).countP (onRow 1)) = 5 := by
    rw [tiling_countP_eq p38_nodup ht (onRow 1), rectCells_countP_row 1 (by omega) (by omega)]
  have hgstar_mem : gstar ∈ gs := by rw [hgs]; simp
  have hgstar_r1 : (P38.map gstar.apply).countP (onRow 1) = 4 :=
    (p38_vert_row01_lemma gstar (ht.inRect gstar hgstar_mem)).2.1 hgstar5
  have hrest_in : ∀ g ∈ L1 ++ L2,
      (P38.map g.apply).countP (onRow 1) = 0 ∨
      (P38.map g.apply).countP (onRow 1) = 2 ∨
      (P38.map g.apply).countP (onRow 1) = 5 := by
    intro g hg
    have hg_gs : g ∈ gs := by
      rw [hgs]
      rcases List.mem_append.mp hg with h1 | h2
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
    have hr0 : (P38.map g.apply).countP (onRow 0) = 0 := by
      rcases List.mem_append.mp hg with h1 | h2
      · exact hL1 g h1
      · exact hL2 g h2
    exact (p38_vert_row01_lemma g (ht.inRect g hg_gs)).2.2 hr0
  have hsplit : sumNat gs (fun g => (P38.map g.apply).countP (onRow 1)) =
      sumNat (L1 ++ L2) (fun g => (P38.map g.apply).countP (onRow 1)) +
      (P38.map gstar.apply).countP (onRow 1) := by
    rw [hgs]
    simp [sumNat, List.map_append, List.sum_append]
    omega
  have hrest_eq1 : sumNat (L1 ++ L2) (fun g => (P38.map g.apply).countP (onRow 1)) = 1 := by omega
  exact sum_025_ne_1 (L1 ++ L2) _ hrest_in hrest_eq1

/-- Complete divisor classification for a * b = 38 * k, 1 ≤ k ≤ 5, 5 ≤ a ≤ b, 12 ≤ b. -/
private theorem factor_cases (a b k : Nat)
    (hk1 : 1 ≤ k) (hk5 : k ≤ 5) (ha5 : 5 ≤ a) (hab : a ≤ b) (hb12 : 12 ≤ b)
    (hprod : k * 38 = a * b) :
    (k = 3 ∧ a = 6 ∧ b = 19) ∨
    (k = 4 ∧ a = 8 ∧ b = 19) ∨
    (k = 5 ∧ a = 5 ∧ b = 38) ∨
    (k = 5 ∧ a = 10 ∧ b = 19) := by
  have ha13 : a ≤ 13 := by
    match Nat.lt_or_ge a 14 with
    | Or.inl h => omega
    | Or.inr h =>
      have : 14 * 14 ≤ a * b := Nat.mul_le_mul h (by omega)
      omega
  have hk_or : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  have ha_or : a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 := by omega
  rcases hk_or with rfl | rfl | rfl | rfl | rfl <;>
    rcases ha_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    omega

/-- Main negative theorem: no rectangle R(a, b) is tiled by 1, 2, 3, 4, or 5 congruent
    copies of P38 (all 8 D₄ symmetries, reflections included). -/
theorem p38_no_tiling_lt_6 (a b : Nat) (gs : List GridIso)
    (hk1 : 1 ≤ gs.length) (hk5 : gs.length ≤ 5) (ht : Tiling P38 a b gs) : False := by
  suffices hle : ∀ (a' b' : Nat) (gs' : List GridIso),
      1 ≤ gs'.length → gs'.length ≤ 5 → a' ≤ b' → Tiling P38 a' b' gs' → False by
    by_cases hab : a ≤ b
    · exact hle a b gs hk1 hk5 hab ht
    · exact hle b a (gs.map GridIso.swapAxes) (by simpa using hk1) (by simpa using hk5) (by omega) ht.transpose
  intro a' b' gs' hk1' hk5' hab' ht'
  have harea : gs'.length * 38 = a' * b' := by
    have := tiling_area_eq p38_nodup ht'
    simpa [p38_length] using this
  have hne : gs' ≠ [] := by intro h; simp [h] at hk1'
  rcases List.exists_mem_of_ne_nil gs' hne with ⟨g0, hg0⟩
  have hbox := p38_box_bounds g0 (ht'.inRect g0 hg0)
  have ha5 : 5 ≤ a' := by rcases hbox with ⟨_, h12, h5⟩ | ⟨_, h5, h12⟩ <;> omega
  have hb12 : 12 ≤ b' := by rcases hbox with ⟨_, h12, h5⟩ | ⟨_, h5, h12⟩ <;> omega
  rcases factor_cases a' b' gs'.length hk1' hk5' ha5 hab' hb12 harea with
    ⟨hk, ha, hb⟩ | ⟨hk, ha, hb⟩ | ⟨hk, ha, hb⟩ | ⟨hk, ha, hb⟩
  · subst ha hb; exact no_tiling_2k_19 (by omega) (by omega) gs' hk ht'
  · subst ha hb; exact no_tiling_2k_19 (by omega) (by omega) gs' hk ht'
  · subst ha hb; exact no_tiling_5_38 gs' ht'
  · subst ha hb; exact no_tiling_2k_19 (by omega) (by omega) gs' hk ht'

/-- Non-rectangularity of `P38` (no single congruent copy tiles any rectangle). -/
theorem p38_non_rectangular (a b : Nat) (g : GridIso) : ¬ Tiling P38 a b [g] :=
  p38_no_tiling_lt_6 a b [g] (by simp) (by simp)

/-- Theorem 1(i): `P38` is a 38-cell edge-connected, hole-free, non-rectangular polyomino
    with exact bounding box `[0, 12) × [0, 5)`. -/
theorem p38_part_i :
    P38.Nodup ∧ P38.length = 38 ∧ Connected P38 ∧ HoleFree P38 ∧
    BoundingBox P38 12 5 ∧ (∀ (a b : Nat) (g : GridIso), ¬ Tiling P38 a b [g]) :=
  ⟨p38_nodup, p38_length, p38_connected, p38_hole_free, p38_bounding_box, p38_non_rectangular⟩

/-- Full Theorem 1 stated directly for `P38`: parts (i), (ii), and (iii). -/
theorem p38_order_six :
    P38.Nodup ∧ P38.length = 38 ∧ Connected P38 ∧ HoleFree P38 ∧
    BoundingBox P38 12 5 ∧
    (∀ (a b : Nat) (g : GridIso), ¬ Tiling P38 a b [g]) ∧
    (∃ gs : List GridIso, gs.length = 6 ∧ (∀ g ∈ gs, g.sym.isRotation) ∧ Tiling P38 12 19 gs) ∧
    (∀ (a b : Nat) (gs : List GridIso), 1 ≤ gs.length → gs.length ≤ 5 → ¬ Tiling P38 a b gs) :=
  ⟨p38_nodup, p38_length, p38_connected, p38_hole_free, p38_bounding_box,
   p38_non_rectangular, p38_tiles_12x19_rotations, p38_no_tiling_lt_6⟩

/-- Existential form of Theorem 1, witnessed by `P38`. -/
theorem exists_order6_polyomino :
    ∃ P : List Cell,
      P.Nodup ∧ P.length = 38 ∧ Connected P ∧ HoleFree P ∧ BoundingBox P 12 5 ∧
      (∃ gs : List GridIso, gs.length = 6 ∧ (∀ g ∈ gs, g.sym.isRotation) ∧ Tiling P 12 19 gs) ∧
      (∀ (a b : Nat) (gs : List GridIso), 1 ≤ gs.length → gs.length ≤ 5 → ¬ Tiling P a b gs) :=
  ⟨P38, p38_nodup, p38_length, p38_connected, p38_hole_free, p38_bounding_box,
   p38_tiles_12x19_rotations, p38_no_tiling_lt_6⟩

/-- info: 'Order6.p38_part_i' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p38_part_i

/-- info: 'Order6.p38_tiles_12x19_rotations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p38_tiles_12x19_rotations

/-- info: 'Order6.p38_no_tiling_lt_6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p38_no_tiling_lt_6

/-- info: 'Order6.p38_order_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p38_order_six

/-- info: 'Order6.exists_order6_polyomino' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_order6_polyomino

end Order6
