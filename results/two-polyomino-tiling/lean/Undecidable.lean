import Encoding
import Tiling.Proofs.Undecidability

/-!
# One 2 x 2m rectangle of squares with edge rules: undecidable

Joins `tiles_iff_gapAssign` (`Encoding.lean`) to J. Stade's Lean theorem on gap assignments
(`JackStade/stick-tiling-lean`, Apache-2.0) and, through it, to the undecidability of Wang tiling
(`edemaine/lean-wang`).  `Input`, `Tiles` and `undecidable` are the statement.
-/

open StickPolyhex StickPolyhex.ABSim LeanWang Primrec

namespace SquareStick

/-- The input: `m`, a finite list of the allowed odd end contacts `(back, e2, same, q)`, and a finite
list of the allowed odd shifts `(true, n)` for `n` and `(false, n)` for `-n`. -/
abbrev Input := ℕ × List (Bool × Bool × Bool × ℕ) × List (Bool × ℕ)

/-- `(back, e2, same, q)` in the list: on the back (else the front) of a stick, an end e2 (else e1)
of a stick with the same (else the opposite) hand may stand at position `q`, that is on the
squares `2q + 1` and `2q + 2` counted from e1. -/
def allowed (I : Input) (back e2 same : Bool) (q : Int) : Prop :=
  ∃ n : ℕ, q = n ∧ (back, e2, same, n) ∈ I.2.1

/-- A stick whose front lies on the back of a stick with the same hand may be shifted by the odd number `d`,
counted in the direction from e1 to e2. -/
def shift (I : Input) (d : Int) : Prop :=
  ∃ n : ℕ, ((true, n) ∈ I.2.2 ∧ d = n) ∨ ((false, n) ∈ I.2.2 ∧ d = -(n : ℤ))

/-- The `2 x 2m` stick tiles the plane under the rules E0, E1, E2, the listed odd contacts and shifts, and with
sticks front to front only if they have the same hand. -/
def Tiles (I : Input) : Prop :=
  ∃ T : Stick → Prop, _root_.Tiling I.1 T ∧ Rules I.1 T ∧ Marks I.1 (allowed I) (shift I) T

/-! ### Stade's finite specification as a `Spec` -/

def toSpec (D : GapSpecData) : Spec where
  s := D.s
  v := D.v
  L i x := ∃ b ∈ D.Lval i.toNat, x = (b : ℤ)
  R i x := ∃ b ∈ D.Rval i.toNat, x = (b : ℤ)
  lo i := min 0 ((D.ilo i.toNat : ℤ) - D.v)
  hi i := max 0 ((D.ihi i.toNat : ℤ) - D.v)
  hs := by exact_mod_cast D.one_le_s
  hv := by exact_mod_cast D.one_le_v
  hL := by
    rintro i x ⟨b, hb, rfl⟩
    have := (D.mem_Lval).1 hb; exact ⟨by exact_mod_cast this.2.1, by exact_mod_cast this.2.2⟩
  hR := by
    rintro i x ⟨b, hb, rfl⟩
    have := (D.mem_Rval).1 hb; exact ⟨by exact_mod_cast this.2.1, by exact_mod_cast this.2.2⟩
  hlo i := by have := D.ilo_bounds i.toNat; have := D.one_le_v; omega
  hhi i := by have := D.ihi_bounds i.toNat; have := D.one_le_v; omega

theorem sg_eq (D : GapSpecData) (i : ℕ) : (toSpec D).sg i = (D.toGapSpec.sigma i : ℤ) := by
  have h : ((i : ℤ) = (D.s : ℤ)) ↔ i = D.s := by exact_mod_cast Iff.rfl
  simp only [Spec.sg, GapSpec.sigma, toSpec, GapSpecData.toGapSpec_s, h]
  split <;> simp

theorem assign_iff (D : GapSpecData) (h0 : ∀ k, D.toGapSpec.Imin k ≤ 0 ∧ 0 ≤ D.toGapSpec.Imax k) :
    Nonempty (GapAssignment D.toGapSpec) ↔ Nonempty (GapAssign (toSpec D)) := by
  have lo : ∀ k : ℕ, (toSpec D).lo k = D.toGapSpec.Imin k := by
    intro k; have := (h0 k).1
    simp only [toSpec, Int.toNat_natCast, GapSpecData.toGapSpec_Imin] at *; omega
  have hi : ∀ k : ℕ, (toSpec D).hi k = D.toGapSpec.Imax k := by
    intro k; have := (h0 k).2
    simp only [toSpec, Int.toNat_natCast, GapSpecData.toGapSpec_Imax] at *; omega
  constructor
  · rintro ⟨A⟩
    refine ⟨⟨fun r => (A.st r : ℤ), A.xv, A.yv, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro r; have := A.state_mem r; exact ⟨by exact_mod_cast this.1, Int.ofNat_le.2 this.2⟩
    · intro r; have := A.state_cycle (r + 1); rw [show r + 1 - 1 = r by omega] at this
      rw [sg_eq, this]
    · intro r k; have := A.x_mem r k; simpa [toSpec] using this
    · intro r k; have := A.y_mem r k; simpa [toSpec] using this
    · intro r k; have := A.value_sum (r + 1) k; rwa [show r + 1 - 1 = r by omega] at this
    · intro r k; have := A.interval (r + 1) k; rw [show r + 1 - 1 = r by omega] at this
      rw [lo, hi]; exact this
  · rintro ⟨B⟩
    have st : ∀ r, ((B.st r).toNat : ℤ) = B.st r := fun r =>
      Int.toNat_of_nonneg (by have := (B.st_mem r).1; omega)
    refine ⟨⟨fun r => (B.st r).toNat, B.x, B.y, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro r; have := B.st_mem r; have e := st r
      have h2 : B.st r ≤ (D.s : ℤ) := this.2
      constructor
      · omega
      · show (B.st r).toNat ≤ D.s; omega
    · intro r
      have := B.st_next (r - 1); rw [show r - 1 + 1 = r by omega, ← st r, sg_eq] at this
      rw [this]; simp
    · intro r k; have := B.x_mem r k; simpa [toSpec] using this
    · intro r k; have := B.y_mem r k; simpa [toSpec] using this
    · intro r k; have := B.sum (r - 1) k; rwa [show r - 1 + 1 = r by omega] at this
    · intro r k; have := B.interval (r - 1) k; rw [show r - 1 + 1 = r by omega] at this
      rw [← st (r - 1), lo, hi] at this; exact this

/-! ### Stade's intervals contain 0 -/

theorem match_zero (D : ABData) (g : ℤ → ℤ) (i : ℕ) :
    (D.matchData g i).lo ≤ 0 ∧ 0 ≤ (D.matchData g i).hi := by
  have hk := D.one_le_kz
  unfold ABData.matchData
  split_ifs <;> constructor <;> dsimp only <;> omega

theorem free₁_zero (D : ABData) (i : ℕ) : (D.freeData₁ i).lo ≤ 0 ∧ 0 ≤ (D.freeData₁ i).hi := by
  have hd := D.d_pos
  unfold ABData.freeData₁
  split_ifs <;> constructor <;> dsimp only <;> omega

theorem free₂_zero (D : ABData) (i : ℕ) : (D.freeData₂ i).lo ≤ 0 ∧ 0 ≤ (D.freeData₂ i).hi := by
  have hd := D.d_pos
  unfold ABData.freeData₂
  split_ifs <;> constructor <;> dsimp only <;> omega

theorem data_zero (D : ABData) (q : ℕ) : (D.data q).lo ≤ 0 ∧ 0 ≤ (D.data q).hi := by
  unfold ABData.data
  split_ifs
  · exact ⟨le_refl _, le_refl _⟩
  · exact match_zero _ _ _
  · exact match_zero _ _ _
  · exact free₁_zero _ _
  · exact match_zero _ _ _
  · exact match_zero _ _ _
  · exact free₂_zero _ _
  · exact ⟨le_refl _, le_refl _⟩

theorem reduce_zero (T : TileSet) (k : ℕ) : (reduceSpecData T).toGapSpec.Imin k ≤ 0 ∧
    0 ≤ (reduceSpecData T).toGapSpec.Imax k := by
  by_cases h : T = []
  · have e : (reduceSpecData T).toGapSpec = emptyGapSpec := by
      rw [reduceSpecData, if_pos h, emptySpecData_toGapSpec]
    rw [e]; exact ⟨le_refl _, le_refl _⟩
  · rw [reduceSpecData_toGapSpec h]; exact data_zero _ k

theorem reduce_correct (T : TileSet) :
    Nonempty (GapAssignment (reduceSpecData T).toGapSpec) ↔ TilesPlane T := by
  constructor
  · rintro ⟨A⟩; exact tilesPlane_of_stickTilesGrid (stickTilesGrid_of_gapAssignment A)
  · intro h; exact nonempty_gapAssignment_of_stickTilesGrid (stickTilesGrid_of_tilesPlane h)

/-! ### The list of marks -/

section
variable (D : GapSpecData)

def w : ℕ := 2 * D.v - 1
def W : ℕ := w D * (D.s - 1)
def Kn : ℕ := W D + 4 * D.v
def ln : ℕ := Kn D + 1 + W D + 2 * D.v

/-- Marks of bucket `i + 1`, position `j` in the bucket, back. -/
def backAt (i j : ℕ) : List (Bool × Bool × Bool × ℕ) :=
  (if j < Kn D + w D * i + D.v + (D.v - D.ilo (i+1)) then [(true, true, false, i * ln D + j)] else []) ++
  (if Kn D + w D * i + D.v ≤ j + (D.ihi (i+1) - D.v) then [(true, true, true, i * ln D + j)] else []) ++
  (if Kn D + w D * i + D.v ≤ j + (D.ihi (i+1) - D.v) then
    (if j ≤ Kn D + w D * i + D.v + (D.v - D.ilo (i+1)) then [(true, false, false, i * ln D + j)] else [])
    else [])

/-- The same on the front. -/
def frontAt (i j : ℕ) : List (Bool × Bool × Bool × ℕ) :=
  if j < Kn D + w D * (D.sigma (i+1) - 1) + D.v then
    [(false, true, true, (D.s - 1 - i) * ln D + j), (false, false, false, (D.s - 1 - i) * ln D + j)]
  else
    [(false, false, true, (D.s - 1 - i) * ln D + j), (false, true, false, (D.s - 1 - i) * ln D + j)]

def bucket (i : ℕ) : List (Bool × Bool × Bool × ℕ) :=
  ((D.Rval (i+1)).map fun y => (true, false, true, i * ln D + D.v - y)) ++
  ((D.Lval (i+1)).map fun x => (true, false, false, i * ln D + ln D + x - D.v - 1)) ++
  (List.range (ln D)).flatMap fun j => backAt D i j ++ frontAt D i j

def markList : List (Bool × Bool × Bool × ℕ) := (List.range D.s).flatMap (bucket D)

def shiftsAt (i : ℕ) : List (Bool × ℕ) :=
  ((D.Lval (i+1)).map fun x => (true, 2 * (i * ln D + ln D + x - D.v - 1) + 3)) ++
  ((D.Rval (i+1)).map fun y => (false, 2 * (D.s * ln D + 1) - 1 - 2 * (i * ln D + D.v - y)))

def shiftList : List (Bool × ℕ) := (List.range D.s).flatMap (shiftsAt D)

def toInput : Input := (D.s * ln D + 1, markList D, shiftList D)

theorem cast_w : (w D : ℤ) = 2 * (D.v : ℤ) - 1 := by have := D.one_le_v; unfold w; omega

theorem cast_wk (i : ℕ) : (toSpec D).wk ((i : ℤ) + 1) = (w D * i : ℕ) := by
  simp only [Spec.wk, toSpec]; push_cast [cast_w]; ring

theorem cast_W : (toSpec D).wk (toSpec D).s = (W D : ℕ) := by
  have h := D.one_le_s
  have := cast_wk D (D.s - 1)
  rw [show (((D.s - 1 : ℕ) : ℤ) + 1) = (D.s : ℤ) by omega] at this
  exact this

theorem cast_K : (toSpec D).K = (Kn D : ℕ) := by
  simp only [Spec.K, cast_W, Kn]; simp only [toSpec]; push_cast; ring

theorem cast_l : (toSpec D).l = (ln D : ℕ) := by
  simp only [Spec.l, cast_W, cast_K, ln]; simp only [toSpec]; push_cast; ring

theorem cast_bk (i : ℕ) : (toSpec D).bk ((i : ℤ) + 1) = (i * ln D : ℕ) := by
  simp only [Spec.bk, cast_l]; push_cast; ring

theorem cast_m : (toSpec D).m = (D.s * ln D + 1 : ℕ) := by
  simp only [Spec.m, Spec.M, cast_l]; simp only [toSpec]; push_cast; ring

/-- A state is `i + 1` with `i < s`. -/
theorem state {i : ℤ} (h1 : 1 ≤ i) (h2 : i ≤ (toSpec D).s) : ∃ n : ℕ, n < D.s ∧ i = (n : ℤ) + 1 := by
  have h2 : i ≤ (D.s : ℤ) := h2
  exact ⟨(i - 1).toNat, by omega, by omega⟩

theorem mem_markList (a b c : Bool) (n : ℕ) : (a, b, c, n) ∈ markList D ↔
    ∃ i < D.s, (∃ y ∈ D.Rval (i+1), (true, false, true, i * ln D + D.v - y) = (a, b, c, n)) ∨
      (∃ x ∈ D.Lval (i+1), (true, false, false, i * ln D + ln D + x - D.v - 1) = (a, b, c, n)) ∨
      ∃ j < ln D, (a, b, c, n) ∈ backAt D i j ∨ (a, b, c, n) ∈ frontAt D i j := by
  simp only [markList, bucket, List.mem_flatMap, List.mem_range, List.mem_append, List.mem_map,
    or_assoc]

theorem lo_eq (i : ℕ) : (toSpec D).lo ((i : ℤ) + 1) = -((D.v - D.ilo (i+1) : ℕ) : ℤ) := by
  simp only [toSpec, show ((i : ℤ) + 1).toNat = i + 1 by omega]; omega

theorem hi_eq (i : ℕ) : (toSpec D).hi ((i : ℤ) + 1) = ((D.ihi (i+1) - D.v : ℕ) : ℤ) := by
  simp only [toSpec, show ((i : ℤ) + 1).toNat = i + 1 by omega]; omega

theorem sg_cast (i : ℕ) : (toSpec D).wk ((toSpec D).sg ((i : ℤ) + 1)) =
    (w D * (D.sigma (i+1) - 1) : ℕ) := by
  have e := sg_eq D (i+1)
  have h1 : 1 ≤ D.sigma (i+1) := by unfold GapSpecData.sigma; split <;> omega
  rw [show ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 by push_cast; ring] at e
  rw [e, GapSpecData.toGapSpec_sigma]
  have := cast_wk D (D.sigma (i+1) - 1)
  rwa [show (((D.sigma (i+1) - 1 : ℕ) : ℤ) + 1) = (D.sigma (i+1) : ℤ) by omega] at this

theorem flip_bk {i : ℕ} (h : i < D.s) :
    (toSpec D).bk ((toSpec D).s - ((i : ℤ) + 1) + 1) = ((D.s - 1 - i) * ln D : ℕ) := by
  have := cast_bk D (D.s - 1 - i)
  rwa [show (((D.s - 1 - i : ℕ) : ℤ) + 1) = (toSpec D).s - ((i : ℤ) + 1) + 1 by
    show _ = (D.s : ℤ) - _ + 1; omega] at this

theorem ok_iff (a b c : Bool) (q : ℤ) :
    (toSpec D).ok a b c q ↔ allowed (toInput D) a b c q := by
  have hv := D.one_le_v
  have hK : Kn D = W D + 4 * D.v := rfl
  have hl : ln D = Kn D + 1 + W D + 2 * D.v := rfl
  have sv : (toSpec D).v = (D.v : ℤ) := rfl
  have wl : ∀ {i : ℕ}, i < D.s → w D * i ≤ W D := fun {i} h => Nat.mul_le_mul_left _ (by omega)
  have sl : ∀ {i : ℕ}, i < D.s → w D * (D.sigma (i+1) - 1) ≤ W D := fun {i} h =>
    Nat.mul_le_mul_left _ (by unfold GapSpecData.sigma; split <;> omega)
  simp only [allowed, toInput, mem_markList, backAt, frontAt]
  constructor
  · cases a <;> cases b <;> cases c <;> simp only [Spec.ok]
    -- front
    all_goals first
      | rintro ⟨i, i1, i2, h1, h2⟩
        obtain ⟨n, hn, rfl⟩ := state D i1 i2
        rw [flip_bk D hn] at h1 h2
        rw [sg_cast, cast_K, sv] at *
        try rw [cast_l] at h2
        have := sl hn
        refine ⟨((D.s - 1 - n) * ln D + (q - ((D.s - 1 - n) * ln D : ℕ)).toNat), by push_cast at *; omega,
          n, hn, Or.inr (Or.inr ⟨(q - ((D.s - 1 - n) * ln D : ℕ)).toNat, by omega, Or.inr ?_⟩)⟩
        first
          | (rw [if_pos (by omega)]; simp)
          | (rw [if_neg (by omega)]; simp)
      | rintro ⟨i, y, i1, i2, hy, rfl⟩
        obtain ⟨n, hn, rfl⟩ := state D i1 i2
        obtain ⟨y, hy, rfl⟩ := hy
        rw [show ((n : ℤ) + 1).toNat = n + 1 by omega] at hy
        have := (D.mem_Rval).1 hy
        rw [cast_bk, sv]
        exact ⟨n * ln D + D.v - y, by omega, n, hn, Or.inl ⟨y, hy, rfl⟩⟩
      | rintro (⟨i, y, i1, i2, hy, rfl⟩ | ⟨i, i1, i2, h1, h2⟩)
        · obtain ⟨n, hn, rfl⟩ := state D i1 i2
          obtain ⟨y, hy, rfl⟩ := hy
          rw [show ((n : ℤ) + 1).toNat = n + 1 by omega] at hy
          have := (D.mem_Lval).1 hy
          rw [cast_bk, sv, cast_l]
          exact ⟨n * ln D + ln D + y - D.v - 1, by omega, n, hn, Or.inr (Or.inl ⟨y, hy, rfl⟩)⟩
        · obtain ⟨n, hn, rfl⟩ := state D i1 i2
          rw [cast_bk, cast_K, cast_wk, sv] at h1 h2
          rw [hi_eq] at h1; rw [lo_eq] at h2
          have := wl hn; have := (D.ihi_bounds (n+1)); have := (D.ilo_bounds (n+1))
          refine ⟨(n * ln D + (q - (n * ln D : ℕ)).toNat), by omega,
            n, hn, Or.inr (Or.inr ⟨(q - (n * ln D : ℕ)).toNat, by omega, Or.inl ?_⟩)⟩
          simp only [List.mem_append]
          refine Or.inr ?_
          rw [if_pos (by omega), if_pos (by omega)]; simp
      | rintro ⟨i, i1, i2, h1, h2, h3⟩
        obtain ⟨n, hn, rfl⟩ := state D i1 i2
        rw [cast_bk] at h1 h2 h3
        first | rw [lo_eq] at h3 | rw [hi_eq] at h3
        rw [cast_K, cast_wk, sv] at h3
        rw [cast_l] at h2
        have := wl hn
        refine ⟨(n * ln D + (q - (n * ln D : ℕ)).toNat), by omega,
          n, hn, Or.inr (Or.inr ⟨(q - (n * ln D : ℕ)).toNat, by omega, Or.inl ?_⟩)⟩
        simp only [List.mem_append]
        refine Or.inl ?_
        first
          | (rw [if_pos (c := _ < _) (by omega)]; simp)
          | (rw [if_pos (c := _ ≤ _) (by omega)]; simp)
  · rintro ⟨n, rfl, i, hi, ⟨y, hy, e⟩ | ⟨x, hx, e⟩ | ⟨j, hj, h | h⟩⟩
    · simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      have := (D.mem_Rval).1 hy
      refine ⟨(i : ℤ) + 1, y, by omega, by show _ ≤ (D.s : ℤ); omega,
        ⟨y, by rwa [show ((i : ℤ) + 1).toNat = i + 1 by omega], rfl⟩, ?_⟩
      rw [cast_bk, sv]; omega
    · simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      have := (D.mem_Lval).1 hx
      refine Or.inl ⟨(i : ℤ) + 1, x, by omega, by show _ ≤ (D.s : ℤ); omega,
        ⟨x, by rwa [show ((i : ℤ) + 1).toNat = i + 1 by omega], rfl⟩, ?_⟩
      rw [cast_bk, sv, cast_l]; omega
    · have := wl hi
      rw [List.mem_append, List.mem_append] at h
      rcases h with (h | h) | h
      · split at h
        · simp only [List.mem_singleton, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          refine ⟨(i : ℤ) + 1, by omega, by show _ ≤ (D.s : ℤ); omega, ?_, ?_, ?_⟩
          · rw [cast_bk]; omega
          · rw [cast_bk, cast_l]; omega
          · rw [cast_bk, cast_K, cast_wk, sv, lo_eq]; omega
        · simp at h
      · split at h
        · simp only [List.mem_singleton, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          refine ⟨(i : ℤ) + 1, by omega, by show _ ≤ (D.s : ℤ); omega, ?_, ?_, ?_⟩
          · rw [cast_bk]; omega
          · rw [cast_bk, cast_l]; omega
          · rw [cast_bk, cast_K, cast_wk, sv, hi_eq]; omega
        · simp at h
      · split at h
        · split at h
          · simp only [List.mem_singleton, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h
            refine Or.inr ⟨(i : ℤ) + 1, by omega, by show _ ≤ (D.s : ℤ); omega, ?_, ?_⟩
            · rw [cast_bk, cast_K, cast_wk, sv, hi_eq]; omega
            · rw [cast_bk, cast_K, cast_wk, sv, lo_eq]; omega
          · simp at h
        · simp at h
    · have := sl hi
      split at h <;>
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
        · refine ⟨(i : ℤ) + 1, by omega, by show _ ≤ (D.s : ℤ); omega, ?_, ?_⟩
          · rw [flip_bk D hi]; first | omega | (rw [cast_K, sg_cast, sv]; omega)
          · rw [flip_bk D hi]; first | (rw [cast_l]; omega) | (rw [cast_K, sg_cast, sv]; omega)

theorem mem_shiftList (a : Bool) (n : ℕ) : (a, n) ∈ shiftList D ↔ ∃ i < D.s,
    (∃ x ∈ D.Lval (i+1), (true, 2 * (i * ln D + ln D + x - D.v - 1) + 3) = (a, n)) ∨
    (∃ y ∈ D.Rval (i+1), (false, 2 * (D.s * ln D + 1) - 1 - 2 * (i * ln D + D.v - y)) = (a, n)) := by
  simp only [shiftList, shiftsAt, List.mem_flatMap, List.mem_range, List.mem_append, List.mem_map]

theorem shift_iff (d : ℤ) : (toSpec D).sh d ↔ shift (toInput D) d := by
  have hv := D.one_le_v
  have hl : ln D = Kn D + 1 + W D + 2 * D.v := rfl
  have hK : Kn D = W D + 4 * D.v := rfl
  have sv : (toSpec D).v = (D.v : ℤ) := rfl
  have bl : ∀ {i : ℕ}, i < D.s → i * ln D + ln D ≤ D.s * ln D := fun {i} h => by
    have := Nat.mul_le_mul_right (ln D) (show i + 1 ≤ D.s from h)
    rwa [Nat.add_mul, Nat.one_mul] at this
  simp only [shift, toInput, mem_shiftList, Spec.sh, Spec.En]
  constructor
  · rintro (⟨q, ⟨i, x, i1, i2, hx, rfl⟩, rfl⟩ | ⟨i, y, i1, i2, hy, rfl⟩)
    · obtain ⟨n, hn, rfl⟩ := state D i1 i2
      obtain ⟨x, hx, rfl⟩ := hx
      rw [show ((n : ℤ) + 1).toNat = n + 1 by omega] at hx
      have := (D.mem_Lval).1 hx
      rw [cast_bk, sv, cast_l]
      exact ⟨_, Or.inl ⟨⟨n, hn, Or.inl ⟨x, hx, rfl⟩⟩, by omega⟩⟩
    · obtain ⟨n, hn, rfl⟩ := state D i1 i2
      obtain ⟨y, hy, rfl⟩ := hy
      rw [show ((n : ℤ) + 1).toNat = n + 1 by omega] at hy
      have := (D.mem_Rval).1 hy; have := bl hn
      rw [cast_bk, sv, cast_m]
      exact ⟨_, Or.inr ⟨⟨n, hn, Or.inr ⟨y, hy, rfl⟩⟩, by omega⟩⟩
  · rintro ⟨n, ⟨⟨i, hi, ⟨x, hx, e⟩ | ⟨y, hy, e⟩⟩, rfl⟩ | ⟨⟨i, hi, ⟨x, hx, e⟩ | ⟨y, hy, e⟩⟩, rfl⟩⟩
    · simp only [Prod.mk.injEq, true_and] at e
      have := (D.mem_Lval).1 hx
      refine Or.inl ⟨_, ⟨(i : ℤ) + 1, x, by omega, by show _ ≤ (D.s : ℤ); omega,
        ⟨x, by rwa [show ((i : ℤ) + 1).toNat = i + 1 by omega], rfl⟩, rfl⟩, ?_⟩
      rw [cast_bk, sv, cast_l]; omega
    · simp at e
    · simp at e
    · simp only [Prod.mk.injEq, true_and] at e
      have := (D.mem_Rval).1 hy; have := bl hi
      refine Or.inr ⟨(i : ℤ) + 1, y, by omega, by show _ ≤ (D.s : ℤ); omega,
        ⟨y, by rwa [show ((i : ℤ) + 1).toNat = i + 1 by omega], rfl⟩, ?_⟩
      rw [cast_bk, sv, cast_m]; omega

end

/-! ### The map is computable -/

section
open GapSpecData

theorem w_pr : Primrec w :=
  (nat_sub.comp (nat_mul.comp (Primrec.const 2) v_primrec) (Primrec.const 1)).of_eq fun _ => rfl
theorem W_pr : Primrec W :=
  (nat_mul.comp w_pr (nat_sub.comp s_primrec (Primrec.const 1))).of_eq fun _ => rfl
theorem K_pr : Primrec Kn :=
  (nat_add.comp W_pr (nat_mul.comp (Primrec.const 4) v_primrec)).of_eq fun _ => rfl
theorem l_pr : Primrec ln :=
  (nat_add.comp (nat_add.comp (nat_add.comp K_pr (Primrec.const 1)) W_pr)
    (nat_mul.comp (Primrec.const 2) v_primrec)).of_eq fun _ => rfl

/-- A constant label in front of a computed position. -/
theorem lab {α : Type} [Primcodable α] (a b c : Bool) {f : α → ℕ} (h : Primrec f) :
    Primrec fun x => (a, b, c, f x) :=
  Primrec.pair (Primrec.const a) (Primrec.pair (Primrec.const b) (Primrec.pair (Primrec.const c) h))

theorem one {α β : Type} [Primcodable α] [Primcodable β] {f : α → β} (h : Primrec f) :
    Primrec fun x => [f x] := Primrec.list_cons.comp h (Primrec.const [])

theorem at_pr : Primrec fun p : (GapSpecData × ℕ) × ℕ => backAt p.1.1 p.1.2 p.2 ++ frontAt p.1.1 p.1.2 p.2 := by
  have dD : Primrec fun p : (GapSpecData × ℕ) × ℕ => p.1.1 := Primrec.fst.comp Primrec.fst
  have di : Primrec fun p : (GapSpecData × ℕ) × ℕ => p.1.2 := Primrec.snd.comp Primrec.fst
  have dj : Primrec fun p : (GapSpecData × ℕ) × ℕ => p.2 := Primrec.snd
  have di1 := Primrec.succ.comp di
  have v' := v_primrec.comp dD
  have pos := nat_add.comp (nat_mul.comp di (l_pr.comp dD)) dj
  have fpos := nat_add.comp (nat_mul.comp (nat_sub.comp (nat_sub.comp (s_primrec.comp dD)
    (Primrec.const 1)) di) (l_pr.comp dD)) dj
  have turn := nat_add.comp (nat_add.comp (K_pr.comp dD) (nat_mul.comp (w_pr.comp dD) di)) v'
  have fturn := nat_add.comp (nat_add.comp (K_pr.comp dD) (nat_mul.comp (w_pr.comp dD)
    (nat_sub.comp (sigma_primrec.comp dD di1) (Primrec.const 1)))) v'
  have b1 := Primrec.ite (nat_lt.comp dj (nat_add.comp turn (nat_sub.comp v' (ilo_primrec.comp dD di1))))
    (one (lab true true false pos)) (Primrec.const [])
  have b2 := Primrec.ite (nat_le.comp turn (nat_add.comp dj (nat_sub.comp (ihi_primrec.comp dD di1) v')))
    (one (lab true true true pos)) (Primrec.const [])
  have b3 := Primrec.ite (nat_le.comp turn (nat_add.comp dj (nat_sub.comp (ihi_primrec.comp dD di1) v')))
    (Primrec.ite (nat_le.comp dj (nat_add.comp turn (nat_sub.comp v' (ilo_primrec.comp dD di1))))
      (one (lab true false false pos)) (Primrec.const [])) (Primrec.const [])
  have f1 := Primrec.ite (nat_lt.comp dj fturn)
    (Primrec.list_cons.comp (lab false true true fpos) (one (lab false false false fpos)))
    (Primrec.list_cons.comp (lab false false true fpos) (one (lab false true false fpos)))
  exact (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp b1 b2) b3) f1).of_eq fun p => rfl

theorem bucket_pr : Primrec₂ bucket := by
  have dD : Primrec fun p : (GapSpecData × ℕ) × ℕ => p.1.1 := Primrec.fst.comp Primrec.fst
  have di : Primrec fun p : (GapSpecData × ℕ) × ℕ => p.1.2 := Primrec.snd.comp Primrec.fst
  have dj : Primrec fun p : (GapSpecData × ℕ) × ℕ => p.2 := Primrec.snd
  have base := nat_mul.comp di (l_pr.comp dD)
  have r : Primrec fun p : GapSpecData × ℕ =>
      (p.1.Rval (p.2+1)).map fun y => (true, false, true, p.2 * ln p.1 + p.1.v - y) :=
    Primrec.list_map (Rval_primrec.comp Primrec.fst (Primrec.succ.comp Primrec.snd))
      (lab true false true (nat_sub.comp (nat_add.comp base (v_primrec.comp dD)) dj))
  have l : Primrec fun p : GapSpecData × ℕ =>
      (p.1.Lval (p.2+1)).map fun x => (true, false, false, p.2 * ln p.1 + ln p.1 + x - p.1.v - 1) :=
    Primrec.list_map (Lval_primrec.comp Primrec.fst (Primrec.succ.comp Primrec.snd))
      (lab true false false (nat_sub.comp (nat_sub.comp (nat_add.comp (nat_add.comp base (l_pr.comp dD)) dj)
        (v_primrec.comp dD)) (Primrec.const 1)))
  have t : Primrec fun p : GapSpecData × ℕ =>
      (List.range (ln p.1)).flatMap fun j => backAt p.1 p.2 j ++ frontAt p.1 p.2 j :=
    Primrec.list_flatMap (Primrec.list_range.comp (l_pr.comp Primrec.fst)) at_pr
  exact (Primrec.list_append.comp (Primrec.list_append.comp r l) t).of_eq fun p => rfl

theorem toInput_pr : Primrec toInput := by
  have dD : Primrec fun p : (GapSpecData × ℕ) × ℕ => p.1.1 := Primrec.fst.comp Primrec.fst
  have di : Primrec fun p : (GapSpecData × ℕ) × ℕ => p.1.2 := Primrec.snd.comp Primrec.fst
  have dj : Primrec fun p : (GapSpecData × ℕ) × ℕ => p.2 := Primrec.snd
  have base := nat_mul.comp di (l_pr.comp dD)
  have two : ∀ {f : (GapSpecData × ℕ) × ℕ → ℕ}, Primrec f → Primrec fun p => 2 * f p := fun h =>
    nat_mul.comp (Primrec.const 2) h
  have m' : Primrec fun p : (GapSpecData × ℕ) × ℕ => p.1.1.s * ln p.1.1 + 1 :=
    Primrec.succ.comp (nat_mul.comp (s_primrec.comp dD) (l_pr.comp dD))
  have sl : Primrec fun p : GapSpecData × ℕ =>
      (p.1.Lval (p.2+1)).map fun x => (true, 2 * (p.2 * ln p.1 + ln p.1 + x - p.1.v - 1) + 3) :=
    Primrec.list_map (Lval_primrec.comp Primrec.fst (Primrec.succ.comp Primrec.snd))
      (Primrec.pair (Primrec.const true) (nat_add.comp (two (nat_sub.comp (nat_sub.comp (nat_add.comp
        (nat_add.comp base (l_pr.comp dD)) dj) (v_primrec.comp dD)) (Primrec.const 1))) (Primrec.const 3)))
  have sr : Primrec fun p : GapSpecData × ℕ => (p.1.Rval (p.2+1)).map fun y =>
      (false, 2 * (p.1.s * ln p.1 + 1) - 1 - 2 * (p.2 * ln p.1 + p.1.v - y)) :=
    Primrec.list_map (Rval_primrec.comp Primrec.fst (Primrec.succ.comp Primrec.snd))
      (Primrec.pair (Primrec.const false) (nat_sub.comp (nat_sub.comp (two m') (Primrec.const 1))
        (two (nat_sub.comp (nat_add.comp base (v_primrec.comp dD)) dj))))
  have sh : Primrec₂ shiftsAt := (Primrec.list_append.comp sl sr).of_eq fun p => rfl
  have h' : Primrec shiftList := Primrec.list_flatMap (Primrec.list_range.comp s_primrec) sh
  have h : Primrec markList := Primrec.list_flatMap (Primrec.list_range.comp s_primrec) bucket_pr
  exact (Primrec.pair (Primrec.succ.comp (nat_mul.comp s_primrec l_pr)) (Primrec.pair h h')).of_eq fun _ => rfl

end

/-! ### The theorem -/

/-- A Wang tile set tiles the plane exactly when its marked stick does. -/
theorem reduction (T : TileSet) : TilesPlane T ↔ Tiles (toInput (reduceSpecData T)) := by
  rw [← reduce_correct T, assign_iff _ (reduce_zero T), ← tiles_iff_gapAssign]
  have e : (toSpec (reduceSpecData T)).ok = allowed (toInput (reduceSpecData T)) := by
    funext a b c q; exact propext (ok_iff _ a b c q)
  have e' : (toSpec (reduceSpecData T)).sh = shift (toInput (reduceSpecData T)) := by
    funext d; exact propext (shift_iff _ d)
  unfold Tiles
  rw [← e, ← e']
  have em : (((toInput (reduceSpecData T)).1 : ℕ) : ℤ) = (toSpec (reduceSpecData T)).m := (cast_m _).symm
  rw [em]

/-- Wang tiling reduces computably to tiling by one marked `2 x 2m` stick. -/
theorem wang_reduces : ManyOneReducible TilesPlane Tiles :=
  ⟨fun T => toInput (reduceSpecData T), (toInput_pr.comp reduceSpecData_primrec).to_comp, reduction⟩

/-- If Wang tiling is undecidable (Berger 1966), so is tiling by one marked `2 x 2m` stick. -/
theorem undecidable_of_wang (h : ¬ ComputablePred TilesPlane) : ¬ ComputablePred Tiles :=
  fun k => h (ComputablePred.computable_of_manyOneReducible wang_reduces k)

/-- No algorithm decides, given `m` and finite lists of allowed odd end contacts and shifts, whether one
`2 x 2m` rectangle of squares tiles the plane under these edge rules (all 8 isometries allowed).
The Wang tiling theorem is `lean-wang`'s, whose proof uses `native_decide`. -/
theorem undecidable : ¬ ComputablePred Tiles :=
  undecidable_of_wang LeanWang.domino_problem_undecidable

end SquareStick
