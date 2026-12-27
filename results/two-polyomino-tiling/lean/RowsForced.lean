/-!
# One 2 x 2m stick with edge rules is forced into rows

The first step of the proof.  Core Lean only; no Mathlib.
`Stick`, `Mem`, `Tiling`, `Rules`, `Rows` and `rows_forced` are the statement.
-/

/-- A placed stick.  `(x, y)` is its lowest leftmost square.  `up`: upright.
`b`: the back is on top (flat stick) or on the left (upright stick).  `h`: hand +. -/
structure Stick where
  x : Int
  y : Int
  up : Bool
  b : Bool
  h : Bool

/-- The stick covers the unit square with lower left corner `(a, c)`. -/
def Mem (m : Int) (s : Stick) (a c : Int) : Prop :=
  if s.up then s.x ≤ a ∧ a < s.x + 2 ∧ s.y ≤ c ∧ c < s.y + 2*m
  else s.x ≤ a ∧ a < s.x + 2*m ∧ s.y ≤ c ∧ c < s.y + 2

/-- Every unit square is covered by exactly one stick of `T`. -/
def Tiling (m : Int) (T : Stick → Prop) : Prop :=
  ∀ a c, ∃ s, (T s ∧ Mem m s a c) ∧ ∀ t, T t → Mem m t a c → t = s

/-- Rules E0, E1 and E2.  Further rules may only restrict the tilings, so the theorem does not need them.
The right end of a flat stick, or the top end of an upright one, is e2 exactly when `h = b`. -/
structure Rules (m : Int) (T : Stick → Prop) : Prop where
  /-- E0: no end on an end. -/
  e0f : ∀ s t, T s → T t → s.up = false → t.up = false → t.x = s.x + 2*m →
    t.y ≤ s.y + 1 → s.y ≤ t.y + 1 → False
  e0u : ∀ s t, T s → T t → s.up = true → t.up = true → t.y = s.y + 2*m →
    t.x ≤ s.x + 1 → s.x ≤ t.x + 1 → False
  /-- E1: long sides that touch are aligned (never back to back), or shifted by an odd amount, back to front, with the same hand. -/
  e1f : ∀ s t, T s → T t → s.up = false → t.up = false → t.y = s.y + 2 →
    s.x < t.x + 2*m → t.x < s.x + 2*m →
    (t.x = s.x ∧ ¬(s.b = true ∧ t.b = false)) ∨
    ((t.x - s.x) % 2 = 1 ∧ s.b = t.b ∧ s.h = t.h)
  e1u : ∀ s t, T s → T t → s.up = true → t.up = true → t.x = s.x + 2 →
    s.y < t.y + 2*m → t.y < s.y + 2*m →
    (t.y = s.y ∧ ¬(s.b = false ∧ t.b = true)) ∨
    ((t.y - s.y) % 2 = 1 ∧ s.b = t.b ∧ s.h = t.h)
  /-- E2: an even end contact is made onto a back, by e2 iff the hands agree.
  Here the right, left, top and bottom end of `s` lies on `v`. -/
  e2r : ∀ s v, T s → T v → s.up = false → v.up = true → v.x = s.x + 2*m →
    v.y ≤ s.y → s.y + 2 ≤ v.y + 2*m → (s.y - v.y) % 2 = 0 →
    v.b = true ∧ (s.h = s.b ↔ s.h = v.h)
  e2l : ∀ s v, T s → T v → s.up = false → v.up = true → s.x = v.x + 2 →
    v.y ≤ s.y → s.y + 2 ≤ v.y + 2*m → (s.y - v.y) % 2 = 0 →
    v.b = false ∧ (s.h ≠ s.b ↔ s.h = v.h)
  e2t : ∀ s v, T s → T v → s.up = true → v.up = false → v.y = s.y + 2*m →
    v.x ≤ s.x → s.x + 2 ≤ v.x + 2*m → (s.x - v.x) % 2 = 0 →
    v.b = false ∧ (s.h = s.b ↔ s.h = v.h)
  e2b : ∀ s v, T s → T v → s.up = true → v.up = false → s.y = v.y + 2 →
    v.x ≤ s.x → s.x + 2 ≤ v.x + 2*m → (s.x - v.x) % 2 = 0 →
    v.b = true ∧ (s.h ≠ s.b ↔ s.h = v.h)

/-- The rows `y, ..., y + 2m - 1` form a strip that no stick crosses.  It consists of blocks of `m` aligned
flat sticks, all with back direction `β` and all starting in columns of parity `p`, separated
on both sides by gaps of `g` upright sticks with `2 ≤ g ≤ m - 1`. -/
structure Strip (m : Int) (T : Stick → Prop) (β : Bool) (p y : Int) : Prop where
  someFlat : ∃ s, T s ∧ s.up = false ∧ s.y = y
  upright : ∀ s, T s → s.up = true → s.y < y + 2*m → y < s.y + 2*m → s.y = y
  flat : ∀ s, T s → s.up = false → s.y < y + 2*m → y < s.y + 2 →
    s.b = β ∧ (s.x - p) % 2 = 0 ∧ y ≤ s.y ∧ s.y + 2 ≤ y + 2*m ∧ (s.y - y) % 2 = 0 ∧
    (∀ j, 0 ≤ j → j < m → ∃ t, T t ∧ t.up = false ∧ t.x = s.x ∧ t.y = y + 2*j) ∧
    (∃ g, 2 ≤ g ∧ g ≤ m - 1 ∧
      (∀ j, 0 ≤ j → j < g → ∃ t, T t ∧ t.up = true ∧ t.x = s.x + 2*m + 2*j ∧ t.y = y) ∧
      ∃ t, T t ∧ t.up = false ∧ t.x = s.x + 2*m + 2*g ∧ t.y = y) ∧
    (∃ g, 2 ≤ g ∧ g ≤ m - 1 ∧
      (∀ j, 0 ≤ j → j < g → ∃ t, T t ∧ t.up = true ∧ t.x = s.x - 2 - 2*j ∧ t.y = y) ∧
      ∃ t, T t ∧ t.up = false ∧ t.x = s.x - 2*m - 2*g ∧ t.y = y)

/-- The whole plane is cut into such strips; the parity of the blocks alternates. -/
def Rows (m : Int) (T : Stick → Prop) : Prop :=
  ∃ (r p : Int) (β : Bool), ∀ k : Int, Strip m T β (p + k) (r + 2*m*k)

/-- Reflection in the diagonal: swaps flat and upright. -/
def transpose (T : Stick → Prop) : Stick → Prop :=
  fun s => T ⟨s.y, s.x, !s.up, !s.b, !s.h⟩

namespace RowsForced

abbrev P := Int → Int → Bool → Bool → Prop

/-- Working form: flat and upright sticks as two predicates. -/
structure Sys (m : Int) (F U : P) : Prop where
  hm : 2 ≤ m
  cov : ∀ a c, (∃ x y b h, F x y b h ∧ x ≤ a ∧ a < x + 2*m ∧ y ≤ c ∧ c < y + 2) ∨
    (∃ x y b h, U x y b h ∧ x ≤ a ∧ a < x + 2 ∧ y ≤ c ∧ c < y + 2*m)
  ff : ∀ {x y b h x' y' b' h'}, F x y b h → F x' y' b' h' → x < x' + 2*m → x' < x + 2*m →
    y < y' + 2 → y' < y + 2 → x = x' ∧ y = y' ∧ b = b' ∧ h = h'
  uu : ∀ {x y b h x' y' b' h'}, U x y b h → U x' y' b' h' → x < x' + 2 → x' < x + 2 →
    y < y' + 2*m → y' < y + 2*m → x = x' ∧ y = y' ∧ b = b' ∧ h = h'
  fu : ∀ {x y b h x' y' b' h'}, F x y b h → U x' y' b' h' → x < x' + 2 → x' < x + 2*m →
    y < y' + 2*m → y' < y + 2 → False
  e0f : ∀ {x y b h x' y' b' h'}, F x y b h → F x' y' b' h' → x' = x + 2*m →
    y' ≤ y + 1 → y ≤ y' + 1 → False
  e0u : ∀ {x y b h x' y' b' h'}, U x y b h → U x' y' b' h' → y' = y + 2*m →
    x' ≤ x + 1 → x ≤ x' + 1 → False
  e1f : ∀ {x y b h x' y' b' h'}, F x y b h → F x' y' b' h' → y' = y + 2 →
    x < x' + 2*m → x' < x + 2*m →
    (x' = x ∧ ¬(b = true ∧ b' = false)) ∨
    ((x' - x) % 2 = 1 ∧ b = b' ∧ h = h')
  e1u : ∀ {x y b h x' y' b' h'}, U x y b h → U x' y' b' h' → x' = x + 2 →
    y < y' + 2*m → y' < y + 2*m →
    (y' = y ∧ ¬(b = false ∧ b' = true)) ∨
    ((y' - y) % 2 = 1 ∧ b = b' ∧ h = h')
  e2r : ∀ {x y b h x' y' b' h'}, F x y b h → U x' y' b' h' → x' = x + 2*m →
    y' ≤ y → y + 2 ≤ y' + 2*m → (y - y') % 2 = 0 → b' = true ∧ (h = b ↔ h = h')
  e2l : ∀ {x y b h x' y' b' h'}, F x y b h → U x' y' b' h' → x = x' + 2 →
    y' ≤ y → y + 2 ≤ y' + 2*m → (y - y') % 2 = 0 → b' = false ∧ (h ≠ b ↔ h = h')
  e2t : ∀ {x y b h x' y' b' h'}, U x y b h → F x' y' b' h' → y' = y + 2*m →
    x' ≤ x → x + 2 ≤ x' + 2*m → (x - x') % 2 = 0 → b' = false ∧ (h = b ↔ h = h')
  e2b : ∀ {x y b h x' y' b' h'}, U x y b h → F x' y' b' h' → y = y' + 2 →
    x' ≤ x → x + 2 ≤ x' + 2*m → (x - x') % 2 = 0 → b' = true ∧ (h ≠ b ↔ h = h')

/-! ### Symmetries -/

/-- Reflection in the diagonal. -/
def diag (A : P) : P := fun x y b h => A y x (!b) (!h)
/-- Reflection left-right, flat sticks. -/
def mxF (m : Int) (F : P) : P := fun x y b h => F (-x - 2*m) y b (!h)
/-- Reflection left-right, upright sticks. -/
def mxU (U : P) : P := fun x y b h => U (-x - 2) y (!b) (!h)

theorem Sys.tr {m F U} (S : Sys m F U) : Sys m (diag U) (diag F) where
  hm := S.hm
  cov a c := by
    rcases S.cov c a with ⟨x, y, b, h, H, _⟩ | ⟨x, y, b, h, H, _⟩
    · exact Or.inr ⟨y, x, !b, !h, by simpa [diag] using H, by omega⟩
    · exact Or.inl ⟨y, x, !b, !h, by simpa [diag] using H, by omega⟩
  ff H K _ _ _ _ := by
    have := S.uu H K (by omega) (by omega) (by omega) (by omega); simp at this; simp [this]
  uu H K _ _ _ _ := by
    have := S.ff H K (by omega) (by omega) (by omega) (by omega); simp at this; simp [this]
  fu H K _ _ _ _ := S.fu K H (by omega) (by omega) (by omega) (by omega)
  e0f H K _ _ _ := S.e0u H K (by omega) (by omega) (by omega)
  e0u H K _ _ _ := S.e0f H K (by omega) (by omega) (by omega)
  e1f H K _ _ _ := by
    have := S.e1u H K (by omega) (by omega) (by omega); simpa using this
  e1u H K _ _ _ := by
    have := S.e1f H K (by omega) (by omega) (by omega); simpa using this
  e2r H K _ _ _ _ := by
    have := S.e2t H K (by omega) (by omega) (by omega) (by omega); simpa using this
  e2l H K _ _ _ _ := by
    have := S.e2b H K (by omega) (by omega) (by omega) (by omega); simpa using this
  e2t H K _ _ _ _ := by
    have := S.e2r H K (by omega) (by omega) (by omega) (by omega); simpa using this
  e2b H K _ _ _ _ := by
    have := S.e2l H K (by omega) (by omega) (by omega) (by omega); simpa using this

theorem Sys.mx {m F U} (S : Sys m F U) : Sys m (mxF m F) (mxU U) where
  hm := S.hm
  cov a c := by
    rcases S.cov (-a - 1) c with ⟨x, y, b, h, H, _⟩ | ⟨x, y, b, h, H, _⟩
    · refine Or.inl ⟨-x - 2*m, y, b, !h, ?_, by omega⟩
      have e : -(-x - 2*m) - 2*m = x := by omega
      simpa [mxF, e] using H
    · refine Or.inr ⟨-x - 2, y, !b, !h, ?_, by omega⟩
      have e : -(-x - 2) - 2 = x := by omega
      simpa [mxU, e] using H
  ff H K _ _ _ _ := by
    have := S.ff H K (by omega) (by omega) (by omega) (by omega)
    simp at this; exact ⟨by omega, this.2⟩
  uu H K _ _ _ _ := by
    have := S.uu H K (by omega) (by omega) (by omega) (by omega)
    simp at this; exact ⟨by omega, this.2⟩
  fu H K _ _ _ _ := S.fu H K (by omega) (by omega) (by omega) (by omega)
  e0f H K _ _ _ := S.e0f K H (by omega) (by omega) (by omega)
  e0u H K _ _ _ := S.e0u H K (by omega) (by omega) (by omega)
  e1f H K _ _ _ := by
    rcases S.e1f H K (by omega) (by omega) (by omega) with ⟨a, b⟩ | ⟨a, b, c⟩
    · exact Or.inl ⟨by omega, b⟩
    · exact Or.inr ⟨by omega, b, by simpa using c⟩
  e1u H K _ _ _ := by
    rcases S.e1u K H (by omega) (by omega) (by omega) with ⟨a, b⟩ | ⟨a, b, c⟩
    · refine Or.inl ⟨by omega, ?_⟩
      rintro ⟨rfl, rfl⟩; exact b ⟨rfl, rfl⟩
    · refine Or.inr ⟨by omega, ?_, ?_⟩
      · simpa using b.symm
      · simpa using c.symm
  e2r {x y b h x' y' b' h'} H K _ _ _ _ := by
    have := S.e2l H K (by omega) (by omega) (by omega) (by omega)
    revert this; cases b <;> cases h <;> cases b' <;> cases h' <;> decide
  e2l {x y b h x' y' b' h'} H K _ _ _ _ := by
    have := S.e2r H K (by omega) (by omega) (by omega) (by omega)
    revert this; cases b <;> cases h <;> cases b' <;> cases h' <;> decide
  e2t {x y b h x' y' b' h'} H K _ _ _ _ := by
    have := S.e2t H K (by omega) (by omega) (by omega) (by omega)
    revert this; cases b <;> cases h <;> cases b' <;> cases h' <;> decide
  e2b {x y b h x' y' b' h'} H K _ _ _ _ := by
    have := S.e2b H K (by omega) (by omega) (by omega) (by omega)
    revert this; cases b <;> cases h <;> cases b' <;> cases h' <;> decide

section
variable {m : Int} {F U : P}

/-! ### Step 0: one stick per end -/

theorem Sys.endR (S : Sys m F U) {x y b h} (H : F x y b h) :
    ∃ v b' h', U (x + 2*m) v b' h' ∧ v ≤ y ∧ y + 2 ≤ v + 2*m := by
  have hm := S.hm
  have key : ∀ c, y ≤ c → c < y + 2 → ∃ v b' h', U (x + 2*m) v b' h' ∧ v ≤ c ∧ c < v + 2*m := by
    intro c _ _
    rcases S.cov (x + 2*m) c with ⟨x', y', b', h', K, _⟩ | ⟨x', y', b', h', K, _⟩
    · by_cases e : x' = x + 2*m
      · exact (S.e0f H K e (by omega) (by omega)).elim
      · have := S.ff H K (by omega) (by omega) (by omega) (by omega); omega
    · by_cases e : x' = x + 2*m
      · subst e; exact ⟨y', b', h', K, by omega, by omega⟩
      · exact (S.fu H K (by omega) (by omega) (by omega) (by omega)).elim
  obtain ⟨v, b1, h1, V, _, _⟩ := key y (by omega) (by omega)
  obtain ⟨w, b2, h2, W, _, _⟩ := key (y + 1) (by omega) (by omega)
  by_cases e : y + 2 ≤ v + 2*m
  · exact ⟨v, b1, h1, V, by omega, e⟩
  · by_cases e' : w = v + 2*m
    · exact (S.e0u V W e' (by omega) (by omega)).elim
    · have := S.uu V W (by omega) (by omega) (by omega) (by omega); omega

theorem Sys.endL (S : Sys m F U) {x y b h} (H : F x y b h) :
    ∃ v b' h', U (x - 2) v b' h' ∧ v ≤ y ∧ y + 2 ≤ v + 2*m := by
  have H' : mxF m F (-x - 2*m) y b (!h) := by
    have e : -(-x - 2*m) - 2*m = x := by omega
    simpa [mxF, e] using H
  obtain ⟨v, b', h', V, _, _⟩ := S.mx.endR H'
  have e : -(-x - 2*m + 2*m) - 2 = x - 2 := by omega
  exact ⟨v, !b', !h', by simpa only [mxU, e] using V, by omega, by omega⟩

theorem Sys.endT (S : Sys m F U) {x y b h} (H : U x y b h) :
    ∃ v b' h', F v (y + 2*m) b' h' ∧ v ≤ x ∧ x + 2 ≤ v + 2*m := by
  obtain ⟨v, b', h', V, _, _⟩ := S.tr.endR (x := y) (y := x) (b := !b) (h := !h)
    (by simpa [diag] using H)
  exact ⟨v, !b', !h', V, by omega, by omega⟩

/-! ### Step 1: blocks -/

theorem Sys.upStep (S : Sys m F U) {x y b h v b' h'} (H : F x y b h) (V : U (x + 2*m) v b' h')
    (h1 : v ≤ y) (h2 : y + 2 < v + 2*m) :
    (∃ b h, F x (y + 2) b h) ∨ ∃ b h, U (x + 2*m - 2) (y + 2) b h := by
  have hm := S.hm
  rcases S.cov (x + 2*m - 1) (y + 2) with ⟨x', y', b1, h1, K, _⟩ | ⟨x', y', b1, h1, K, _⟩
  · left
    have ex : x' = x := by
      by_cases e : x' = x
      · exact e
      · exact (S.fu K V (by omega) (by omega) (by omega) (by omega)).elim
    have ey : y' = y + 2 := by
      by_cases e : y' = y + 2
      · exact e
      · have := S.ff H K (by omega) (by omega) (by omega) (by omega); omega
    subst ex ey; exact ⟨_, _, K⟩
  · right
    have ex : x' = x + 2*m - 2 := by
      by_cases e : x' = x + 2*m - 2
      · exact e
      · have := S.uu K V (by omega) (by omega) (by omega) (by omega); omega
    have ey : y' = y + 2 := by
      by_cases e : y' = y + 2
      · exact e
      · exact (S.fu H K (by omega) (by omega) (by omega) (by omega)).elim
    subst ex ey; exact ⟨_, _, K⟩

theorem Sys.upStepEven (S : Sys m F U) {x y b h v b' h'} (H : F x y b h)
    (V : U (x + 2*m) v b' h') (h1 : v ≤ y) (h2 : y + 2 < v + 2*m) (h3 : (y - v) % 2 = 0) :
    ∃ b h, F x (y + 2) b h := by
  rcases S.upStep H V h1 h2 with K | ⟨b1, h1, K⟩
  · exact K
  · rcases S.e1u K V (by omega) (by omega) (by omega) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

theorem Sys.downStepEven (S : Sys m F U) {x y b h v b' h'} (H : F x y b h)
    (V : U (x + 2*m) v b' h') (h1 : v < y) (h2 : y + 2 ≤ v + 2*m) (h3 : (y - v) % 2 = 0) :
    ∃ b h, F x (y - 2) b h := by
  have hm := S.hm
  rcases S.cov (x + 2*m - 1) (y - 1) with ⟨x', y', b1, h1, K, _⟩ | ⟨x', y', b1, h1, K, _⟩
  · have ex : x' = x := by
      by_cases e : x' = x
      · exact e
      · exact (S.fu K V (by omega) (by omega) (by omega) (by omega)).elim
    have ey : y' = y - 2 := by
      by_cases e : y' = y - 2
      · exact e
      · have := S.ff H K (by omega) (by omega) (by omega) (by omega); omega
    subst ex ey; exact ⟨_, _, K⟩
  · exfalso
    have ex : x' = x + 2*m - 2 := by
      by_cases e : x' = x + 2*m - 2
      · exact e
      · have := S.uu K V (by omega) (by omega) (by omega) (by omega); omega
    have ey : y' + 2*m = y := by
      by_cases e : y' + 2*m = y
      · exact e
      · exact (S.fu H K (by omega) (by omega) (by omega) (by omega)).elim
    rcases S.e1u K V (by omega) (by omega) (by omega) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- The `m` flat sticks starting at column `x` that fill rows `v, ..., v + 2m - 1`. -/
def Blk (m : Int) (F : P) (x v : Int) : Prop := ∀ j, 0 ≤ j → j < m → ∃ b h, F x (v + 2*j) b h

theorem Sys.blockR (S : Sys m F U) {x y b h v b' h'} (H : F x y b h) (V : U (x + 2*m) v b' h')
    (h1 : v ≤ y) (h2 : y + 2 ≤ v + 2*m) (h3 : (y - v) % 2 = 0) : Blk m F x v := by
  have up : ∀ k : Nat, y + 2*k + 2 ≤ v + 2*m → ∃ b h, F x (y + 2*k) b h := by
    intro k; induction k with
    | zero => intro _; exact ⟨b, h, by simpa using H⟩
    | succ k ih =>
      intro _
      obtain ⟨b1, h1, K⟩ := ih (by omega)
      have := S.upStepEven K V (by omega) (by omega) (by omega)
      have e : y + 2*(k + 1 : Nat) = y + 2*k + 2 := by omega
      rw [e]; exact this
  have dn : ∀ k : Nat, v ≤ y - 2*k → ∃ b h, F x (y - 2*k) b h := by
    intro k; induction k with
    | zero => intro _; exact ⟨b, h, by simpa using H⟩
    | succ k ih =>
      intro _
      obtain ⟨b1, h1, K⟩ := ih (by omega)
      have := S.downStepEven K V (by omega) (by omega) (by omega)
      have e : y - 2*(k + 1 : Nat) = y - 2*k - 2 := by omega
      rw [e]; exact this
  intro j _ _
  by_cases e : y ≤ v + 2*j
  · have := up ((v + 2*j - y)/2).toNat (by omega)
    have e' : y + 2*(((v + 2*j - y)/2).toNat : Int) = v + 2*j := by omega
    rwa [e'] at this
  · have := dn ((y - (v + 2*j))/2).toNat (by omega)
    have e' : y - 2*(((y - (v + 2*j))/2).toNat : Int) = v + 2*j := by omega
    rwa [e'] at this

theorem mxF_back {x y b h} (H : F x y b h) : mxF m F (-x - 2*m) y b (!h) := by
  have e : -(-x - 2*m) - 2*m = x := by omega
  simpa [mxF, e] using H

theorem mxU_back {x y b h} (H : U x y b h) : mxU U (-x - 2) y (!b) (!h) := by
  have e : -(-x - 2) - 2 = x := by omega
  simpa [mxU, e] using H

theorem cast2 {A : P} {x x' y y' b h} (H : A x y b h) (e : x = x') (e' : y = y') : A x' y' b h := by
  subst e e'; exact H

theorem Sys.blockL (S : Sys m F U) {x y b h v b' h'} (H : F x y b h) (V : U (x - 2) v b' h')
    (h1 : v ≤ y) (h2 : y + 2 ≤ v + 2*m) (h3 : (y - v) % 2 = 0) : Blk m F x v := by
  have := S.mx.blockR (mxF_back H) (cast2 (mxU_back V) (by omega) rfl) h1 h2 h3
  intro j a b
  obtain ⟨b1, h1, K⟩ := this j a b
  exact ⟨b1, !h1, cast2 (A := F) K (by omega) rfl⟩

/-! ### Step 2: flanks -/

theorem Sys.flankL (S : Sys m F U) {x v b' h'} (B : Blk m F x v) (V : U (x + 2*m) v b' h') :
    ∃ b h, U (x - 2) v b h := by
  have hm := S.hm
  obtain ⟨b0, h0, Q0⟩ := B 0 (by omega) (by omega)
  obtain ⟨w, b1, h1, W, _, _⟩ := S.endL Q0
  by_cases e : w = v
  · subst e; exact ⟨_, _, W⟩
  exfalso
  by_cases p : (v - w) % 2 = 0
  · have B' := S.blockL Q0 W (by omega) (by omega) (by omega)
    obtain ⟨b2, h2, K⟩ := B' ((v - w)/2 - 1) (by omega) (by omega)
    obtain ⟨u, b3, h3, Z, _, _⟩ := S.endR K
    by_cases e' : v = u + 2*m
    · exact S.e0u Z V e' (by omega) (by omega)
    · have := S.uu Z V (by omega) (by omega) (by omega) (by omega); omega
  · obtain ⟨b2, h2, K⟩ := B ((w + 2*m - v - 1)/2) (by omega) (by omega)
    obtain ⟨u, b3, h3, Z, _, _⟩ := S.endL K
    have := S.uu Z W (by omega) (by omega) (by omega) (by omega); omega

theorem Sys.flankR (S : Sys m F U) {x v b' h'} (B : Blk m F x v) (V : U (x - 2) v b' h') :
    ∃ b h, U (x + 2*m) v b h := by
  have B' : Blk m (mxF m F) (-x - 2*m) v := by
    intro j a b
    obtain ⟨b1, h1, K⟩ := B j a b
    exact ⟨b1, !h1, mxF_back K⟩
  obtain ⟨b, h, K⟩ := S.mx.flankL B' (cast2 (mxU_back V) (by omega) rfl)
  exact ⟨!b, !h, cast2 (A := U) K (by omega) rfl⟩

/-! ### Step 3: flanks are posts -/

theorem Sys.oddTop (S : Sys m F U) {x v vb vh x1 b1 h1} (B : Blk m F x v)
    (V : U (x + 2*m) v vb vh) (X : F x1 (v + 2*m) b1 h1) (l1 : x1 ≤ x + 2*m)
    (l2 : x + 2 ≤ x1) : (x1 - x) % 2 = 1 := by
  have hm := S.hm
  by_cases odd : (x1 - x) % 2 = 1
  · exact odd
  exfalso
  obtain ⟨b0, h0, Q0⟩ := B 0 (by omega) (by omega)
  obtain ⟨b9, h9, Q9⟩ := B (m - 1) (by omega) (by omega)
  have R : ∀ j, 0 ≤ j → j < m → ∃ b h, U (x1 + 2*j) v b h := by
    have R' : Blk m (diag U) v x1 :=
      S.tr.blockR (x := v) (y := x + 2*m) (v := x1) (b := !vb) (h := !vh) (b' := !b1) (h' := !h1)
        (by simpa [diag] using V) (by simpa [diag] using X)
        (by omega) (by omega) (by omega)
    intro j a b
    obtain ⟨b, h, K⟩ := R' j a b
    exact ⟨!b, !h, K⟩
  have e1 : x1 = x + 2*m := by
    by_cases e : x1 = x + 2*m
    · exact e
    · obtain ⟨b, h, K⟩ := R ((x + 2*m - x1)/2 - 1) (by omega) (by omega)
      exact (S.fu Q0 K (by omega) (by omega) (by omega) (by omega)).elim
  obtain ⟨w, b2, h2, W, _, _⟩ := S.endL X
  have e2 : w = v + 2*m := by
    by_cases e : w = v + 2*m
    · exact e
    · exact (S.fu Q9 W (by omega) (by omega) (by omega) (by omega)).elim
  subst e2
  have B2 := S.blockL X W (by omega) (by omega) (by omega)
  obtain ⟨b3, h3, U'⟩ := S.flankR B2 W
  obtain ⟨b4, h4, Vm⟩ := R (m - 1) (by omega) (by omega)
  rcases S.cov (x1 + 2*m) (v + 2*m - 1) with ⟨x', y', b5, h5, Y, _⟩ | ⟨x', y', b5, h5, Y, _⟩
  · have ey : y' = v + 2*m - 2 := by
      by_cases e : y' = v + 2*m - 2
      · exact e
      · exact (S.fu Y U' (by omega) (by omega) (by omega) (by omega)).elim
    have ex : x' = x1 + 2*m := by
      by_cases e : x' = x1 + 2*m
      · exact e
      · exact (S.fu Y Vm (by omega) (by omega) (by omega) (by omega)).elim
    have f1 := (S.e2l Y Vm (by omega) (by omega) (by omega) (by omega)).1
    have f2 := (S.e2r Q0 V (by omega) (by omega) (by omega) (by omega)).1
    have f3 := (S.e2t V X (by omega) (by omega) (by omega) (by omega)).2
    have f4 := (S.e2t Vm X (by omega) (by omega) (by omega) (by omega)).2
    revert f1 f2 f3 f4
    cases vb <;> cases vh <;> cases b4 <;> cases h4 <;> cases h1 <;> decide
  · have ex : x' = x1 + 2*m := by
      by_cases e : x' = x1 + 2*m
      · exact e
      · have := S.uu Y Vm (by omega) (by omega) (by omega) (by omega); omega
    have ey : v + 2*m = y' + 2*m := by
      by_cases e : v + 2*m = y' + 2*m
      · exact e
      · have := S.uu Y U' (by omega) (by omega) (by omega) (by omega); omega
    exact S.e0u Y U' ey (by omega) (by omega)

/-! ### Step 4: walking along a strip -/

/-- A block whose sticks all have back direction `β`, with its right flank. -/
def Core (m : Int) (F U : P) (β : Bool) (x y : Int) : Prop :=
  (∀ j, 0 ≤ j → j < m → ∃ h, F x (y + 2*j) β h) ∧ ∃ b h, U (x + 2*m) y b h

theorem Core.blk {β x y} (C : Core m F U β x y) : Blk m F x y := by
  intro j a b
  obtain ⟨h, K⟩ := C.1 j a b
  exact ⟨β, h, K⟩

theorem Sys.coreOf (S : Sys m F U) {x y vb vh} (B : Blk m F x y) (V : U (x + 2*m) y vb vh) :
    Core m F U vh x y := by
  refine ⟨fun j a b => ?_, vb, vh, V⟩
  obtain ⟨b1, h1, K⟩ := B j a b
  have f := (S.e2r K V (by omega) (by omega) (by omega) (by omega)).2
  have e : b1 = vh := by revert f; cases b1 <;> cases h1 <;> cases vh <;> decide
  subst e; exact ⟨h1, K⟩

/-- `g` upright sticks side by side in the rows from `y`, the first at column `a`. -/
def Posts (U : P) (a y g : Int) : Prop := ∀ j, 0 ≤ j → j < g → ∃ b h, U (a + 2*j) y b h

theorem Sys.walk (S : Sys m F U) {x y vb vh x1 b1 h1} (B : Blk m F x y)
    (V : U (x + 2*m) y vb vh) (X : F x1 (y + 2*m) b1 h1) (l1 : x1 ≤ x + 2*m)
    (l2 : x + 2 ≤ x1) (k : Nat) :
    (∃ g : Int, 1 ≤ g ∧ Posts U (x + 2*m) y g ∧ Blk m F (x + 2*m + 2*g) y ∧
      x + 2*g < x1) ∨ (Posts U (x + 2*m) y (k + 1) ∧ x + 2*(k + 1) < x1) := by
  have hm := S.hm
  have odd := S.oddTop B V X l1 l2
  induction k with
  | zero =>
    right
    refine ⟨fun j _ _ => ?_, by omega⟩
    have : j = 0 := by omega
    subst this; exact ⟨vb, vh, cast2 V (by omega) rfl⟩
  | succ k ih =>
    rcases ih with ih | ⟨PP, lt⟩
    · exact Or.inl ih
    obtain ⟨b2, h2, L⟩ := PP k (by omega) (by omega)
    rcases S.cov (x + 2*m + 2*(k + 1)) (y + 2*m - 1) with
      ⟨x', y', b3, h3, Z, _⟩ | ⟨x', y', b3, h3, Z, _⟩
    · left
      have ey : y' = y + 2*m - 2 := by
        by_cases e : y' = y + 2*m - 2
        · exact e
        · have := S.ff Z X (by omega) (by omega) (by omega) (by omega); omega
      have ex : x' = x + 2*m + 2*(k + 1) := by
        by_cases e : x' = x + 2*m + 2*(k + 1)
        · exact e
        · exact (S.fu Z L (by omega) (by omega) (by omega) (by omega)).elim
      subst ex ey
      refine ⟨k + 1, by omega, PP, ?_, lt⟩
      exact S.blockL Z (cast2 L (by omega) rfl) (by omega) (by omega) (by omega)
    · right
      have ey : y' = y := by
        by_cases e : y' = y
        · exact e
        · exact (S.fu X Z (by omega) (by omega) (by omega) (by omega)).elim
      have ex : x' = x + 2*m + 2*(k + 1) := by
        by_cases e : x' = x + 2*m + 2*(k + 1)
        · exact e
        · have := S.uu Z L (by omega) (by omega) (by omega) (by omega); omega
      subst ex ey
      refine ⟨fun j a b => ?_, ?_⟩
      · by_cases e : j = k + 1
        · subst e; exact ⟨_, _, Z⟩
        · exact PP j a (by omega)
      · obtain ⟨u, b4, h4, X', _, _⟩ := S.endT Z
        have := S.ff X X' (by omega) (by omega) (by omega) (by omega); omega

theorem Sys.right (S : Sys m F U) {β x y} (C : Core m F U β x y) :
    ∃ g, 2 ≤ g ∧ g ≤ m - 1 ∧ Posts U (x + 2*m) y g ∧ Core m F U β (x + 2*m + 2*g) y ∧
      ∃ x1 h, F x1 (y + 2*m) β h ∧ x < x1 ∧ x1 < x + 2*m ∧ x + 2*g < x1 ∧
        (x1 - x) % 2 = 1 := by
  have hm := S.hm
  have B := C.blk
  obtain ⟨vb, vh, V⟩ := C.2
  obtain ⟨x1, b1, h1, X, _, _⟩ := S.endT V
  have odd := S.oddTop B V X (by omega) (by omega)
  rcases S.walk B V X (by omega) (by omega) m.toNat with ⟨g, g1, PP, B2, lt⟩ | ⟨_, _⟩
  case inr => omega
  obtain ⟨b2, h2, L⟩ := PP (g - 1) (by omega) (by omega)
  obtain ⟨b3, h3, Q⟩ := B2 0 (by omega) (by omega)
  obtain ⟨h4, Q0⟩ := C.1 0 (by omega) (by omega)
  have g2 : 2 ≤ g := by
    by_cases e : g = 1
    · subst e
      have f1 := (S.e2r Q0 V (by omega) (by omega) (by omega) (by omega)).1
      have f2 := (S.e2l Q L (by omega) (by omega) (by omega) (by omega)).1
      have := S.uu V L (by omega) (by omega) (by omega) (by omega)
      rw [this.2.2.1, f2] at f1; cases f1
    · omega
  obtain ⟨b5, h5, W⟩ := S.flankR B2 (cast2 L (by omega) rfl)
  have C2 := S.coreOf B2 W
  -- both blocks touch `X` from below
  obtain ⟨h6, T1⟩ := C.1 (m - 1) (by omega) (by omega)
  obtain ⟨h7, T2⟩ := C2.1 (m - 1) (by omega) (by omega)
  have f1 : β = b1 := by
    rcases S.e1f T1 X (by omega) (by omega) (by omega) with ⟨_, _⟩ | ⟨_, f, _⟩
    · omega
    · exact f
  have f2 : h5 = b1 := by
    rcases S.e1f T2 X (by omega) (by omega) (by omega) with ⟨_, _⟩ | ⟨_, f, _⟩
    · omega
    · exact f
  subst f1 f2
  exact ⟨g, g2, by omega, PP, C2, x1, h1, X, by omega, by omega, by omega, odd⟩

/-! ### Step 5: neighbouring strips -/

theorem Sys.up (S : Sys m F U) {β x y} (C : Core m F U β x y) :
    ∃ x1, Core m F U β x1 (y + 2*m) ∧ (x1 - x) % 2 = 1 := by
  have hm := S.hm
  obtain ⟨g, _, _, PP, C2, x1, h1, X, _, _, _, odd⟩ := S.right C
  obtain ⟨w, b, h, W, _, _⟩ := S.endR X
  obtain ⟨h2, T2⟩ := C2.1 (m - 1) (by omega) (by omega)
  have e : w = y + 2*m := by
    by_cases e : w = y + 2*m
    · exact e
    · exact (S.fu T2 W (by omega) (by omega) (by omega) (by omega)).elim
  subst e
  have B := S.blockR X W (by omega) (by omega) (by omega)
  have C3 := S.coreOf B W
  obtain ⟨h3, X'⟩ := C3.1 0 (by omega) (by omega)
  have := S.ff X X' (by omega) (by omega) (by omega) (by omega)
  rw [← this.2.2.1] at C3
  exact ⟨x1, C3, odd⟩

theorem Sys.down (S : Sys m F U) {β x y} (C : Core m F U β x y) :
    ∃ x1, Core m F U β x1 (y - 2*m) ∧ (x1 - x) % 2 = 1 := by
  have hm := S.hm
  have S' := S.tr.mx.tr
  obtain ⟨vb, vh, V⟩ := C.2
  have C' : Core m (diag (mxU (diag F))) (diag (mxF m (diag U))) (!β) x (-y - 2*m) := by
    refine ⟨fun j a b => ?_, vb, !vh, ?_⟩
    · obtain ⟨h, K⟩ := C.1 (m - 1 - j) (by omega) (by omega)
      refine ⟨!h, ?_⟩
      have e : -(-y - 2*m + 2*j) - 2 = y + 2*(m - 1 - j) := by omega
      simpa [diag, mxU, e] using K
    · have e : -(-y - 2*m) - 2*m = y := by omega
      simpa [diag, mxF, e] using V
  obtain ⟨x1, D, odd⟩ := S'.up C'
  obtain ⟨wb, wh, W⟩ := D.2
  refine ⟨x1, ⟨fun j a b => ?_, wb, !wh, ?_⟩, odd⟩
  · obtain ⟨h, K⟩ := D.1 (m - 1 - j) (by omega) (by omega)
    refine ⟨!h, ?_⟩
    have e : -(-y + 2*(m - 1 - j)) - 2 = y - 2*m + 2*j := by omega
    simpa [diag, mxU, e] using K
  · have e : -(-y - 2*m + 2*m) - 2*m = y - 2*m := by omega
    simpa [diag, mxF, e] using W

theorem Sys.left (S : Sys m F U) {β x y} (C : Core m F U β x y) :
    ∃ g, 2 ≤ g ∧ g ≤ m - 1 ∧ (∀ j, 0 ≤ j → j < g → ∃ b h, U (x - 2 - 2*j) y b h) ∧
      Core m F U β (x - 2*m - 2*g) y := by
  have hm := S.hm
  obtain ⟨_, _, V⟩ := C.2
  obtain ⟨wb, wh, W⟩ := S.flankL C.blk V
  have C' : Core m (mxF m F) (mxU U) β (-x - 2*m) y := by
    refine ⟨fun j a b => ?_, !wb, !wh, cast2 (mxU_back W) (by omega) rfl⟩
    obtain ⟨h, K⟩ := C.1 j a b
    exact ⟨!h, mxF_back K⟩
  obtain ⟨g, g1, g2, PP, D, _⟩ := S.mx.right C'
  refine ⟨g, g1, g2, fun j a b => ?_, fun j a b => ?_, ?_⟩
  · obtain ⟨b, h, K⟩ := PP j a b
    exact ⟨!b, !h, cast2 (A := U) K (by omega) rfl⟩
  · obtain ⟨h, K⟩ := D.1 j a b
    exact ⟨!h, cast2 (A := F) K (by omega) rfl⟩
  · obtain ⟨b, h, K⟩ := PP (g - 1) (by omega) (by omega)
    exact ⟨!b, !h, cast2 (A := U) K (by omega) rfl⟩

/-- Column `c` of the strip at `y` belongs to an upright stick or to a block of the strip. -/
def Good (m : Int) (F U : P) (β : Bool) (p y c : Int) : Prop :=
  (∃ a b h, U a y b h ∧ a ≤ c ∧ c < a + 2) ∨
  (∃ a, Core m F U β a y ∧ (a - p) % 2 = 0 ∧ a ≤ c ∧ c < a + 2*m)

theorem Sys.goodR (S : Sys m F U) {β p y} (N : Nat) : ∀ x c, Core m F U β x y →
    (x - p) % 2 = 0 → x ≤ c → c < x + N → Good m F U β p y c := by
  have hm := S.hm
  induction N with
  | zero => intros; omega
  | succ N ih =>
    intro x c C hp _ _
    by_cases l : c < x + 2*m
    · exact Or.inr ⟨x, C, hp, by omega, l⟩
    obtain ⟨g, _, _, PP, D, _⟩ := S.right C
    by_cases l' : c < x + 2*m + 2*g
    · obtain ⟨b, h, K⟩ := PP ((c - x - 2*m)/2) (by omega) (by omega)
      exact Or.inl ⟨_, b, h, K, by omega, by omega⟩
    · exact ih _ c D (by omega) (by omega) (by omega)

theorem Sys.goodL (S : Sys m F U) {β p y} (N : Nat) : ∀ x c, Core m F U β x y →
    (x - p) % 2 = 0 → c < x + 2*m → x - N ≤ c → Good m F U β p y c := by
  have hm := S.hm
  induction N with
  | zero => intro x c C hp _ _; exact Or.inr ⟨x, C, hp, by omega, by omega⟩
  | succ N ih =>
    intro x c C hp _ _
    by_cases l : x ≤ c
    · exact Or.inr ⟨x, C, hp, by omega, by omega⟩
    obtain ⟨g, _, _, PP, D⟩ := S.left C
    by_cases l' : x - 2*g ≤ c
    · obtain ⟨b, h, K⟩ := PP ((x - 1 - c)/2) (by omega) (by omega)
      exact Or.inl ⟨_, b, h, K, by omega, by omega⟩
    · exact ih _ c D (by omega) (by omega) (by omega)

theorem Sys.good (S : Sys m F U) {β x y} (C : Core m F U β x y) (c : Int) :
    Good m F U β x y c := by
  have hm := S.hm
  by_cases l : x ≤ c
  · exact S.goodR (c - x + 1).toNat x c C (by omega) l (by omega)
  · exact S.goodL (x - c).toNat x c C (by omega) (by omega) (by omega)

/-! ### Step 6: some contact is even -/

theorem Sys.climb (S : Sys m F U) {x v vb vh} (V : U (x + 2*m) v vb vh) (N : Nat) :
    ∀ y b h, F x y b h → v ≤ y → y + 2 ≤ v + 2*m → v + 2*m ≤ y + N → (y - v) % 2 = 1 →
    ∃ y' b h, U (x + 2*m - 2) y' b h ∧ ∃ b h, F x (y' - 2) b h := by
  have hm := S.hm
  induction N with
  | zero => intros; omega
  | succ N ih =>
    intro y b h H _ _ _ _
    rcases S.upStep H V (by omega) (by omega) with ⟨b1, h1, K⟩ | ⟨b1, h1, K⟩
    · by_cases e : y + 4 ≤ v + 2*m
      · exact ih (y + 2) b1 h1 K (by omega) (by omega) (by omega) (by omega)
      · obtain ⟨w, b2, h2, W, _, _⟩ := S.endR K
        have := S.uu V W (by omega) (by omega) (by omega) (by omega); omega
    · exact ⟨_, _, _, K, b, h, cast2 H rfl (by omega)⟩

/-- Some block with a right flank exists, perhaps after a reflection in the diagonal. -/
theorem Sys.start (S : Sys m F U) :
    (∃ β x y, Core m F U β x y) ∨ (∃ β x y, Core m (diag U) (diag F) β x y) := by
  have hm := S.hm
  have flat : ∃ x y b h, F x y b h := by
    rcases S.cov 0 0 with ⟨x, y, b, h, K, _⟩ | ⟨x, y, b, h, K, _⟩
    · exact ⟨x, y, b, h, K⟩
    · obtain ⟨v, b', h', K', _⟩ := S.endT K
      exact ⟨_, _, _, _, K'⟩
  obtain ⟨x, y, b, h, H⟩ := flat
  obtain ⟨v, vb, vh, V, _, _⟩ := S.endR H
  by_cases p : (y - v) % 2 = 0
  · exact Or.inl ⟨_, _, _, S.coreOf (S.blockR H V (by omega) (by omega) p) V⟩
  right
  obtain ⟨y', b1, h1, W, b2, h2, K⟩ :=
    S.climb V (v + 2*m - y).toNat y b h H (by omega) (by omega) (by omega) (by omega)
  -- the upright stick `W` stands on the flat stick `K` at an even place
  have W' : diag U y' (x + 2*m - 2) (!b1) (!h1) := by simpa [diag] using W
  have K' : diag F (y' - 2) x (!b2) (!h2) := by simpa [diag] using K
  have B := S.tr.blockL W' K' (by omega) (by omega) (by omega)
  obtain ⟨b3, h3, Z⟩ := S.tr.flankR B K'
  exact ⟨_, _, _, S.tr.coreOf B Z⟩

theorem Sys.allUp (S : Sys m F U) {β x r} (C : Core m F U β x r) (k : Nat) :
    ∃ x1, Core m F U β x1 (r + 2*m*k) ∧ (x1 - (x + k)) % 2 = 0 := by
  induction k with
  | zero => exact ⟨x, by simpa using C, by omega⟩
  | succ k ih =>
    obtain ⟨x1, D, _⟩ := ih
    obtain ⟨x2, E, _⟩ := S.up D
    have e : r + 2*m*(k + 1 : Nat) = r + 2*m*k + 2*m := by
      rw [Int.natCast_succ, Int.mul_add]; omega
    exact ⟨x2, by rw [e]; exact E, by omega⟩

theorem Sys.allDown (S : Sys m F U) {β x r} (C : Core m F U β x r) (k : Nat) :
    ∃ x1, Core m F U β x1 (r + 2*m*(-k)) ∧ (x1 - (x + -k)) % 2 = 0 := by
  induction k with
  | zero => exact ⟨x, by simpa using C, by omega⟩
  | succ k ih =>
    obtain ⟨x1, D, _⟩ := ih
    obtain ⟨x2, E, _⟩ := S.down D
    have e : r + 2*m*(-(k + 1 : Nat)) = r + 2*m*(-k) - 2*m := by
      rw [Int.natCast_succ, Int.neg_add, Int.mul_add]; omega
    exact ⟨x2, by rw [e]; exact E, by omega⟩

theorem Sys.all (S : Sys m F U) {β x r} (C : Core m F U β x r) (k : Int) :
    ∃ x1, Core m F U β x1 (r + 2*m*k) ∧ (x1 - (x + k)) % 2 = 0 := by
  by_cases l : 0 ≤ k
  · have := S.allUp C k.toNat
    rwa [Int.toNat_of_nonneg l] at this
  · have := S.allDown C (-k).toNat
    rwa [Int.toNat_of_nonneg (by omega), Int.neg_neg] at this

end

/-! ### Back to sticks -/

def fl (T : Stick → Prop) : P := fun x y b h => T ⟨x, y, false, b, h⟩
def ur (T : Stick → Prop) : P := fun x y b h => T ⟨x, y, true, b, h⟩

theorem toSys {m : Int} {T : Stick → Prop} (hm : 2 ≤ m) (H : Tiling m T) (R : Rules m T) :
    Sys m (fl T) (ur T) := by
  have one : ∀ s t a c, T s → T t → Mem m s a c → Mem m t a c → s = t := by
    intro s t a c hs ht ms mt
    obtain ⟨u, _, hu⟩ := H a c
    rw [hu s hs ms, hu t ht mt]
  have mx : ∀ a b : Int, ∃ c, a ≤ c ∧ b ≤ c ∧ (c = a ∨ c = b) := by
    intro a b
    by_cases l : a ≤ b
    · exact ⟨b, l, by omega, Or.inr rfl⟩
    · exact ⟨a, by omega, by omega, Or.inl rfl⟩
  constructor
  case hm => exact hm
  case cov =>
    intro a c
    obtain ⟨⟨x, y, up, b, h⟩, ⟨hs, ms⟩, _⟩ := H a c
    cases up
    · exact Or.inl ⟨x, y, b, h, hs, by simpa [Mem] using ms⟩
    · exact Or.inr ⟨x, y, b, h, hs, by simpa [Mem] using ms⟩
  case ff =>
    intro x y b h x' y' b' h' A B _ _ _ _
    obtain ⟨a, _⟩ := mx x x'
    obtain ⟨c, _⟩ := mx y y'
    have := one _ _ a c A B (by simp [Mem]; omega) (by simp [Mem]; omega)
    simpa using this
  case uu =>
    intro x y b h x' y' b' h' A B _ _ _ _
    obtain ⟨a, _⟩ := mx x x'
    obtain ⟨c, _⟩ := mx y y'
    have := one _ _ a c A B (by simp [Mem]; omega) (by simp [Mem]; omega)
    simpa using this
  case fu =>
    intro x y b h x' y' b' h' A B _ _ _ _
    obtain ⟨a, _⟩ := mx x x'
    obtain ⟨c, _⟩ := mx y y'
    have := one _ _ a c A B (by simp [Mem]; omega) (by simp [Mem]; omega)
    simp at this
  case e0f => intro x y b h x' y' b' h' A B; exact R.e0f _ _ A B rfl rfl
  case e0u => intro x y b h x' y' b' h' A B; exact R.e0u _ _ A B rfl rfl
  case e1f => intro x y b h x' y' b' h' A B; exact R.e1f _ _ A B rfl rfl
  case e1u => intro x y b h x' y' b' h' A B; exact R.e1u _ _ A B rfl rfl
  case e2r => intro x y b h x' y' b' h' A B; exact R.e2r _ _ A B rfl rfl
  case e2l => intro x y b h x' y' b' h' A B; exact R.e2l _ _ A B rfl rfl
  case e2t => intro x y b h x' y' b' h' A B; exact R.e2t _ _ A B rfl rfl
  case e2b => intro x y b h x' y' b' h' A B; exact R.e2b _ _ A B rfl rfl

theorem Sys.strip {m : Int} {T : Stick → Prop} (S : Sys m (fl T) (ur T)) {β x y p}
    (C : Core m (fl T) (ur T) β x y) (hp : (x - p) % 2 = 0) : Strip m T β p y := by
  have hm := S.hm
  constructor
  · obtain ⟨h, K⟩ := C.1 0 (by omega) (by omega)
    exact ⟨_, K, rfl, by simp⟩
  · rintro ⟨a, w, up, b, h⟩ hs hup l1 l2
    simp only at hup l1 l2 ⊢
    subst hup
    have hs' : ur T a w b h := hs
    rcases S.good C a with ⟨a', b', h', K, _, _⟩ | ⟨a', D, _, _, _⟩
    · have := S.uu hs' K (by omega) (by omega) (by omega) (by omega); omega
    · exfalso
      by_cases e : y ≤ w
      · obtain ⟨h1, K⟩ := D.1 ((w - y)/2) (by omega) (by omega)
        exact S.fu K hs' (by omega) (by omega) (by omega) (by omega)
      · obtain ⟨h1, K⟩ := D.1 0 (by omega) (by omega)
        exact S.fu K hs' (by omega) (by omega) (by omega) (by omega)
  · rintro ⟨a, w, up, b, h⟩ hs hup l1 l2
    simp only at hup l1 l2 ⊢
    subst hup
    have hs' : fl T a w b h := hs
    rcases S.good C a with ⟨a', b', h', K, _, _⟩ | ⟨a', D, pa, _, _⟩
    · exact (S.fu hs' K (by omega) (by omega) (by omega) (by omega)).elim
    have loc : ∃ j, 0 ≤ j ∧ j < m ∧ a = a' ∧ w = y + 2*j ∧ b = β := by
      by_cases e : y ≤ w
      · obtain ⟨h1, K⟩ := D.1 ((w - y)/2) (by omega) (by omega)
        have := S.ff hs' K (by omega) (by omega) (by omega) (by omega)
        exact ⟨(w - y)/2, by omega, by omega, this.1, this.2.1, this.2.2.1⟩
      · obtain ⟨h1, K⟩ := D.1 0 (by omega) (by omega)
        have := S.ff hs' K (by omega) (by omega) (by omega) (by omega)
        omega
    obtain ⟨j, _, _, rfl, rfl, rfl⟩ := loc
    refine ⟨rfl, by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
    · intro i i1 i2
      obtain ⟨h1, K⟩ := D.1 i i1 i2
      exact ⟨_, K, rfl, rfl, rfl⟩
    · obtain ⟨g, g1, g2, PP, E, _⟩ := S.right D
      refine ⟨g, g1, g2, fun i i1 i2 => ?_, ?_⟩
      · obtain ⟨b1, h1, K⟩ := PP i i1 i2
        exact ⟨_, K, rfl, rfl, rfl⟩
      · obtain ⟨h1, K⟩ := E.1 0 (by omega) (by omega)
        exact ⟨_, K, rfl, rfl, by simp⟩
    · obtain ⟨g, g1, g2, PP, E⟩ := S.left D
      refine ⟨g, g1, g2, fun i i1 i2 => ?_, ?_⟩
      · obtain ⟨b1, h1, K⟩ := PP i i1 i2
        exact ⟨_, K, rfl, rfl, rfl⟩
      · obtain ⟨h1, K⟩ := E.1 0 (by omega) (by omega)
        exact ⟨_, K, rfl, rfl, by simp⟩

end RowsForced

open RowsForced in
/-- **Rows are forced.**  In every tiling by 2 x 2m sticks that obeys E0, E1 and E2, the plane or its
reflection in the diagonal is cut into horizontal strips as described by `Strip`. -/
theorem rows_forced (m : Int) (hm : 2 ≤ m) (T : Stick → Prop) (H : Tiling m T) (R : Rules m T) :
    Rows m T ∨ Rows m (transpose T) := by
  have S := toSys hm H R
  rcases S.start with ⟨β, x, r, C⟩ | ⟨β, x, r, C⟩
  · left
    refine ⟨r, x, β, fun k => ?_⟩
    obtain ⟨x1, D, e⟩ := S.all C k
    exact S.strip D e
  · right
    have S' : Sys m (fl (transpose T)) (ur (transpose T)) := S.tr
    refine ⟨r, x, β, fun k => ?_⟩
    obtain ⟨x1, D, e⟩ := S'.all C k
    exact S'.strip D e

/-- For `m = 2` nothing tiles. -/
theorem none_for_length_four (T : Stick → Prop) (H : Tiling 2 T) (R : Rules 2 T) : False := by
  have key : ∀ T' : Stick → Prop, Rows 2 T' → False := by
    rintro T' ⟨r, p, β, K⟩
    have K0 := K 0
    obtain ⟨s, hs, up, e⟩ := K0.someFlat
    obtain ⟨_, _, _, _, _, _, ⟨g, _, _, _⟩, _⟩ := K0.flat s hs up (by omega) (by omega)
    omega
  rcases rows_forced 2 (by decide) T H R with h | h
  · exact key _ h
  · exact key _ h

/-! ### The rules can be obeyed

A periodic tiling by 2 x 6 sticks (`m = 3`): blocks of 3 flat sticks, gaps of 2 upright
sticks, and each strip shifted by 5 from the one below. -/

def sample (s : Stick) : Prop := ∃ i j : Int,
  (s.up = false ∧ s.b = true ∧ s.h = true ∧ s.x = 10*i + 5*j ∧
    (s.y = 6*j ∨ s.y = 6*j + 2 ∨ s.y = 6*j + 4)) ∨
  (s.up = true ∧ s.b = true ∧ s.h = true ∧ s.x = 10*i + 5*j + 6 ∧ s.y = 6*j) ∨
  (s.up = true ∧ s.b = false ∧ s.h = false ∧ s.x = 10*i + 5*j + 8 ∧ s.y = 6*j)

theorem sample_tiles : Tiling 3 sample := by
  intro a c
  have mem : ∀ x y up b h, Mem 3 ⟨x, y, up, b, h⟩ a c ↔
      (up = true ∧ x ≤ a ∧ a < x + 2 ∧ y ≤ c ∧ c < y + 6) ∨
      (up = false ∧ x ≤ a ∧ a < x + 6 ∧ y ≤ c ∧ c < y + 2) := by
    intro x y up b h; cases up <;> simp [Mem]
  let j := c / 6
  let i := (a - 5*(c/6)) / 10
  have uniq : ∀ x y up b h x' y' up' b' h', sample ⟨x, y, up, b, h⟩ → sample ⟨x', y', up', b', h'⟩ →
      Mem 3 ⟨x, y, up, b, h⟩ a c → Mem 3 ⟨x', y', up', b', h'⟩ a c →
      (⟨x', y', up', b', h'⟩ : Stick) = ⟨x, y, up, b, h⟩ := by
    rintro x y up b h x' y' up' b' h' ⟨i, j, H⟩ ⟨i', j', H'⟩ M M'
    rw [mem] at M M'
    simp only at H H'
    rcases H with ⟨rfl, rfl, rfl, _, _⟩ | ⟨rfl, rfl, rfl, _, _⟩ | ⟨rfl, rfl, rfl, _, _⟩ <;>
    rcases H' with ⟨rfl, rfl, rfl, _, _⟩ | ⟨rfl, rfl, rfl, _, _⟩ | ⟨rfl, rfl, rfl, _, _⟩ <;>
    simp at M M' ⊢ <;> omega
  have ex : ∃ x y up b h, sample ⟨x, y, up, b, h⟩ ∧ Mem 3 ⟨x, y, up, b, h⟩ a c := by
    by_cases l1 : a - (10*i + 5*j) < 6
    · refine ⟨10*i + 5*j, 6*j + 2*((c - 6*j)/2), false, true, true, ⟨i, j, Or.inl ?_⟩, ?_⟩
      · simp only [true_and]; omega
      · rw [mem]; right; simp only [true_and]; omega
    · by_cases l2 : a - (10*i + 5*j) < 8
      · refine ⟨10*i + 5*j + 6, 6*j, true, true, true, ⟨i, j, Or.inr (Or.inl ?_)⟩, ?_⟩
        · simp
        · rw [mem]; left; simp only [true_and]; omega
      · refine ⟨10*i + 5*j + 8, 6*j, true, false, false, ⟨i, j, Or.inr (Or.inr ?_)⟩, ?_⟩
        · simp
        · rw [mem]; left; simp only [true_and]; omega
  obtain ⟨x, y, up, b, h, hs, ms⟩ := ex
  exact ⟨_, ⟨hs, ms⟩, fun ⟨x', y', up', b', h'⟩ ht mt => uniq _ _ _ _ _ _ _ _ _ _ hs ht ms mt⟩

theorem sample_rules : Rules 3 sample := by
  constructor <;>
  · rintro ⟨x, y, up, b, h⟩ ⟨x', y', up', b', h'⟩ ⟨i, j, H⟩ ⟨i', j', H'⟩
    simp only at H H' ⊢
    rcases H with ⟨rfl, rfl, rfl, _, _⟩ | ⟨rfl, rfl, rfl, _, _⟩ | ⟨rfl, rfl, rfl, _, _⟩ <;>
    rcases H' with ⟨rfl, rfl, rfl, _, _⟩ | ⟨rfl, rfl, rfl, _, _⟩ | ⟨rfl, rfl, rfl, _, _⟩ <;>
    simp <;> omega
