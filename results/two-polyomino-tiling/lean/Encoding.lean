import RowsForced

/-!
# The forced rows carry Stade's gap conditions

The second step of the proof.  Core Lean only.  `Spec`, `GapAssign`, `Spec.ok`, `Marks` and
`tiles_iff_gapAssign` are the statement.  The gap conditions are those of J. Stade, arXiv
2506.11628v2, Section 2.5, in the form `GapAssignment` of his Lean repository
`JackStade/stick-tiling-lean` (Apache-2.0).
-/

/-- States `1..s`, values `1..v`; allowed left and right values and an interval around 0 for
each state. -/
structure Spec where
  s : Int
  v : Int
  L : Int → Int → Prop
  R : Int → Int → Prop
  lo : Int → Int
  hi : Int → Int
  hs : 1 ≤ s
  hv : 1 ≤ v
  hL : ∀ i x, L i x → 1 ≤ x ∧ x ≤ v
  hR : ∀ i x, R i x → 1 ≤ x ∧ x ≤ v
  hlo : ∀ i, -(v - 1) ≤ lo i ∧ lo i ≤ 0
  hhi : ∀ i, 0 ≤ hi i ∧ hi i ≤ v - 1

namespace Spec
variable (G : Spec)

/-- The next state, cyclically. -/
def sg (i : Int) : Int := if i = G.s then 1 else i + 1
/-- `(2v - 1)(i - 1)`. -/
def wk (i : Int) : Int := (2*G.v - 1) * (i - 1)
/-- Extra length of every left part. -/
def K : Int := G.wk G.s + 4*G.v
/-- Length of a bucket. -/
def l : Int := G.K + 1 + G.wk G.s + 2*G.v
/-- First position of bucket `i`. -/
def bk (i : Int) : Int := (i - 1) * G.l
/-- Number of positions. -/
def M : Int := G.s * G.l
/-- The stick is `2 x 2m`. -/
def m : Int := G.M + 1

/-- The last position of a gap may be `q`. -/
def En (q : Int) : Prop := ∃ i x, 1 ≤ i ∧ i ≤ G.s ∧ G.L i x ∧ q = G.bk i + G.l - G.v + x - 1

/-- The allowed odd shifts of a stick whose front lies on the back of a stick with the same hand,
counted in the direction from e1 to e2. -/
def sh (d : Int) : Prop := (∃ q, G.En q ∧ d = 2*q + 3) ∨
  ∃ i y, 1 ≤ i ∧ i ≤ G.s ∧ G.R i y ∧ d = 2*(G.bk i + G.v - y) + 1 - 2*G.m

/-- The marks.  `ok back e2 same q`: on the back (or front) of a stick, at position `q` counted from
its end e1, an end e2 (or e1) of a stick with the same (or opposite) hand may stand. -/
def ok : Bool → Bool → Bool → Int → Prop
  | true, false, true, q => ∃ i y, 1 ≤ i ∧ i ≤ G.s ∧ G.R i y ∧ q = G.bk i + G.v - y
  | true, false, false, q => G.En q ∨ ∃ i, 1 ≤ i ∧ i ≤ G.s ∧
      G.bk i + G.K + G.wk i + G.v - G.hi i ≤ q ∧ q ≤ G.bk i + G.K + G.wk i + G.v - G.lo i
  | true, true, false, q => ∃ i, 1 ≤ i ∧ i ≤ G.s ∧ G.bk i ≤ q ∧ q < G.bk i + G.l ∧
      q < G.bk i + G.K + G.wk i + G.v - G.lo i
  | true, true, true, q => ∃ i, 1 ≤ i ∧ i ≤ G.s ∧ G.bk i ≤ q ∧ q < G.bk i + G.l ∧
      G.bk i + G.K + G.wk i + G.v - G.hi i ≤ q
  | false, true, true, q | false, false, false, q => ∃ i, 1 ≤ i ∧ i ≤ G.s ∧
      G.bk (G.s - i + 1) ≤ q ∧ q < G.bk (G.s - i + 1) + G.K + G.wk (G.sg i) + G.v
  | false, false, true, q | false, true, false, q => ∃ i, 1 ≤ i ∧ i ≤ G.s ∧
      G.bk (G.s - i + 1) + G.K + G.wk (G.sg i) + G.v ≤ q ∧ q < G.bk (G.s - i + 1) + G.l

end Spec

/-- Stade's gap conditions: a state for each row and two values for each gap.  Row `r` is directly
above row `r - 1`. -/
structure GapAssign (G : Spec) where
  st : Int → Int
  x : Int → Int → Int
  y : Int → Int → Int
  st_mem : ∀ r, 1 ≤ st r ∧ st r ≤ G.s
  st_next : ∀ r, st r = G.sg (st (r + 1))
  x_mem : ∀ r k, G.L (st r) (x r k)
  y_mem : ∀ r k, G.R (st r) (y r k)
  sum : ∀ r k, x (r + 1) k + y (r + 1) k = y r k + x r (k + 1)
  interval : ∀ r k, G.lo (st r) ≤ y r k - x (r + 1) k ∧ y r k - x (r + 1) k ≤ G.hi (st r)

/-- Position, counted from e1, of an end that starts `d` squares after the left (or lower) end of a
stick with back `b` and hand `h`. -/
def pos (m : Int) (b h : Bool) (d : Int) : Int := if h = b then (d - 1)/2 else m - 2 - (d - 1)/2

/-- The restrictions used beyond E0-E2.  Every end contact at an odd distance is allowed by `ok` (fields
`r`, `l`, `t`, `b`: the right, left, top and bottom end of `s` on `v`).  Sticks front to front have the same
hand (`ff` flat, `uf` upright).  Every odd shift is allowed by `sh` (`sf` flat, `su` upright). -/
structure Marks (m : Int) (ok : Bool → Bool → Bool → Int → Prop) (sh : Int → Prop)
    (T : Stick → Prop) : Prop where
  ff : ∀ s t, T s → T t → s.up = false → t.up = false → t.y = s.y + 2 →
    s.x < t.x + 2*m → t.x < s.x + 2*m → s.b = false → t.b = true → s.h = t.h
  uf : ∀ s t, T s → T t → s.up = true → t.up = true → t.x = s.x + 2 →
    s.y < t.y + 2*m → t.y < s.y + 2*m → s.b = true → t.b = false → s.h = t.h
  sf : ∀ s t, T s → T t → s.up = false → t.up = false → t.y = s.y + 2 →
    s.x < t.x + 2*m → t.x < s.x + 2*m → (t.x - s.x) % 2 = 1 → s.h = t.h →
    sh (if s.h then t.x - s.x else s.x - t.x)
  su : ∀ s t, T s → T t → s.up = true → t.up = true → t.x = s.x + 2 →
    s.y < t.y + 2*m → t.y < s.y + 2*m → (t.y - s.y) % 2 = 1 → s.h = t.h →
    sh (if s.h then s.y - t.y else t.y - s.y)
  r : ∀ s v, T s → T v → s.up = false → v.up = true → v.x = s.x + 2*m →
    v.y ≤ s.y → s.y + 2 ≤ v.y + 2*m → (s.y - v.y) % 2 = 1 →
    ok v.b (s.h == s.b) (s.h == v.h) (pos m v.b v.h (s.y - v.y))
  l : ∀ s v, T s → T v → s.up = false → v.up = true → s.x = v.x + 2 →
    v.y ≤ s.y → s.y + 2 ≤ v.y + 2*m → (s.y - v.y) % 2 = 1 →
    ok (!v.b) (s.h != s.b) (s.h == v.h) (pos m v.b v.h (s.y - v.y))
  t : ∀ s v, T s → T v → s.up = true → v.up = false → v.y = s.y + 2*m →
    v.x ≤ s.x → s.x + 2 ≤ v.x + 2*m → (s.x - v.x) % 2 = 1 →
    ok (!v.b) (s.h == s.b) (s.h == v.h) (pos m v.b v.h (s.x - v.x))
  b : ∀ s v, T s → T v → s.up = true → v.up = false → s.y = v.y + 2 →
    v.x ≤ s.x → s.x + 2 ≤ v.x + 2*m → (s.x - v.x) % 2 = 1 →
    ok v.b (s.h != s.b) (s.h == v.h) (pos m v.b v.h (s.x - v.x))

namespace Spec
variable (G : Spec)

theorem step_mul (a i j : Int) (ha : 0 ≤ a) (h : i < j) : a * (i - 1) + a ≤ a * (j - 1) := by
  have h1 : a * (i - 1) + a = a * i := by rw [Int.mul_sub]; omega
  rw [h1]; exact Int.mul_le_mul_of_nonneg_left (by omega) ha

theorem wk_lt {i j : Int} (h : i < j) : G.wk i + (2*G.v - 1) ≤ G.wk j :=
  step_mul _ i j (by have := G.hv; omega) h

theorem wk_one : G.wk 1 = 0 := by simp [wk]

theorem wk_nonneg {i : Int} (h : 1 ≤ i) : 0 ≤ G.wk i := by
  have := G.hv
  by_cases e : i = 1
  · subst e; rw [wk_one]; omega
  · have := G.wk_lt (i := 1) (j := i) (by omega); rw [wk_one] at this; omega

theorem wk_le {i : Int} (h : i ≤ G.s) : G.wk i ≤ G.wk G.s := by
  have := G.hv
  by_cases e : i = G.s
  · subst e; omega
  · have := G.wk_lt (i := i) (j := G.s) (by omega); omega

theorem l_pos : 7 ≤ G.l := by
  have := G.wk_nonneg G.hs; have := G.hv; simp only [l, K]; omega

theorem bk_lt {i j : Int} (h : i < j) : G.bk i + G.l ≤ G.bk j := by
  have := step_mul G.l i j (by have := G.l_pos; omega) h
  simp only [bk, Int.mul_comm _ G.l]; exact this

theorem bk_one : G.bk 1 = 0 := by simp [bk]

theorem bk_nonneg {i : Int} (h : 1 ≤ i) : 0 ≤ G.bk i := by
  have := G.l_pos
  by_cases e : i = 1
  · subst e; rw [bk_one]; omega
  · have := G.bk_lt (i := 1) (j := i) (by omega); rw [bk_one] at this; omega

theorem bk_end : G.bk G.s + G.l = G.M := by simp only [bk, M, Int.sub_mul]; omega

theorem bk_le {i : Int} (h : i ≤ G.s) : G.bk i + G.l ≤ G.M := by
  have := G.l_pos; have e := G.bk_end
  by_cases e' : i = G.s
  · subst e'; omega
  · have := G.bk_lt (i := i) (j := G.s) (by omega); omega

theorem bk_flip (i : Int) : G.bk (G.s - i + 1) + G.bk i + G.l = G.M := by
  simp only [bk, M, Int.sub_mul, Int.add_mul]; omega

theorem sg_mem {i : Int} (h : 1 ≤ i ∧ i ≤ G.s) : 1 ≤ G.sg i ∧ G.sg i ≤ G.s := by
  have := G.hs; unfold sg; split <;> omega

end Spec

namespace RowsForced

/-! ### From an assignment to a tiling -/

/-- Two-sided partial sums. -/
def sumZ (f : Int → Int) : Int → Int
  | .ofNat n => n.rec 0 (fun j a => a + f j)
  | .negSucc n => n.rec (- f (-1)) (fun j a => a - f (.negSucc (j + 1)))

theorem sumZ_succ (f : Int → Int) (k : Int) : sumZ f (k + 1) = sumZ f k + f k := by
  match k with
  | .ofNat n => rfl
  | .negSucc 0 => show (0 : Int) = - f (-1) + f (-1); omega
  | .negSucc (n + 1) =>
    show sumZ f (.negSucc n) = (sumZ f (.negSucc n) - f (.negSucc (n + 1))) + f (.negSucc (n + 1))
    omega

theorem int_ind {p : Int → Prop} (h0 : p 0) (hs : ∀ k, p k ↔ p (k + 1)) (k : Int) : p k := by
  have up : ∀ n : Nat, p n := by
    intro n; induction n with
    | zero => exact h0
    | succ n ih => exact (hs n).1 ih
  have dn : ∀ n : Nat, p (-n) := by
    intro n; induction n with
    | zero => exact h0
    | succ n ih =>
      have e : (-((n + 1 : Nat) : Int)) + 1 = -(n : Int) := by omega
      exact (hs _).2 (by rw [e]; exact ih)
  by_cases h : 0 ≤ k
  · have := up k.toNat; rwa [Int.toNat_of_nonneg h] at this
  · have := dn (-k).toNat; rwa [Int.toNat_of_nonneg (by omega), Int.neg_neg] at this

section
variable {G : Spec} (A : GapAssign G)

/-- Number of uprights with back left, in all, in gap `k` of row `r`; first square of the gap. -/
def gl (r k : Int) : Int := G.K + G.wk (A.st (r - 1)) + A.x r k
def gn (r k : Int) : Int := G.l - 2*G.v + A.x r k + A.y r k
def gd (r k : Int) : Int := 2 * gn A r k + 2 * (G.bk (A.st r) + G.v - A.y r k) + 1
def gp (r k : Int) : Int :=
  sumZ (fun r => gd A r 0) r + sumZ (fun k => 2 * gn A r k + 2 * G.m) k

theorem gp_right (r k : Int) : gp A r (k + 1) = gp A r k + 2 * gn A r k + 2 * G.m := by
  simp only [gp, sumZ_succ]; omega

theorem gp_up (r k : Int) : gp A (r + 1) k = gp A r k + gd A r k := by
  refine int_ind (p := fun k => gp A (r + 1) k = gp A r k + gd A r k) ?_ ?_ k
  · simp only [gp, sumZ_succ]; show _ + sumZ _ 0 = _ + sumZ _ 0 + _
    simp only [show ∀ f, sumZ f 0 = 0 from fun _ => rfl]; omega
  · intro k
    show gp A (r + 1) k = gp A r k + gd A r k ↔ gp A (r + 1) (k + 1) = gp A r (k + 1) + gd A r (k + 1)
    rw [gp_right, gp_right]
    have := A.sum r k
    simp only [gd, gn]; omega

/-- All numerical facts about one gap that the checks below use. -/
theorem gap_facts (r k : Int) : 2 ≤ gl A r k ∧ gl A r k + 2 ≤ gn A r k ∧ gn A r k ≤ G.l ∧
    gn A r k + 1 ≤ G.m ∧ 0 ≤ G.bk (A.st r) + G.v - A.y r k ∧
    G.bk (A.st r) + G.v - A.y r k + gn A (r + 1) k ≤ G.M := by
  have a := A.st_mem (r - 1); have a' := A.st_mem r
  have b := G.wk_nonneg a.1; have b' := G.wk_le a.2
  have c := G.hL _ _ (A.x_mem r k); have d := G.hR _ _ (A.y_mem r k)
  have c' := G.hL _ _ (A.x_mem r (k + 1))
  have e := G.bk_nonneg a'.1; have e' := G.bk_le a'.2
  have f := G.bk_nonneg G.hs; have f' := G.bk_le (Int.le_refl G.s)
  have g := A.sum r k
  have h := G.hv
  simp only [gl, gn, Spec.m]
  have hl : G.l = G.K + 1 + G.wk G.s + 2*G.v := rfl
  have hK : G.K = G.wk G.s + 4*G.v := rfl
  omega

/-- The gaps of a row are in order. -/
theorem gp_mono (r : Int) {k k' : Int} (h : k < k') :
    gp A r k + 2 * gn A r k + 2 * G.m ≤ gp A r k' := by
  have hm : 0 ≤ G.m := by have := gap_facts A r k; omega
  have : ∀ n : Nat, gp A r k + 2 * gn A r k + 2 * G.m ≤ gp A r (k + 1 + n) := by
    intro n; induction n with
    | zero => have := gp_right A r k; simp; omega
    | succ n ih =>
      have := gp_right A r (k + 1 + n)
      have := gap_facts A r (k + 1 + n)
      have e : k + 1 + ((n + 1 : Nat) : Int) = k + 1 + n + 1 := by omega
      rw [e]; omega
  have := this (k' - k - 1).toNat
  rwa [Int.toNat_of_nonneg (by omega), show k + 1 + (k' - k - 1) = k' by omega] at this

/-- Every column lies in some gap or in the block after it. -/
theorem gp_cover (r a : Int) : ∃ k, gp A r k ≤ a ∧ a < gp A r (k + 1) := by
  have hm : 1 ≤ G.m := by have := gap_facts A r 0; omega
  have up : ∀ n : Nat, gp A r 0 + n ≤ gp A r n := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have := gp_right A r n; have := gap_facts A r n
      push_cast; omega
  have dn : ∀ n : Nat, gp A r (-n) ≤ gp A r 0 - n := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have := gp_right A r (-((n + 1 : Nat) : Int)); have := gap_facts A r (-((n + 1 : Nat) : Int))
      rw [show -((n + 1 : Nat) : Int) + 1 = -(n : Int) by omega] at *
      omega
  have go : ∀ n : Nat, ∀ k, gp A r k ≤ a → a < gp A r (k + n) → ∃ k, gp A r k ≤ a ∧ a < gp A r (k + 1) := by
    intro n; induction n with
    | zero => intro k _ _; simp at *; omega
    | succ n ih =>
      intro k h1 h2
      by_cases h : a < gp A r (k + 1)
      · exact ⟨k, h1, h⟩
      · refine ih (k + 1) (by omega) ?_
        rwa [show k + 1 + (n : Int) = k + ((n + 1 : Nat) : Int) by omega]
  let N := (gp A r 0 - a).toNat
  let N' := (a - gp A r 0).toNat + 1
  have h1 := dn N; have h2 := up N'
  refine go (N + N') (-N) (by omega) ?_
  rw [show -(N : Int) + ((N + N' : Nat) : Int) = N' by omega]; omega

/-- Lowest line of row `r`. -/
def row (G : Spec) (r : Int) : Int := 2 * (G.m * r)

theorem m_pos (G : Spec) : 8 ≤ G.m := by
  have := G.l_pos; have := G.bk_le (Int.le_refl G.s); have := G.bk_nonneg G.hs
  simp only [Spec.m]; omega

theorem row_succ (G : Spec) (r : Int) : row G (r + 1) = row G r + 2 * G.m := by
  simp only [row, Int.mul_add]; omega

theorem row_even (G : Spec) (r : Int) : row G r % 2 = 0 := by simp only [row]; omega

theorem row_lt (G : Spec) {r r' : Int} (h : r < r') : row G r + 2 * G.m ≤ row G r' := by
  have hm := m_pos G
  have : G.m * (r + 1) ≤ G.m * r' := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  rw [Int.mul_add] at this; simp only [row]; omega

theorem row_eq (G : Spec) {r r' c : Int} (h1 : row G r ≤ c) (h2 : c < row G r + 2 * G.m)
    (h3 : row G r' ≤ c) (h4 : c < row G r' + 2 * G.m) : r = r' := by
  rcases Int.lt_trichotomy r r' with h | h | h
  · have := row_lt G h; omega
  · exact h
  · have := row_lt G h; omega

theorem row_cover (G : Spec) (c : Int) : ∃ r, row G r ≤ c ∧ c < row G r + 2 * G.m := by
  have hm := m_pos G
  refine ⟨c / (2 * G.m), ?_⟩
  have h1 := Int.mul_ediv_self_le (x := c) (k := 2 * G.m) (by omega)
  have h2 := Int.lt_mul_ediv_self_add (x := c) (k := 2 * G.m) (by omega)
  have e : row G (c / (2 * G.m)) = 2 * G.m * (c / (2 * G.m)) := by simp only [row, Int.mul_assoc]
  omega

theorem gap_eq (r : Int) {k k' a : Int} (h1 : gp A r k ≤ a)
    (h2 : a < gp A r k + 2 * gn A r k + 2 * G.m) (h3 : gp A r k' ≤ a)
    (h4 : a < gp A r k' + 2 * gn A r k' + 2 * G.m) : k = k' := by
  rcases Int.lt_trichotomy k k' with h | h | h
  · have := gp_mono A r h; omega
  · exact h
  · have := gp_mono A r h; omega

theorem gp_par0 (r k : Int) : (gp A r k - gp A r 0) % 2 = 0 := by
  refine int_ind (p := fun k => (gp A r k - gp A r 0) % 2 = 0) (by simp) ?_ k
  intro k; have := gp_right A r k
  show _ % 2 = 0 ↔ _ % 2 = 0
  omega

theorem gp_par (r k k' : Int) : (gp A (r + 1) k' - gp A r k) % 2 = 1 := by
  have := gp_par0 A r k; have := gp_par0 A (r + 1) k'; have := gp_up A r 0
  simp only [gd] at this; omega

/-- The tiling built from an assignment. -/
def built (s : Stick) : Prop := ∃ r k i : Int,
  (s.up = false ∧ s.b = true ∧ s.h = true ∧ 0 ≤ i ∧ i < G.m ∧
    s.x = gp A r k + 2 * gn A r k ∧ s.y = row G r + 2*i) ∨
  (s.up = true ∧ 0 ≤ i ∧ i < gn A r k ∧ s.x = gp A r k + 2*i ∧ s.y = row G r ∧
    ((s.b = true ∧ i < gl A r k ∧ (s.h = true ↔ i = 0)) ∨
     (s.b = false ∧ gl A r k ≤ i ∧ (s.h = false ↔ i = gl A r k ∨ i = gn A r k - 1))))

theorem built_tiles : Tiling G.m (built A) := by
  have hm := m_pos G
  intro a c
  obtain ⟨r, r1, r2⟩ := row_cover G c
  obtain ⟨k, k1, k2⟩ := gp_cover A r a
  rw [gp_right] at k2
  have gf := gap_facts A r k
  have uniq : ∀ s t, built A s → built A t → Mem G.m s a c → Mem G.m t a c → t = s := by
    rintro ⟨x, y, up, b, h⟩ ⟨x', y', up', b', h'⟩ ⟨r, k, i, H⟩ ⟨r', k', i', H'⟩ M M'
    simp only at H H'
    have g1 := gap_facts A r k; have g2 := gap_facts A r' k'
    rcases H with ⟨rfl, rfl, rfl, _, _, _, _⟩ | ⟨rfl, _, _, _, _, H⟩ <;>
    rcases H' with ⟨rfl, rfl, rfl, _, _, _, _⟩ | ⟨rfl, _, _, _, _, H'⟩ <;>
    simp only [Mem, ite_true, Bool.false_eq_true, ite_false] at M M' <;>
    obtain rfl : r = r' := row_eq G (c := c) (by omega) (by omega) (by omega) (by omega) <;>
    obtain rfl : k = k' := gap_eq A r (a := a) (by omega) (by omega) (by omega) (by omega)
    · simp only [Stick.mk.injEq, and_true]; omega
    · omega
    · omega
    · obtain rfl : i = i' := by omega
      have e1 : x' = x := by omega
      have e2 : y' = y := by omega
      subst e1 e2
      rcases H with ⟨rfl, _, H⟩ | ⟨rfl, _, H⟩ <;> rcases H' with ⟨rfl, _, H'⟩ | ⟨rfl, _, H'⟩
      · have : h' = h := by rw [Bool.eq_iff_iff, H, H']
        rw [this]
      · omega
      · omega
      · have : (h' = false) ↔ (h = false) := by rw [H, H']
        have : h' = h := by cases h <;> cases h' <;> simp_all
        rw [this]
  have ex : ∃ s, built A s ∧ Mem G.m s a c := by
    by_cases l1 : a < gp A r k + 2 * gn A r k
    · by_cases l2 : (a - gp A r k)/2 < gl A r k
      · refine ⟨⟨gp A r k + 2*((a - gp A r k)/2), row G r, true, true, decide ((a - gp A r k)/2 = 0)⟩,
          ⟨r, k, (a - gp A r k)/2, Or.inr ⟨rfl, by omega, by omega, rfl, rfl, Or.inl ⟨rfl, l2, ?_⟩⟩⟩, ?_⟩
        · simp
        · simp only [Mem, ite_true]; omega
      · refine ⟨⟨gp A r k + 2*((a - gp A r k)/2), row G r, true, false,
          !decide ((a - gp A r k)/2 = gl A r k ∨ (a - gp A r k)/2 = gn A r k - 1)⟩,
          ⟨r, k, (a - gp A r k)/2, Or.inr ⟨rfl, by omega, by omega, rfl, rfl, Or.inr ⟨rfl, by omega, ?_⟩⟩⟩, ?_⟩
        · rw [Bool.not_eq_false', decide_eq_true_iff]
        · simp only [Mem, ite_true]; omega
    · refine ⟨⟨gp A r k + 2 * gn A r k, row G r + 2*((c - row G r)/2), false, true, true⟩,
        ⟨r, k, (c - row G r)/2, Or.inl ⟨rfl, rfl, rfl, by omega, by omega, rfl, rfl⟩⟩, ?_⟩
      simp only [Mem, Bool.false_eq_true, ite_false]; omega
  obtain ⟨s, hs, ms⟩ := ex
  exact ⟨s, ⟨hs, ms⟩, fun t ht mt => uniq s t hs ht ms mt⟩

theorem built_flat {x y b h} (H : built A ⟨x, y, false, b, h⟩) : b = true ∧ h = true ∧
    ∃ r k i, 0 ≤ i ∧ i < G.m ∧ x = gp A r k + 2 * gn A r k ∧ y = row G r + 2*i := by
  obtain ⟨r, k, i, H⟩ := H
  simp only [Bool.false_eq_true, false_and, or_false, true_and] at H
  exact ⟨H.1, H.2.1, r, k, i, H.2.2⟩

theorem built_up {x y b h} (H : built A ⟨x, y, true, b, h⟩) :
    ∃ r k i, 0 ≤ i ∧ i < gn A r k ∧ x = gp A r k + 2*i ∧ y = row G r ∧
    ((b = true ∧ i < gl A r k ∧ (h = true ↔ i = 0)) ∨
     (b = false ∧ gl A r k ≤ i ∧ (h = false ↔ i = gl A r k ∨ i = gn A r k - 1))) := by
  obtain ⟨r, k, i, H⟩ := H
  simp only [Bool.true_eq_false, false_and, false_or, true_and] at H
  exact ⟨r, k, i, H⟩

/-- The block of row `r + 1` between its gaps `k` and `k + 1` ends over the block after gap
`k + 1` of row `r`. -/
theorem over (r k : Int) : gp A (r + 1) k + 2 * gn A (r + 1) k + 2 * G.m =
    gp A r (k + 1) + 2 * gn A r (k + 1) + 2 * (G.bk (A.st r) + G.v - A.y r (k + 1)) + 1 := by
  have := gp_right A (r + 1) k; have := gp_up A r (k + 1)
  simp only [gd] at this; omega

/-- An upright of row `r` below a flat stick of row `r + 1`. -/
theorem below {r k i k' : Int} (h1 : 0 ≤ i) (h2 : i < gn A r k)
    (h3 : gp A (r + 1) k' + 2 * gn A (r + 1) k' ≤ gp A r k + 2*i)
    (h4 : gp A r k + 2*i + 2 ≤ gp A (r + 1) k' + 2 * gn A (r + 1) k' + 2 * G.m) : k = k' + 1 := by
  have o := over A r k'
  have f := gap_facts A r (k' + 1); have f0 := gap_facts A (r + 1) (k' + 1)
  have hM : G.m = G.M + 1 := rfl
  rcases Int.lt_trichotomy k (k' + 1) with h | h | h
  · have := gp_mono A r h; omega
  · exact h
  · have := gp_mono A r h; omega

/-- An upright of row `r + 1` standing on a flat stick of row `r`. -/
theorem above {r k i k' : Int} (h1 : 0 ≤ i) (h2 : i < gn A (r + 1) k')
    (h3 : gp A r k + 2 * gn A r k ≤ gp A (r + 1) k' + 2*i)
    (h4 : gp A (r + 1) k' + 2*i + 2 ≤ gp A r k + 2 * gn A r k + 2 * G.m) : k' = k := by
  have o := gp_up A r k
  simp only [gd] at o
  have f := gap_facts A r k; have f1 := gap_facts A (r + 1) k; have f' := gap_facts A (r + 1) k'
  have hM : G.m = G.M + 1 := rfl
  rcases Int.lt_trichotomy k' k with h | h | h
  · have := gp_mono A (r + 1) h; omega
  · exact h
  · have := gp_mono A (r + 1) h; omega

theorem built_rules : Rules G.m (built A) := by
  have hm := m_pos G
  constructor
  case e0f =>
    rintro ⟨x, y, up, b, h⟩ ⟨x', y', up', b', h'⟩ H H' rfl rfl e1 e2 e3
    obtain ⟨_, _, r, k, i, _, _, _, _⟩ := built_flat A H
    obtain ⟨_, _, r', k', i', _, _, _, _⟩ := built_flat A H'
    simp only at e1 e2 e3
    have := row_even G r; have := row_even G r'
    obtain rfl : r = r' := row_eq G (c := y) (by omega) (by omega) (by omega) (by omega)
    have := gap_facts A r k; have := gap_facts A r k'
    rcases Int.lt_trichotomy k k' with h | h | h
    · have := gp_mono A r h; omega
    · subst h; omega
    · have := gp_mono A r h; omega
  case e0u =>
    rintro ⟨x, y, up, b, h⟩ ⟨x', y', up', b', h'⟩ H H' rfl rfl e1 e2 e3
    obtain ⟨r, k, i, _, _, _, _, _⟩ := built_up A H
    obtain ⟨r', k', i', _, _, _, _, _⟩ := built_up A H'
    simp only at e1 e2 e3
    have rs := row_succ G r
    obtain rfl : r + 1 = r' := row_eq G (c := y') (by omega) (by omega) (by omega) (by omega)
    have o := gp_up A r k'
    simp only [gd] at o
    have f := gap_facts A r k'; have f' := gap_facts A (r + 1) k'; have := gap_facts A r k
    have hM : G.m = G.M + 1 := rfl
    rcases Int.lt_trichotomy k k' with h | h | h
    · have := gp_mono A r h; omega
    · subst h; omega
    · have := gp_mono A r h; omega
  case e1f =>
    rintro ⟨x, y, up, b, h⟩ ⟨x', y', up', b', h'⟩ H H' rfl rfl e1 e2 e3
    obtain ⟨rfl, rfl, r, k, i, _, _, _, _⟩ := built_flat A H
    obtain ⟨rfl, rfl, r', k', i', _, _, _, _⟩ := built_flat A H'
    simp only at e1 e2 e3 ⊢
    have rs := row_succ G r
    by_cases c : i + 1 < G.m
    · left
      obtain rfl : r = r' := row_eq G (c := y') (by omega) (by omega) (by omega) (by omega)
      have := gap_facts A r k; have := gap_facts A r k'
      rcases Int.lt_trichotomy k k' with h | h | h
      · have := gp_mono A r h; omega
      · subst h; simp; omega
      · have := gp_mono A r h; omega
    · right
      obtain rfl : r + 1 = r' := row_eq G (c := y') (by omega) (by omega) (by omega) (by omega)
      have := gp_par A r k k'
      simp; omega
  case e1u =>
    rintro ⟨x, y, up, b, h⟩ ⟨x', y', up', b', h'⟩ H H' rfl rfl e1 e2 e3
    obtain ⟨r, k, i, _, _, _, _, K⟩ := built_up A H
    obtain ⟨r', k', i', _, _, _, _, K'⟩ := built_up A H'
    simp only at e1 e2 e3 ⊢
    left
    have f := gap_facts A r k; have f' := gap_facts A r' k'
    obtain rfl : r = r' := by
      rcases Int.lt_trichotomy r r' with h | h | h
      · have := row_lt G h; omega
      · exact h
      · have := row_lt G h; omega
    obtain rfl : k = k' := by
      rcases Int.lt_trichotomy k k' with h | h | h
      · have := gp_mono A r h; omega
      · exact h
      · have := gp_mono A r h; omega
    obtain rfl : i' = i + 1 := by omega
    refine ⟨by omega, ?_⟩
    rintro ⟨rfl, rfl⟩; simp at K K'; omega
  case e2r =>
    rintro ⟨x, y, up, b, h⟩ ⟨x', y', up', b', h'⟩ H H' rfl rfl e1 e2 e3 e4
    obtain ⟨rfl, rfl, r, k, i, _, _, _, _⟩ := built_flat A H
    obtain ⟨r', k', i', _, _, _, _, K⟩ := built_up A H'
    simp only at e1 e2 e3 e4 ⊢
    obtain rfl : r = r' := row_eq G (c := y) (by omega) (by omega) (by omega) (by omega)
    have := gp_right A r k; have := gap_facts A r (k + 1)
    obtain rfl : k + 1 = k' := gap_eq A r (a := x') (by omega) (by omega) (by omega) (by omega)
    obtain rfl : i' = 0 := by omega
    rcases K with ⟨rfl, _, K⟩ | ⟨rfl, _, _⟩
    · simp [K.2 rfl]
    · omega
  case e2l =>
    rintro ⟨x, y, up, b, h⟩ ⟨x', y', up', b', h'⟩ H H' rfl rfl e1 e2 e3 e4
    obtain ⟨rfl, rfl, r, k, i, _, _, _, _⟩ := built_flat A H
    obtain ⟨r', k', i', _, _, _, _, K⟩ := built_up A H'
    simp only at e1 e2 e3 e4 ⊢
    obtain rfl : r = r' := row_eq G (c := y) (by omega) (by omega) (by omega) (by omega)
    have := gap_facts A r k
    obtain rfl : k = k' := gap_eq A r (a := x') (by omega) (by omega) (by omega) (by omega)
    have e : i' = gn A r k - 1 := by omega
    rcases K with ⟨rfl, _, _⟩ | ⟨rfl, _, K⟩
    · omega
    · simp [K.2 (Or.inr e)]
  case e2t =>
    rintro ⟨x, y, up, b, h⟩ ⟨x', y', up', b', h'⟩ H H' rfl rfl e1 e2 e3 e4
    obtain ⟨r, k, i, _, _, _, _, _⟩ := built_up A H
    obtain ⟨_, _, r', k', i', _, _, _, _⟩ := built_flat A H'
    simp only at e1 e2 e3 e4
    have rs := row_succ G r
    obtain rfl : r + 1 = r' := row_eq G (c := y') (by omega) (by omega) (by omega) (by omega)
    have := gp_par A r k k'; omega
  case e2b =>
    rintro ⟨x, y, up, b, h⟩ ⟨x', y', up', b', h'⟩ H H' rfl rfl e1 e2 e3 e4
    obtain ⟨r, k, i, _, _, _, _, _⟩ := built_up A H
    obtain ⟨_, _, r', k', i', _, _, _, _⟩ := built_flat A H'
    simp only at e1 e2 e3 e4
    have rs := row_succ G r'; have := row_even G r; have := row_even G r'
    have lt : r' < r := by
      rcases Int.lt_trichotomy r' r with h | h | h
      · exact h
      · subst h; omega
      · have := row_lt G h; omega
    have := row_lt G lt
    obtain rfl : r' + 1 = r := row_eq G (c := y) (by omega) (by omega) (by omega) (by omega)
    have := gp_par A r' k' k; omega

/-- Uprights that touch along long sides are neighbours in one gap. -/
theorem side {x y b h x' y' b' h'} (H : built A ⟨x, y, true, b, h⟩) (H' : built A ⟨x', y', true, b', h'⟩)
    (e1 : x' = x + 2) (e2 : y < y' + 2*G.m) (e3 : y' < y + 2*G.m) : y' = y ∧
    (b = true → b' = false → h = h') := by
  obtain ⟨r, k, i, _, _, _, _, K⟩ := built_up A H
  obtain ⟨r', k', i', _, _, _, _, K'⟩ := built_up A H'
  have f := gap_facts A r k; have f' := gap_facts A r' k'
  have hm := m_pos G
  obtain rfl : r = r' := by
    rcases Int.lt_trichotomy r r' with h | h | h
    · have := row_lt G h; omega
    · exact h
    · have := row_lt G h; omega
  obtain rfl : k = k' := by
    rcases Int.lt_trichotomy k k' with h | h | h
    · have := gp_mono A r h; omega
    · exact h
    · have := gp_mono A r h; omega
  obtain rfl : i' = i + 1 := by omega
  refine ⟨by omega, ?_⟩
  rintro rfl rfl
  simp at K K'
  have a : h' = false := K'.2.2 (Or.inl (by omega))
  cases h
  · exact a.symm
  · have := K.2.1 rfl; omega

theorem built_marks : Marks G.m G.ok G.sh (built A) := by
  have hm := m_pos G
  constructor
  case ff =>
    rintro ⟨x, y, up, b, h⟩ ⟨x', y', up', b', h'⟩ H H' rfl rfl e1 e2 e3 e4 e5
    have := (built_flat A H).1; simp only at e4; rw [e4] at this; cases this
  case uf =>
    rintro ⟨x, y, up, b, h⟩ ⟨x', y', up', b', h'⟩ H H' rfl rfl e1 e2 e3 e4 e5
    exact (side A H H' e1 e2 e3).2 e4 e5
  case su =>
    rintro ⟨x, y, up, b, h⟩ ⟨x', y', up', b', h'⟩ H H' rfl rfl e1 e2 e3 e4 _
    have := (side A H H' e1 e2 e3).1; simp only at e4; omega
  case sf =>
    rintro ⟨x, y, up, b, h⟩ ⟨x', y', up', b', h'⟩ H H' rfl rfl e1 e2 e3 e4 _
    obtain ⟨rfl, rfl, r, k, i, _, _, _, _⟩ := built_flat A H
    obtain ⟨rfl, rfl, r', k', i', _, _, _, _⟩ := built_flat A H'
    simp only [ite_true] at e1 e2 e3 e4 ⊢
    have rs := row_succ G r
    have f := gap_facts A r k
    by_cases c : i + 1 < G.m
    · exfalso
      obtain rfl : r = r' := row_eq G (c := y') (by omega) (by omega) (by omega) (by omega)
      have := gp_par0 A r k; have := gp_par0 A r k'; omega
    · obtain rfl : r + 1 = r' := row_eq G (c := y') (by omega) (by omega) (by omega) (by omega)
      have s1 := A.st_mem r
      have hM : G.m = G.M + 1 := rfl
      have o := over A r k'
      have o' := gp_up A r k'
      simp only [gd] at o'
      have f1 := gap_facts A r (k'+1); have f2 := gap_facts A (r+1) k'; have f3 := gap_facts A r k'
      have f4 := gap_facts A (r+1) (k'+1)
      have hk : k = k' ∨ k = k' + 1 := by
        rcases Int.lt_trichotomy k k' with h | h | h
        · have := gp_mono A r h; omega
        · exact Or.inl h
        · by_cases h2 : k = k' + 1
          · exact Or.inr h2
          · have := gp_mono A r (show k' + 1 < k by omega); omega
      rcases hk with rfl | rfl
      · left
        have hN : gn A (r + 1) k = G.l - 2*G.v + A.x (r + 1) k + A.y (r + 1) k := rfl
        have hs := A.sum r k
        exact ⟨_, ⟨A.st r, _, s1.1, s1.2, A.x_mem r (k+1), rfl⟩, by omega⟩
      · right
        exact ⟨A.st r, _, s1.1, s1.2, A.y_mem r (k'+1), by omega⟩
  case r =>
    rintro ⟨x, y, up, b, h⟩ ⟨x', y', up', b', h'⟩ H H' rfl rfl e1 e2 e3 e4
    obtain ⟨_, _, r, k, i, _, _, _, _⟩ := built_flat A H
    obtain ⟨r', k', i', _, _, _, _, _⟩ := built_up A H'
    simp only at e4
    have := row_even G r; have := row_even G r'; omega
  case l =>
    rintro ⟨x, y, up, b, h⟩ ⟨x', y', up', b', h'⟩ H H' rfl rfl e1 e2 e3 e4
    obtain ⟨_, _, r, k, i, _, _, _, _⟩ := built_flat A H
    obtain ⟨r', k', i', _, _, _, _, _⟩ := built_up A H'
    simp only at e4
    have := row_even G r; have := row_even G r'; omega
  case t =>
    rintro ⟨x, y, up, b, h⟩ ⟨x', y', up', b', h'⟩ H H' rfl rfl e1 e2 e3 e4
    obtain ⟨r, k, i, _, _, _, _, K⟩ := built_up A H
    obtain ⟨rfl, rfl, r', k', i', _, _, _, _⟩ := built_flat A H'
    simp only at e1 e2 e3 e4 ⊢
    have rs := row_succ G r
    obtain rfl : r + 1 = r' := row_eq G (c := y') (by omega) (by omega) (by omega) (by omega)
    obtain rfl : k = k' + 1 := below A (by omega) ‹i < gn A r k› (by omega) (by omega)
    have o := over A r k'
    have s1 := A.st_mem r
    have fl := G.bk_flip (A.st r)
    have hM : G.m = G.M + 1 := rfl
    have hN : gn A r (k' + 1) = G.l - 2*G.v + A.x r (k' + 1) + A.y r (k' + 1) := rfl
    have hL : gl A r (k' + 1) = G.K + G.wk (G.sg (A.st r)) + A.x r (k' + 1) := by
      have := A.st_next (r - 1); rw [show r - 1 + 1 = r by omega] at this
      rw [← this]; rfl
    have hx := G.hL _ _ (A.x_mem r (k' + 1)); have hy := G.hR _ _ (A.y_mem r (k' + 1))
    have q : pos G.m true true (x - x') =
        i + G.bk (G.s - A.st r + 1) + G.v - A.x r (k' + 1) := by
      simp only [pos, ite_true]; omega
    rw [q]
    rcases K with ⟨rfl, _, K⟩ | ⟨rfl, _, K⟩ <;> cases h <;>
      exact ⟨A.st r, s1.1, s1.2, by omega, by omega⟩
  case b =>
    rintro ⟨x, y, up, b, h⟩ ⟨x', y', up', b', h'⟩ H H' rfl rfl e1 e2 e3 e4
    obtain ⟨r, k, i, _, _, _, _, K⟩ := built_up A H
    obtain ⟨rfl, rfl, r', k', i', _, _, _, _⟩ := built_flat A H'
    simp only at e1 e2 e3 e4 ⊢
    have rs := row_succ G r'; have := row_even G r; have := row_even G r'
    have lt : r' < r := by
      rcases Int.lt_trichotomy r' r with h | h | h
      · exact h
      · subst h; omega
      · have := row_lt G h; omega
    have := row_lt G lt
    obtain rfl : r' + 1 = r := row_eq G (c := y) (by omega) (by omega) (by omega) (by omega)
    obtain rfl : k = k' := above A (by omega) ‹i < gn A (r' + 1) k› (by omega) (by omega)
    have o := gp_up A r' k
    simp only [gd] at o
    have s1 := A.st_mem r'
    have hN : gn A (r' + 1) k = G.l - 2*G.v + A.x (r' + 1) k + A.y (r' + 1) k := rfl
    have hL : gl A (r' + 1) k = G.K + G.wk (A.st r') + A.x (r' + 1) k := by
      show G.K + G.wk (A.st (r' + 1 - 1)) + _ = _
      rw [show r' + 1 - 1 = r' by omega]
    have hx := G.hL _ _ (A.x_mem r' (k + 1)); have hy := G.hR _ _ (A.y_mem r' k)
    have hs := A.sum r' k; have hi := A.interval r' k
    have q : pos G.m true true (x - x') = i + G.bk (A.st r') + G.v - A.y r' k := by
      simp only [pos, ite_true]; omega
    rw [q]
    rcases K with ⟨rfl, _, K⟩ | ⟨rfl, _, K⟩ <;> cases h
    · exact ⟨A.st r', s1.1, s1.2, by omega, by omega, by omega⟩
    · have := K.1 rfl
      exact ⟨A.st r', _, s1.1, s1.2, A.y_mem r' k, by omega⟩
    · have := K.1 rfl
      rcases this with e | e
      · exact Or.inr ⟨A.st r', s1.1, s1.2, by omega, by omega⟩
      · exact Or.inl ⟨A.st r', _, s1.1, s1.2, A.x_mem r' (k + 1), by omega⟩
    · exact ⟨A.st r', s1.1, s1.2, by omega, by omega, by omega⟩

end

/-! ### From a tiling to an assignment: one line between two rows, as integers

`e` is the position where a gap starts, `c` the number of its uprights with back left, `g` the
number of all its uprights. -/

section
variable (G : Spec)

/-- A gap of the row above, over a stick of hand +. -/
def UpOK (e c g : Int) : Prop := 1 ≤ c ∧ c < g ∧ G.ok true false true e ∧
  G.En (e + g - 1) ∧
  (∀ i, 0 ≤ i → i < c → G.ok true false true (e + i) ∨ G.ok true true false (e + i)) ∧
  (∀ i, c ≤ i → i < g → G.ok true true true (e + i) ∨ G.ok true false false (e + i))

/-- A gap of the row below, under a stick of hand +. -/
def LoOK (f c g : Int) : Prop :=
  (∀ i, 0 ≤ i → i < c → G.ok false true true (f + i)) ∧
  (∀ i, c ≤ i → i < g → G.ok false false true (f + i))

theorem bucket_eq {i j q : Int} (h1 : G.bk i ≤ q) (h2 : q < G.bk i + G.l) (h3 : G.bk j ≤ q)
    (h4 : q < G.bk j + G.l) : i = j := by
  rcases Int.lt_trichotomy i j with h | h | h
  · have := G.bk_lt h; omega
  · exact h
  · have := G.bk_lt h; omega

theorem consts : G.l = G.K + 1 + G.wk G.s + 2*G.v ∧ G.K = G.wk G.s + 4*G.v ∧ 1 ≤ G.v ∧
    0 ≤ G.wk G.s := ⟨rfl, rfl, G.hv, G.wk_nonneg G.hs⟩

/-- Step 1: an upper gap lies in one bucket and turns near its turning point. -/
theorem upper {e c g : Int} (H : UpOK G e c g) : ∃ i y x, 1 ≤ i ∧ i ≤ G.s ∧ G.R i y ∧ G.L i x ∧
    e = G.bk i + G.v - y ∧ e + g = G.bk i + G.l - G.v + x ∧
    G.bk i + G.K + G.wk i + G.v - G.hi i ≤ e + c ∧
    e + c ≤ G.bk i + G.K + G.wk i + G.v - G.lo i := by
  obtain ⟨c1, c2, ⟨i, y, i1, i2, hy, e1⟩, ⟨j, x, j1, j2, hx, e2⟩, left, right⟩ := H
  obtain ⟨k1, k2, k3, k4⟩ := consts G
  have y1 := G.hR _ _ hy; have x1 := G.hL _ _ hx
  have wi := G.wk_nonneg i1; have wi' := G.wk_le i2
  have loi := G.hlo i; have hii := G.hhi i
  have hij : i = j := by
    rcases Int.lt_trichotomy i j with h | h | h
    · exfalso
      have b := G.bk_lt h
      have i3 : i < i + 1 := by omega
      have b1 := G.bk_lt i3
      -- the last position of bucket `i` is of right kind
      have q1 : c ≤ G.bk i + G.l - 1 - e := by
        by_cases l : G.bk i + G.l - 1 - e < c
        · exfalso
          rcases left (G.bk i + G.l - 1 - e) (by omega) l with
            ⟨i', y', a1, a2, hy', a3⟩ | ⟨i', a1, a2, a3, a4, a5⟩
          · have := G.hR _ _ hy'
            obtain rfl : i = i' := bucket_eq G (q := e + (G.bk i + G.l - 1 - e))
              (by omega) (by omega) (by omega) (by omega)
            omega
          · obtain rfl : i = i' := bucket_eq G (q := e + (G.bk i + G.l - 1 - e))
              (by omega) (by omega) (by omega) (by omega)
            omega
        · omega
      -- so the first position of bucket `i + 1` is too
      have b2 : G.bk (i + 1) = G.bk i + G.l := by simp only [Spec.bk, Int.sub_mul, Int.add_mul]; omega
      rcases right (G.bk i + G.l - e) (by omega) (by omega) with
        ⟨i', a1, a2, a3, a4, a5⟩ | ⟨i', x', a1, a2, hx', a3⟩ | ⟨i', a1, a2, a3, a4⟩
      · obtain rfl : i + 1 = i' := bucket_eq G (q := e + (G.bk i + G.l - e))
          (by omega) (by omega) (by omega) (by omega)
        have := G.hhi (i + 1); have := G.wk_nonneg a1; omega
      · have := G.hL _ _ hx'
        obtain rfl : i + 1 = i' := bucket_eq G (q := e + (G.bk i + G.l - e))
          (by omega) (by omega) (by omega) (by omega)
        omega
      · have := G.hhi i'; have := G.hlo i'; have := G.wk_nonneg a1; have := G.wk_le a2
        obtain rfl : i + 1 = i' := bucket_eq G (q := e + (G.bk i + G.l - e))
          (by omega) (by omega) (by omega) (by omega)
        omega
    · exact h
    · have b := G.bk_lt h; omega
  subst hij
  refine ⟨i, y, x, i1, i2, hy, hx, e1, by omega, ?_, ?_⟩
  · rcases right c (Int.le_refl _) c2 with
      ⟨i', a1, a2, a3, a4, a5⟩ | ⟨i', x', a1, a2, hx', a3⟩ | ⟨i', a1, a2, a3, a4⟩
    · obtain rfl : i = i' := bucket_eq G (q := e + c) (by omega) (by omega) (by omega) (by omega)
      omega
    · have := G.hL _ _ hx'
      obtain rfl : i = i' := bucket_eq G (q := e + c) (by omega) (by omega) (by omega) (by omega)
      omega
    · have := G.hhi i'; have := G.hlo i'; have := G.wk_nonneg a1; have := G.wk_le a2
      obtain rfl : i = i' := bucket_eq G (q := e + c) (by omega) (by omega) (by omega) (by omega)
      omega
  · rcases left (c - 1) (by omega) (by omega) with
      ⟨i', y', a1, a2, hy', a3⟩ | ⟨i', a1, a2, a3, a4, a5⟩
    · have := G.hR _ _ hy'
      obtain rfl : i = i' := bucket_eq G (q := e + (c - 1))
        (by omega) (by omega) (by omega) (by omega)
      omega
    · obtain rfl : i = i' := bucket_eq G (q := e + (c - 1))
        (by omega) (by omega) (by omega) (by omega)
      omega

/-- An upper gap is no longer than a bucket, and its left part is the longer one. -/
theorem upper_long {e c g : Int} (H : UpOK G e c g) : g ≤ G.l ∧ g < 2 * c := by
  obtain ⟨i, y, x, i1, i2, hy, hx, _, _, _, _⟩ := upper G H
  obtain ⟨k1, k2, k3, k4⟩ := consts G
  have := G.hR _ _ hy; have := G.hL _ _ hx; have := G.hhi i
  have := G.wk_nonneg i1; omega

/-- Step 2: the lower gap between two blocks whose upper gaps start at `e1` and `e2`. -/
theorem lower {e1 g1 e2 g2 f c g i y x i' y' x' : Int}
    (i1 : 1 ≤ i) (i2 : i ≤ G.s) (hx : G.L i x) (hy' : G.R i' y')
    (_a1 : e1 = G.bk i + G.v - y) (a2 : e1 + g1 = G.bk i + G.l - G.v + x)
    (a3 : e2 = G.bk i' + G.v - y') (_a4 : e2 + g2 = G.bk i' + G.l - G.v + x')
    (L : LoOK G f c g) (hf : e1 + g1 + f = G.M) (he : e2 + g = e1 + g1)
    (hc : 1 ≤ c) (hcg : c < g) (hg : g ≤ G.l) :
    i = i' ∧ c = G.K + G.wk (G.sg i) + x ∧ g = G.l - 2*G.v + x + y' := by
  obtain ⟨k1, k2, k3, k4⟩ := consts G
  have x1 := G.hL _ _ hx; have y1 := G.hR _ _ hy'
  obtain rfl : i = i' := by
    rcases Int.lt_trichotomy i i' with h | h | h
    · have := G.bk_lt h; omega
    · exact h
    · have := G.bk_lt h; omega
  have fl := G.bk_flip i
  have sm := G.sg_mem ⟨i1, i2⟩
  have w1 := G.wk_nonneg sm.1; have w2 := G.wk_le sm.2
  refine ⟨rfl, ?_, by omega⟩
  obtain ⟨p, p1, p2, p3, p4⟩ := L.1 (c - 1) (by omega) (by omega)
  obtain ⟨q, q1, q2, q3, q4⟩ := L.2 c (Int.le_refl _) hcg
  have w3 := G.wk_le (G.sg_mem ⟨p1, p2⟩).2; have w4 := G.wk_nonneg (G.sg_mem ⟨q1, q2⟩).1
  have ep : G.s - i + 1 = G.s - p + 1 := bucket_eq G (q := f + (c - 1))
    (by omega) (by omega) (by omega) (by omega)
  have eq : G.s - i + 1 = G.s - q + 1 := bucket_eq G (q := f + c)
    (by omega) (by omega) (by omega) (by omega)
  obtain rfl : i = p := by omega
  obtain rfl : i = q := by omega
  omega

end

/-! ### Marks and symmetries -/

/-- `Marks` for two predicates. -/
structure Mk (m : Int) (ok : Bool → Bool → Bool → Int → Prop) (sh : Int → Prop) (F U : P) : Prop where
  sf : ∀ {x y b h x' y' b'}, F x y b h → F x' y' b' h → y' = y + 2 → x < x' + 2*m → x' < x + 2*m →
    (x' - x) % 2 = 1 → sh (if h then x' - x else x - x')
  su : ∀ {x y b h x' y' b'}, U x y b h → U x' y' b' h → x' = x + 2 → y < y' + 2*m → y' < y + 2*m →
    (y' - y) % 2 = 1 → sh (if h then y - y' else y' - y)
  r : ∀ {x y b h x' y' b' h'}, F x y b h → U x' y' b' h' → x' = x + 2*m → y' ≤ y →
    y + 2 ≤ y' + 2*m → (y - y') % 2 = 1 → ok b' (h == b) (h == h') (pos m b' h' (y - y'))
  l : ∀ {x y b h x' y' b' h'}, F x y b h → U x' y' b' h' → x = x' + 2 → y' ≤ y →
    y + 2 ≤ y' + 2*m → (y - y') % 2 = 1 → ok (!b') (h != b) (h == h') (pos m b' h' (y - y'))
  t : ∀ {x y b h x' y' b' h'}, U x y b h → F x' y' b' h' → y' = y + 2*m → x' ≤ x →
    x + 2 ≤ x' + 2*m → (x - x') % 2 = 1 → ok (!b') (h == b) (h == h') (pos m b' h' (x - x'))
  b : ∀ {x y b h x' y' b' h'}, U x y b h → F x' y' b' h' → y = y' + 2 → x' ≤ x →
    x + 2 ≤ x' + 2*m → (x - x') % 2 = 1 → ok b' (h != b) (h == h') (pos m b' h' (x - x'))

theorem pos_not (m b h d) : pos m (!b) (!h) d = pos m b h d := by
  cases b <;> cases h <;> rfl

theorem pos_flip {m d : Int} (b h) (hd : d % 2 = 1) :
    pos m b (!h) (2*m - 2 - d) = pos m b h d := by
  cases b <;> cases h <;> simp [pos] <;> omega

theorem pos_flip' {m d : Int} (b h) (hd : d % 2 = 1) :
    pos m (!b) h (2*m - 2 - d) = pos m b h d := by
  cases b <;> cases h <;> simp [pos] <;> omega

theorem Mk.tr {m ok sh F U} (S : Mk m ok sh F U) : Mk m ok sh (diag U) (diag F) where
  sf {x y b h x' y' b'} H K a1 a2 a3 a4 := by
    have := S.su H K a1 a2 a3 a4; revert this; cases h <;> exact id
  su {x y b h x' y' b'} H K a1 a2 a3 a4 := by
    have := S.sf H K a1 a2 a3 a4; revert this; cases h <;> exact id
  r {x y b h x' y' b' h'} H K a1 a2 a3 a4 := by
    have := S.t H K a1 a2 a3 a4
    rw [pos_not] at this; revert this
    cases b <;> cases h <;> cases b' <;> cases h' <;> exact id
  l {x y b h x' y' b' h'} H K a1 a2 a3 a4 := by
    have := S.b H K a1 a2 a3 a4
    rw [pos_not] at this; revert this
    cases b <;> cases h <;> cases b' <;> cases h' <;> exact id
  t {x y b h x' y' b' h'} H K a1 a2 a3 a4 := by
    have := S.r H K a1 a2 a3 a4
    rw [pos_not] at this; revert this
    cases b <;> cases h <;> cases b' <;> cases h' <;> exact id
  b {x y b h x' y' b' h'} H K a1 a2 a3 a4 := by
    have := S.l H K a1 a2 a3 a4
    rw [pos_not] at this; revert this
    cases b <;> cases h <;> cases b' <;> cases h' <;> exact id

theorem Mk.mx {m ok sh F U} (S : Mk m ok sh F U) : Mk m ok sh (mxF m F) (mxU U) where
  sf {x y b h x' y' b'} H K a1 a2 a3 a4 := by
    have := S.sf H K a1 (by omega) (by omega) (by omega)
    rw [show -x' - 2*m - (-x - 2*m) = x - x' by omega, show -x - 2*m - (-x' - 2*m) = x' - x by omega] at this
    revert this; cases h <;> exact id
  su {x y b h x' y' b'} H K a1 a2 a3 a4 := by
    have := S.su K H (by omega) a3 a2 (by omega)
    revert this; cases h <;> exact id
  r {x y b h x' y' b' h'} H K a1 a2 a3 a4 := by
    have := S.l H K (by omega) a2 a3 a4
    rw [pos_not] at this; revert this
    cases b <;> cases h <;> cases b' <;> cases h' <;> exact id
  l {x y b h x' y' b' h'} H K a1 a2 a3 a4 := by
    have := S.r H K (by omega) a2 a3 a4
    rw [pos_not] at this; revert this
    cases b <;> cases h <;> cases b' <;> cases h' <;> exact id
  t {x y b h x' y' b' h'} H K a1 a2 a3 a4 := by
    have := S.t H K a1 (by omega) (by omega) (by omega)
    rw [show -x - 2 - (-x' - 2*m) = 2*m - 2 - (x - x') by omega, pos_flip _ _ a4] at this
    revert this; cases b <;> cases h <;> cases b' <;> cases h' <;> exact id
  b {x y b h x' y' b' h'} H K a1 a2 a3 a4 := by
    have := S.b H K a1 (by omega) (by omega) (by omega)
    rw [show -x - 2 - (-x' - 2*m) = 2*m - 2 - (x - x') by omega, pos_flip _ _ a4] at this
    revert this; cases b <;> cases h <;> cases b' <;> cases h' <;> exact id

/-- Two-sided sequences. -/
theorem int_chain {α : Type} (Q : Int → α → Prop) (Rl : Int → α → α → Prop)
    (up : ∀ r a, Q r a → ∃ b, Q (r + 1) b ∧ Rl r a b)
    (dn : ∀ r a, Q (r + 1) a → ∃ b, Q r b ∧ Rl r b a) (a0 : α) (h0 : Q 0 a0) :
    ∃ f : Int → α, f 0 = a0 ∧ ∀ r, Q r (f r) ∧ Rl r (f r) (f (r + 1)) := by
  classical
  let u : (n : Nat) → {a : α // Q n a} := fun n => n.rec ⟨a0, h0⟩
    (fun n a => ⟨Classical.choose (up n a.1 a.2), (Classical.choose_spec (up n a.1 a.2)).1⟩)
  have hu : ∀ n : Nat, Rl n (u n).1 (u (n + 1)).1 := fun n =>
    (Classical.choose_spec (up n (u n).1 (u n).2)).2
  let d : (n : Nat) → {a : α // Q (-n) a} := fun n => n.rec ⟨a0, h0⟩
    (fun n a =>
      have h : Q (-((n + 1 : Nat) : Int) + 1) a.1 := by
        rw [show -((n + 1 : Nat) : Int) + 1 = -(n : Int) by omega]; exact a.2
      ⟨Classical.choose (dn _ a.1 h), (Classical.choose_spec (dn _ a.1 h)).1⟩)
  have hd : ∀ n : Nat, Rl (-((n + 1 : Nat) : Int)) (d (n + 1)).1 (d n).1 := fun n =>
    have h : Q (-((n + 1 : Nat) : Int) + 1) (d n).1 := by
      rw [show -((n + 1 : Nat) : Int) + 1 = -(n : Int) by omega]; exact (d n).2
    (Classical.choose_spec (dn _ (d n).1 h)).2
  refine ⟨fun r => match r with | .ofNat n => (u n).1 | .negSucc n => (d (n + 1)).1, rfl, ?_⟩
  intro r
  match r with
  | .ofNat n => exact ⟨(u n).2, hu n⟩
  | .negSucc 0 => exact ⟨(d 1).2, hd 0⟩
  | .negSucc (n + 1) => exact ⟨(d (n + 2)).2, hd (n + 1)⟩

/-! ### Assembling an assignment from the integers of all lines -/

/-- Gap `k` of row `r` has `g r k` uprights, `c r k` of them with back left.  Line `r` lies
between rows `r` and `r + 1` and has hand + when `lam r`.  Gap `k` of row `r + 1` starts at `e r k`
over a block of row `r`, and gap `k` of row `r` starts at `f r k` under a block of row `r + 1`. -/
theorem assemble (G : Spec) (g c e f : Int → Int → Int) (lam : Int → Bool) (h0 : lam 0 = true)
    (hc : ∀ r k, 1 ≤ c r k ∧ c r k < g r k)
    (up : ∀ r k, (lam r = true → UpOK G (e r k) (c (r+1) k) (g (r+1) k)) ∧
      (lam r = false → UpOK G (G.M - e r k - g (r+1) k) (g (r+1) k - c (r+1) k) (g (r+1) k)))
    (lo : ∀ r k, (lam r = true → LoOK G (f r k) (c r k) (g r k)) ∧
      (lam r = false → LoOK G (G.M - f r k - g r k) (g r k - c r k) (g r k)))
    (h1 : ∀ r k, e r k + g (r+1) k + f r (k+1) = G.M)
    (h2 : ∀ r k, e r (k+1) + g r (k+1) = e r k + g (r+1) k) : Nonempty (GapAssign G) := by
  classical
  obtain ⟨k1, k2, k3, k4⟩ := consts G
  have hgl : ∀ r k, g r k ≤ G.l := by
    intro r k
    have := up (r - 1) k
    rw [show r - 1 + 1 = r by omega] at this
    cases hl : lam (r - 1)
    · exact (upper_long G (this.2 hl)).1
    · exact (upper_long G (this.1 hl)).1
  -- the longer part of a gap, read from the line below it and from the line above it
  have dn1 : ∀ r k, (lam r = true → g (r+1) k < 2 * c (r+1) k) ∧
      (lam r = false → 2 * c (r+1) k < g (r+1) k) := by
    intro r k
    refine ⟨fun h => (upper_long G ((up r k).1 h)).2, fun h => ?_⟩
    have := (upper_long G ((up r k).2 h)).2; omega
  have up1 : ∀ r k, (lam r = true → g r (k+1) < 2 * c r (k+1)) ∧
      (lam r = false → 2 * c r (k+1) < g r (k+1)) := by
    intro r k
    have c1 := hc r (k+1); have c2 := hgl r (k+1); have r1 := h1 r k; have r2 := h2 r k
    constructor
    · intro h
      obtain ⟨i, y, x, i1, i2, hy, hx, a1, a2, _, _⟩ := upper G ((up r k).1 h)
      obtain ⟨j, y', x', j1, j2, hy', hx', b1, b2, _, _⟩ := upper G ((up r (k+1)).1 h)
      obtain ⟨_, q1, q2⟩ := lower G i1 i2 hx hy' a1 a2 b1 b2 ((lo r (k+1)).1 h) r1 r2 c1.1 c1.2 c2
      have := G.wk_nonneg (G.sg_mem ⟨i1, i2⟩).1; have := G.hL _ _ hx; have := G.hR _ _ hy'
      omega
    · intro h
      obtain ⟨i, y, x, i1, i2, hy, hx, a1, a2, _, _⟩ := upper G ((up r k).2 h)
      obtain ⟨j, y', x', j1, j2, hy', hx', b1, b2, _, _⟩ := upper G ((up r (k+1)).2 h)
      obtain ⟨_, q1, q2⟩ := lower G j1 j2 hx' hy b1 b2 a1 a2 ((lo r (k+1)).2 h)
        (by omega) (by omega) (by omega) (by omega) c2
      have := G.wk_nonneg (G.sg_mem ⟨j1, j2⟩).1; have := G.hL _ _ hx'; have := G.hR _ _ hy
      omega
  have same : ∀ r, lam r = lam (r+1) := by
    intro r
    have a := dn1 r 1; have b := up1 (r+1) 0
    rw [show (0:Int) + 1 = 1 by omega] at b
    cases h : lam r <;> cases h' : lam (r+1)
    · rfl
    · have := a.2 h; have := b.1 h'; omega
    · have := a.1 h; have := b.2 h'; omega
    · rfl
  have all : ∀ r, lam r = true := by
    intro r
    refine int_ind (p := fun r => lam r = true) h0 ?_ r
    intro r; show lam r = true ↔ lam (r+1) = true; rw [same r]
  have U := fun r k => upper G ((up r k).1 (all r))
  let I : Int → Int → Int := fun r k => Classical.choose (U r k)
  let Y : Int → Int → Int := fun r k => Classical.choose (Classical.choose_spec (U r k))
  let X : Int → Int → Int := fun r k =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (U r k)))
  have H : ∀ r k, 1 ≤ I r k ∧ I r k ≤ G.s ∧ G.R (I r k) (Y r k) ∧ G.L (I r k) (X r k) ∧
      e r k = G.bk (I r k) + G.v - Y r k ∧
      e r k + g (r+1) k = G.bk (I r k) + G.l - G.v + X r k ∧
      G.bk (I r k) + G.K + G.wk (I r k) + G.v - G.hi (I r k) ≤ e r k + c (r+1) k ∧
      e r k + c (r+1) k ≤ G.bk (I r k) + G.K + G.wk (I r k) + G.v - G.lo (I r k) := fun r k =>
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (U r k)))
  have Lw : ∀ r k, I r k = I r (k+1) ∧ c r (k+1) = G.K + G.wk (G.sg (I r k)) + X r k ∧
      g r (k+1) = G.l - 2*G.v + X r k + Y r (k+1) := by
    intro r k
    obtain ⟨i1, i2, hy, hx, a1, a2, _, _⟩ := H r k
    obtain ⟨j1, j2, hy', hx', b1, b2, _, _⟩ := H r (k+1)
    exact lower G i1 i2 hx hy' a1 a2 b1 b2 ((lo r (k+1)).1 (all r)) (h1 r k) (h2 r k)
      (hc r (k+1)).1 (hc r (k+1)).2 (hgl r (k+1))
  have Ic : ∀ r k, I r k = I r 0 := by
    intro r k
    refine int_ind (p := fun k => I r k = I r 0) rfl ?_ k
    intro k; show I r k = I r 0 ↔ I r (k+1) = I r 0; rw [(Lw r k).1]
  -- one gap seen from both sides
  have main : ∀ r k, I r 0 = G.sg (I (r+1) 0) ∧
      X (r+1) k + Y (r+1) (k+1) = Y r (k+1) + X r (k+1) ∧
      G.lo (I r 0) ≤ Y r (k+1) - X (r+1) k ∧ Y r (k+1) - X (r+1) k ≤ G.hi (I r 0) := by
    intro r k
    obtain ⟨i1, i2, hy, hx, a1, a2, a3, a4⟩ := H r (k+1)
    obtain ⟨j1, j2, _, hx', _⟩ := H (r+1) k
    obtain ⟨_, _, hy'', _⟩ := H (r+1) (k+1)
    obtain ⟨_, q1, q2⟩ := Lw (r+1) k
    have y1 := G.hR _ _ hy; have x1 := G.hL _ _ hx'
    have l1 := G.hlo (I r (k+1)); have l2 := G.hhi (I r (k+1))
    have key : I r (k+1) = G.sg (I (r+1) k) := by
      rcases Int.lt_trichotomy (I r (k+1)) (G.sg (I (r+1) k)) with h | h | h
      · have := G.wk_lt h; omega
      · exact h
      · have := G.wk_lt h; omega
    rw [← key] at q1
    rw [Ic r, Ic (r+1)] at key
    rw [Ic r] at a1 a2 a3 a4 q1
    exact ⟨key, by omega, by omega, by omega⟩
  refine ⟨⟨fun r => I r 0, fun r k => X r (k-2), fun r k => Y r (k-1),
    fun r => ⟨(H r 0).1, (H r 0).2.1⟩, fun r => (main r 0).1, ?_, ?_, ?_, ?_⟩⟩
  · intro r k; have := (H r (k-2)).2.2.2.1; rwa [Ic r] at this
  · intro r k; have := (H r (k-1)).2.2.1; rwa [Ic r] at this
  · intro r k
    have := (main r (k-2)).2.1
    rw [show k - 2 + 1 = k - 1 by omega] at this
    show X (r+1) (k-2) + Y (r+1) (k-1) = Y r (k-1) + X r (k+1-2)
    rw [show k + 1 - 2 = k - 1 by omega]; exact this
  · intro r k
    have := (main r (k-2)).2.2
    rwa [show k - 2 + 1 = k - 1 by omega] at this

/-! ### Rows of blocks and gaps, indexed by the integers -/

section
variable {m : Int} {F U : P}

/-- A gap of `g` uprights starting at column `a`, the first `c` with back left. -/
def GapK (U : P) (β : Bool) (a y c g : Int) : Prop := 1 ≤ c ∧ c < g ∧ U a y true β ∧
  U (a + 2*(g-1)) y false (!β) ∧ (∀ j, 0 ≤ j → j < c → ∃ h, U (a + 2*j) y true h) ∧
  (∀ j, c ≤ j → j < g → ∃ h, U (a + 2*j) y false h)

/-- The block at `b` follows the block at `a`. -/
def Nx (m : Int) (U : P) (β : Bool) (y a b : Int) : Prop :=
  ∃ g c, 2 ≤ g ∧ b = a + 2*m + 2*g ∧ GapK U β (a + 2*m) y c g

theorem Sys.kinds (S : Sys m F U) {β x y g} (C : Core m F U β x y) (g2 : 2 ≤ g)
    (PP : Posts U (x + 2*m) y g) (D : Core m F U β (x + 2*m + 2*g) y) :
    ∃ c, GapK U β (x + 2*m) y c g := by
  have hm := S.hm
  obtain ⟨h0, Q⟩ := C.1 0 (by omega) (by omega)
  obtain ⟨h1, Q'⟩ := D.1 0 (by omega) (by omega)
  obtain ⟨b2, h2, V⟩ := PP 0 (by omega) (by omega)
  obtain ⟨b3, h3, W⟩ := PP (g-1) (by omega) (by omega)
  have V : U (x + 2*m) y b2 h2 := cast2 V (by omega) rfl
  have e1 := S.e2r Q V (by omega) (by omega) (by omega) (by omega)
  have e2 := S.e2l Q' W (by omega) (by omega) (by omega) (by omega)
  obtain ⟨rfl, e1⟩ := e1
  obtain ⟨rfl, e2⟩ := e2
  obtain rfl : h2 = β := by revert e1; cases h0 <;> cases h2 <;> cases β <;> decide
  obtain rfl : h3 = !h2 := by revert e2; cases h1 <;> cases h2 <;> cases h3 <;> decide
  have go : ∀ k : Nat, (k : Int) < g →
      (∀ j : Int, 0 ≤ j → j ≤ k → ∃ h, U (x + 2*m + 2*j) y true h) ∨
      ∃ c : Int, 1 ≤ c ∧ c ≤ k ∧ (∀ j : Int, 0 ≤ j → j < c → ∃ h, U (x + 2*m + 2*j) y true h) ∧
        (∀ j : Int, c ≤ j → j ≤ k → ∃ h, U (x + 2*m + 2*j) y false h) := by
    intro k; induction k with
    | zero =>
      intro _; left; intro j _ _
      obtain rfl : j = 0 := by omega
      exact ⟨h2, cast2 V (by omega) rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨b, h, Z⟩ := PP (k+1) (by omega) (by omega)
      rcases ih (by omega) with L | ⟨c, c1, c2, L, R⟩
      · cases b
        · right
          refine ⟨k+1, by omega, by omega, fun j a b => L j a (by omega), fun j a b => ?_⟩
          obtain rfl : j = k+1 := by omega
          exact ⟨h, Z⟩
        · left; intro j a b
          by_cases e : j = k+1
          · subst e; exact ⟨h, Z⟩
          · exact L j a (by omega)
      · right
        refine ⟨c, c1, by omega, L, fun j a b' => ?_⟩
        by_cases e : j = k+1
        · subst e
          obtain ⟨h', Z'⟩ := R k c2 (Int.le_refl _)
          cases b
          · exact ⟨h, Z⟩
          · rcases S.e1u Z' Z (by omega) (by omega) (by omega) with ⟨_, n⟩ | ⟨n, _⟩
            · exact (n ⟨rfl, rfl⟩).elim
            · omega
        · exact R j a (by omega)
  rcases go (g-1).toNat (by omega) with L | ⟨c, c1, c2, L, R⟩
  · obtain ⟨h, Z⟩ := L (g-1) (by omega) (by omega)
    have := S.uu W Z (by omega) (by omega) (by omega) (by omega)
    simp at this
  · exact ⟨c, c1, by omega, V, W, L, fun j a b => R j a (by omega)⟩

theorem GapK.post {β a y c g j} (H : GapK U β a y c g) (j1 : 0 ≤ j) (j2 : j < g) :
    ∃ b h, U (a + 2*j) y b h := by
  by_cases l : j < c
  · obtain ⟨h, K⟩ := H.2.2.2.2.1 j j1 l; exact ⟨_, h, K⟩
  · obtain ⟨h, K⟩ := H.2.2.2.2.2 j (by omega) j2; exact ⟨_, h, K⟩

theorem Sys.nx_unique (S : Sys m F U) {β x y z z'} (C : Core m F U β z y) (C' : Core m F U β z' y)
    (H : Nx m U β y x z) (H' : Nx m U β y x z') : z = z' := by
  have hm := S.hm
  obtain ⟨g, c, g2, rfl, K⟩ := H
  obtain ⟨g', c', g2', rfl, K'⟩ := H'
  obtain ⟨_, Q⟩ := C.1 0 (by omega) (by omega)
  obtain ⟨_, Q'⟩ := C'.1 0 (by omega) (by omega)
  rcases Int.lt_trichotomy g g' with h | h | h
  · obtain ⟨_, _, V⟩ := K'.post (j := g) (by omega) h
    exact (S.fu Q V (by omega) (by omega) (by omega) (by omega)).elim
  · rw [h]
  · obtain ⟨_, _, V⟩ := K.post (j := g') (by omega) h
    exact (S.fu Q' V (by omega) (by omega) (by omega) (by omega)).elim

theorem Sys.next (S : Sys m F U) {β x y} (C : Core m F U β x y) :
    ∃ z, Core m F U β z y ∧ Nx m U β y x z ∧ ∃ x1, Core m F U β x1 (y + 2*m) ∧ x < x1 ∧
      x1 < x + 2*m ∧ z < x1 + 2*m ∧ (x1 - x) % 2 = 1 := by
  have hm := S.hm
  obtain ⟨g, g2, _, PP, C2, x1, h1, X, l1, l2, l3, odd⟩ := S.right C
  obtain ⟨c, K⟩ := S.kinds C g2 PP C2
  refine ⟨_, C2, ⟨g, c, g2, rfl, K⟩, x1, ?_, l1, l2, by omega, odd⟩
  obtain ⟨w, b, h, W, _, _⟩ := S.endR X
  obtain ⟨h2, T2⟩ := C2.1 (m - 1) (by omega) (by omega)
  have e : w = y + 2*m := by
    by_cases e : w = y + 2*m
    · exact e
    · exact (S.fu T2 W (by omega) (by omega) (by omega) (by omega)).elim
  subst e
  have C3 := S.coreOf (S.blockR X W (by omega) (by omega) (by omega)) W
  obtain ⟨h3, X'⟩ := C3.1 0 (by omega) (by omega)
  have := S.ff X X' (by omega) (by omega) (by omega) (by omega)
  rw [← this.2.2.1] at C3; exact C3

theorem Sys.prev (S : Sys m F U) {β x y} (C : Core m F U β x y) :
    ∃ a, Core m F U β a y ∧ Nx m U β y a x := by
  have hm := S.hm
  obtain ⟨g, g1, _, PP, D⟩ := S.left C
  obtain ⟨z, Cz, H, _⟩ := S.next D
  refine ⟨_, D, ?_⟩
  obtain rfl : z = x := by
    obtain ⟨g', c, g2, e, K⟩ := H
    obtain ⟨_, Q⟩ := C.1 0 (by omega) (by omega)
    obtain ⟨_, Q'⟩ := Cz.1 0 (by omega) (by omega)
    rcases Int.lt_trichotomy g' g with h | h | h
    · obtain ⟨_, _, V⟩ := PP (g - g' - 1) (by omega) (by omega)
      exact (S.fu Q' V (by omega) (by omega) (by omega) (by omega)).elim
    · omega
    · obtain ⟨_, _, V⟩ := K.post (j := g) (by omega) h
      exact (S.fu Q V (by omega) (by omega) (by omega) (by omega)).elim
  exact H

/-- `f` lists the blocks of the row at height `y`. -/
def RowP (m : Int) (F U : P) (β : Bool) (y : Int) (f : Int → Int) : Prop :=
  ∀ k, Core m F U β (f k) y ∧ Nx m U β y (f k) (f (k+1))

/-- The row `f'` lies directly above the row `f`. -/
def Lk (m : Int) (f f' : Int → Int) : Prop :=
  ∀ k, f k < f' k ∧ f' k < f k + 2*m ∧ f (k+1) < f' k + 2*m ∧ (f' k - f k) % 2 = 1

theorem Sys.rowOf (S : Sys m F U) {β x y} (C : Core m F U β x y) :
    ∃ f, f 0 = x ∧ RowP m F U β y f := by
  obtain ⟨f, f0, hf⟩ := int_chain (fun _ a => Core m F U β a y) (fun _ a b => Nx m U β y a b)
    (fun _ a h => by obtain ⟨z, h1, h2, _⟩ := S.next h; exact ⟨z, h1, h2⟩)
    (fun _ a h => S.prev h) x C
  exact ⟨f, f0, hf⟩

theorem Sys.upRow (S : Sys m F U) {β y f} (H : RowP m F U β y f) :
    ∃ f', RowP m F U β (y + 2*m) f' ∧ Lk m f f' := by
  classical
  have hm := S.hm
  have ex : ∀ k, ∃ x1, Core m F U β x1 (y + 2*m) ∧ f k < x1 ∧ x1 < f k + 2*m ∧
      f (k+1) < x1 + 2*m ∧ (x1 - f k) % 2 = 1 := by
    intro k
    obtain ⟨z, h1, h2, h3⟩ := S.next (H k).1
    rw [S.nx_unique h1 (H (k+1)).1 h2 (H k).2] at h3; exact h3
  let f' := fun k => Classical.choose (ex k)
  have hf : ∀ k, Core m F U β (f' k) (y + 2*m) ∧ f k < f' k ∧ f' k < f k + 2*m ∧
      f (k+1) < f' k + 2*m ∧ (f' k - f k) % 2 = 1 := fun k => Classical.choose_spec (ex k)
  refine ⟨f', fun k => ⟨(hf k).1, ?_⟩, fun k => (hf k).2⟩
  obtain ⟨z, h1, h2, _⟩ := S.next (hf k).1
  have a := hf k; have b := hf (k+1)
  obtain ⟨g0, c0, g02, e0, _⟩ := (H k).2
  obtain rfl : z = f' (k+1) := by
    obtain ⟨g, c, g2, e, K⟩ := h2
    obtain ⟨_, Q⟩ := h1.1 0 (by omega) (by omega)
    obtain ⟨_, Q'⟩ := b.1.1 0 (by omega) (by omega)
    obtain ⟨_, Q0⟩ := a.1.1 0 (by omega) (by omega)
    rcases Int.lt_trichotomy z (f' (k+1)) with h | h | h
    · by_cases l : f' (k+1) < z + 2*m
      · have := S.ff Q Q' (by omega) (by omega) (by omega) (by omega); omega
      · omega
    · exact h
    · by_cases l : f' (k+1) < f' k + 2*m
      · have := S.ff Q0 Q' (by omega) (by omega) (by omega) (by omega); omega
      · obtain ⟨_, _, V⟩ := K.post (j := (f' (k+1) - f' k - 2*m)/2) (by omega) (by omega)
        exact (S.fu Q' V (by omega) (by omega) (by omega) (by omega)).elim
  exact h2

/-- Reflection top-bottom. -/
def myF (F : P) : P := fun x y b h => F x (-y - 2) (!b) (!h)
def myU (m : Int) (U : P) : P := fun x y b h => U x (-y - 2*m) b (!h)

theorem myF_myF : myF (myF F) = F := by
  funext x y b h; simp only [myF, Bool.not_not]; rw [show -(-y - 2) - 2 = y by omega]

theorem myU_myU : myU m (myU m U) = U := by
  funext x y b h; simp only [myU, Bool.not_not]; rw [show -(-y - 2*m) - 2*m = y by omega]

theorem Sys.my (S : Sys m F U) : Sys m (myF F) (myU m U) := by
  have h := S.tr.mx.tr
  have e1 : diag (mxU (diag F)) = myF F := by
    funext x y b h; simp [diag, mxU, myF]
  have e2 : diag (mxF m (diag U)) = myU m U := by
    funext x y b h; simp [diag, mxF, myU]
  rwa [e1, e2] at h

theorem Core.my {β x y} (C : Core m F U β x y) :
    Core m (myF F) (myU m U) (!β) x (-y - 2*m) := by
  obtain ⟨vb, vh, V⟩ := C.2
  refine ⟨fun j a b => ?_, vb, !vh, ?_⟩
  · obtain ⟨h, K⟩ := C.1 (m - 1 - j) (by omega) (by omega)
    refine ⟨!h, ?_⟩
    have e : -(-y - 2*m + 2*j) - 2 = y + 2*(m - 1 - j) := by omega
    simpa only [myF, e, Bool.not_not] using K
  · have e : -(-y - 2*m) - 2*m = y := by omega
    simpa only [myU, e, Bool.not_not] using V

theorem myU_back {x y b h} (H : U x y b h) : myU m U x (-y - 2*m) b (!h) := by
  have e : -(-y - 2*m) - 2*m = y := by omega
  simpa only [myU, e, Bool.not_not] using H

theorem Nx.my {β y a b} (H : Nx m U β y a b) : Nx m (myU m U) (!β) (-y - 2*m) a b := by
  obtain ⟨g, c, g2, e, c1, c2, V, W, L, R⟩ := H
  refine ⟨g, c, g2, e, c1, c2, myU_back V, myU_back W, fun j a b => ?_, fun j a b => ?_⟩
  · obtain ⟨h, K⟩ := L j a b; exact ⟨!h, myU_back K⟩
  · obtain ⟨h, K⟩ := R j a b; exact ⟨!h, myU_back K⟩

theorem RowP.my {β y f} (H : RowP m F U β y f) :
    RowP m (myF F) (myU m U) (!β) (-y - 2*m) f := fun k => ⟨(H k).1.my, (H k).2.my⟩

theorem Sys.downRow (S : Sys m F U) {β y f} (H : RowP m F U β (y + 2*m) f) :
    ∃ f', RowP m F U β y f' ∧ Lk m f' f := by
  obtain ⟨f', h1, h2⟩ := S.my.upRow H.my
  have h3 := h1.my
  rw [myF_myF, myU_myU, Bool.not_not,
    show -(-(y + 2*m) - 2*m + 2*m) - 2*m = y by omega] at h3
  refine ⟨fun k => f' (k-1), fun k => ?_, fun k => ?_⟩
  · have := h3 (k-1)
    rw [show k - 1 + 1 = k + 1 - 1 by omega] at this; exact this
  · have a := h2 (k-1); have b := h2 k
    rw [show k - 1 + 1 = k by omega] at a
    show f' (k-1) < f k ∧ f k < f' (k-1) + 2*m ∧ f' (k+1-1) < f k + 2*m ∧
      (f k - f' (k-1)) % 2 = 1
    rw [show k + 1 - 1 = k by omega]
    obtain ⟨g, c, g2, e, _⟩ := (H (k-1)).2
    rw [show k - 1 + 1 = k by omega] at e
    omega

theorem Sys.allRows (S : Sys m F U) {β x y} (C : Core m F U β x y) :
    ∃ Z : Int → Int → Int, Z 0 0 = x ∧ ∀ r, RowP m F U β (y + 2*(m*r)) (Z r) ∧ Lk m (Z r) (Z (r+1)) := by
  obtain ⟨f, f0, hf⟩ := S.rowOf C
  have e : ∀ r, y + 2*(m*(r+1)) = y + 2*(m*r) + 2*m := by
    intro r; rw [Int.mul_add]; omega
  obtain ⟨Z, z0, hZ⟩ := int_chain (fun r a => RowP m F U β (y + 2*(m*r)) a) (fun _ a b => Lk m a b)
    (fun r a h => by rw [e r]; exact S.upRow h)
    (fun r a h => by rw [e r] at h; exact S.downRow h) f (by simpa using hf)
  exact ⟨Z, by rw [z0, f0], hZ⟩

/-- All flat sticks along one line have the same hand. -/
theorem Sys.lineHand (S : Sys m F U) {β y f f'} (H : RowP m F U β y f)
    (H' : RowP m F U β (y + 2*m) f') (K : Lk m f f') : ∃ h, ∀ k,
    F (f k) (y + 2*m - 2) β h ∧ F (f' k) (y + 2*m) β h := by
  have hm := S.hm
  have top : ∀ k, ∃ h, F (f k) (y + 2*m - 2) β h := fun k => by
    obtain ⟨h, T⟩ := (H k).1.1 (m-1) (by omega) (by omega)
    exact ⟨h, cast2 T rfl (by omega)⟩
  have bot : ∀ k, ∃ h, F (f' k) (y + 2*m) β h := fun k => by
    obtain ⟨h, T⟩ := (H' k).1.1 0 (by omega) (by omega)
    exact ⟨h, cast2 T rfl (by omega)⟩
  have e1 : ∀ k h h', F (f k) (y + 2*m - 2) β h → F (f' k) (y + 2*m) β h' → h = h' := by
    intro k h h' T T'
    have := K k
    rcases S.e1f T T' (by omega) (by omega) (by omega) with ⟨_, _⟩ | ⟨_, _, e⟩
    · omega
    · exact e
  have e2 : ∀ k h h', F (f (k+1)) (y + 2*m - 2) β h → F (f' k) (y + 2*m) β h' → h = h' := by
    intro k h h' T T'
    have := K k; obtain ⟨g, c, g2, e, _⟩ := (H k).2
    rcases S.e1f T T' (by omega) (by omega) (by omega) with ⟨_, _⟩ | ⟨_, _, e⟩
    · omega
    · exact e
  obtain ⟨h, T0⟩ := top 0
  have all : ∀ k, F (f k) (y + 2*m - 2) β h := by
    intro k
    refine int_ind (p := fun k => F (f k) (y + 2*m - 2) β h) T0 ?_ k
    intro k
    obtain ⟨h1, B⟩ := bot k
    constructor
    · intro T; obtain ⟨h2, T2⟩ := top (k+1)
      rw [e1 k _ _ T B, ← e2 k _ _ T2 B]; exact T2
    · intro T; obtain ⟨h2, T2⟩ := top k
      rw [e2 k _ _ T B, ← e1 k _ _ T2 B]; exact T2
  refine ⟨h, fun k => ⟨all k, ?_⟩⟩
  obtain ⟨h1, B⟩ := bot k
  rw [e1 k _ _ (all k) B]; exact B

end

/-! ### The marks along one line -/

section
variable {G : Spec} {F U : P}

theorem upMarks (Q : Mk G.m G.ok G.sh F U) {a y c g z e : Int} {h : Bool} (H : GapK U true a y c g)
    (T : F z (y - 2) true h) (ha : a = z + 2*e + 1) (e0 : 0 ≤ e) (e1 : e + g ≤ G.M)
    (hE : (h = true → G.En (e + g - 1)) ∧ (h = false → G.En (G.M - e - 1))) :
    (h = true → UpOK G e c g) ∧ (h = false → UpOK G (G.M - e - g) (g - c) g) := by
  obtain ⟨c1, c2, V, W, L, R⟩ := H
  have hM : G.m = G.M + 1 := rfl
  have mk : ∀ i b h', 0 ≤ i → i < g → U (a + 2*i) y b h' →
      G.ok true (h' != b) (h' == h) (if h = true then e + i else G.M - 1 - e - i) := by
    intro i b h' i0 i1 K
    have := Q.b K T (by omega) (by omega) (by omega) (by omega)
    have e : pos G.m true h (a + 2*i - z) = if h = true then e + i else G.M - 1 - e - i := by
      cases h <;> simp [pos] <;> omega
    rwa [e] at this
  have mV := mk 0 _ _ (by omega) (by omega) (cast2 V (by omega) rfl)
  have mW := mk (g-1) _ _ (by omega) (by omega) W
  constructor
  · rintro rfl
    simp only [ite_true] at mk mV mW
    refine ⟨c1, c2, ?_, ?_, fun i i0 i1 => ?_, fun i i0 i1 => ?_⟩
    · simpa using mV
    · exact hE.1 rfl
    · obtain ⟨h', K⟩ := L i i0 i1
      have := mk i _ _ i0 (by omega) K
      cases h'
      · exact Or.inr this
      · exact Or.inl this
    · obtain ⟨h', K⟩ := R i i0 i1
      have := mk i _ _ (by omega) i1 K
      cases h'
      · exact Or.inr this
      · exact Or.inl this
  · rintro rfl
    simp only [Bool.false_eq_true, ite_false] at mk mV mW
    refine ⟨by omega, by omega, ?_, ?_, fun i i0 i1 => ?_, fun i i0 i1 => ?_⟩
    · rw [show G.M - e - g = G.M - 1 - e - (g-1) by omega]; exact mW
    · rw [show G.M - e - g + g - 1 = G.M - e - 1 by omega]; exact hE.2 rfl
    · obtain ⟨h', K⟩ := R (g-1-i) (by omega) (by omega)
      have := mk (g-1-i) _ _ (by omega) (by omega) K
      rw [show G.M - 1 - e - (g-1-i) = G.M - e - g + i by omega] at this
      cases h'
      · exact Or.inl this
      · exact Or.inr this
    · obtain ⟨h', K⟩ := L (g-1-i) (by omega) (by omega)
      have := mk (g-1-i) _ _ (by omega) (by omega) K
      rw [show G.M - 1 - e - (g-1-i) = G.M - e - g + i by omega] at this
      cases h'
      · exact Or.inl this
      · exact Or.inr this

theorem loMarks (Q : Mk G.m G.ok G.sh F U) {a y c g z f : Int} {h : Bool} (H : GapK U true a y c g)
    (T : F z (y + 2*G.m) true h) (ha : a = z + 2*f + 1) (f0 : 0 ≤ f) (f1 : f + g ≤ G.M) :
    (h = true → LoOK G f c g) ∧ (h = false → LoOK G (G.M - f - g) (g - c) g) := by
  obtain ⟨c1, c2, V, W, L, R⟩ := H
  have hM : G.m = G.M + 1 := rfl
  have mk : ∀ i b h', 0 ≤ i → i < g → U (a + 2*i) y b h' →
      G.ok false (h' == b) (h' == h) (if h = true then f + i else G.M - 1 - f - i) := by
    intro i b h' i0 i1 K
    have := Q.t K T (by omega) (by omega) (by omega) (by omega)
    have e : pos G.m true h (a + 2*i - z) = if h = true then f + i else G.M - 1 - f - i := by
      cases h <;> simp [pos] <;> omega
    rwa [e] at this
  constructor
  · rintro rfl
    simp only [ite_true] at mk
    refine ⟨fun i i0 i1 => ?_, fun i i0 i1 => ?_⟩
    · obtain ⟨h', K⟩ := L i i0 i1
      have := mk i _ _ i0 (by omega) K
      cases h' <;> exact this
    · obtain ⟨h', K⟩ := R i i0 i1
      have := mk i _ _ (by omega) i1 K
      cases h' <;> exact this
  · rintro rfl
    simp only [Bool.false_eq_true, ite_false] at mk
    refine ⟨fun i i0 i1 => ?_, fun i i0 i1 => ?_⟩
    · obtain ⟨h', K⟩ := R (g-1-i) (by omega) (by omega)
      have := mk (g-1-i) _ _ (by omega) (by omega) K
      rw [show G.M - 1 - f - (g-1-i) = G.M - f - g + i by omega] at this
      cases h' <;> exact this
    · obtain ⟨h', K⟩ := L (g-1-i) (by omega) (by omega)
      have := mk (g-1-i) _ _ (by omega) (by omega) K
      rw [show G.M - 1 - f - (g-1-i) = G.M - f - g + i by omega] at this
      cases h' <;> exact this

theorem sh_pos {d : Int} (H : G.sh d) (h : 0 < d) : ∃ q, G.En q ∧ d = 2*q + 3 := by
  rcases H with H | ⟨i, y, i1, i2, hy, e⟩
  · exact H
  · have := G.hR _ _ hy; have := G.bk_le i2; have := G.l_pos
    have hM : G.m = G.M + 1 := rfl
    have hl : G.l = G.K + 1 + G.wk G.s + 2*G.v := rfl
    have hK : G.K = G.wk G.s + 4*G.v := rfl
    have := G.wk_nonneg G.hs; omega

/-- A tiling with backs up and one line of hand + gives an assignment. -/
theorem assign_of (S : Sys G.m F U) (Q : Mk G.m G.ok G.sh F U) {x y : Int}
    (C : Core G.m F U true x y) (T0 : F x (y + 2*G.m - 2) true true) : Nonempty (GapAssign G) := by
  classical
  have hm := S.hm
  have hM : G.m = G.M + 1 := rfl
  obtain ⟨Z, z0, hZ⟩ := S.allRows C
  have e : ∀ r, y + 2*(G.m*(r+1)) = y + 2*(G.m*r) + 2*G.m := by
    intro r; rw [Int.mul_add]; omega
  have LH := fun r => S.lineHand (hZ r).1 (by rw [← e r]; exact (hZ (r+1)).1) (hZ r).2
  let lam := fun r => Classical.choose (LH r)
  have hl : ∀ r k, F (Z r k) (y + 2*(G.m*r) + 2*G.m - 2) true (lam r) ∧
      F (Z (r+1) k) (y + 2*(G.m*r) + 2*G.m) true (lam r) := fun r => Classical.choose_spec (LH r)
  have N := fun r k => ((hZ r).1 k).2
  let g := fun r k => Classical.choose (N r k)
  let c := fun r k => Classical.choose (Classical.choose_spec (N r k))
  have hg : ∀ r k, 2 ≤ g r k ∧ Z r (k+1) = Z r k + 2*G.m + 2*g r k ∧
      GapK U true (Z r k + 2*G.m) (y + 2*(G.m*r)) (c r k) (g r k) :=
    fun r k => Classical.choose_spec (Classical.choose_spec (N r k))
  refine assemble G g c (fun r k => (Z (r+1) k + 2*G.m - Z r (k+1) - 1)/2)
    (fun r k => (Z r k + 2*G.m - Z (r+1) k - 1)/2) lam ?_ ?_ ?_ ?_ ?_ ?_
  · have := (hl 0 0).1
    rw [z0] at this
    have := S.ff this T0 (by omega) (by omega) (by simp; omega) (by simp; omega)
    exact this.2.2.2
  · intro r k; have := (hg r k).2.2; exact ⟨this.1, this.2.1⟩
  · intro r k
    have a := hg (r+1) k; have b := (hZ r).2 k; have b' := (hZ r).2 (k+1)
    have d := (hg r k).2.1
    have T := (hl r (k+1)).1
    refine upMarks Q a.2.2 (z := Z r (k+1)) (by rw [e r]; exact T) (by omega) (by omega) (by omega) ⟨?_, ?_⟩
    · intro h
      have q := Q.sf T (hl r (k+1)).2 (by omega) (by omega) (by omega) (by omega)
      rw [if_pos h] at q
      obtain ⟨q, hq, eq⟩ := sh_pos q (by omega)
      rwa [show (Z (r+1) k + 2*G.m - Z r (k+1) - 1)/2 + g (r+1) k - 1 = q by omega]
    · intro h
      have q := Q.sf T (hl r k).2 (by omega) (by omega) (by omega) (by omega)
      rw [if_neg (by rw [h]; exact Bool.false_ne_true)] at q
      obtain ⟨q, hq, eq⟩ := sh_pos q (by omega)
      rwa [show G.M - (Z (r+1) k + 2*G.m - Z r (k+1) - 1)/2 - 1 = q by omega]
  · intro r k
    have a := hg r k; have b := (hZ r).2 k
    exact loMarks Q a.2.2 (hl r k).2 (by omega) (by omega) (by omega)
  · intro r k
    have a := hg (r+1) k; have b := (hZ r).2 k; have b' := (hZ r).2 (k+1)
    have d := (hg r k).2.1
    show (Z (r+1) k + 2*G.m - Z r (k+1) - 1)/2 + g (r+1) k +
      (Z r (k+1) + 2*G.m - Z (r+1) (k+1) - 1)/2 = G.M
    omega
  · intro r k
    have a := hg (r+1) k; have b := (hZ r).2 k; have b' := (hZ r).2 (k+1)
    have d := (hg r k).2.1; have d' := (hg r (k+1)).2.1
    show (Z (r+1) (k+1) + 2*G.m - Z r (k+1+1) - 1)/2 + g r (k+1) =
      (Z (r+1) k + 2*G.m - Z r (k+1) - 1)/2 + g (r+1) k
    omega

theorem Mk.my {m : Int} {ok sh F U} (S : Mk m ok sh F U) : Mk m ok sh (myF F) (myU m U) := by
  have h := S.tr.mx.tr
  have e1 : diag (mxU (diag F)) = myF F := by
    funext x y b h; simp [diag, mxU, myF]
  have e2 : diag (mxF m (diag U)) = myU m U := by
    funext x y b h; simp [diag, mxF, myU]
  rwa [e1, e2] at h

theorem assign_of_core (S : Sys G.m F U) (Q : Mk G.m G.ok G.sh F U) {β : Bool} {x y : Int}
    (C : Core G.m F U β x y) : Nonempty (GapAssign G) := by
  have up : ∀ {F U : P} {x y : Int}, Sys G.m F U → Mk G.m G.ok G.sh F U → Core G.m F U true x y →
      Nonempty (GapAssign G) := by
    intro F U x y S Q C
    have hm := S.hm
    obtain ⟨h, T⟩ := C.1 (G.m - 1) (by omega) (by omega)
    have T : F x (y + 2*G.m - 2) true h := cast2 T rfl (by omega)
    cases h
    · -- reflect left to right
      obtain ⟨_, _, V⟩ := C.2
      obtain ⟨wb, wh, W⟩ := S.flankL C.blk V
      have C' : Core G.m (mxF G.m F) (mxU U) true (-x - 2*G.m) y := by
        refine ⟨fun j a b => ?_, !wb, !wh, cast2 (mxU_back W) (by omega) rfl⟩
        obtain ⟨h, K⟩ := C.1 j a b
        exact ⟨!h, mxF_back K⟩
      exact assign_of S.mx Q.mx C' (mxF_back T)
    · exact assign_of S Q C T
  cases β
  · exact up S.my Q.my C.my
  · exact up S Q C

end

theorem toMk {m : Int} {ok sh} {T : Stick → Prop} (H : Marks m ok sh T) : Mk m ok sh (fl T) (ur T) where
  sf A B a b c d := H.sf _ _ A B rfl rfl a b c d rfl
  su A B a b c d := H.su _ _ A B rfl rfl a b c d rfl
  r A B := H.r _ _ A B rfl rfl
  l A B := H.l _ _ A B rfl rfl
  t A B := H.t _ _ A B rfl rfl
  b A B := H.b _ _ A B rfl rfl

end RowsForced

open RowsForced in
/-- **The encoding.**  One 2 x 2m stick with the rules E0, E1, E2 and the marks of `G` tiles the plane exactly
when `G` has a gap assignment. -/
theorem tiles_iff_gapAssign (G : Spec) :
    (∃ T, Tiling G.m T ∧ Rules G.m T ∧ Marks G.m G.ok G.sh T) ↔ Nonempty (GapAssign G) := by
  constructor
  · rintro ⟨T, H, R, K⟩
    have S := toSys (by have := m_pos G; omega) H R
    have Q := toMk K
    rcases S.start with ⟨β, x, y, C⟩ | ⟨β, x, y, C⟩
    · exact assign_of_core S Q C
    · exact assign_of_core S.tr Q.tr C
  · rintro ⟨A⟩
    exact ⟨built A, built_tiles A, built_rules A, built_marks A⟩
