import Mathlib

/-!
No large flat rectangles. This holds for any square-free relation `Γ`
in place of the undirected graph, and for any graph over the complex that is injective on
neighbours and lifts squares, in place of the universal cover.

A vertex of the complex has three coordinates. Each has a side (`false` is `A`, `true` is `B`)
and a label. The only condition used here is `Valid`: an `A` coordinate followed by a `B`
coordinate has labels related by `Γ`.
-/

namespace CdTwo.Flat

variable {Λ : Type} (Γ : Λ → Λ → Prop)

/-- Three coordinates, each with a side and a label. -/
abbrev St (Λ : Type) := Fin 3 → Bool × Λ

/-- The condition on vertices. -/
def Valid (v : St Λ) : Prop :=
  ∀ i, (v i).1 = false → (v (i + 1)).1 = true → Γ (v i).2 (v (i + 1)).2

/-- `v` and `w` differ exactly in coordinate `i`, which changes its side. -/
def Step (i : Fin 3) (v w : St Λ) : Prop := (w i).1 = !(v i).1 ∧ ∀ j, j ≠ i → w j = v j

/-- `Γ` has no four-cycle. -/
def SqFree : Prop := ∀ x x' y y', Γ x y → Γ x y' → Γ x' y → Γ x' y' → x = x' ∨ y = y'

/-- A graph over the complex: its edges map to edges, it is injective on neighbours, and squares
of the complex lift to closed squares. -/
structure Cov (W : Type) where
  G : SimpleGraph W
  π : W → St Λ
  val : ∀ w, Valid Γ (π w)
  step : ∀ {w w'}, G.Adj w w' → ∃ i, Step i (π w) (π w')
  inj : ∀ {w a b}, G.Adj w a → G.Adj w b → π a = π b → a = b
  sq : ∀ {w a b i j F}, G.Adj w a → G.Adj w b → Step i (π w) (π a) → Step j (π w) (π b) → i ≠ j →
    Step j (π a) F → Step i (π b) F → Valid Γ F → ∃ c, G.Adj a c ∧ G.Adj b c ∧ π c = F

variable {Γ} {W : Type} (X : Cov Γ W)

lemma Step.symm {i : Fin 3} {v w : St Λ} (h : Step i v w) : Step i w v :=
  ⟨by rw [h.1, Bool.not_not], fun j hj => (h.2 j hj).symm⟩

lemma Step.unique {i j : Fin 3} {v w : St Λ} (h : Step i v w) (h' : Step j v w) : i = j := by
  by_contra e
  have := h.1
  rw [h'.2 i e] at this
  cases hv : (v i).1 <;> simp [hv] at this

namespace Cov

/-- An edge of colour `i`. -/
def Edge (i : Fin 3) (w w' : W) : Prop := X.G.Adj w w' ∧ Step i (X.π w) (X.π w')

variable {X}

lemma Edge.symm {i : Fin 3} {w w' : W} (h : X.Edge i w w') : X.Edge i w' w :=
  ⟨h.1.symm, h.2.symm⟩

variable (X)

/-- A flat rectangle: its unit squares are squares of the complex, and it is geodesic. This is
Genevois, Definition 3.2. Only two opposite corners are used, so only their distance is asked
for, which makes the theorem below stronger. -/
structure Rect (p q : ℕ) (f : ℕ → ℕ → W) : Prop where
  sq : ∀ x < p, ∀ y < q, ∃ i j, i ≠ j ∧ X.Edge i (f x y) (f (x + 1) y) ∧
    X.Edge j (f x y) (f x (y + 1)) ∧ X.Edge j (f (x + 1) y) (f (x + 1) (y + 1)) ∧
    X.Edge i (f x (y + 1)) (f (x + 1) (y + 1))
  geo : ∀ w : X.G.Walk (f 0 0) (f p q), p + q ≤ w.length

/-- The same with all vertical edges of one colour `k`, and a colour `h x` for each horizontal
step. -/
structure Strip (p q : ℕ) (k : Fin 3) (h : ℕ → Fin 3) (f : ℕ → ℕ → W) : Prop where
  hor : ∀ x < p, ∀ y ≤ q, X.Edge (h x) (f x y) (f (x + 1) y)
  ver : ∀ x ≤ p, ∀ y < q, X.Edge k (f x y) (f x (y + 1))
  ne : ∀ x < p, h x ≠ k
  geo : ∀ w : X.G.Walk (f 0 0) (f p q), p + q ≤ w.length

variable {X} {p q : ℕ} {k : Fin 3} {h : ℕ → Fin 3} {f : ℕ → ℕ → W}

namespace Strip

/-- Monotone walks in the grid. -/
lemma walk (R : X.Strip p q k h f) {x y : ℕ} (hy : y ≤ q) :
    ∀ m n, x + m ≤ p → y + n ≤ q →
      ∃ w : X.G.Walk (f x y) (f (x + m) (y + n)), w.length = m + n := by
  intro m n hm hn
  induction n with
  | zero =>
    induction m with
    | zero => exact ⟨.nil, rfl⟩
    | succ m ih =>
      obtain ⟨w, hw⟩ := ih (by omega)
      refine ⟨w.concat (R.hor (x + m) (by omega) _ hy).1, ?_⟩
      rw [SimpleGraph.Walk.length_concat, hw]
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih (by omega)
    refine ⟨w.concat (R.ver (x + m) hm _ (by omega)).1, ?_⟩
    rw [SimpleGraph.Walk.length_concat, hw]; omega

/-- Two different points on a monotone path are different vertices. -/
lemma distinct (R : X.Strip p q k h f) {x y m n : ℕ} (hx : x + m ≤ p) (hy : y + n ≤ q)
    (hmn : 0 < m + n) : f x y ≠ f (x + m) (y + n) := by
  intro e
  obtain ⟨w₁, h₁⟩ := R.walk (x := 0) (Nat.zero_le q) x y (by omega) (by omega)
  obtain ⟨w₂, h₂⟩ := R.walk (x := x + m) hy (p - (x + m)) (q - (y + n)) (by omega) (by omega)
  have := R.geo ((w₁.copy rfl (by rw [Nat.zero_add, Nat.zero_add, e])).append
    (w₂.copy rfl (by congr 1 <;> omega)))
  rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_copy,
    SimpleGraph.Walk.length_copy, h₁, h₂] at this
  omega

/-- The side of coordinate `i` in column `x`. -/
def side (_ : X.Strip p q k h f) (i : Fin 3) (x : ℕ) : Bool := (X.π (f x 0) i).1

/-- Away from `k`, the coordinates are constant up each column. -/
lemma const (R : X.Strip p q k h f) {x : ℕ} (hx : x ≤ p) {i : Fin 3} (hi : i ≠ k) :
    ∀ y ≤ q, X.π (f x y) i = X.π (f x 0) i := by
  intro y hy
  induction y with
  | zero => rfl
  | succ y ih => rw [(R.ver x hx y (by omega)).2.2 i hi, ih (by omega)]

/-- Coordinate `k` is constant along each row. -/
lemma const' (R : X.Strip p q k h f) {y : ℕ} (hy : y ≤ q) :
    ∀ x ≤ p, X.π (f x y) k = X.π (f 0 y) k := by
  intro x hx
  induction x with
  | zero => rfl
  | succ x ih => rw [(R.hor x (by omega) y hy).2.2 k (R.ne x (by omega)).symm, ih (by omega)]

/-- Some interior row has coordinate `k` on a given side. -/
lemma row (R : X.Strip p q k h f) (hq : 3 ≤ q) (x : ℕ) (hx : x ≤ p) (b : Bool) :
    ∃ y, 1 ≤ y ∧ y + 1 ≤ q ∧ (X.π (f x y) k).1 = b := by
  by_cases hb : (X.π (f x 1) k).1 = b
  · exact ⟨1, le_rfl, by omega, hb⟩
  · refine ⟨2, by omega, by omega, ?_⟩
    rw [(R.ver x hx 1 (by omega)).2.1]
    cases b <;> simpa using hb

/-- The two horizontal neighbours of an interior column, when both steps have the colour `m`, have
different labels in coordinate `m`. -/
lemma hor_ne (R : X.Strip p q k h f) {x y : ℕ} (hx : x + 2 ≤ p) (hy : y ≤ q)
    (e : h x = h (x + 1)) : (X.π (f x y) (h x)).2 ≠ (X.π (f (x + 2) y) (h x)).2 := by
  intro e2
  have a := (R.hor x (by omega) y hy)
  have b : X.Edge (h (x + 1)) (f (x + 1) y) (f (x + 2) y) := (R.hor (x + 1) (by omega) y hy)
  rw [← e] at b
  have D : f x y ≠ f (x + 2) y := R.distinct (m := 2) (n := 0) hx hy (by omega)
  refine D (X.inj a.1.symm b.1 (funext fun j => ?_))
  by_cases hj : j = h x
  · subst hj
    exact Prod.ext (by rw [b.2.1, a.2.1, Bool.not_not]) e2
  · rw [b.2.2 j hj, a.2.2 j hj]

/-- The two vertical neighbours have different labels in coordinate `k`. -/
lemma ver_ne (R : X.Strip p q k h f) {x y : ℕ} (hx : x ≤ p) (hy : y + 2 ≤ q) :
    (X.π (f x y) k).2 ≠ (X.π (f x (y + 2)) k).2 := by
  intro e2
  have a := (R.ver x hx y (by omega))
  have b : X.Edge k (f x (y + 1)) (f x (y + 2)) := (R.ver x hx (y + 1) (by omega))
  have D : f x y ≠ f x (y + 2) := R.distinct (m := 0) (n := 2) hx hy (by omega)
  refine D (X.inj a.1.symm b.1 (funext fun j => ?_))
  by_cases hj : j = k
  · subst hj
    exact Prod.ext (by rw [b.2.1, a.2.1, Bool.not_not]) e2
  · rw [b.2.2 j hj, a.2.2 j hj]

lemma fin3 (k i : Fin 3) (h : i ≠ k) : i = k + 1 ∨ i = k + 2 := by
  revert k i; decide

lemma fin3' (k : Fin 3) : k + 1 ≠ k ∧ k + 2 ≠ k ∧ k + 1 ≠ k + 2 ∧ k + 1 + 1 = k + 2 ∧
    k + 2 + 1 = k := by revert k; decide

/-- If coordinate `k + 1` is on side `A` in an interior column, one of the two steps there has
colour `k + 2`. Otherwise the four neighbours at a row with `k` on side `B` give a four-cycle. -/
lemma ruleA (hΓ : SqFree Γ) (R : X.Strip p q k h f) (hq : 3 ≤ q) {x : ℕ} (hx : x + 2 ≤ p)
    (hs : R.side (k + 1) (x + 1) = false) : h x = k + 2 ∨ h (x + 1) = k + 2 := by
  by_contra hc
  push Not at hc
  obtain ⟨k1, k2, k12, -, -⟩ := fin3' k
  have e1 : h x = k + 1 := (fin3 k _ (R.ne x (by omega))).resolve_right hc.1
  have e2 : h (x + 1) = k + 1 := (fin3 k _ (R.ne (x + 1) (by omega))).resolve_right hc.2
  obtain ⟨y, hy1, hy2, hy⟩ := R.row hq (x + 1) (by omega) true
  obtain ⟨y, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
  have hs' : ∀ z ≤ q, (X.π (f (x + 1) z) (k + 1)).1 = false := fun z hz => by
    rw [R.const (by omega) k1 z hz]; exact hs
  have key : ∀ x' ≤ p, ∀ y' ≤ q, (X.π (f x' y') k).1 = false → (X.π (f x' y') (k + 1)).1 = true →
      Γ (X.π (f 0 y') k).2 (X.π (f x' 0) (k + 1)).2 := by
    intro x' hx' y' hy' h1 h2
    have := X.val (f x' y') k h1 h2
    rwa [R.const' hy' x' hx', R.const hx' k1 y' hy'] at this
  have l : ∀ z ≤ q, (X.π (f x z) (k + 1)).1 = true := fun z hz => by
    have := (R.hor x (by omega) z hz).2.symm.1
    rw [e1, hs' z hz] at this; exact this
  have r : ∀ z ≤ q, (X.π (f (x + 2) z) (k + 1)).1 = true := fun z hz => by
    have := (R.hor (x + 1) (by omega) z hz).2.1
    rw [e2, hs' z hz] at this; exact this
  have kk : ∀ x' ≤ p, ∀ z ≤ q, (X.π (f x' z) k).1 = (X.π (f (x + 1) z) k).1 :=
    fun x' hx' z hz => by rw [R.const' hz x' hx', R.const' hz (x + 1) (by omega)]
  have d : (X.π (f (x + 1) y) k).1 = false := by
    have := (R.ver (x + 1) (by omega) y (by omega)).2.symm.1
    rw [hy] at this; exact this
  have u : (X.π (f (x + 1) (y + 2)) k).1 = false := by
    have := (R.ver (x + 1) (by omega) (y + 1) (by omega)).2.1
    rw [hy] at this; exact this
  rcases hΓ _ _ _ _
    (key x (by omega) y (by omega) (by rw [kk _ (by omega) _ (by omega), d]) (l _ (by omega)))
    (key (x + 2) hx y (by omega) (by rw [kk _ hx _ (by omega), d]) (r _ (by omega)))
    (key x (by omega) (y + 2) (by omega) (by rw [kk _ (by omega) _ (by omega), u])
      (l _ (by omega)))
    (key (x + 2) hx (y + 2) (by omega) (by rw [kk _ hx _ (by omega), u]) (r _ (by omega)))
    with e | e
  · exact R.ver_ne (Nat.zero_le p) (by omega) e
  · have := R.hor_ne (x := x) (y := 0) hx (Nat.zero_le q) (e1.trans e2.symm)
    rw [e1] at this; exact this e

/-- The mirror rule: if coordinate `k + 2` is on side `B` in an interior column, one of the two
steps there has colour `k + 1`. -/
lemma ruleB (hΓ : SqFree Γ) (R : X.Strip p q k h f) (hq : 3 ≤ q) {x : ℕ} (hx : x + 2 ≤ p)
    (hs : R.side (k + 2) (x + 1) = true) : h x = k + 1 ∨ h (x + 1) = k + 1 := by
  by_contra hc
  push Not at hc
  obtain ⟨k1, k2, k12, -, k3⟩ := fin3' k
  have e1 : h x = k + 2 := (fin3 k _ (R.ne x (by omega))).resolve_left hc.1
  have e2 : h (x + 1) = k + 2 := (fin3 k _ (R.ne (x + 1) (by omega))).resolve_left hc.2
  obtain ⟨y, hy1, hy2, hy⟩ := R.row hq (x + 1) (by omega) false
  obtain ⟨y, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
  have hs' : ∀ z ≤ q, (X.π (f (x + 1) z) (k + 2)).1 = true := fun z hz => by
    rw [R.const (by omega) k2 z hz]; exact hs
  have key : ∀ x' ≤ p, ∀ y' ≤ q, (X.π (f x' y') k).1 = true → (X.π (f x' y') (k + 2)).1 = false →
      Γ (X.π (f x' 0) (k + 2)).2 (X.π (f 0 y') k).2 := by
    intro x' hx' y' hy' h1 h2
    have := X.val (f x' y') (k + 2) h2 (by rw [k3]; exact h1)
    rwa [k3, R.const' hy' x' hx', R.const hx' k2 y' hy'] at this
  have l : ∀ z ≤ q, (X.π (f x z) (k + 2)).1 = false := fun z hz => by
    have := (R.hor x (by omega) z hz).2.symm.1
    rw [e1, hs' z hz] at this; exact this
  have r : ∀ z ≤ q, (X.π (f (x + 2) z) (k + 2)).1 = false := fun z hz => by
    have := (R.hor (x + 1) (by omega) z hz).2.1
    rw [e2, hs' z hz] at this; exact this
  have kk : ∀ x' ≤ p, ∀ z ≤ q, (X.π (f x' z) k).1 = (X.π (f (x + 1) z) k).1 :=
    fun x' hx' z hz => by rw [R.const' hz x' hx', R.const' hz (x + 1) (by omega)]
  have d : (X.π (f (x + 1) y) k).1 = true := by
    have := (R.ver (x + 1) (by omega) y (by omega)).2.symm.1
    rw [hy] at this; exact this
  have u : (X.π (f (x + 1) (y + 2)) k).1 = true := by
    have := (R.ver (x + 1) (by omega) (y + 1) (by omega)).2.1
    rw [hy] at this; exact this
  rcases hΓ _ _ _ _
    (key x (by omega) y (by omega) (by rw [kk _ (by omega) _ (by omega), d]) (l _ (by omega)))
    (key x (by omega) (y + 2) (by omega) (by rw [kk _ (by omega) _ (by omega), u])
      (l _ (by omega)))
    (key (x + 2) hx y (by omega) (by rw [kk _ hx _ (by omega), d]) (r _ (by omega)))
    (key (x + 2) hx (y + 2) (by omega) (by rw [kk _ hx _ (by omega), u]) (r _ (by omega)))
    with e | e
  · have := R.hor_ne (x := x) (y := 0) hx (Nat.zero_le q) (e1.trans e2.symm)
    rw [e1] at this; exact this e
  · exact R.ver_ne (Nat.zero_le p) (by omega) e

/-- An interior column of type `BA`. -/
def Bad (R : X.Strip p q k h f) (x : ℕ) : Prop :=
  0 < x ∧ x < p ∧ R.side (k + 2) x = true ∧ R.side (k + 1) x = false

/-- With no `BA` column there is no wide strip. -/
lemma no_good (hΓ : SqFree Γ) (R : X.Strip p q k h f) (hp : 5 ≤ p) (hq : 3 ≤ q)
    (hR : ∀ x, ¬ R.Bad x) : False := by
  obtain ⟨k1, k2, k12, -, -⟩ := fin3' k
  -- how one step changes the two sides
  have tog : ∀ x < p, (h x = k + 1 ∧ R.side (k + 1) (x + 1) = !R.side (k + 1) x ∧
      R.side (k + 2) (x + 1) = R.side (k + 2) x) ∨
      (h x = k + 2 ∧ R.side (k + 2) (x + 1) = !R.side (k + 2) x ∧
      R.side (k + 1) (x + 1) = R.side (k + 1) x) := by
    intro x hx
    have E := (R.hor x hx 0 (Nat.zero_le q)).2
    rcases fin3 k _ (R.ne x hx) with e | e <;> rw [e] at E
    · exact .inl ⟨e, E.1, congrArg Prod.fst (E.2 _ k12.symm)⟩
    · exact .inr ⟨e, E.1, congrArg Prod.fst (E.2 _ k12)⟩
  -- a column of type `AA` or `BB` two steps from the ends is impossible
  have no : ∀ x, x + 3 ≤ p → 1 ≤ x → R.side (k + 1) (x + 1) ≠ R.side (k + 2) (x + 1) := by
    intro x hx hx1 e
    have t1 := tog x (by omega)
    have t2 := tog (x + 1) (by omega)
    have n1 := hR x
    have n2 := hR (x + 2)
    simp only [Bad, not_and] at n1 n2
    have n1 := n1 (by omega) (by omega)
    have n2 := n2 (by omega) (by omega)
    have t2' : (h (x + 1) = k + 1 ∧ R.side (k + 1) (x + 2) = !R.side (k + 1) (x + 1) ∧
      R.side (k + 2) (x + 2) = R.side (k + 2) (x + 1)) ∨
      (h (x + 1) = k + 2 ∧ R.side (k + 2) (x + 2) = !R.side (k + 2) (x + 1) ∧
      R.side (k + 1) (x + 2) = R.side (k + 1) (x + 1)) := t2
    cases hs : R.side (k + 1) (x + 1)
    · have r := R.ruleA hΓ hq (x := x) (by omega) hs
      rw [hs] at e t1 t2'
      rw [← e] at t1 t2'
      rcases r with r | r
      · rcases t1 with t | t
        · exact k12 (t.1.symm.trans r)
        · exact n1 (by simpa using t.2.1.symm) t.2.2.symm
      · rcases t2' with t | t
        · exact k12 (t.1.symm.trans r)
        · exact n2 t.2.1 t.2.2
    · have r := R.ruleB hΓ hq (x := x) (by omega) (by rw [← e, hs])
      rw [hs] at e t1 t2'
      rw [← e] at t1 t2'
      rcases r with r | r
      · rcases t1 with t | t
        · exact n1 t.2.2.symm (by simpa using t.2.1.symm)
        · exact k12 (r.symm.trans t.1)
      · rcases t2' with t | t
        · exact n2 t.2.2 t.2.1
        · exact k12 (r.symm.trans t.1)
  have a := no 1 (by omega) le_rfl
  have b := no 2 (by omega) (by omega)
  have c : (h 2 = k + 1 ∧ R.side (k + 1) (2 + 1) = !R.side (k + 1) (1 + 1) ∧
      R.side (k + 2) (2 + 1) = R.side (k + 2) (1 + 1)) ∨
      (h 2 = k + 2 ∧ R.side (k + 2) (2 + 1) = !R.side (k + 2) (1 + 1) ∧
      R.side (k + 1) (2 + 1) = R.side (k + 1) (1 + 1)) := tog 2 (by omega)
  revert a b c
  generalize R.side (k + 1) (1 + 1) = s1
  generalize R.side (k + 2) (1 + 1) = s2
  generalize R.side (k + 1) (2 + 1) = s3
  generalize R.side (k + 2) (2 + 1) = s4
  cases s1 <;> cases s2 <;> cases s3 <;> cases s4 <;> simp

/-- Exchange a `BA` column for an `AB` column across the squares of its corners. -/
lemma exchange (hΓ : SqFree Γ) (R : X.Strip p q k h f) (hq : 3 ≤ q) {x : ℕ}
    (hB : R.Bad (x + 1)) :
    ∃ h' f', ∃ R' : X.Strip p q k h' f', ¬ R'.Bad (x + 1) ∧ ∀ x', R'.Bad x' → R.Bad x' := by
  obtain ⟨-, hxp, hs2, hs1⟩ := hB
  obtain ⟨k1, k2, k12, -, k3⟩ := fin3' k
  have hab : h x ≠ h (x + 1) := by
    intro e
    have r1 := R.ruleA hΓ hq (x := x) (by omega) hs1
    have r2 := R.ruleB hΓ hq (x := x) (by omega) hs2
    rw [← e, or_self] at r1 r2
    exact k12 (r2.symm.trans r1)
  have hak := R.ne x (by omega)
  have hbk := R.ne (x + 1) (by omega)
  -- the two steps at the column
  have E1 : ∀ y ≤ q, X.Edge (h x) (f (x + 1) y) (f x y) := fun y hy => (R.hor x (by omega) y hy).symm
  have E2 : ∀ y ≤ q, X.Edge (h (x + 1)) (f (x + 1) y) (f (x + 2) y) :=
    fun y hy => R.hor (x + 1) (by omega) y hy
  let F : ℕ → St Λ := fun y j => if j = h (x + 1) then X.π (f (x + 2) y) j else X.π (f x y) j
  have Fb : ∀ y, F y (h (x + 1)) = X.π (f (x + 2) y) (h (x + 1)) := fun y => ite_eq_left rfl
  have Fn : ∀ y j, j ≠ h (x + 1) → F y j = X.π (f x y) j := fun y j hj => ite_eq_right hj
  have S1 : ∀ y ≤ q, Step (h (x + 1)) (X.π (f x y)) (F y) := fun y hy =>
    ⟨by rw [Fb, (E2 y hy).2.1, (E1 y hy).2.2 _ hab.symm], Fn y⟩
  have S2 : ∀ y ≤ q, Step (h x) (X.π (f (x + 2) y)) (F y) := fun y hy => by
    refine ⟨by rw [Fn y _ hab, (E1 y hy).2.1, (E2 y hy).2.2 _ hab], fun j hj => ?_⟩
    by_cases hjb : j = h (x + 1)
    · subst hjb; exact Fb y
    · rw [Fn y j hjb, (E1 y hy).2.2 j hj, (E2 y hy).2.2 j hjb]
  -- the values of the corner, side by side with the neighbour that changes the same coordinate
  have Fk1 : ∀ y ≤ q, F y k = X.π (f x y) k := fun y _ => Fn y k hbk.symm
  have Fk2 : ∀ y ≤ q, F y k = X.π (f (x + 2) y) k := fun y hy => (S2 y hy).2 k hak.symm
  have side1 : ∀ y ≤ q, (F y (k + 1)).1 = true := fun y hy => by
    have s0 : (X.π (f (x + 1) y) (k + 1)).1 = false := by
      rw [R.const (by omega) k1 y hy]; exact hs1
    by_cases e : k + 1 = h (x + 1)
    · rw [e, Fb, (E2 y hy).2.1, ← e, s0]; rfl
    · have e' : k + 1 = h x := by
        rcases fin3 k _ hak with a | a
        · exact a.symm
        · rcases fin3 k _ hbk with b | b
          · exact absurd b.symm e
          · exact absurd (a.trans b.symm) hab
      rw [Fn y _ e, e', (E1 y hy).2.1, ← e', s0]; rfl
  have side2 : ∀ y ≤ q, (F y (k + 2)).1 = false := fun y hy => by
    have s0 : (X.π (f (x + 1) y) (k + 2)).1 = true := by
      rw [R.const (by omega) k2 y hy]; exact hs2
    by_cases e : k + 2 = h (x + 1)
    · rw [e, Fb, (E2 y hy).2.1, ← e, s0]; rfl
    · have e' : k + 2 = h x := by
        rcases fin3 k _ hak with a | a
        · rcases fin3 k _ hbk with b | b
          · exact absurd (a.trans b.symm) hab
          · exact absurd b.symm e
        · exact a.symm
      rw [Fn y _ e, e', (E1 y hy).2.1, ← e', s0]; rfl
  have V : ∀ y ≤ q, Valid Γ (F y) := fun y hy i h1 h2 => by
    by_cases ik : i = k
    · subst ik
      by_cases e : i + 1 = h (x + 1)
      · have t : F y (i + 1) = X.π (f (x + 2) y) (i + 1) := by rw [e]; exact Fb y
        rw [Fk2 y hy] at h1 ⊢; rw [t] at h2 ⊢; exact X.val _ i h1 h2
      · rw [Fk1 y hy] at h1 ⊢; rw [Fn y _ e] at h2 ⊢; exact X.val _ i h1 h2
    · rcases fin3 k i ik with e0 | e0 <;> subst e0
      · rw [side1 y hy] at h1; exact absurd h1 (by simp)
      · rw [k3] at h2 ⊢
        have val2 : ∀ w, (X.π w (k + 2)).1 = false → (X.π w k).1 = true →
            Γ (X.π w (k + 2)).2 (X.π w k).2 := fun w a b => by
          have := X.val w (k + 2) a (by rw [k3]; exact b)
          rwa [k3] at this
        by_cases e : k + 2 = h (x + 1)
        · have t : F y (k + 2) = X.π (f (x + 2) y) (k + 2) := by rw [e]; exact Fb y
          rw [Fk2 y hy] at h2 ⊢; rw [t] at h1 ⊢; exact val2 _ h1 h2
        · rw [Fk1 y hy] at h2 ⊢; rw [Fn y _ e] at h1 ⊢; exact val2 _ h1 h2
  have ex : ∀ y, ∃ c, y ≤ q → X.G.Adj (f x y) c ∧ X.G.Adj (f (x + 2) y) c ∧ X.π c = F y := by
    intro y
    by_cases hy : y ≤ q
    · obtain ⟨c, hc⟩ := X.sq (E1 y hy).1 (E2 y hy).1 (E1 y hy).2 (E2 y hy).2 hab (S1 y hy)
        (S2 y hy) (V y hy)
      exact ⟨c, fun _ => hc⟩
    · exact ⟨f 0 0, fun h => absurd h hy⟩
  choose c hc using ex
  have C1 : ∀ y ≤ q, X.Edge (h (x + 1)) (f x y) (c y) := fun y hy =>
    ⟨(hc y hy).1, by rw [(hc y hy).2.2]; exact S1 y hy⟩
  have C2 : ∀ y ≤ q, X.Edge (h x) (c y) (f (x + 2) y) := fun y hy =>
    Edge.symm ⟨(hc y hy).2.1, by rw [(hc y hy).2.2]; exact S2 y hy⟩
  -- the new column is a path of colour `k`
  have C3 : ∀ y < q, X.Edge k (c y) (c (y + 1)) := by
    intro y hy
    have s : Step k (X.π (c y)) (X.π (c (y + 1))) := by
      rw [(hc y hy.le).2.2, (hc (y + 1) hy).2.2]
      refine ⟨?_, fun j hj => ?_⟩
      · rw [Fk1 _ hy, Fk1 _ hy.le]; exact (R.ver x (by omega) y hy).2.1
      · by_cases hjb : j = h (x + 1)
        · subst hjb; rw [Fb, Fb]; exact (R.ver (x + 2) (by omega) y hy).2.2 _ hj
        · rw [Fn _ _ hjb, Fn _ _ hjb]; exact (R.ver x (by omega) y hy).2.2 _ hj
    refine ⟨?_, s⟩
    obtain ⟨c', h1, h2, h3⟩ := X.sq (R.ver x (by omega) y hy).1 (C1 y hy.le).1
      (R.ver x (by omega) y hy).2 (C1 y hy.le).2 hbk.symm (C1 (y + 1) hy).2 s (X.val _)
    rwa [X.inj h1 (C1 (y + 1) hy).1 h3] at h2
  let f' : ℕ → ℕ → W := fun x' y => if x' = x + 1 then c y else f x' y
  let h' : ℕ → Fin 3 := fun x' => if x' = x then h (x + 1) else if x' = x + 1 then h x else h x'
  have f1 : ∀ y, f' (x + 1) y = c y := fun y => ite_eq_left rfl
  have f2 : ∀ x' y, x' ≠ x + 1 → f' x' y = f x' y := fun x' y hx' => ite_eq_right hx'
  have R' : X.Strip p q k h' f' := by
    refine ⟨fun x' hx' y hy => ?_, fun x' hx' y hy => ?_, fun x' hx' => ?_, ?_⟩
    · by_cases a : x' = x
      · subst a
        rw [f1, f2 _ _ (by omega)]; simpa only [h', ite_true] using C1 y hy
      · by_cases b : x' = x + 1
        · subst b
          rw [f1, f2 _ _ (by omega)]
          have : h' (x + 1) = h x := by simp [h']
          rw [this]; exact C2 y hy
        · rw [f2 _ _ b, f2 _ _ (by omega)]
          have : h' x' = h x' := by simp [h', a, b]
          rw [this]; exact R.hor x' hx' y hy
    · by_cases b : x' = x + 1
      · subst b; rw [f1, f1]; exact C3 y hy
      · rw [f2 _ _ b, f2 _ _ b]; exact R.ver x' hx' y hy
    · show (if x' = x then h (x + 1) else if x' = x + 1 then h x else h x') ≠ k
      split_ifs
      · exact hbk
      · exact hak
      · exact R.ne x' hx'
    · rw [f2 _ _ (by omega), f2 _ _ (by omega)]; exact R.geo
  have new : ¬ R'.Bad (x + 1) := by
    rintro ⟨-, -, a, -⟩
    have a : (X.π (f' (x + 1) 0) (k + 2)).1 = true := a
    rw [f1, (hc 0 (Nat.zero_le q)).2.2, side2 0 (Nat.zero_le q)] at a
    exact absurd a (by simp)
  refine ⟨h', f', R', new, fun x' hx' => ?_⟩
  have hne : x' ≠ x + 1 := fun e => new (e ▸ hx')
  obtain ⟨a, b, c1, c2⟩ := hx'
  have c1 : (X.π (f' x' 0) (k + 2)).1 = true := c1
  have c2 : (X.π (f' x' 0) (k + 1)).1 = false := c2
  rw [f2 _ _ hne] at c1 c2
  exact ⟨a, b, c1, c2⟩

/-- There is no wide strip. -/
theorem none (hΓ : SqFree Γ) (hp : 5 ≤ p) (hq : 3 ≤ q) :
    ∀ h f, ¬ X.Strip p q k h f := by
  classical
  have main : ∀ n h f, ∀ R : X.Strip p q k h f,
      ((Finset.range p).filter R.Bad).card = n → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro h f R hn
      by_cases hb : ∃ x, R.Bad x
      · obtain ⟨x, hx⟩ := hb
        obtain ⟨x, rfl⟩ : ∃ z, x = z + 1 := ⟨x - 1, by have := hx.1; omega⟩
        obtain ⟨h', f', R', h1, h2⟩ := R.exchange hΓ hq hx
        refine ih _ ?_ h' f' R' rfl
        rw [← hn]
        refine Finset.card_lt_card ⟨fun x' hx' => ?_, fun hsub => h1 ?_⟩
        · rw [Finset.mem_filter] at hx' ⊢; exact ⟨hx'.1, h2 _ hx'.2⟩
        · exact (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr hx.2.1, hx⟩))).2
      · exact R.no_good hΓ hp hq (not_exists.mp hb)
  exact fun h f R => main _ h f R rfl

end Strip

/-- **No large flat rectangle.** Every flat rectangle has a side of length at most four. -/
theorem Rect.thin (hΓ : SqFree Γ) (R : X.Rect p q f) : p < 5 ∨ q < 5 := by
  by_contra hc
  push Not at hc
  obtain ⟨hp, hq⟩ := hc
  -- the colour of a horizontal step does not depend on the row, nor of a vertical on the column
  have H : ∀ x, ∃ i, x < p → ∀ y ≤ q, X.Edge i (f x y) (f (x + 1) y) := by
    intro x
    by_cases hx : x < p
    · obtain ⟨i, j, -, h1, -, -, -⟩ := R.sq x hx 0 (by omega)
      refine ⟨i, fun _ y hy => ?_⟩
      induction y with
      | zero => exact h1
      | succ y ih =>
        obtain ⟨i', j', -, h1', -, -, h4'⟩ := R.sq x hx y (by omega)
        rwa [h1'.2.unique (ih (by omega)).2] at h4'
    · exact ⟨0, fun h => absurd h hx⟩
  have V : ∀ y, ∃ j, y < q → ∀ x ≤ p, X.Edge j (f x y) (f x (y + 1)) := by
    intro y
    by_cases hy : y < q
    · obtain ⟨i, j, -, -, h2, -, -⟩ := R.sq 0 (by omega) y hy
      refine ⟨j, fun _ x hx => ?_⟩
      induction x with
      | zero => exact h2
      | succ x ih =>
        obtain ⟨i', j', -, -, h2', h3', -⟩ := R.sq x (by omega) y hy
        rwa [h2'.2.unique (ih (by omega)).2] at h3'
    · exact ⟨0, fun h => absurd h hy⟩
  choose h hh using H
  choose v hv using V
  have hne : ∀ x < p, ∀ y < q, h x ≠ v y := by
    intro x hx y hy e
    obtain ⟨i, j, hij, h1, h2, -, -⟩ := R.sq x hx y hy
    exact hij ((h1.2.unique (hh x hx y hy.le).2).trans (e.trans
      ((hv y hy x hx.le).2.unique h2.2)))
  by_cases hv' : ∀ y < q, v y = v 0
  · refine Strip.none (k := v 0) hΓ hp (by omega) h f
      ⟨hh, fun x hx y hy => ?_, fun x hx => hne x hx 0 (by omega), R.geo⟩
    rw [← hv' y hy]; exact hv y hy x hx
  · push Not at hv'
    obtain ⟨y₁, hy₁, hvy⟩ := hv'
    have fin : ∀ a b c d : Fin 3, a ≠ b → c ≠ a → c ≠ b → d ≠ a → d ≠ b → c = d := by decide
    refine Strip.none (k := h 0) hΓ hq (by omega) v (fun y x => f x y)
      ⟨hv, fun y hy x hx => ?_, fun y hy => (hne 0 (by omega) y hy).symm, fun w => ?_⟩
    · rw [fin _ _ (h 0) (h x) hvy (hne 0 (by omega) y₁ hy₁) (hne 0 (by omega) 0 (by omega))
        (hne x hx y₁ hy₁) (hne x hx 0 (by omega))]
      exact hh x hx _ hy
    · rw [Nat.add_comm]; exact R.geo w

end Cov

/-! ### Control: `SqFree` cannot be dropped

For the relation that always holds, the square grid is a graph over the complex in the sense of
`Cov`, and it contains flat rectangles of every size. So `Cov` and `Rect` can be satisfied. -/

section control

/-- The projection of the square grid. -/
def gπ (w : ℤ × ℤ) : St ℤ := ![(decide (Odd w.1), w.1), (decide (Odd w.2), w.2), (false, 0)]

/-- Neighbours in the square grid. -/
def gadj (w w' : ℤ × ℤ) : Prop :=
  ((w'.1 = w.1 + 1 ∨ w'.1 = w.1 - 1) ∧ w'.2 = w.2) ∨
    ((w'.2 = w.2 + 1 ∨ w'.2 = w.2 - 1) ∧ w'.1 = w.1)

lemma odd_flip {a b : ℤ} (h : b = a + 1 ∨ b = a - 1) : decide (Odd b) = !decide (Odd a) := by
  have : Odd b ↔ ¬ Odd a := by
    rw [Int.odd_iff, Int.odd_iff]; omega
  by_cases ha : Odd a <;> simp [this, ha]

lemma gstep0 {w w' : ℤ × ℤ} (h : w'.1 = w.1 + 1 ∨ w'.1 = w.1 - 1) (h2 : w'.2 = w.2) :
    Step 0 (gπ w) (gπ w') := by
  refine ⟨odd_flip h, fun j hj => ?_⟩
  fin_cases j
  · exact absurd rfl hj
  · simp [gπ, h2]
  · rfl

lemma gstep1 {w w' : ℤ × ℤ} (h : w'.2 = w.2 + 1 ∨ w'.2 = w.2 - 1) (h2 : w'.1 = w.1) :
    Step 1 (gπ w) (gπ w') := by
  refine ⟨odd_flip h, fun j hj => ?_⟩
  fin_cases j
  · simp [gπ, h2]
  · exact absurd rfl hj
  · rfl

lemma gπ_inj {a b : ℤ × ℤ} (h : gπ a = gπ b) : a = b :=
  Prod.ext (congrArg Prod.snd (congrFun h 0) :) (congrArg Prod.snd (congrFun h 1) :)

/-- The square grid over the complex without conditions. -/
def gcov : Cov (fun _ _ : ℤ => True) (ℤ × ℤ) where
  G := { Adj := gadj
         symm := ⟨by intro a b h; unfold gadj at *; omega⟩
         loopless := ⟨by intro a h; unfold gadj at h; omega⟩ }
  π := gπ
  val _ _ _ _ := trivial
  step := by
    rintro w w' (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨0, gstep0 h1 h2⟩
    · exact ⟨1, gstep1 h1 h2⟩
  inj _ _ h := gπ_inj h
  sq := by
    intro w a b i j F ha hb hi hj hij h1 h2 _
    have ha : gadj w a := ha
    have hb : gadj w b := hb
    have cor : ∀ a b : ℤ × ℤ, ∀ i j, gadj w a → gadj w b → Step i (gπ w) (gπ a) →
        Step j (gπ w) (gπ b) → i ≠ j → a.2 = w.2 → b.1 = w.1 ∧ i = 0 ∧ j = 1 := by
      intro a b i j ha hb hi hj hij e
      have a1 : a.1 = w.1 + 1 ∨ a.1 = w.1 - 1 := by unfold gadj at ha; omega
      have i0 : i = 0 := hi.unique (gstep0 a1 e)
      rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd (i0.trans (hj.unique (gstep0 h1 h2)).symm) hij
      · exact ⟨h2, i0, hj.unique (gstep1 h1 h2)⟩
    have fin : ∀ (c a b : ℤ × ℤ), Step 1 (gπ a) F → Step 0 (gπ b) F → c.1 = a.1 → c.2 = b.2 →
        gπ c = F := by
      intro c a b h1 h2 e1 e2
      funext l; fin_cases l
      · exact (by simp [gπ, e1] : gπ c 0 = gπ a 0).trans (h1.2 0 (by decide)).symm
      · exact (by simp [gπ, e2] : gπ c 1 = gπ b 1).trans (h2.2 1 (by decide)).symm
      · exact (h1.2 2 (by decide)).symm
    rcases id ha with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · obtain ⟨b1, rfl, rfl⟩ := cor a b i j ha hb hi hj hij a2
      refine ⟨(a.1, b.2), ?_, ?_, fin _ a b h1 h2 rfl rfl⟩ <;>
        · show gadj _ _
          unfold gadj at ha hb ⊢; dsimp only; omega
    · rcases id hb with ⟨b1, b2⟩ | ⟨b1, b2⟩
      · obtain ⟨-, rfl, rfl⟩ := cor b a j i hb ha hj hi hij.symm b2
        refine ⟨(b.1, a.2), ?_, ?_, fin _ b a h2 h1 rfl rfl⟩ <;>
          · show gadj _ _
            unfold gadj at ha hb ⊢; dsimp only; omega
      · exact absurd ((hi.unique (gstep1 a1 a2)).trans (hj.unique (gstep1 b1 b2)).symm) hij

lemma gwalk {u v : ℤ × ℤ} (w : gcov.G.Walk u v) : v.1 - u.1 + (v.2 - u.2) ≤ w.length := by
  induction w with
  | nil => simp
  | cons h _ ih =>
    have h : gadj _ _ := h
    rw [SimpleGraph.Walk.length_cons]; unfold gadj at h; push_cast; omega

/-- Flat rectangles of every size, when `Γ` has four-cycles. -/
theorem control (p q : ℕ) : gcov.Rect p q (fun x y => ((x : ℤ), (y : ℤ))) := by
  have e0 : ∀ x y : ℕ, gcov.Edge 0 ((x : ℤ), (y : ℤ)) (((x + 1 : ℕ) : ℤ), (y : ℤ)) := fun x y =>
    ⟨.inl ⟨.inl (by push_cast; rfl), rfl⟩, gstep0 (.inl (by push_cast; rfl)) rfl⟩
  have e1 : ∀ x y : ℕ, gcov.Edge 1 ((x : ℤ), (y : ℤ)) ((x : ℤ), ((y + 1 : ℕ) : ℤ)) := fun x y =>
    ⟨.inr ⟨.inl (by push_cast; rfl), rfl⟩, gstep1 (.inl (by push_cast; rfl)) rfl⟩
  refine ⟨fun x _ y _ => ⟨0, 1, by decide, e0 x y, e1 x y, e1 (x + 1) y, e0 x (y + 1)⟩, ?_⟩
  intro w
  have := gwalk w
  simp only [Nat.cast_zero, sub_zero] at this
  exact_mod_cast this

end control

end CdTwo.Flat
