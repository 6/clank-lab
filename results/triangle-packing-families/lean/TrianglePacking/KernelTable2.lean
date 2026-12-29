import TrianglePacking.KernelOdd
import TrianglePacking.TableParser

/-!
# Table 2 of the Graham triangle packings

The two ends consist of translated triangular grids. The `Move` tests below
check the two short displacements at each tooth. The other separations follow
from the grid spacing, and `phase` checks clearance above the top row.
`strip` assembles the result by induction, retaining an edge condition to
separate each tooth from the next one and eventually from the middle.

For the small middle we run the original checker on an explicit permutation.
The proof transfers its guarantees back to the layer assembled by `Build`,
then proves that the original sorted sweep succeeds on the entire layer.
All distances and shifts in these computations are integers.
-/

namespace TrianglePacking
namespace KernelTwo

/- In the original (p,q) coordinates a diameter is U and the row step
   is V. The squared distance numerator in (p+q,q) coordinates is D. -/
abbrev V : ℤ := 500_000_000_000
abbrev U : ℤ := 1000000000000

def safe (p q : Pt) := U * U ≤ d2 p q

/-- Only lattice sites in the first column may come within 0.3 diameters
    of the left boundary of a strip. -/
def edge (p : Pt) (x : ℤ) : Prop :=
  x ≤ p.1 ∧ (p.1 < x + 300_000_000_000 → p.1 = x ∧ ∃ r : ℤ, p.2 = r * V)

def D (x y : ℤ) := x*x + 3*y*y

theorem safe_iff (p q : Pt) : safe p q ↔ U * U ≤ D (q.1 + q.2 - p.1 - p.2) (q.2 - p.2) := by
  unfold safe D d2
  convert Iff.rfl using 2
  ring

theorem safe_comm {p q : Pt} (h : safe p q) : safe q p := by
  unfold safe at *
  rwa [d2_comm]

theorem byCol {p q : Pt} (h : p.1 + 1300000000000 ≤ q.1) : safe p q := by
  unfold safe d2 U
  nlinarith [sq_nonneg (p.1-q.1+4*(p.2-q.2)), sq_nonneg (q.1-p.1-1300000000000)]

theorem byY {p q : Pt} (h : p.2 + 600_000_000_000 ≤ q.2) : safe p q := by
  rw [safe_iff]
  unfold D U
  nlinarith [sq_nonneg (q.1+q.2-p.1-p.2), sq_nonneg (q.2-p.2-600_000_000_000)]

structure Move (a h : ℤ) : Prop where
  lo : 0 ≤ a
  lh : a ≤ h
  hi : h ≤ 70000000000
  straight : U*U ≤ D (U-a) h
  diag : U*U ≤ D (V-a) (V+h)
  small : a ≤ 10000000000

theorem Dmono {x y z : ℤ} (hx : 0 ≤ x) (hz : x ≤ z) : D x y ≤ D z y := by
  unfold D
  nlinarith

theorem shifted {a h : ℤ} (m : Move a h) (j r : ℤ) (hj : 1 ≤ j) :
    U*U ≤ D (U*j - V*r - a) (V*r + h) := by
  obtain ⟨ha, hh, hu, hs, hd, hb⟩ := m
  unfold V U at *
  by_cases hr : r = 0
  · subst r
    simp only [mul_zero, zero_add]
    exact hs.trans (Dmono (by omega) (by omega))
  by_cases hr' : r = 1
  · subst r
    simp only [mul_one]
    exact hd.trans (Dmono (by omega) (by omega))
  by_cases hr'' : r ≤ -1
  · have e : 1000000000000 ≤ 1000000000000*j - 500_000_000_000*r - a := by omega
    apply le_trans _ (Dmono (by decide : (0 : ℤ) ≤ 1000000000000) e)
    unfold D
    nlinarith [sq_nonneg (500_000_000_000*r+h)]
  · have e : 1000000000000 ≤ 500_000_000_000*r+h := by omega
    unfold D
    nlinarith [sq_nonneg (1000000000000*j-500_000_000_000*r-a),
      sq_nonneg (500_000_000_000*r+h-1000000000000)]

theorem grid (i r : ℤ) (ne : i ≠ 0 ∨ r ≠ 0) :
    U*U ≤ D (U*i + V*r) (V*r) := by
  have m : Move 0 0 := by constructor <;> decide
  rcases lt_trichotomy (i+r) 0 with h | h | h
  · have t := shifted m (-(i+r)) (-r) (by omega)
    convert t using 1
    unfold D V U; ring
  · have e : (1 : ℤ) ≤ r^2 := by
      have : 1 ≤ r ∨ r ≤ -1 := by omega
      rcases this with h1|h1 <;> nlinarith [sq_nonneg (r-1), sq_nonneg (r+1)]
    rw [show i = -r by omega]
    unfold D V U; nlinarith
  · have t := shifted m (i+r) r (by omega)
    convert t using 1
    unfold D V U; ring

def site (x a h i r : ℤ) : Pt := (x + U*i - a - h, V*r + h)

theorem site_grid (x a h i r j s : ℤ) (ne : i ≠ j ∨ r ≠ s) :
    safe (site x a h i r) (site x a h j s) := by
  rw [safe_iff]
  convert grid (j-i) (s-r) (by omega) using 1
  simp only [site]; congr 1 <;> ring

theorem site_move {a h : ℤ} (m : Move a h) (x i r j s : ℤ) (e : i+r < j+s) :
    safe (site x 0 0 i r) (site x a h j s) := by
  rw [safe_iff]
  convert shifted m (j+s-i-r) (s-r) (by omega) using 1
  simp only [site, D, V, U]; ring

/-- A tooth has R rows of R+1 sites. Across the diagonal i+r = R
    the translation in (p+q,q) coordinates changes from (0,0) to (-a,h). -/
def toothPt (R : ℕ) (x : ℤ) (t : Pt) (r i : ℕ) :=
  if i < R-r then site x 0 0 i r else site x t.1 t.2 i r

theorem tooth_pair {R : ℕ} {x : ℤ} {t : Pt} (m : Move t.1 t.2)
    {r i s j : ℕ} (ne : i ≠ j ∨ r ≠ s) :
    safe (toothPt R x t r i) (toothPt R x t s j) := by
  unfold toothPt
  split <;> split
  · apply site_grid; omega
  · apply site_move m; omega
  · apply safe_comm; apply site_move m; omega
  · apply site_grid; omega

def step (R : ℕ) (x : ℤ) (t : Pt) := x + U*(R+1 : ℤ) - 2*t.1

theorem tooth_edge {R : ℕ} {x : ℤ} {t : Pt} (m : Move t.1 t.2)
    {r i : ℕ} (hr : r < R) (hi : i ≤ R) :
    edge (toothPt R x t r i) x ∧ (toothPt R x t r i).1 ≤ step R x t - U := by
  obtain ⟨ha, hh, hu, _, _, hb⟩ := m
  unfold toothPt edge step
  split <;> simp only [site, U, V]
  · refine ⟨⟨by omega, fun h => ⟨by omega, r, by ring⟩⟩, by omega⟩
  · exact ⟨⟨by omega, by intro; omega⟩, by omega⟩

theorem tooth_cross {R : ℕ} {x : ℤ} {t p : Pt} (m : Move t.1 t.2)
    {r i : ℕ} (hr : r < R) (hi : i ≤ R) (hp : edge p (step R x t)) :
    safe (toothPt R x t r i) p := by
  have e := (tooth_edge (x := x) m hr hi).2
  by_cases h : p.1 < step R x t + 300_000_000_000
  · obtain ⟨ep, s, es⟩ := hp.2 h
    unfold toothPt
    split
    · apply byCol
      have := m.small
      simp only [site, step, U] at *
      omega
    · rw [safe_iff, ep, es]
      convert shifted m (R+1-(i : ℤ)) ((r : ℤ)-s) (by omega) using 1
      unfold D step site
      ring
  · apply byCol; unfold U at e; omega

def top (R : ℕ) (F : ℤ) (p : Pt) : Prop :=
  ∀ r : ℤ, (r = R ∨ r = R + 1) → ∀ i : ℤ, safe p (U*i, r*V + F)

/-- Reduce the horizontal offset modulo U to test the nearest site
    one row higher. More distant rows are handled by byY. -/
def phase (F x a h : ℤ) : Bool :=
  let z := (x - a - F) % U
  decide (U*U ≤ D (z - V) (V+F-h))

theorem phase_min (w i : ℤ) : |w % U - V| ≤ |w + U*i - V| := by
  have h := Int.emod_add_mul_ediv w U
  have h1 := Int.emod_nonneg w (by decide : U ≠ 0)
  have h2 := Int.emod_lt_of_pos w (by decide : 0 < U)
  unfold U V at *
  rw [abs_le]
  rcases le_or_gt 0 (w / 1000000000000 + i) with g|g
  · rcases eq_or_lt_of_le g with g|g
    · have e : w % 1000000000000 = w+1000000000000*i := by omega
      rw [e, ← abs_le]
    · rw [abs_of_nonneg (by omega : 0 ≤ w + 1000000000000*i - 500_000_000_000)]; omega
  · rw [abs_of_neg (by omega : w + 1000000000000*i - 500_000_000_000 < 0)]; omega

theorem site_top {R r i : ℕ} {F x a h : ℤ} (hr : r < R)
    (hu : h ≤ 70000000000) (hf : 0 ≤ F) (ht : phase F x a h = true) :
    top R F (site x a h i r) := by
  intro s hs j
  by_cases he : s = r + 1
  · rw [safe_iff, he]
    simp only [phase, decide_eq_true_eq] at ht
    have h1 := sq_le_sq.mpr (phase_min (x-a-F) (i-j))
    have h2 : U * U ≤ D (x-a-F + U*(i-j)-V) (V+F-h) := by
      unfold D at *
      nlinarith
    convert h2 using 1
    simp only [D, site]; ring
  · apply byY
    simp only [site, V]
    omega

def tile (R : ℕ) (x : ℤ) (t : Pt) : List Pt :=
  (List.range R).flatMap fun r => (List.range (R+1)).map (toothPt R x t r)

theorem tile_pair {R : ℕ} {x : ℤ} {t : Pt} (m : Move t.1 t.2) :
    (tile R x t).Pairwise safe := by
  simp only [tile, List.pairwise_flatMap, List.pairwise_map, List.mem_range, List.mem_map]
  refine ⟨fun r _ => List.pairwise_lt_range.imp (fun h => tooth_pair m (.inl h.ne)),
    List.pairwise_lt_range.imp ?_⟩
  rintro r s h _ ⟨i, _, rfl⟩ _ ⟨j, _, rfl⟩
  exact tooth_pair m (.inr h.ne)

def teeth (R : ℕ) (x : ℤ) : List Pt → List Pt
  | [] => []
  | t :: ts => tile R x t ++ teeth R (step R x t) ts

def stopX (R : ℕ) (x : ℤ) : List Pt → ℤ
  | [] => x
  | t :: ts => stopX R (step R x t) ts

def testEnd (R : ℕ) (F x : ℤ) : List Pt → Bool
  | [] => true
  | t :: ts =>
    decide (0 ≤ t.1) && decide (t.1 ≤ t.2) && decide (t.2 ≤ 70000000000) &&
    decide (U*U ≤ D (U-t.1) t.2) && decide (U*U ≤ D (V-t.1) (V+t.2)) &&
    decide (t.1 ≤ 10000000000) &&
    phase F x 0 0 && phase F x t.1 t.2 && testEnd R F (step R x t) ts

structure Strip (R : ℕ) (F x y : ℤ) (l : List Pt) : Prop where
  mono : x ≤ y
  gap : x = y ∨ x + U ≤ y
  pts : ∀ p ∈ l, edge p x ∧ p.1 ≤ y - U ∧ 0 ≤ p.2 ∧ p.2 < R*V ∧ top R F p
  pair : l.Pairwise safe
  cross : ∀ p ∈ l, ∀ q, edge q y → safe p q

theorem strip {R : ℕ} {F : ℤ} (hr : 1 ≤ R) (hf : 0 ≤ F) (x : ℤ) (ts : List Pt)
    (ht : testEnd R F x ts = true) :
    Strip R F x (stopX R x ts) (teeth R x ts) := by
  induction ts generalizing x with
  | nil => simp [stopX, teeth]; exact ⟨le_rfl, .inl rfl, by simp, by simp, by simp⟩
  | cons t ts ih =>
    simp only [testEnd, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha,hh⟩,hu⟩,hs⟩,hd⟩,hb⟩,hp⟩,hp'⟩,ht⟩ := ht
    have m : Move t.1 t.2 := ⟨ha,hh,hu,hs,hd,hb⟩
    have k := ih _ ht
    have gm := k.mono
    have gx : x + U ≤ step R x t := by unfold step U; omega
    simp only [stopX, teeth]
    refine ⟨by unfold U at gx; omega, .inr (by omega), ?_, List.pairwise_append.mpr ⟨tile_pair m, k.pair, ?_⟩, ?_⟩
    · intro p h
      rcases List.mem_append.mp h with he|he
      · simp only [tile, List.mem_flatMap, List.mem_map, List.mem_range, Nat.lt_succ_iff] at he
        obtain ⟨r, er, i, ei, rfl⟩ := he
        have e := tooth_edge (x := x) m er ei
        refine ⟨e.1, by omega, ?_⟩
        unfold toothPt
        split
        · exact ⟨by simp only [site,V]; omega, by simp only [site,V]; omega,
            site_top er (by decide) hf hp⟩
        · exact ⟨by simp only [site,V]; omega, by simp only [site,V]; omega, site_top er hu hf hp'⟩
      · obtain ⟨⟨p1,_⟩,p2⟩ := k.pts p he
        unfold U at gx
        exact ⟨⟨by omega, by intro; omega⟩,p2⟩
    · intro p he q hq
      simp only [tile, List.mem_flatMap, List.mem_map, List.mem_range, Nat.lt_succ_iff] at he
      obtain ⟨r, er, i, ei, rfl⟩ := he
      exact tooth_cross m er ei (k.pts q hq).1
    · intro p h q hq
      rcases List.mem_append.mp h with he|he
      · simp only [tile, List.mem_flatMap, List.mem_map, List.mem_range, Nat.lt_succ_iff] at he
        obtain ⟨r, er, i, ei, rfl⟩ := he
        rcases k.gap with ht|hs
        · rw [← ht] at hq; exact tooth_cross m er ei hq
        · apply byCol
          have he := (tooth_edge (x := x) m er ei).2
          have := hq.1
          unfold U at *
          omega
      · exact k.cross p he q hq

/- Relate the array-building loops to lists of sites. The equality
   layer_eq includes both truncations of the same list of moves. -/
def rect (R : ℕ) (lo : ℕ) (hi : ℕ → ℕ) (f : ℕ → ℕ → Pt) :=
  (List.range R).flatMap fun r => (List.range' lo (hi r - lo)).map (f r)

theorem pushAll (l : List ℕ) (f : ℕ → Pt) (p : Array Pt) :
    (forIn l p (fun i p => ForInStep.yield (p.push (f i))) : Id (Array Pt)) =
    (p ++ (l.map f).toArray : Array Pt) := by
  induction l generalizing p with
  | nil => simp; rfl
  | cons x l ih =>
    rw [List.forIn_cons]
    change (forIn l (p.push (f x)) _ : Id (Array Pt)) = _
    rw [ih]
    apply Array.toList_inj.mp; simp

theorem appendAll (l : List ℕ) (f : ℕ → List Pt) (p : Array Pt) :
    (forIn l p (fun i p => ForInStep.yield (p ++ (f i).toArray)) : Id (Array Pt)) =
    (p ++ (l.flatMap f).toArray : Array Pt) := by
  induction l generalizing p with
  | nil => simp; rfl
  | cons x l ih =>
    rw [List.forIn_cons]
    change (forIn l (p ++ (f x).toArray) _ : Id (Array Pt)) = _
    rw [ih]
    simp [Array.append_assoc]

def addTile (R : ℕ) (t : Pt) (s : Array Pt × ℤ × ℤ) : Id (ForInStep (Array Pt × ℤ × ℤ)) :=
  .yield (s.1 ++ (tile R (s.2.2*U+s.2.1) t).toArray, s.2.1-2*t.1, s.2.2+R+1)

theorem runTiles (R : ℕ) (ts : List Pt) (p : Array Pt) (X b : ℤ) :
    let st := (forIn ts (p,X,b) (addTile R) : Id (Array Pt × ℤ × ℤ)).run
    st.1.toList = p.toList ++ teeth R (b*U+X) ts ∧
    st.2.1 = stopX R (b*U+X) ts - (b + (R+1 : ℤ)*ts.length)*U := by
  induction ts generalizing p X b with
  | nil => simp [teeth, stopX]
  | cons t ts ih =>
    rw [List.forIn_cons]
    have e := ih (p ++ (tile R (b*U+X) t).toArray) (X-2*t.1) (b+R+1)
    rw [show (b+R+1)*U+(X-2*t.1) = step R (b*U+X) t by unfold step; ring] at e
    simp only [Array.toList_append, List.append_assoc] at e
    simp only [teeth, stopX, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [show (b+(R+1:ℤ)*(ts.length+1))*U = (b+R+1+(R+1:ℤ)*ts.length)*U by ring]
    exact e

theorem bindId {α β : Type} (a : Id α) (f : α → Id β) : (a >>= f) = f a := rfl
theorem pureId {α : Type} (a : α) : (pure a : Id α) = a := rfl

theorem ends_spec (R : ℕ) (ts : List Pt) :
    (ends R ts).1.toList = teeth R 0 ts ∧
    (ends R ts).2 = stopX R 0 ts - U*(R+1 : ℤ)*ts.length := by
  unfold ends
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.add_sub_cancel, Nat.div_one, Nat.sub_zero, pushAll, bindId, pureId, appendAll]
  have e (b X : ℤ) (t : Pt) (r i : ℕ) :
      (if i < R-r then ((b+i)*(2*unit)+X, (r:ℤ)*unit)
       else ((b+i)*(2*unit)+X-t.1-t.2, (r:ℤ)*unit+t.2)) =
      toothPt R (b*U+X) t r i := by
    unfold toothPt site
    split <;> simp only [unit, U, V, Prod.mk.injEq] <;> constructor <;> ring
  simp only [e, ← List.range_eq_range']
  have h := runTiles R ts #[] 0 0
  simp only [List.nil_append, zero_mul, zero_add] at h
  rw [show U*(R+1:ℤ)*ts.length = ((R+1:ℤ)*ts.length)*U by ring]
  exact h

def side (s : Spec) := ((s.M:ℤ)-1)*(2*unit)+2*s.F
def mirror (s : Spec) (p : Pt) : Pt := (side s - p.1 - 2*p.2,p.2)
def shiftX (R : ℕ) (l : List Pt) := stopX R 0 l - U*(R+1 : ℤ)*l.length

def mid (s : Spec) (xl xr : ℤ) (core : List Pt) :=
  let a0 := s.A*(s.R+1)
  let b0 := s.B*(s.R+1)
  core ++ rect s.R a0 (fun _ => a0+10) (fun r i => ((i:ℤ)*U+xl,(r:ℤ)*V)) ++
    rect s.R b0 (fun r => s.M+1-r-(a0+10)-s.C) (fun r i =>
      (side s - ((i:ℤ)*U+xr) - 2*((r:ℤ)*V), (r:ℤ)*V))

def raw (s : Spec) (l r core : List Pt) :=
  teeth s.R 0 l ++ (teeth s.R 0 r).map (mirror s) ++
    mid s (shiftX s.R l) (shiftX s.R r) core

def cmp (a b : Pt) := decide (a.1+a.2 ≤ b.1+b.2)

theorem layer_eq (s : Spec) :
    s.layer = (raw s ((parse s.teeth).take s.A) ((parse s.teeth).take s.B)
      (parse s.core)).mergeSort cmp := by
  unfold Spec.layer
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.add_sub_cancel, Nat.div_one, Nat.sub_zero, pushAll, bindId, pureId, appendAll,
    Array.toList_append, Array.toList_map, List.append_assoc, (ends_spec _ _).1, (ends_spec _ _).2]
  simp only [raw, mid, rect, shiftX, List.append_assoc, List.range_eq_range']
  rfl

/- The sort only proposes an order for the short middle. Its permutation property
is proved for every fuel value. Separate checks certify order and distances. -/
def combine : ℕ → List Pt → List Pt → List Pt
  | 0, a, b => a ++ b
  | _+1, [], b => b
  | _+1, a, [] => a
  | n+1, a::as, b::bs =>
    if cmp a b then a :: combine n as (b::bs) else b :: combine n (a::as) bs

def order : ℕ → List Pt → List Pt
  | 0, l => l
  | n+1, l =>
    if l.length ≤ 1 then l else
    combine l.length (order n (l.take (l.length / 2))) (order n (l.drop (l.length / 2)))

theorem combine_perm (n : ℕ) (a b : List Pt) : (combine n a b).Perm (a ++ b) := by
  induction n generalizing a b with
  | zero => simp [combine]
  | succ n ih =>
    cases a with
    | nil => simp [combine]
    | cons a as =>
      cases b with
      | nil => simp [combine]
      | cons b bs =>
        rw [combine]
        split
        · exact (ih _ _).cons _
        · exact ((ih _ _).cons _).trans List.perm_middle.symm

theorem order_perm (n : ℕ) (l : List Pt) : (order n l).Perm l := by
  induction n generalizing l with
  | zero => simp [order]
  | succ n ih =>
    rw [order]
    split
    · exact .refl _
    · exact (combine_perm _ _ _).trans (by simpa using (
        (ih (l.take (l.length/2))).append (ih (l.drop (l.length/2)))))

def edgeB (x : ℤ) (p : Pt) :=
  decide (x ≤ p.1) && (decide (x + 300_000_000_000 ≤ p.1) ||
    (decide (p.1 = x) && decide (p.2 % V = 0)))

theorem edgeB_ok {x : ℤ} {p : Pt} (h : edgeB x p = true) : edge p x := by
  simp only [edgeB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, fun hp => ?_⟩
  obtain ⟨h1,h2⟩ := h.2.resolve_left (not_le.mpr hp)
  exact ⟨h1, p.2 / V, by rw [Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero h2)]⟩

def center (s : Spec) (l r : ℤ) (ps : List Pt) : Bool :=
  check unit s.M s.R s.F s.c ps.length (order 12 ps) &&
  ps.all (fun p => edgeB l p && edgeB r (mirror s p))

def valid (s : Spec) (p : Pt) := pointB unit s.M s.R s.F p = true
def gap (s : Spec) (p : Pt) := s.c - U < p.1 ∧ p.1 < s.c + 8*U

structure Body (s : Spec) (l : List Pt) : Prop where
  pair : l.Pairwise safe
  pts : ∀ p ∈ l, valid s p
  band : ∀ p ∈ l, gap s p → p ∈ flats unit s.c s.R
  full : ∀ p ∈ flats unit s.c s.R, p ∈ l

theorem center_ok {s : Spec} {L Z : ℤ} {l : List Pt} (h : center s L Z l = true) :
    Body s l ∧ ∀ p ∈ l, edge p L ∧ edge (mirror s p) Z := by
  simp only [center, check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨_,hso⟩,hsw⟩,hpt⟩,hfl,hfl'⟩,hed⟩ := h
  have perm := order_perm 12 l
  refine ⟨⟨?_, fun p hp => hpt p (perm.mem_iff.mpr hp), ?_, ?_⟩,
    fun p hp => ⟨edgeB_ok (hed p hp).1, edgeB_ok (hed p hp).2⟩⟩
  · exact (perm.pairwise_iff (fun h => safe_comm h)).mp
      (sweep_sound (by decide) _ (sorted_sound _ hso) hsw)
  · intro p hp hg
    apply List.contains_iff_mem.mp
    apply hfl
    exact List.mem_filter.mpr ⟨perm.mem_iff.mpr hp,
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true hg.1, decide_eq_true hg.2⟩⟩
  · intro p hp
    exact perm.mem_iff.mp (List.mem_filter.mp (List.contains_iff_mem.mp (hfl' p hp))).1

theorem sorted_ok : ∀ l : List Pt, l.Pairwise (fun a b => cmp a b = true) → sortedB l = true
  | [], _ => rfl
  | [_], _ => rfl
  | a::b::l, h => by
    rw [sortedB, Bool.and_eq_true]
    exact ⟨(List.pairwise_cons.mp h).1 b (by simp), sorted_ok _ (List.pairwise_cons.mp h).2⟩

theorem far_ok (p : Pt) : ∀ l : List Pt, (∀ q ∈ l, safe p q) → far unit p l = true
  | [], _ => rfl
  | q::l, h => by
    rw [far]
    split
    · rfl
    · exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (h _ (by simp)), far_ok p l (fun a ha => h a (by simp [ha]))⟩

theorem sweep_ok : ∀ l : List Pt, l.Pairwise safe → sweep unit l = true
  | [], _ => rfl
  | p::l, h => by
    rw [sweep, Bool.and_eq_true]
    exact ⟨far_ok p _ (List.pairwise_cons.mp h).1, sweep_ok _ (List.pairwise_cons.mp h).2⟩

theorem body_ok {s : Spec} {l : List Pt} (b : Body s l)
    (hF : 0 ≤ s.F) (hF' : s.F ≤ V) (hr : 1 ≤ s.R) (hm : s.R + 2 ≤ s.M)
    (hn : l.length = s.N) :
    check unit s.M s.R s.F s.c s.N (l.mergeSort cmp) = true := by
  have perm := List.mergeSort_perm l cmp
  have ho := List.pairwise_mergeSort (le := cmp) (by simp [cmp]; intros; omega)
    (by simp [cmp]; intros; omega) l
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨by decide, hF⟩, ?_⟩, hr⟩, hm⟩, perm.length_eq.trans hn⟩, sorted_ok _ ho⟩,
    sweep_ok _ ((perm.pairwise_iff (fun h => safe_comm h)).mpr b.pair)⟩,
    fun p hp => b.pts p (perm.mem_iff.mp hp)⟩, ?_, ?_⟩
  · unfold V at hF'; unfold unit; omega
  · intro p hp
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hp
    exact List.contains_iff_mem.mpr (b.band p (perm.mem_iff.mp hp.1) hp.2)
  · intro p hp
    apply List.contains_iff_mem.mpr
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨perm.mem_iff.mpr (b.full p hp), ?_⟩
    obtain ⟨i,r,hi,hi',_,_,rfl⟩ := mem_flats.mp hp
    simp only [unit]; omega

theorem mirror_safe (s : Spec) {p q : Pt} (h : safe p q) : safe (mirror s p) (mirror s q) := by
  rw [safe_iff] at *
  convert h using 1
  simp only [mirror,D]; ring

theorem mirror_top (s : Spec) {p : Pt} (h : top s.R s.F p) : top s.R s.F (mirror s p) := by
  intro r hr i
  have t := mirror_safe s (h r hr (s.M-1-r-i))
  convert t using 1
  simp only [mirror, side, U, V, unit, Prod.mk.injEq]
  exact ⟨by ring, trivial⟩

theorem top_valid {s : Spec} {p : Pt} (hx : 0 ≤ p.1) (hy : 0 ≤ p.2) (hw : p.1+2*p.2 ≤ side s)
    (hb : p.2 < s.R*V) (hf : 0 ≤ s.F) (ht : top s.R s.F p) : valid s p := by
  have lat (r : ℤ) (hr : r = s.R ∨ r = s.R+1) : latB unit s.M r s.F p = true := by
    rw [latB, List.all_eq_true]
    intro j _
    exact Bool.or_eq_true_iff.mpr (.inr (decide_eq_true (ht r hr _)))
  simp only [valid, pointB, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨hy,hx⟩,hw⟩,by change p.2 < s.R*V+s.F; omega⟩,lat _ (.inl rfl)⟩,lat _ (.inr rfl)⟩

theorem teeth_len (R : ℕ) (x : ℤ) (ts : List Pt) :
    (teeth R x ts).length = ts.length * (R*(R+1)) := by
  induction ts generalizing x with
  | nil => simp [teeth]
  | cons t ts ih =>
    rw [teeth, List.length_append, ih, List.length_cons]
    have e : (tile R x t).length = R*(R+1) := by
      unfold tile
      simp [List.length_flatMap]
    rw [e]; ring

theorem join {s : Spec} {l r c : List Pt} {x z : ℤ}
    (hf : 0 ≤ s.F) (hl : Strip s.R s.F 0 x l) (hr : Strip s.R s.F 0 z r)
    (hx : x ≤ s.c) (hz : z + s.R*U + s.c + 8*U ≤ side s)
    (hc : center s x z c = true) :
    Body s (l ++ r.map (mirror s) ++ c) := by
  obtain ⟨bc, be⟩ := center_ok hc
  have left (p : Pt) (hp : p ∈ l) : valid s p ∧ p.1 ≤ s.c-U := by
    obtain ⟨⟨h,_⟩,h1,h2,h3,h4⟩ := hl.pts p hp
    have := hr.mono
    unfold U V at *
    exact ⟨top_valid h h2 (by omega) h3 hf h4, by omega⟩
  have right (p : Pt) (hp : p ∈ r) : valid s (mirror s p) ∧ s.c+8*U ≤ (mirror s p).1 := by
    obtain ⟨⟨h,_⟩,h1,h2,h3,h4⟩ := hr.pts p hp
    have := hl.mono
    unfold U V at *
    refine ⟨top_valid ?_ h2 ?_ h3 hf (mirror_top s h4), ?_⟩ <;> simp only [mirror] <;> omega
  constructor
  · rw [List.pairwise_append, List.pairwise_append, List.pairwise_map]
    refine ⟨⟨hl.pair, hr.pair.imp (fun h => mirror_safe s h), ?_⟩, bc.pair, ?_⟩
    · intro p hp q hq
      obtain ⟨q,hqr,rfl⟩ := List.mem_map.mp hq
      have := (left p hp).2
      have := (right q hqr).2
      apply byCol
      unfold U at *
      omega
    · intro p hp q hq
      rcases List.mem_append.mp hp with h|h
      · exact hl.cross _ h _ (be q hq).1
      · obtain ⟨p,hpr,rfl⟩ := List.mem_map.mp h
        have t := mirror_safe s (hr.cross p hpr _ (be q hq).2)
        rwa [show mirror s (mirror s q) = q by ext <;> simp [mirror]; ring] at t
  · simp only [List.mem_append, List.mem_map]
    rintro p ((h|⟨p,h,rfl⟩)|h)
    · exact (left p h).1
    · exact (right p h).1
    · exact bc.pts p h
  · simp only [List.mem_append, List.mem_map]
    rintro p ((h|⟨p,h,rfl⟩)|h) hg
    · exact absurd hg.1 (not_lt.mpr (left p h).2)
    · exact absurd hg.2 (not_lt.mpr (right p h).2)
    · exact bc.band p h hg
  · exact fun p hp => List.mem_append.mpr (.inr (bc.full p hp))

/-- Check both ends and the middle, the interval reserved for the flat
    columns, and the total number of sites before sorting. -/
def verify (s : Spec) (ts core : List Pt) :=
  let l := ts.take s.A
  let r := ts.take s.B
  let x := stopX s.R 0 l
  let z := stopX s.R 0 r
  let c := mid s (shiftX s.R l) (shiftX s.R r) core
  decide (0 ≤ s.F) && decide (s.F ≤ V) && decide (1 ≤ s.R) && decide (s.R+2 ≤ s.M) &&
  testEnd s.R s.F 0 l && testEnd s.R s.F 0 r &&
  decide (x ≤ s.c) && decide (z+s.R*U+s.c+8*U ≤ side s) &&
  decide (l.length*(s.R*(s.R+1)) + r.length*(s.R*(s.R+1)) + c.length = s.N) &&
  center s x z c

theorem verify_ok (s : Spec) (ts core : List Pt)
    (ht : parse s.teeth = ts) (hc : parse s.core = core)
    (h : verify s ts core = true) : s.ok = true := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hf,hf'⟩,hr⟩,hm⟩,hl⟩,hz⟩,hx⟩,hs⟩,hn⟩,hb⟩ := h
  rw [Spec.ok, layer_eq, ht, hc, raw]
  exact body_ok (join hf (strip hr hf _ _ hl) (strip hr hf _ _ hz) hx hs hb) hf hf' hr hm
    (by simp only [List.length_append, List.length_map, teeth_len]; exact hn)

/- The endpoint computation uses the checked integer square roots from
   KernelOdd. The two inequalities in bounds also verify the gain and
   the first permitted row count for each interval. -/
open KernelOdd

def fastOpen (E n : ℕ) : Bool :=
  let N := 10 ^ 40
  match checkedRip (3 * (10 ^ 5 + E) ^ 2) (4 * 10 ^ 10) N n ((10 ^ 5 + E) * (N / 10 ^ 5) / 2 + 1) with
  | none => false
  | some W => decide (2 * W * 10 ^ 5 + E * N < 3 * 10 ^ 5 * N)

theorem open_ok {E n : ℕ} (h : fastOpen E n = true) : openB E n = true := by
  simp only [fastOpen] at h
  split at h
  · contradiction
  · rename_i W hw
    simp only [openB, rip_of_checked hw]
    exact h

def bounds (s : Spec) : Bool :=
  decide (s.N = ∑ r ∈ Finset.range s.R, (s.M - r) + 2) && decide (s.M ≤ 3*s.k0+1) &&
  match s.k1 with
  | some n => fastOpen s.E n
  | none => decide (3 * (10 ^ 5 + s.E) ^ 2 ≤ 4 * 10 ^ 10)

theorem row {s : Spec} (hg : s.ok = true) (hb : bounds s = true) : rowOk 2 3 1 s = true := by
  simp only [bounds, rowOk, Bool.and_eq_true] at hb ⊢
  refine ⟨⟨⟨hg,hb.1.1⟩,hb.1.2⟩,?_⟩
  rcases h : s.k1 with _ | n
  · rw [h] at hb; exact hb.2
  · rw [h] at hb; exact open_ok hb.2

set_option maxHeartbeats 20000000 in
theorem endpoints : table2.all bounds = true := by
  simp only [table2, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

/- Hand reflexivity of the long String.ofList literals directly to the
   kernel. Elaborating rfl here can take minutes for the longest string.
   The only proof term generated is Eq.refl of the left side. -/
open Lean Meta Elab Tactic in
elab "table2_refl" : tactic => do
  let g ← getMainGoal
  let some (_, l, _) := (← g.getType).eq? | throwError "expected equality"
  g.assign (← mkEqRefl l)
  replaceMainGoal []

/- Each row checks both decimal strings against the original Spec before
   verifying the geometry. Keep the decisions separate to bound memory. -/
section
set_option Elab.async false
open Grid
set_option maxRecDepth 150000
set_option maxHeartbeats 100000000

private noncomputable def teeth2278 := chars% s2_2278.teeth
private noncomputable def core2278 := chars% s2_2278.core
private theorem check2278 : s2_2278.ok = true :=
  verify_ok _ (reads teeth2278) (reads core2278)
    (parse_eq teeth2278 (by table2_refl) (by decide +kernel))
    (parse_eq core2278 (by table2_refl) (by decide +kernel)) (by decide +kernel)

private noncomputable def teeth2290 := chars% s2_2290.teeth
private noncomputable def core2290 := chars% s2_2290.core
private theorem check2290 : s2_2290.ok = true :=
  verify_ok _ (reads teeth2290) (reads core2290)
    (parse_eq teeth2290 (by table2_refl) (by decide +kernel))
    (parse_eq core2290 (by table2_refl) (by decide +kernel)) (by decide +kernel)

private noncomputable def teeth2311 := chars% s2_2311.teeth
private noncomputable def core2311 := chars% s2_2311.core
private theorem check2311 : s2_2311.ok = true :=
  verify_ok _ (reads teeth2311) (reads core2311)
    (parse_eq teeth2311 (by table2_refl) (by decide +kernel))
    (parse_eq core2311 (by table2_refl) (by decide +kernel)) (by decide +kernel)

private noncomputable def teeth2329 := chars% s2_2329.teeth
private noncomputable def core2329 := chars% s2_2329.core
private theorem check2329 : s2_2329.ok = true :=
  verify_ok _ (reads teeth2329) (reads core2329)
    (parse_eq teeth2329 (by table2_refl) (by decide +kernel))
    (parse_eq core2329 (by table2_refl) (by decide +kernel)) (by decide +kernel)

private noncomputable def teeth2371 := chars% s2_2371.teeth
private noncomputable def core2371 := chars% s2_2371.core
private theorem check2371 : s2_2371.ok = true :=
  verify_ok _ (reads teeth2371) (reads core2371)
    (parse_eq teeth2371 (by table2_refl) (by decide +kernel))
    (parse_eq core2371 (by table2_refl) (by decide +kernel)) (by decide +kernel)

private noncomputable def teeth2431 := chars% s2_2431.teeth
private noncomputable def core2431 := chars% s2_2431.core
private theorem check2431 : s2_2431.ok = true :=
  verify_ok _ (reads teeth2431) (reads core2431)
    (parse_eq teeth2431 (by table2_refl) (by decide +kernel))
    (parse_eq core2431 (by table2_refl) (by decide +kernel)) (by decide +kernel)

private noncomputable def teeth2539 := chars% s2_2539.teeth
private noncomputable def core2539 := chars% s2_2539.core
private theorem check2539 : s2_2539.ok = true :=
  verify_ok _ (reads teeth2539) (reads core2539)
    (parse_eq teeth2539 (by table2_refl) (by decide +kernel))
    (parse_eq core2539 (by table2_refl) (by decide +kernel)) (by decide +kernel)

private noncomputable def teeth2734 := chars% s2_2734.teeth
private noncomputable def core2734 := chars% s2_2734.core
private theorem check2734 : s2_2734.ok = true :=
  verify_ok _ (reads teeth2734) (reads core2734)
    (parse_eq teeth2734 (by table2_refl) (by decide +kernel))
    (parse_eq core2734 (by table2_refl) (by decide +kernel)) (by decide +kernel)

private noncomputable def teeth3139 := chars% s2_3139.teeth
private noncomputable def core3139 := chars% s2_3139.core
private theorem check3139 : s2_3139.ok = true :=
  verify_ok _ (reads teeth3139) (reads core3139)
    (parse_eq teeth3139 (by table2_refl) (by decide +kernel))
    (parse_eq core3139 (by table2_refl) (by decide +kernel)) (by decide +kernel)

private noncomputable def teeth4045 := chars% s2_4045.teeth
private noncomputable def core4045 := chars% s2_4045.core
private theorem check4045 : s2_4045.ok = true :=
  verify_ok _ (reads teeth4045) (reads core4045)
    (parse_eq teeth4045 (by table2_refl) (by decide +kernel))
    (parse_eq core4045 (by table2_refl) (by decide +kernel)) (by decide +kernel)

private noncomputable def teeth6988 := chars% s2_6988.teeth
private noncomputable def core6988 := chars% s2_6988.core
private theorem check6988 : s2_6988.ok = true :=
  verify_ok _ (reads teeth6988) (reads core6988)
    (parse_eq teeth6988 (by table2_refl) (by decide +kernel))
    (parse_eq core6988 (by table2_refl) (by decide +kernel)) (by decide +kernel)

private noncomputable def teeth17000 := chars% s2_17000.teeth
private noncomputable def core17000 := chars% s2_17000.core
private theorem check17000 : s2_17000.ok = true :=
  verify_ok _ (reads teeth17000) (reads core17000)
    (parse_eq teeth17000 (by table2_refl) (by decide +kernel))
    (parse_eq core17000 (by table2_refl) (by decide +kernel)) (by decide +kernel)

theorem geometry : table2.all Spec.ok = true := by
  simp only [table2, List.all_cons, List.all_nil,
    check2278, check2290, check2311, check2329, check2371, check2431,
    check2539, check2734, check3139, check4045, check6988, check17000, Bool.and_self]

end
end KernelTwo

/-- The full second table, including the first interval and the unbounded tail. -/
theorem table2_ok_kernel : (table2.all (rowOk 2 3 1) && covers 759 table2) = true := by
  rw [Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun s hs => KernelTwo.row (List.all_eq_true.mp KernelTwo.geometry s hs)
    (List.all_eq_true.mp KernelTwo.endpoints s hs), ?_⟩
  decide +kernel

/-- info: 'TrianglePacking.table2_ok_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms table2_ok_kernel

end TrianglePacking
