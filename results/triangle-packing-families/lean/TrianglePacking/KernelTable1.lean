import TrianglePacking.MainBase

/-!
# Table 1 by kernel reduction

The original checker expands and sorts every point. Here only the middle is
checked that way. Each end is a chain of pairs of translated triangles. We
check their offsets on a small grid and prove that this suffices for all
points, including contacts across the joins. The conclusion is the original
Boolean identity, so the family proofs can use it directly.
-/

namespace TrianglePacking.KernelTable1
/-! ## Reading the decimal data

Use a structural traversal on characters. The invariant for the library
splitter tracks byte positions at the start of the word and the current
character. The digit test includes the underscore rules of the library parser.
-/
open String
private def bytes (l : List Char) := (ofList l).utf8ByteSize

@[simp] private theorem bytes_nil : bytes [] = 0 := rfl
@[simp] private theorem bytes_cons (a : Char) (l : List Char) :
    bytes (a :: l) = a.utf8Size + bytes l := by
  simp [bytes, ofList_cons, utf8ByteSize_append, utf8ByteSize_singleton]
@[simp] private theorem bytes_append (l r : List Char) : bytes (l ++ r) = bytes l + bytes r := by
  induction l <;> simp_all [Nat.add_assoc]

private theorem getAux (l : List Char) (c : Char) (xs : List Char) (i : Pos.Raw) :
    Pos.Raw.utf8GetAux (l ++ c :: xs) i ⟨i.1 + bytes l⟩ = c := by
  induction l generalizing i with
  | nil => simp [Pos.Raw.utf8GetAux]
  | cons d l ih =>
    have h := d.utf8Size_pos
    simp only [List.cons_append, Pos.Raw.utf8GetAux, bytes_cons]
    rw [ite_eq_right (by intro e; have := congrArg Pos.Raw.byteIdx e; simp only at this; omega)]
    simpa only [Pos.Raw.byteIdx_add_char, Nat.add_assoc] using ih (i + d)

private theorem takeAux (w xs : List Char) (i : Pos.Raw) :
    Pos.Raw.extract.go₂ (w ++ xs) i ⟨i.1 + bytes w⟩ = w := by
  induction w generalizing i with
  | nil => cases xs <;> simp [Pos.Raw.extract.go₂]
  | cons d w ih =>
    have h := d.utf8Size_pos
    simp only [List.cons_append, Pos.Raw.extract.go₂, bytes_cons]
    rw [ite_eq_right (by intro e; have := congrArg Pos.Raw.byteIdx e; simp only at this; omega)]
    simpa only [Pos.Raw.byteIdx_add_char, Nat.add_assoc] using congrArg (d :: ·) (ih (i + d))

private theorem dropAux (l w xs : List Char) (i : Pos.Raw) :
    Pos.Raw.extract.go₁ (l ++ (w ++ xs)) i ⟨i.1 + bytes l⟩ ⟨i.1 + bytes l + bytes w⟩ = w := by
  induction l generalizing i with
  | nil =>
    simp only [List.nil_append, bytes_nil, Nat.add_zero]
    have e := takeAux w xs i
    cases h : w ++ xs <;> rw [h] at e <;> simpa [Pos.Raw.extract.go₁, Pos.Raw.extract.go₂] using e
  | cons d l ih =>
    have h := d.utf8Size_pos
    simp only [List.cons_append, Pos.Raw.extract.go₁, bytes_cons]
    rw [ite_eq_right (by intro e; have := congrArg Pos.Raw.byteIdx e; simp only at this; omega)]
    simpa only [Pos.Raw.byteIdx_add_char, Nat.add_assoc] using ih (i + d)

private theorem extract (l w xs : List Char) :
    Pos.Raw.extract (ofList (l ++ w ++ xs)) ⟨bytes l⟩ ⟨bytes (l ++ w)⟩ = ofList w := by
  simp only [Pos.Raw.extract, toList_ofList, bytes_append, List.append_assoc]
  split
  · rename_i h
    cases w with
    | nil => rfl
    | cons d w => rw [bytes_cons] at h; have := d.utf8Size_pos; omega
  · simpa using congrArg ofList (dropAux l w xs 0)

private def wordsAux : List Char → List Char → List (List Char)
  | [], w => [w]
  | c :: xs, w => if c == ' ' then w :: wordsAux xs [] else wordsAux xs (w ++ [c])

private theorem addChar (n : Nat) (c : Char) : (Pos.Raw.mk n + c) = ⟨n + c.utf8Size⟩ := rfl

private theorem splitAux (xs l w : List Char) (r : List String) :
    splitOnAux (ofList (l ++ w ++ xs)) " " ⟨bytes l⟩ ⟨bytes (l ++ w)⟩ 0 r =
      r.reverse ++ (wordsAux xs w).map ofList := by
  induction xs generalizing l w r with
  | nil =>
    rw [splitOnAux.eq_1, ite_eq_left (by simp [Pos.Raw.atEnd, bytes]), extract]
    simp [wordsAux]
  | cons c xs ih =>
    have g : Pos.Raw.get (ofList (l ++ w ++ c :: xs)) ⟨bytes (l ++ w)⟩ = c := by
      simpa [Pos.Raw.get] using getAux (l ++ w) c xs 0
    have e : Pos.Raw.atEnd (ofList (l ++ w ++ c :: xs)) ⟨bytes (l ++ w)⟩ ≠ true := by
      have := c.utf8Size_pos
      simp only [Pos.Raw.atEnd, ne_eq, decide_eq_true_eq]
      change ¬ bytes (l ++ w) ≥ bytes (l ++ w ++ c :: xs)
      simp only [bytes_append, bytes_cons]; omega
    rw [splitOnAux.eq_1, ite_eq_right e, g, show Pos.Raw.get " " 0 = ' ' from rfl, wordsAux]
    by_cases hc : c == ' '
    · rw [ite_eq_left hc, ite_eq_left hc]
      have hc' := eq_of_beq hc
      subst c
      simp only [Pos.Raw.next, g, show Pos.Raw.get " " 0 = ' ' from rfl,
        show Pos.Raw.atEnd " " ((0 : Pos.Raw) + ' ') = true from rfl, ite_true]
      rw [show (Pos.Raw.mk (bytes (l ++ w)) + ' ').unoffsetBy ((0 : Pos.Raw) + ' ') = ⟨bytes (l ++ w)⟩ by
        apply Pos.Raw.ext; change bytes (l ++ w) + 1 - 1 = bytes (l ++ w); omega, extract]
      simpa [Nat.add_assoc, addChar] using ih (l ++ w ++ [' ']) [] (ofList w :: r)
    · rw [ite_eq_right hc, ite_eq_right hc]
      have z (p : Pos.Raw) : p.unoffsetBy 0 = p := by apply Pos.Raw.ext; exact Nat.sub_zero _
      rw [z, Pos.Raw.next, g]
      simpa [Nat.add_assoc, addChar] using ih l (w ++ [c]) r

private def digits (w : List Char) : Bool := Id.run do
  let mut lastWasDigit := false
  for c in w do
    if c = '_' then
      if !lastWasDigit then return false
      lastWasDigit := false
    else if c.isDigit then
      lastWasDigit := true
    else return false
  return lastWasDigit

private def valid (w : List Char) : Bool := (w.head? != some '-') && digits w

private def number (w : List Char) : Int :=
  .ofNat (w.foldl (fun n c => if c = '_' then n else n * 10 + (c.toNat - '0'.toNat)) 0)

private theorem number_eq (w : List Char) (h : valid w = true) :
    (ofList w).toInt! = number w := by
  have h₁ : (ofList w).toSlice.dropPrefix? '-' = none := by
    rw [Slice.dropPrefix?_eq_none_iff, Slice.startsWith_char_eq_head?]
    simpa [valid] using (Bool.and_eq_true _ _).mp h |>.1
  have h₂ : (ofList w).toSlice.isNat = true := by
    unfold Slice.isNat
    simp only [Slice.forIn_eq_forIn_toList, copy_toSlice, toList_ofList]
    exact ((Bool.and_eq_true _ _).mp h).2
  unfold toInt! Slice.toInt! Slice.toInt?
  rw [h₁]
  simp [Slice.toNat?, h₂, Slice.foldl_eq_foldl_toList, number]

def reads (cs : List Char) : List Pt := parse.pairs ((wordsAux cs []).map number)
def good (cs : List Char) : Bool := (wordsAux cs []).all valid

theorem parse_eq {s : String} (cs : List Char) (hs : s = ofList cs)
    (hc : good cs = true) : parse s = reads cs := by
  have split : (ofList cs).splitOn " " = (wordsAux cs []).map ofList := by
    rw [splitOn, ite_eq_right (by decide)]
    simpa using splitAux cs [] [] []
  rw [hs, parse, split, List.map_map, reads]
  exact congrArg parse.pairs (List.map_congr_left fun w hw => number_eq w (List.all_eq_true.mp hc w hw))
end TrianglePacking.KernelTable1

namespace TrianglePacking.KernelTable1

/-! ## Relating the array builder to a list of blocks -/

abbrev U := 2 * unit
def side (s : Spec) := ((s.M : Int) - 1) * U + 2 * s.F
def flipPt (s : Spec) (p : Pt) : Pt := (side s - p.1 - 2 * p.2, p.2)

def atCell (R : Nat) (x : Int) (t : Pt) (r i : Nat) : Pt :=
  let p := x + i * U
  if i < R - r then (p, r * unit) else (p - t.1 - t.2, r * unit + t.2)

def block (R : Nat) (x : Int) (t : Pt) : List Pt :=
  (List.range R).flatMap fun r => (List.range (R+1)).map (atCell R x t r)

def advance (R : Nat) (x : Int) (t : Pt) := x + ((R : Int) + 1) * U - 2 * t.1

def chain (R : Nat) : Int → List Pt → List Pt
  | _, [] => []
  | x, t :: ts => block R x t ++ chain R (advance R x t) ts

def finish (R : Nat) : Int → List Pt → Int
  | x, [] => x
  | x, t :: ts => finish R (advance R x t) ts

private theorem pushRows {α : Type} (l : List α) (f : α → Pt) (P : Array Pt) :
    l.foldl (fun p a => p.push (f a)) P = P ++ (l.map f).toArray := by
  induction l generalizing P <;> simp_all

private theorem appendRows {α : Type} (l : List α) (f : α → List Pt) (P : Array Pt) :
    l.foldl (fun p a => p ++ (f a).toArray) P = P ++ (l.flatMap f).toArray := by
  induction l generalizing P <;> simp_all [Array.append_assoc]

private def addBlock (R : Nat) (b : Array Pt × Int × Int) (a : Pt) :=
  (b.1 ++ ((List.range R).flatMap fun (r : Nat) => (List.range (R+1)).map fun (i : Nat) =>
    let p := (b.2.2 + i)*U + b.2.1
    if i < R - r then (p, r * unit) else (p - a.1 - a.2, r * unit + a.2)).toArray,
   b.2.1 - 2*a.1, b.2.2 + R + 1)

private theorem blocks (R : Nat) (l : List Pt) (p : Array Pt) (z b : Int) :
    let a := l.foldl (addBlock R) (p,z,b)
    a.1.toList = p.toList ++ chain R (b*U+z) l ∧
    a.2.1 + (b + l.length * ((R : Int) + 1)) * U = finish R (b*U+z) l := by
  induction l generalizing p z b with
  | nil => simp [chain, finish, Int.add_comm]
  | cons t ts ih =>
    have e : addBlock R (p,z,b) t =
        (p ++ (block R (b*U+z) t).toArray, z-2*t.1,b+R+1) := by
      simp +unfoldPartialApp [addBlock, block, atCell, Int.add_mul, Int.add_assoc, Int.add_comm]
    simp only [List.foldl_cons,e,chain,finish,List.length_cons]
    have h := ih (p ++ (block R (b*U+z) t).toArray) (z-2*t.1) (b+R+1)
    rw [show (b+R+1)*U + (z-2*t.1) = advance R (b*U+z) t by
      unfold advance U unit; simp only [Int.add_mul]; omega] at h
    rw [show b + ((ts.length+1 : Nat) : Int) * ((R : Int)+1) =
        b+R+1+ts.length*((R : Int)+1) by
          simp only [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]; omega]
    simpa only [Array.toList_append, List.toList_toArray, List.append_assoc] using h

theorem ends_eq (R : Nat) (l : List Pt) :
    (ends R l).1.toList = chain R 0 l ∧
    (ends R l).2 + (l.length * ((R : Int) + 1)) * U = finish R 0 l := by
  simp only [ends, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.add_sub_cancel, Nat.sub_zero, Nat.div_one, ← List.range_eq_range',
    List.forIn_pure_yield_eq_foldl, pure_bind, pushRows, appendRows]
  simpa using! blocks R l #[] 0 0

def left (s : Spec) := s.A * (s.R + 1)
def right (s : Spec) := s.B * (s.R + 1)
def mid (s : Spec) (l : List Pt) (x y : Int) : List Pt :=
  (l ++ (List.range s.R).flatMap fun (r : Nat) =>
    (List.range' (left s) (left s + 10 - left s)).map fun (i : Nat) =>
    ((i : Int) * U + (x - left s * U), (r : Int) * unit)) ++
  (List.range s.R).flatMap fun (r : Nat) =>
    (List.range' (right s) (s.M + 1 - r - (left s + 10) - s.C - right s)).map fun (i : Nat) =>
    (side s - ((i : Int) * U + (y - right s * U)) - 2 * (r * unit), (r : Int) * unit)

def order (a b : Pt) : Bool := a.1 + a.2 ≤ b.1 + b.2

theorem layer_eq (s : Spec) (t l : List Pt) (ht : parse s.teeth = t)
    (hl : parse s.core = l) (ha : s.A ≤ t.length) (hb : s.B ≤ t.length) :
    s.layer = (chain s.R 0 (t.take s.A) ++
      (chain s.R 0 (t.take s.B)).map (flipPt s) ++
      mid s l (finish s.R 0 (t.take s.A)) (finish s.R 0 (t.take s.B))).mergeSort order := by
  have L := ends_eq s.R (t.take s.A)
  have R := ends_eq s.R (t.take s.B)
  simp only [List.length_take, Nat.min_eq_left ha, Nat.min_eq_left hb] at L R
  simp only [Spec.layer, ht, hl, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.add_sub_cancel, Nat.sub_zero, Nat.div_one, ← List.range_eq_range',
    List.forIn_pure_yield_eq_foldl, pure_bind, pushRows, appendRows, Id.run_pure,
    Array.toList_append, Array.toList_map, L.1, R.1, ← L.2, ← R.2, mid, left, right,
    Int.natCast_mul, Int.natCast_add, Int.natCast_one, Int.add_sub_cancel, List.append_assoc]
  rfl

/-! ## Tests for one block

The distance form is both `(p+q)² + 3q²` and `(3p² + (p+4q)²)/4`.
Consequently only three horizontal and vertical grid offsets can matter
for the small translations within or between blocks. For the top boundary
we first reduce the horizontal coordinate modulo the lattice spacing.
-/

def Sep (a b : Pt) := 4 * (unit * unit) ≤ d2 a b
def Lands (s : Spec) (a : Pt) : Prop :=
  0 ≤ a.2 ∧ 0 ≤ a.1 ∧ a.1 + 2*a.2 ≤ side s ∧ a.2 < s.R * unit + s.F ∧
  ∀ (r i : Int), (r = s.R ∨ r = s.R + 1) → 0 ≤ i → i ≤ s.M - 1 - r →
    Sep a (2 * unit * i, r * unit + s.F)

theorem flip_twice (s : Spec) (a : Pt) : flipPt s (flipPt s a) = a := by
  unfold flipPt; ext <;> dsimp; ring

theorem flip_sep (s : Spec) (a b : Pt) : Sep (flipPt s a) (flipPt s b) ↔ Sep a b := by
  suffices d2 (flipPt s a) (flipPt s b) = d2 a b by rw [Sep, Sep, this]
  unfold flipPt d2; dsimp; ring

theorem flip_lands {s : Spec} {a : Pt} (h : Lands s a) : Lands s (flipPt s a) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
  refine ⟨h₁, by unfold flipPt; dsimp; omega, by unfold flipPt; dsimp; omega,h₄,?_⟩
  intro r i hr hi hi'
  rw [← flip_sep s, flip_twice, show flipPt s (2 * unit * i, r * unit + s.F) =
      (2 * unit * (s.M - 1 - r - i), r * unit + s.F) by
    simp [flipPt, side, U]; ring]
  exact h₅ r _ hr (by omega) (by omega)

theorem sep_comm (a b : Pt) : Sep a b ↔ Sep b a := by rw [Sep, Sep,d2_comm]

def dist (p q : Int) := 4 * (unit * unit) ≤ p*p + 2*(p*q) + 4*(q*q)
instance (p q : Int) : Decidable (dist p q) := by unfold dist; infer_instance

theorem wide {p q : Int} (h : p ≤ -1200000000000 ∨ 1200000000000 ≤ p ∨
    q ≤ -600_000_000_000 ∨ 600_000_000_000 ≤ q) : dist p q := by
  unfold dist unit
  rcases h with h|h|h|h
  · nlinarith only [sq_nonneg (p+4*q),
      mul_self_le_mul_self (by decide : (0:Int) ≤ 1200000000000) (show 1200000000000 ≤ -p by omega)]
  · nlinarith only [sq_nonneg (p+4*q),
      mul_self_le_mul_self (by decide : (0:Int) ≤ 1200000000000) h]
  · nlinarith only [sq_nonneg (p+q),
      mul_self_le_mul_self (by decide : (0:Int) ≤ 600_000_000_000) (show 600_000_000_000 ≤ -q by omega)]
  · nlinarith only [sq_nonneg (p+q),
      mul_self_le_mul_self (by decide : (0:Int) ≤ 600_000_000_000) h]

def grid (p q : Int) (P : Int → Int → Prop) [∀ i r, Decidable (P i r)] : Bool :=
  [-1,0,1].all fun i => [-1,0,1].all fun r =>
    !decide (P i r) || decide (dist (i*U+p) (r*unit+q))

theorem grid_sound {p q : Int} {P : Int → Int → Prop} [∀ i r, Decidable (P i r)]
    (g : grid p q P = true) (hp : -100_000_000_000 ≤ p ∧ p ≤ 100_000_000_000)
    (hq : -100_000_000_000 ≤ q ∧ q ≤ 100_000_000_000) {i r : Int} (hr : P i r) :
    dist (i*U+p) (r*unit+q) := by
  simp only [grid, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq] at g
  by_cases hi : i ∈ ([-1,0,1] : List Int)
  · by_cases hj : r ∈ ([-1,0,1] : List Int)
    · exact (g i hi r hj).resolve_left (not_not.mpr hr)
    · apply wide; simp at hj; unfold U unit; omega
  · apply wide; simp at hi; unfold U unit; omega

def top (s : Spec) (p q : Int) : Bool :=
  [-1,0,1,2].all fun i => decide (dist (p % U - i*U) (q-unit-s.F))

/-- Check both orientations at the upper boundary. The inner grid is for
upright versus inverted, and the outer grid is for the next column. -/
def tooth (s : Spec) (x : Int) (t : Pt) : Bool :=
  decide (0 ≤ t.1 ∧ t.1 ≤ t.2 ∧ t.1+t.2 ≤ 100_000_000_000 ∧ t.2 ≤ s.F) &&
  grid (-t.1-t.2) t.2 (fun i r => 1 ≤ i+r) &&
  grid (t.2-t.1) (-t.2) (fun i _ => 1 ≤ i) &&
  top s x 0 && top s (x-t.1-t.2) t.2

def chainB (s : Spec) : Int → List Pt → Bool
  | _, [] => true
  | x, t :: ts => tooth s x t && chainB s (advance s.R x t) ts

structure Tooth (s : Spec) (x : Int) (t : Pt) : Prop where
  bounds : 0 ≤ t.1 ∧ t.1 ≤ t.2 ∧ t.1+t.2 ≤ 100_000_000_000 ∧ t.2 ≤ s.F
  inner : grid (-t.1-t.2) t.2 (fun i r => 1 ≤ i+r) = true
  outer : grid (t.2-t.1) (-t.2) (fun i _ => 1 ≤ i) = true
  first : top s x 0 = true
  last : top s (x-t.1-t.2) t.2 = true

theorem tooth_sound {s : Spec} {x : Int} {t : Pt} (h : tooth s x t = true) : Tooth s x t := by
  simp only [tooth, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩

theorem top_sound {s : Spec} {p q : Int} (h : top s p q = true) (j : Int) :
    dist (p-j*U) (q-unit-s.F) := by
  have e := Int.mul_ediv_add_emod p U
  rw [Int.mul_comm U] at e
  have lo := Int.emod_nonneg p (by decide : U ≠ 0)
  have hi := Int.emod_lt_of_pos p (by decide : 0 < U)
  by_cases hj : j - p / U ∈ ([-1,0,1,2] : List Int)
  · simp only [top,List.all_eq_true,decide_eq_true_eq] at h
    rw [show p-j*U = p%U - (j-p / U)*U by rw [sub_mul]; omega]
    exact h _ hj
  · simp at hj
    apply wide; unfold U unit at *; omega

theorem regular {p q : Int} (h : p ≠ 0 ∨ q ≠ 0) : dist (p*U) (q*unit) := by
  have g : grid 0 0 (fun i r => i ≠ 0 ∨ r ≠ 0) = true := by decide +kernel
  simpa using grid_sound g (by decide) (by decide) (i := p) (r := q) h

variable {s : Spec} {x : Int} {t : Pt}

theorem cells (h : Tooth s x t) {r i r' i' : Nat} (hne : r ≠ r' ∨ i ≠ i') :
    Sep (atCell s.R x t r i) (atCell s.R x t r' i') := by
  have hb := h.bounds
  have inner {i r : Int} := grid_sound (i:=i) (r:=r) h.inner (by omega) (by omega)
  unfold atCell
  dsimp only
  split <;> split
  · change dist _ _
    convert regular (p := (i:Int)-i') (q := (r:Int)-r') (by omega) using 1 <;> ring
  · rw [sep_comm]
    change dist _ _
    convert inner (i := (i':Int)-i) (r := (r':Int)-r) (by omega) using 1 <;> ring
  · change dist _ _
    convert inner (i := (i:Int)-i') (r := (r:Int)-r') (by omega) using 1 <;> ring
  · change dist _ _
    convert regular (p := (i:Int)-i') (q := (r:Int)-r') (by omega) using 1 <;> ring

/-- At a join, every point of the rest either has horizontal slack or is
on the first lattice column. This includes the two ends of the middle. -/
def Edge (x : Int) (b : Pt) := x + 300_000_000_000 ≤ b.1 ∨
    b.1 = x ∧ ∃ r : Int, b.2 = r * unit

theorem across (h : Tooth s x t) {r i : Nat} (hi : i ≤ s.R) {b : Pt}
    (hb : Edge (advance s.R x t) b) : Sep (atCell s.R x t r i) b := by
  have ht := h.bounds
  rw [sep_comm]
  change dist (b.1 - _) (b.2 - _)
  rcases hb with hb|⟨hb,j,hj⟩
  · apply wide
    unfold advance U unit at hb
    unfold atCell U unit; dsimp; split <;> dsimp <;> omega
  · unfold atCell; dsimp; split
    · apply wide; unfold advance U unit at hb; unfold U unit; dsimp; omega
    · rw [hb,hj]
      convert grid_sound h.outer (by omega) (by omega) (i := (s.R:Int)+1-i)
        (r := j-r) (by omega) using 1 <;> simp only [advance] <;> ring

theorem clear (h : Tooth s x t) {r i : Nat} (hr : r < s.R)
    (r' j : Int) (he : r' = s.R ∨ r' = s.R + 1) :
    Sep (atCell s.R x t r i) (2*unit*j,r'*unit+s.F) := by
  have ht := h.bounds
  change dist _ _
  by_cases htop : r' = (r:Int) + 1
  · unfold atCell; dsimp; split
    · convert top_sound h.first (j - i) using 1 <;> simp only [htop,U] <;> ring
    · convert top_sound h.last (j - i) using 1 <;> simp only [htop,U] <;> ring
  · apply wide
    unfold atCell U unit; dsimp; split <;> dsimp <;> omega

theorem block_pair (h : Tooth s x t) : (block s.R x t).Pairwise Sep := by
  rw [block, List.pairwise_flatMap]
  constructor
  · intro r _
    rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp fun h' => cells h (Or.inr h'.ne)
  · apply List.pairwise_lt_range.imp
    intro r r' hr a ha b hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    exact cells h (Or.inl hr.ne)

theorem mem_block {a : Pt} (ha : a ∈ block s.R x t) :
    ∃ r i, r < s.R ∧ i ≤ s.R ∧ atCell s.R x t r i = a := by
  simp only [block,List.mem_flatMap,List.mem_range,List.mem_map] at ha
  obtain ⟨r,h,i,h',e⟩ := ha
  exact ⟨r,i,h,by omega,e⟩

theorem bounds (h : Tooth s x t) (hx : 0 ≤ x)
    (hs : advance s.R x t + s.R*U ≤ side s) {r i : Nat} (hr : r < s.R) (hi : i ≤ s.R) :
    let a := atCell s.R x t r i
    Edge x a ∧ Lands s a ∧ a.1 ≤ advance s.R x t - U ∧
      a.1 + 2*a.2 ≤ advance s.R x t + s.R*U := by
  have ht := h.bounds
  refine ⟨?_,⟨?_,?_,?_,?_,fun r' j he _ _ => clear h hr r' j he⟩,?_,?_⟩
  · unfold Edge atCell; dsimp; split
    · by_cases e : i = 0
      · exact .inr ⟨by simp [e], r, rfl⟩
      · left; unfold U unit; dsimp; omega
    · left; unfold U unit; dsimp; omega
  all_goals
    unfold advance U unit at hs
    simp only [atCell,advance,U,unit]
    split <;> dsimp <;> omega
variable {s : Spec} {x : Int} {ts : List Pt}

theorem progress (hR : 1 ≤ s.R) {t : Pt} (h : Tooth s x t) :
    x + 300_000_000_000 ≤ advance s.R x t := by
  have := h.bounds
  unfold advance U unit; omega

theorem finish_ge (hR : 1 ≤ s.R) (h : chainB s x ts = true) : x ≤ finish s.R x ts := by
  induction ts generalizing x with
  | nil => exact le_rfl
  | cons t ts ih =>
    rw [chainB, Bool.and_eq_true] at h
    have := progress hR (tooth_sound h.1)
    exact le_trans (by omega) (ih h.2)

/-- A chain satisfies the wall and lattice tests, stays inside its end of
the layer and is separated from any continuation satisfying `Edge`. -/
structure Good (s : Spec) (x z : Int) (l : List Pt) : Prop where
  pairs : l.Pairwise Sep
  pts : ∀ a ∈ l, Edge x a ∧ Lands s a ∧ a.1 ≤ z-U ∧ a.1+2*a.2 ≤ z+s.R*U
  next : ∀ a ∈ l, ∀ b, Edge z b → Sep a b

theorem chain_sound (hR : 1 ≤ s.R) (hx : 0 ≤ x) (h : chainB s x ts = true)
    (hside : finish s.R x ts + s.R*U ≤ side s) :
    Good s x (finish s.R x ts) (chain s.R x ts) := by
  induction ts generalizing x with
  | nil => simp [chain]; exact ⟨.nil,by simp,by simp⟩
  | cons t ts ih =>
    rw [chainB, Bool.and_eq_true] at h
    have ht := tooth_sound h.1
    have hy := progress hR ht
    have hz := finish_ge hR h.2
    rw [finish] at hside ⊢
    rw [chain]
    have g := ih (by omega) h.2 hside
    constructor
    · rw [List.pairwise_append]
      refine ⟨block_pair ht,g.pairs,?_⟩
      intro a ha b hb
      obtain ⟨r,i,_,hi,rfl⟩ := mem_block ha
      exact across ht hi (g.pts b hb).1
    · intro a ha
      rcases List.mem_append.mp ha with ha|ha
      · obtain ⟨r,i,hr,hi,rfl⟩ := mem_block ha
        obtain ⟨e,l,b,c⟩ := bounds ht hx (by omega) hr hi
        exact ⟨e,l,by omega,by omega⟩
      · obtain ⟨e,l,b,c⟩ := g.pts a ha
        refine ⟨Or.inl ?_,l,b,c⟩
        unfold Edge at e; omega
    · intro a ha b hb
      rcases List.mem_append.mp ha with ha|ha
      · obtain ⟨r,i,_,hi,rfl⟩ := mem_block ha
        apply across ht hi
        cases ts with
        | nil => exact hb
        | cons u us =>
          simp only [chainB,Bool.and_eq_true] at h
          have := progress hR (tooth_sound h.2.1)
          have := finish_ge hR h.2.2
          unfold Edge at hb; rw [finish] at hb
          left; omega
      · exact g.next a ha b hb

theorem length_chain (R : Nat) (x : Int) (ts : List Pt) :
    (chain R x ts).length = ts.length * (R*(R+1)) := by
  induction ts generalizing x with
  | nil => simp [chain]
  | cons t ts ih =>
    simp [chain, block, List.length_flatMap, List.map_const', ih, Nat.add_mul, Nat.add_comm]

/-! ## Checking the middle and recovering the original Boolean result

The bounded sort only has to be a permutation. The original checker verifies
the ordering explicitly. After adding the ends we use its tests again, this
time by proving them from pairwise separation, the point tests and the
unchanged flat columns.
-/

def merge : Nat → List Pt → List Pt → List Pt
  | 0, l, r => l ++ r
  | _+1, [], r => r
  | _+1, l, [] => l
  | n+1, a::l, b::r => if order a b then a :: merge n l (b::r) else b :: merge n (a::l) r

def sort : Nat → List Pt → List Pt
  | 0, l => l
  | _+1, [] => []
  | _+1, [a] => [a]
  | n+1, l =>
    let k := l.length / 2
    merge l.length (sort n (l.take k)) (sort n (l.drop k))

theorem merge_perm (n : Nat) (l r : List Pt) : (merge n l r).Perm (l ++ r) := by
  induction n generalizing l r with
  | zero => simp [merge]
  | succ n ih =>
    cases l with
    | nil => simp [merge]
    | cons a l =>
      cases r with
      | nil => simp [merge]
      | cons b r =>
        rw [merge]
        split
        · exact (ih _ _).cons _
        · exact ((ih _ _).cons _).trans List.perm_middle.symm

theorem sort_perm (n : Nat) (l : List Pt) : (sort n l).Perm l := by
  induction n generalizing l with
  | zero => simp [sort]
  | succ n ih =>
    match l with
    | [] | [_] => simp [sort]
    | a::b::l =>
      rw [sort] <;> try simp
      exact (merge_perm _ _ _).trans (((ih _).append (ih _)).trans
        (List.Perm.of_eq (List.take_append_drop _ _)))

def edgeB (x : Int) (a : Pt) : Bool :=
  decide (x + 300_000_000_000 ≤ a.1 ∨ (a.1 = x ∧ a.2 % unit = 0))

theorem edge_sound {x : Int} {a : Pt} (h : edgeB x a = true) : Edge x a := by
  rw [edgeB,decide_eq_true_eq] at h
  rcases h with h|⟨h,h'⟩
  · exact Or.inl h
  obtain ⟨r,hr⟩ := Int.dvd_of_emod_eq_zero h'
  exact Or.inr ⟨h,r,hr.trans (mul_comm _ _)⟩

def mids (s : Spec) (x y : Int) (l : List Pt) : Bool :=
  check unit s.M s.R s.F s.c (s.N - (s.A+s.B)*(s.R*(s.R+1))) (sort 12 l) &&
  l.all fun a => edgeB x a && edgeB y (flipPt s a)

/-- The two offsets are measured from opposite walls. The scalar tests keep
the ends out of the eight protected columns, while the middle check includes
both interfaces with the ends. -/
def cert (s : Spec) (t l : List Pt) : Bool :=
  let x := finish s.R 0 (t.take s.A)
  let y := finish s.R 0 (t.take s.B)
  decide (s.A ≤ t.length ∧ s.B ≤ t.length ∧ (s.A+s.B)*(s.R*(s.R+1)) ≤ s.N ∧
    x ≤ s.c ∧ x+s.R*U ≤ side s ∧ y+s.R*U ≤ side s ∧
    s.c+8*U ≤ side s - (y+s.R*U)) &&
  chainB s 0 (t.take s.A) && chainB s 0 (t.take s.B) &&
  mids s x y (mid s l x y)

def zone (s : Spec) (a : Pt) : Bool :=
  decide (s.c - U < a.1) && decide (a.1 < s.c + 8*U)

structure Pass (s : Spec) (l : List Pt) : Prop where
  pairs : l.Pairwise Sep
  pts : ∀ a ∈ l, pointB unit s.M s.R s.F a = true
  flat : ∀ a, (a ∈ l ∧ zone s a = true) ↔ a ∈ flats unit s.c s.R

variable {s : Spec} {l l' : List Pt}

theorem Pass.perm (h : Pass s l) (p : l.Perm l') : Pass s l' := by
  refine ⟨(p.pairwise_iff (fun {a b} => (sep_comm a b).mp)).mp h.pairs,
    fun a ha => h.pts a (p.mem_iff.mpr ha),?_⟩
  intro a
  rw [← p.mem_iff, h.flat]

theorem lands_ok {a : Pt} (h : Lands s a) : pointB unit s.M s.R s.F a = true := by
  obtain ⟨hq,hp,hs,hr,hl⟩ := h
  simp only [pointB, Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨hq,hp⟩,hs⟩,hr⟩,?_⟩,?_⟩
  all_goals
    simp only [latB,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_false_iff,
      decide_eq_false_iff_not,decide_eq_true_eq]
    intro i _
    apply or_iff_not_imp_left.mpr
    intro bounds
    apply hl _ _ (by simp) <;> tauto

theorem Pass.extend (h : Pass s l) (p : l'.Pairwise Sep)
    (hp : ∀ a ∈ l', Lands s a ∧ zone s a = false) (he : ∀ a ∈ l', ∀ b ∈ l, Sep a b) :
    Pass s (l' ++ l) := by
  refine ⟨List.pairwise_append.mpr ⟨p,h.pairs,he⟩,?_,?_⟩
  · intro a ha
    exact (List.mem_append.mp ha).elim (fun e => lands_ok (hp a e).1) (h.pts a)
  · intro a
    rw [← h.flat,List.mem_append]
    by_cases e : a ∈ l'
    · simp [(hp a e).2]
    · simp [e]

theorem pass_of_check {N : Nat} (h : check unit s.M s.R s.F s.c N l = true) :
    (0 ≤ s.F ∧ 2*s.F ≤ U ∧ 1 ≤ s.R ∧ s.R+2 ≤ s.M ∧ l.length = N) ∧ Pass s l := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem,
    List.mem_filter] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,hf⟩,hu⟩,hr⟩,hm⟩,hn⟩,ho⟩,hw⟩,hp⟩,ha,hb⟩
  refine ⟨⟨hf,hu,hr,hm,hn⟩,sweep_sound (by decide : 0 < unit) _ (sorted_sound _ ho) hw,hp,?_⟩
  simp only [zone,Bool.and_eq_true,decide_eq_true_eq,U]
  exact fun a => ⟨ha a,hb a⟩

theorem far_ok {a : Pt} (h : ∀ b ∈ l, Sep a b) : far unit a l = true := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [far]
    split
    · rfl
    · exact Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true (h b (by simp)),ih (fun c hc => h c (by simp [hc]))⟩

theorem sweep_ok (h : l.Pairwise Sep) : sweep unit l = true := by
  induction h with
  | nil => rfl
  | cons p _ ih => rw [sweep,far_ok p,ih]; rfl

theorem sorted_ok : ∀ l : List Pt,
    l.Pairwise (fun a b => order a b = true) → sortedB l = true
  | [], _ | [_], _ => rfl
  | a::b::l,h => by
    rw [List.pairwise_cons] at h
    exact (Bool.and_eq_true _ _).mpr ⟨h.1 b (by simp),sorted_ok _ h.2⟩

theorem check_of_pass (h : Pass s l) (g : 0 ≤ s.F ∧ 2*s.F ≤ U ∧ 1 ≤ s.R ∧
    s.R+2 ≤ s.M ∧ l.length = s.N) :
    check unit s.M s.R s.F s.c s.N (l.mergeSort order) = true := by
  have p := h.perm (List.mergeSort_perm l order).symm
  have sort := List.pairwise_mergeSort (le := order)
    (by simp [order]; intros; omega) (by simp [order]; intros; omega) l
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem,
    List.mem_filter,List.length_mergeSort]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨by decide,g.1⟩,g.2.1⟩,g.2.2.1⟩,g.2.2.2.1⟩,g.2.2.2.2⟩,
    sorted_ok _ sort⟩,sweep_ok p.pairs⟩,p.pts⟩,?_⟩
  have f := p.flat
  simp only [zone,Bool.and_eq_true,decide_eq_true_eq,U] at f
  exact ⟨fun a => (f a).mp,fun a => (f a).mpr⟩

theorem cert_sound (s : Spec) (t l : List Pt) (ht : parse s.teeth = t) (hl : parse s.core = l)
    (h : cert s t l = true) : s.ok = true := by
  simp only [cert,mids,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  let x := finish s.R 0 (t.take s.A)
  let y := finish s.R 0 (t.take s.B)
  let m := mid s l x y
  obtain ⟨⟨⟨⟨ha,hb,hn,hx,hx',hy',hy⟩,ca⟩,cb⟩,hc,he⟩ := h
  obtain ⟨⟨hf,hu,hr,hm,hN⟩,hp⟩ := pass_of_check (s:=s) hc
  have pm : Pass s m := hp.perm (sort_perm 12 m)
  have a := chain_sound hr le_rfl ca hx'
  have b := chain_sound hr le_rfl cb hy'
  have gap : ∀ p ∈ chain s.R 0 (t.take s.B), s.c+8*U ≤ (flipPt s p).1 := by
    intro p h
    have := (b.pts p h).2.2.2
    unfold flipPt; dsimp; omega
  have pr : Pass s ((chain s.R 0 (t.take s.B)).map (flipPt s) ++ m) := by
    apply pm.extend
    · rw [List.pairwise_map]
      exact b.pairs.imp fun h => (flip_sep _ _ _).mpr h
    · intro p h
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
      exact ⟨flip_lands (b.pts p hp).2.1, by simp [zone,not_lt.mpr (gap p hp)]⟩
    · intro p h q hq
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
      rw [← flip_sep s,flip_twice]
      exact b.next _ hp _ (edge_sound (he _ hq).2)
  unfold Spec.ok
  rw [layer_eq s t l ht hl ha hb,List.append_assoc]
  apply check_of_pass
  · apply pr.extend a.pairs
    · intro p h
      refine ⟨(a.pts p h).2.1,?_⟩
      have := (a.pts p h).2.2.1
      simp only [zone, Bool.and_eq_false_iff,decide_eq_false_iff_not]
      left; omega
    · intro p h q hq
      apply a.next p h
      rcases List.mem_append.mp hq with hq|hq
      · obtain ⟨q,hmem,rfl⟩ := List.mem_map.mp hq
        have := gap q hmem
        left; unfold U unit at this; omega
      · exact edge_sound (he _ hq).1
  · refine ⟨hf,hu,hr,hm,?_⟩
    rw [List.length_append,List.length_append,List.length_map,length_chain,length_chain,
      List.length_take,List.length_take,Nat.min_eq_left ha,Nat.min_eq_left hb]
    rw [(sort_perm 12 _).length_eq] at hN
    rw [Nat.add_mul] at hn hN
    omega
end TrianglePacking.KernelTable1

namespace TrianglePacking.KernelTable1

/-! ## Finite endpoints

Newton iteration proposes a square root. The checker certifies it by both
squares before using it in the original ripple recurrence.
-/

private def newton (a : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | n+1, x => newton a n ((x + a / x) / 2)

private def steps (A B N : ℕ) : ℕ → ℕ → Option ℕ
  | 0, u => some u
  | k+1, u =>
    let D := B * u * u + A * N * N
    let T := 4 * A * N ^ 4 / D - (A * N ^ 2 / B + 1)
    let L := newton T 10 (2 * N)
    if L*L ≤ T ∧ T < (L+1)*(L+1) ∧ D ≤ 4 * B * N * N ∧
        L * L * (B * D) + A * N * N * D ≤ 4 * A * B * N ^ 4 ∧ L ≤ 2 * N then
      steps A B N k (2 * N - L) else none

def opened (E n : ℕ) : Bool :=
  let N := 10 ^ 40
  match steps (3 * (10 ^ 5 + E) ^ 2) (4 * 10 ^ 10) N n ((10 ^ 5 + E) * (N / 10 ^ 5) / 2 + 1) with
  | none => false
  | some W => decide (2 * W * 10 ^ 5 + E * N < 3 * 10 ^ 5 * N)

private theorem steps_sound {A B N k u w : ℕ} (h : steps A B N k u = some w) :
    rip A B N k u = some w := by
  induction k generalizing u with
  | zero => exact h
  | succ k ih =>
    rw [steps] at h
    rw [rip]
    split at h
    · rename_i g
      have lo := Nat.le_sqrt.mpr g.1
      have hi := Nat.sqrt_lt.mpr g.2.1
      rw [Nat.le_antisymm (Nat.le_of_lt_succ hi) lo, ite_eq_left g.2.2]
      exact ih h
    · contradiction

theorem opened_sound {E n : ℕ} (h : opened E n = true) : openB E n = true := by
  unfold opened at h
  unfold openB
  dsimp only at h ⊢
  split at h
  · contradiction
  · rename_i e
    rw [steps_sound e]
    exact h

def endpoint (s : Spec) : Bool :=
  match s.k1 with
  | some k1 => opened s.E k1
  | none => decide (3 * (10 ^ 5 + s.E) ^ 2 ≤ 4 * 10 ^ 10)

theorem row (s : Spec) (h : s.ok = true)
    (g : s.N = ∑ r ∈ Finset.range s.R, (s.M - r) + 1) (b : s.M ≤ 2 * s.k0 + 0)
    (e : endpoint s = true) : rowOk 1 2 0 s = true := by
  simp only [rowOk,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨h,g⟩,b⟩,?_⟩
  unfold endpoint at e
  split at e <;> rename_i he <;> rw [he]
  · exact opened_sound e
  · exact e

/-! ## One kernel proof per row

The elaborator supplies lists of characters only. Each one is related to
the actual data string by reflexivity in `parse_eq`.
-/
open Lean Elab Term
local elab "tableChars% " t:term : term => do
  let e ← elabTermEnsuringType t (mkConst ``String)
  let .lit (.strVal s) ← Meta.whnf e | throwError "expected string literal"
  Meta.mkListLit (mkConst ``Char) (s.toList.map toExpr)

-- Emit just Eq.refl. The kernel compares the literal and the list directly.
-- Asking the elaborator to do the same comparison first is costly on the
-- longest strings, since its normalizer unfolds the UTF-8 representation.
open Lean.Elab.Tactic
local elab "string_refl" : tactic => liftMetaTactic fun g => do
  let some (_, l, _) := (← g.getType).eq? | throwError "expected an equality"
  g.assign (← Meta.mkEqRefl l)
  return []

set_option maxRecDepth 150000
set_option maxHeartbeats 200000000
-- Bound peak memory by checking the rows sequentially.
set_option Elab.async false

local macro "verify_row " name:ident s:ident : command =>
  `(section
    private noncomputable def teeth := tableChars% (Spec.teeth $s)
    private noncomputable def core := tableChars% (Spec.core $s)
    private theorem teeth_eq : Spec.teeth $s = String.ofList teeth := by string_refl
    private theorem core_eq : Spec.core $s = String.ofList core := by string_refl
    private theorem $name : rowOk 1 2 0 $s = true :=
      row $s (cert_sound $s (reads teeth) (reads core)
        (parse_eq teeth teeth_eq (by decide +kernel)) (parse_eq core core_eq (by decide +kernel))
        (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    end)

verify_row row1468 s1_1468
verify_row row1474 s1_1474
verify_row row1480 s1_1480
verify_row row1492 s1_1492
verify_row row1510 s1_1510
verify_row row1552 s1_1552
verify_row row1626 s1_1626
verify_row row1780 s1_1780
verify_row row2162 s1_2162
verify_row row3460 s1_3460
verify_row row10900 s1_10900

end TrianglePacking.KernelTable1

namespace TrianglePacking

open KernelTable1 in
/-- Kernel proof of the Table 1 certificate, including coverage from 734. -/
theorem table1_ok_kernel : (table1.all (rowOk 1 2 0) && covers 734 table1) = true := by
  have hc : covers 734 table1 = true := by decide +kernel
  rw [hc, Bool.and_true]
  simp only [table1, List.all_cons, List.all_nil, Bool.and_true, row1468, row1474,
    row1480, row1492, row1510, row1552, row1626, row1780, row2162, row3460, row10900]

end TrianglePacking

/-- info: 'TrianglePacking.table1_ok_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TrianglePacking.table1_ok_kernel
