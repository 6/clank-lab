import Lean
import TrianglePacking.Build
namespace TrianglePacking.Grid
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
end TrianglePacking.Grid
open TrianglePacking TrianglePacking.Grid
open Lean Elab Term
elab "chars% " t:term : term => do
  let e ← elabTermEnsuringType t (mkConst ``String)
  let .lit (.strVal s) ← Meta.whnf e | throwError "expected string literal"
  return (← Meta.mkListLit (mkConst ``Char) (s.toList.map toExpr))
set_option maxRecDepth 150000
set_option maxHeartbeats 100000000
def test := chars% s1_1468.teeth
theorem test_eq : parse s1_1468.teeth = reads test := parse_eq test rfl (by decide +kernel)
#print axioms test_eq
