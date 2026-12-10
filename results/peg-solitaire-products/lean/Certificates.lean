import Reduction
import Frame

namespace PegProduct

abbrev NumberedJump (V : Type) := V × V × V
abbrev Piece (V : Type) := V → Bool

def pop {V : Type} [DecidableEq V] (s : Piece V) (move : NumberedJump V) : Piece V :=
  fun v => decide (v = move.2.2) || (s v && decide (v ≠ move.1) && decide (v ≠ move.2.1))

def legal {V : Type} [DecidableEq V] (edge : V → V → Bool)
    (s : Piece V) (a b c : V) : Bool :=
  decide (a ≠ b) && decide (b ≠ c) && decide (a ≠ c) &&
    edge a b && edge b c && s a && s b && !s c

def valid {V : Type} [DecidableEq V] (edge : V → V → Bool) :
    Piece V → List (NumberedJump V) → Bool
  | _, [] => true
  | s, (a,b,c) :: moves => legal edge s a b c && valid edge (pop s (a,b,c)) moves

def result {V : Type} [DecidableEq V] :
    Piece V → List (NumberedJump V) → Piece V
  | s, [] => s
  | s, move :: moves => result (pop s move) moves

def history {V : Type} [DecidableEq V] :
    Piece V → List (NumberedJump V) → List (Piece V)
  | s, [] => [s]
  | s, move :: moves => s :: history (pop s move) moves

def asState (s : Piece V) : V → Prop := fun v => s v = true

theorem valid_sound {V : Type} [DecidableEq V] {G : Board V} {edge : V → V → Bool}
    (sound : ∀ a b, edge a b = true → G.adj a b)
    {s : Piece V} {moves : List (NumberedJump V)} (ok : valid edge s moves = true) :
    Trace G (asState s) ((history s moves).map asState) (asState (result s moves)) := by
  induction moves generalizing s with
  | nil => exact .nil _
  | cons move tail ih =>
    obtain ⟨a,b,c⟩ := move
    simp only [valid, Bool.and_eq_true] at ok
    have step : Jump G (asState s) (asState (pop s (a,b,c))) := by
      obtain ⟨h, ht⟩ := ok
      simp only [legal, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨hab,hbc⟩,hac⟩,eab⟩,ebc⟩,ha⟩,hb⟩,hc⟩ := h
      refine ⟨a,b,c,hab,hbc,hac,sound a b eab,sound b c ebc,ha,hb,?_,?_⟩
      · simp [asState, hc]
      · intro v
        simp [asState, pop, Bool.and_eq_true, and_assoc]
    exact .cons step (ih ok.2)

def starEdge (m : Nat) (a b : Fin (m+1)) : Bool :=
  decide (a ≠ b ∧ (a.val = 0 ∨ b.val = 0))

def tileEdge (m n : Nat) (a b : Fin (m+1) × Fin (n+1)) : Bool :=
  (decide (a.1 = b.1) && starEdge n a.2 b.2) ||
  (decide (a.2 = b.2) && starEdge m a.1 b.1)

theorem tileEdge_spec (m n) (a b : Fin (m+1) × Fin (n+1)) :
    tileEdge m n a b = true ↔ (product (star m) (star n)).adj a b := by
  simp [tileEdge, starEdge, product, star, Bool.and_eq_true]

def rowMixed {m n : Nat} (s : Piece (Fin (m+1) × Fin (n+1))) (i : Fin (m+1)) : Bool :=
  (List.finRange (n+1)).any (fun j => s (i,j)) &&
  (List.finRange (n+1)).any (fun j => !s (i,j))

def colMixed {m n : Nat} (s : Piece (Fin (m+1) × Fin (n+1))) (j : Fin (n+1)) : Bool :=
  (List.finRange (m+1)).any (fun i => s (i,j)) &&
  (List.finRange (m+1)).any (fun i => !s (i,j))

def checkedBase (m n : Nat) (x y : Fin (m+1) × Fin (n+1))
    (moves : List (NumberedJump (Fin (m+1) × Fin (n+1)))) : Bool :=
  let s : Piece _ := fun v => decide (v ≠ x)
  let final := result s moves
  let states := history s moves
  valid (tileEdge m n) s moves &&
    (List.finRange (m+1)).all (fun i => (List.finRange (n+1)).all
      (fun j => final (i,j) == decide ((i,j) = y))) &&
    (List.finRange (m+1)).all (fun i => states.any (fun p => rowMixed p i)) &&
    (List.finRange (n+1)).all (fun j => states.any (fun p => colMixed p j))

theorem checkedBase_sound (m n) (x y : Fin (m+1) × Fin (n+1)) (moves)
    (ok : checkedBase m n x y moves = true) :
    ∃ states, Trace (product (star m) (star n)) (fun v => v ≠ x) states (fun v => v = y) ∧
      (∀ i, ∃ s ∈ states, Mixed s (fun v => v.1 = i)) ∧
      (∀ j, ∃ s ∈ states, Mixed s (fun v => v.2 = j)) := by
  let s : Piece (Fin (m+1) × Fin (n+1)) := fun v => decide (v ≠ x)
  change (valid (tileEdge m n) s moves && _ && _ && _) = true at ok
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at ok
  obtain ⟨⟨⟨legal, final⟩, rows⟩, cols⟩ := ok
  have hs : asState s = (fun v => v ≠ x) := by
    funext v; simp [asState, s]
  have ht : asState (result s moves) = (fun v => v = y) := by
    funext v
    have h := beq_iff_eq.mp (final v.1 v.2)
    apply propext
    change result s moves (v.1, v.2) = true ↔ (v.1, v.2) = y
    rw [h]
    simp
  refine ⟨(history s moves).map asState, ?_, ?_, ?_⟩
  · simpa only [hs, ht] using (valid_sound (fun a b => (tileEdge_spec m n a b).mp) legal)
  · intro i
    obtain ⟨p, hp, mixed⟩ := List.any_eq_true.mp (rows i)
    simp only [rowMixed, Bool.and_eq_true] at mixed
    obtain ⟨a, _, ha⟩ := List.any_eq_true.mp mixed.1
    obtain ⟨b, _, hb⟩ := List.any_eq_true.mp mixed.2
    exact ⟨asState p, List.mem_map.mpr ⟨p,hp,rfl⟩, ⟨(i,a),rfl,ha⟩, (i,b),rfl,
      by simpa [asState] using hb⟩
  · intro j
    obtain ⟨p, hp, mixed⟩ := List.any_eq_true.mp (cols j)
    simp only [colMixed, Bool.and_eq_true] at mixed
    obtain ⟨a, _, ha⟩ := List.any_eq_true.mp mixed.1
    obtain ⟨b, _, hb⟩ := List.any_eq_true.mp mixed.2
    exact ⟨asState p, List.mem_map.mpr ⟨p,hp,rfl⟩, ⟨(a,j),rfl,ha⟩, (b,j),rfl,
      by simpa [asState] using hb⟩

end PegProduct

namespace PegProduct

def checkedCoverage (m n : Nat)
    (candidate : (Fin (m+1) × Fin (n+1)) → (Fin (m+1) × Fin (n+1)) →
      List (NumberedJump (Fin (m+1) × Fin (n+1)))) : Bool :=
  (List.finRange (m+1)).all fun a => (List.finRange (n+1)).all fun b =>
    (List.finRange (m+1)).all fun c => (List.finRange (n+1)).all fun d =>
      !tileEdge m n (a,b) (c,d) || checkedBase m n (a,b) (c,d) (candidate (a,b) (c,d))

theorem checkedCoverage_sound (m n : Nat) (candidate) (ok : checkedCoverage m n candidate = true) :
    Tile m n := by
  rintro ⟨a,b⟩ ⟨c,d⟩ edge
  simp only [checkedCoverage, List.all_eq_true, List.mem_finRange, true_implies] at ok
  have e := (tileEdge_spec m n (a,b) (c,d)).mpr edge
  have test := ok a b c d
  simp only [e, Bool.not_true, Bool.false_or] at test
  exact checkedBase_sound m n (a,b) (c,d) _ test

abbrev MacroSite := Fin 4 × Fin 2

structure Macro where
  setup : List (NumberedJump MacroSite)
  forward : List (NumberedJump MacroSite)
  backward : List (NumberedJump MacroSite)
  finish : List (NumberedJump MacroSite)

def occupiedExcept (hole : MacroSite) : Piece MacroSite := fun v => decide (v ≠ hole)
def useHub (s : Piece MacroSite) (v : MacroSite) : Bool := if v.2 = 0 then s v else true
def emptyNewRungs (hole : MacroSite) (v : MacroSite) : Bool := decide (v.1.val < 2 ∧ v ≠ hole)

def forMacroSite (test : MacroSite → Bool) : Bool :=
  (List.finRange 4).all fun i => (List.finRange 2).all fun j => test (i,j)

theorem forMacroSite_spec (test) : forMacroSite test = true ↔ ∀ v, test v = true := by
  simp only [forMacroSite, List.all_eq_true, List.mem_finRange, true_implies]
  exact ⟨fun h v => h v.1 v.2, fun h i j => h (i,j)⟩

def readyForFinish (setup forward : Piece MacroSite) (odd : Bool) (v : MacroSite) : Bool :=
  if v.2 = 0 && odd then forward v else setup v

def checkedMacro (hole : MacroSite) (odd : Bool) (row : Macro) : Bool :=
  let edge := tileEdge 3 1
  let start := occupiedExcept hole
  let a := result start row.setup
  let f := result (useHub a) row.forward
  let b := result (useHub f) row.backward
  let beforeFinish := readyForFinish a f odd
  valid edge start row.setup &&
    valid edge (useHub a) row.forward &&
    forMacroSite (fun v => v.2 == 0 || f v == decide (v.1.val < 2)) &&
    valid edge (useHub f) row.backward &&
    forMacroSite (fun v => b v == (if v.2 = 0 then a v else decide (v.1.val < 2))) &&
    valid edge beforeFinish row.finish &&
    forMacroSite (fun v => result beforeFinish row.finish v == emptyNewRungs hole v)

structure MacroProof (hole : MacroSite) (odd : Bool) (row : Macro) : Prop where
  setup :
    Reach (product (star 3) (star 1)) (asState (occupiedExcept hole))
      (asState (result (occupiedExcept hole) row.setup))
  forward :
    let a := result (occupiedExcept hole) row.setup
    let f := result (useHub a) row.forward
    Reach (product (star 3) (star 1)) (asState (useHub a)) (asState f)
  forwardOutput :
    ∀ v : MacroSite, v.2 ≠ 0 →
      result (useHub (result (occupiedExcept hole) row.setup)) row.forward v = decide (v.1.val < 2)
  backward :
    let f := result (useHub (result (occupiedExcept hole) row.setup)) row.forward
    Reach (product (star 3) (star 1)) (asState (useHub f))
      (asState (result (useHub f) row.backward))
  backwardOutput :
    let a := result (occupiedExcept hole) row.setup
    let f := result (useHub a) row.forward
    ∀ v : MacroSite, result (useHub f) row.backward v =
      if v.2 = 0 then a v else decide (v.1.val < 2)
  finish :
    let a := result (occupiedExcept hole) row.setup
    let f := result (useHub a) row.forward
    Reach (product (star 3) (star 1)) (asState (readyForFinish a f odd))
      (asState (emptyNewRungs hole))

theorem checkedMacro_sound (hole : MacroSite) (odd : Bool) (row : Macro)
    (ok : checkedMacro hole odd row = true) : MacroProof hole odd row := by
  let a := result (occupiedExcept hole) row.setup
  let f := result (useHub a) row.forward
  let before := readyForFinish a f odd
  have edge a b := (tileEdge_spec 3 1 a b).mp
  simp only [checkedMacro, Bool.and_eq_true, forMacroSite_spec, beq_iff_eq, Bool.or_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨hs,hf⟩,hfo⟩,hb⟩,hbo⟩,he⟩,heo⟩ := ok
  have setup := (valid_sound edge hs).reach
  have forward := (valid_sound edge hf).reach
  have backward := (valid_sound edge hb).reach
  have finish := (valid_sound edge he).reach
  have out : result before row.finish = emptyNewRungs hole := funext heo
  rw [out] at finish
  exact ⟨setup,forward,fun v h => (hfo v).resolve_left h,backward,hbo,finish⟩

end PegProduct
