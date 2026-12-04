import HomProtectedNested
import HomGuessEnumeration

namespace HomHardness.Blocks.CounterScan
open HomArithmetic.ExplicitGuesses

theorem sweep_range {A : Type} (n start : ℕ) (f : ℕ → A → A) (a : A) :
    sweep n start f a=(List.range' start n).foldl (fun a i=>f i a) a := by
  induction n generalizing start a with
  | zero => rfl
  | succ n ih => simpa only [sweep,List.range'_succ,List.foldl_cons] using
      (ih (start+1) (f start a))

/-- Untyped coordinate pairs preserve the physical enumeration's exact order. -/
def rawAtoms {X : Type} (pairs : List X) (n : ℕ) : List (ℕ × X) :=
  (List.range' 0 n) ×ˢ pairs

def rawGuesses {X : Type} (pairs : List X) (n b : ℕ) := tuples (rawAtoms pairs n) b

theorem rawGuesses_step {X : Type} (pairs : List X) (n b : ℕ) :
    rawGuesses pairs n (b+1)=
      (List.range' 0 n).flatMap (fun i=>pairs.flatMap (fun x=>
        (rawGuesses pairs n b).map (fun t=>Fin.cons (i,x) t))) := by
  simp [rawGuesses,tuples,rawAtoms,List.instSProd,List.product,
    List.flatMap_map,List.map_flatMap,List.flatMap_assoc,List.map_map,Function.comp_def]

theorem fold_flatMap {A X Y : Type} (xs : List X) (ys : X → List Y)
    (f : A → Y → A) (a : A) :
    (xs.flatMap ys).foldl f a=xs.foldl (fun a x=>(ys x).foldl f a) a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,List.foldl_append,List.foldl_cons,ih]

/-- The operational nested effect is the fold of exactly the explicit tuples. -/
theorem nestedEffect_rawFold {A X : Type} (pairs : List X) (n b : ℕ)
    (F : (Fin b → ℕ) → (Fin b → X) → A → A) (a : A) :
    nestedEffect pairs n b F a=(rawGuesses pairs n b).foldl
      (fun a t=>F (fun j=>(t j).1) (fun j=>(t j).2) a) a := by
  induction b generalizing a with
  | zero =>
    simp only [nestedEffect,rawGuesses,tuples,List.foldl_cons,List.foldl_nil]
    apply congrArg₂ (fun u r=>F u r a) <;> exact Subsingleton.elim _ _
  | succ b ih =>
    rw [nestedEffect,rawGuesses_step,sweep_range]
    simp only [fold_flatMap,List.foldl_map]
    congr 1
    funext a i
    congr 1
    funext a x
    have h₁ (t : Fin b → ℕ×X) :
        (fun j=>((Fin.cons (i,x) t : Fin (b+1) → ℕ×X) j).1)=Fin.cons i (fun j=>(t j).1) := by
      funext j; exact Fin.cases rfl (fun _=>rfl) j
    have h₂ (t : Fin b → ℕ×X) :
        (fun j=>((Fin.cons (i,x) t : Fin (b+1) → ℕ×X) j).2)=Fin.cons x (fun j=>(t j).2) := by
      funext j; exact Fin.cases rfl (fun _=>rfl) j
    simpa only [h₁,h₂] using ih (fun u r=>F (Fin.cons i u) (Fin.cons x r)) a

/-- A literal modular-add table accumulates the sum, including the empty list. -/
theorem fold_mod_sum {X : Type} (xs : List X) (p : ℕ) (hp : 0<p)
    (f : X → ℕ) (a : ℕ) (ha : a<p) :
    xs.foldl (fun a x=>(a+f x)%p) a = (a+(xs.map f).sum)%p := by
  induction xs generalizing a with
  | nil => simp [Nat.mod_eq_of_lt ha]
  | cons x xs ih =>
    simp only [List.foldl_cons,List.map_cons,List.sum_cons]
    rw [ih _ (Nat.mod_lt _ hp)]
    rw [Nat.mod_add_mod,Nat.add_assoc]

/-- Canonical sum semantics of the physical modular accumulator. The initial
bank is reduced; hence even a zero-iteration loop returns its proper residue. -/
theorem nestedEffect_mod_sum {X : Type} (pairs : List X) (n b p : ℕ)
    (hp : 0<p) (weight : (Fin b → ℕ × X) → ℕ) (a : ℕ) (ha : a<p) :
    nestedEffect pairs n b
      (fun u r a=>(a+weight (fun j=>(u j,r j)))%p) a =
      (a+((rawGuesses pairs n b).map weight).sum)%p := by
  rw [nestedEffect_rawFold]
  exact fold_mod_sum _ p hp weight a ha


/-- Pointwise mapping of a tuple commutes with the explicit head/tail order. -/
theorem pointwise_cons {X Y : Type} {b : ℕ} (f : X → Y) (x : X) (t : Fin b → X) :
    (fun j=>f ((Fin.cons x t : Fin (b+1) → X) j))=
      Fin.cons (f x) (fun j=>f (t j)) := by
  funext j; exact Fin.cases rfl (fun _=>rfl) j

theorem tuples_map {X Y : Type} (xs : List X) (f : X → Y) (b : ℕ) :
    tuples (xs.map f) b=(tuples xs b).map (fun t j=>f (t j)) := by
  induction b with
  | zero =>
    simp only [tuples,List.map_cons,List.map_nil]
    congr 2
    funext i; exact Fin.elim0 i
  | succ b ih =>
    simp only [tuples,ih,List.instSProd,List.product,List.flatMap_map,List.map_flatMap,
      List.map_map,Function.comp_def]
    congr 1
    funext x
    congr 1
    funext t
    exact (pointwise_cons f x t).symm

variable {H : Type} [LinearOrder H]

def rawAtom {n : ℕ} (g : HomDigits.DifferenceGuess H n) : ℕ×Pair H :=
  (g.coordinate.val,⟨(g.low,g.high),g.ordered⟩)

theorem rawAtoms_map (pairs : List (Pair H)) (n : ℕ) :
    rawAtoms pairs n=(atoms pairs n).map rawAtom := by
  unfold rawAtoms atoms
  rw [← List.range_eq_range',← List.map_coe_finRange n]
  simp [List.instSProd,List.product,List.flatMap_map,List.map_flatMap,List.map_map,
    Function.comp_def,rawAtom]
  rw [← List.map_coe_finRange n,List.flatMap_map]

/-- The actual unary-coordinate list is exactly the dense finite witness list. -/
theorem rawGuesses_map (pairs : List (Pair H)) (n b : ℕ) :
    rawGuesses pairs n b=(guesses pairs n b).map (fun t j=>rawAtom (t j)) := by
  rw [rawGuesses,rawAtoms_map,tuples_map]
  rfl

/-- No source relabeling enters the semantic sum: coordinates are their literal
unary values, and every dense witness occurs with its proper multiplicity. -/
theorem rawGuesses_sum [Fintype H] (pairs : List (Pair H)) (hp : pairs.Nodup)
    (complete : ∀ q : Pair H,q∈pairs) (n b : ℕ)
    (weight : (Fin b → ℕ×Pair H) → ℕ) :
    ((rawGuesses pairs n b).map weight).sum=
      ∑ g : Fin b → HomDigits.DifferenceGuess H n,weight (fun j=>rawAtom (g j)) := by
  rw [rawGuesses_map,List.map_map]
  exact guesses_sum pairs hp complete n b (fun t=>weight (fun j=>rawAtom (t j)))

end HomHardness.Blocks.CounterScan
#print axioms HomHardness.Blocks.CounterScan.nestedEffect_rawFold
#print axioms HomHardness.Blocks.CounterScan.nestedEffect_mod_sum

#print axioms HomHardness.Blocks.CounterScan.rawGuesses_sum
