import HomDigitArithmetic

namespace HomArithmetic.ExplicitGuesses
open HomDigits HomRelDigits HomBoundedExpr
open scoped BigOperators
variable {A : Type} [LinearOrder A]

abbrev Pair (A : Type) [LinearOrder A] := {q : A × A // q.1 < q.2}

/-- Only the host-dependent pair table is fixed. Source coordinates are the
literal increasing list 0,...,n-1, with no choice of source vertex labels. -/
def atoms (pairs : List (Pair A)) (n : ℕ) : List (DifferenceGuess A n) :=
  ((List.finRange n) ×ˢ pairs).map fun q =>
    ⟨q.1,q.2.val.1,q.2.val.2,q.2.property⟩

def tuples {X : Type} (xs : List X) : (k : ℕ) → List (Fin k → X)
  | 0 => [Fin.elim0]
  | k+1 => (xs ×ˢ tuples xs k).map fun q => Fin.cons q.1 q.2

theorem tuples_mem {X : Type} (xs : List X) (k : ℕ) (f : Fin k → X) :
    f ∈ tuples xs k ↔ ∀ i, f i ∈ xs := by
  induction k with
  | zero => simp [tuples,Subsingleton.elim f Fin.elim0]
  | succ k ih =>
    simp only [tuples,List.mem_map]
    constructor
    · rintro ⟨⟨x,t⟩,hxt,rfl⟩ i
      obtain ⟨hx,ht⟩ := List.mem_product.mp hxt
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hx
      · simpa using (ih t).mp ht j
    · intro h
      refine ⟨(f 0,Fin.tail f),List.mem_product.mpr ⟨h 0,(ih _).mpr (fun j => h j.succ)⟩,?_⟩
      funext i
      exact Fin.cases rfl (fun _ => rfl) i

theorem cons_injective {X : Type} (k : ℕ) :
    Function.Injective (fun q : X × (Fin k → X) => Fin.cons (α := fun _ : Fin (k+1) => X) q.1 q.2) := by
  intro q r h
  apply Prod.ext
  · exact congrFun h 0
  · funext j
    exact congrFun h j.succ

theorem tuples_nodup {X : Type} (xs : List X) (hx : xs.Nodup) (k : ℕ) :
    (tuples xs k).Nodup := by
  induction k with
  | zero => simp [tuples]
  | succ k ih => exact (hx.product ih).map (cons_injective k)

theorem tuples_length {X : Type} (xs : List X) (k : ℕ) :
    (tuples xs k).length=xs.length^k := by
  induction k with
  | zero => simp [tuples]
  | succ k ih => simp [tuples,List.length_product,ih,pow_succ,Nat.mul_comm]

theorem atoms_mem (pairs : List (Pair A)) (n : ℕ)
    (complete : ∀ q : Pair A, q ∈ pairs) (g : DifferenceGuess A n) :
    g ∈ atoms pairs n := by
  refine List.mem_map.mpr ⟨(g.coordinate,⟨(g.low,g.high),g.ordered⟩),?_,?_⟩
  · exact List.mem_product.mpr ⟨by simp,complete _⟩
  · cases g; rfl

theorem atoms_nodup (pairs : List (Pair A)) (hp : pairs.Nodup) (n : ℕ) :
    (atoms pairs n).Nodup := by
  apply ((List.nodup_finRange n).product hp).map
  intro q r h
  apply Prod.ext
  · exact congrArg DifferenceGuess.coordinate h
  · apply Subtype.ext
    exact Prod.ext (congrArg DifferenceGuess.low h) (congrArg DifferenceGuess.high h)

theorem atoms_length (pairs : List (Pair A)) (n : ℕ) :
    (atoms pairs n).length=n*pairs.length := by simp [atoms,List.length_product]

/-- Lexicographic nested traversal: coordinate first, then the fixed host pair
list, recursively for each witness position. Empty tuples occur once. -/
def guesses (pairs : List (Pair A)) (n k : ℕ) := tuples (atoms pairs n) k

theorem guesses_zero (pairs : List (Pair A)) (n : ℕ) :
    guesses pairs n 0=[Fin.elim0] := rfl

theorem guesses_step (pairs : List (Pair A)) (n k : ℕ) :
    guesses pairs n (k+1)=
      (List.finRange n).flatMap (fun coordinate => pairs.flatMap (fun pair =>
        (guesses pairs n k).map (fun rest =>
          Fin.cons (⟨coordinate,pair.val.1,pair.val.2,pair.property⟩ : DifferenceGuess A n) rest))) := by
  simp [guesses,tuples,atoms,List.instSProd,List.product,List.flatMap_map,List.map_flatMap,
    List.flatMap_assoc,List.map_map,Function.comp_def]

theorem guesses_complete (pairs : List (Pair A)) (complete : ∀ q : Pair A,q∈pairs)
    (n k : ℕ) (g : Fin k → DifferenceGuess A n) : g ∈ guesses pairs n k :=
  (tuples_mem _ _ _).mpr (fun i => atoms_mem pairs n complete (g i))

theorem guesses_nodup (pairs : List (Pair A)) (hp : pairs.Nodup) (n k : ℕ) :
    (guesses pairs n k).Nodup := tuples_nodup _ (atoms_nodup pairs hp n) k

theorem guesses_length (pairs : List (Pair A)) (n k : ℕ) :
    (guesses pairs n k).length=(n*pairs.length)^k := by
  simp [guesses,tuples_length,atoms_length]

/-- Reordering the digit formula by this explicit list changes neither its sum
nor its multiplicity. The only enumeration assumption concerns a fixed host. -/
theorem guesses_sum [Fintype A] (pairs : List (Pair A)) (hp : pairs.Nodup)
    (complete : ∀ q : Pair A,q∈pairs) (n k : ℕ)
    {R : Type} [AddCommMonoid R] (f : (Fin k → DifferenceGuess A n) → R) :
    ((guesses pairs n k).map f).sum=∑ g, f g := by
  classical
  have hu : (guesses pairs n k).toFinset=Finset.univ := by
    ext g; simp [guesses_complete pairs complete n k g]
  rw [← List.sum_toFinset f (guesses_nodup pairs hp n k),hu]

theorem guesses_prod [Fintype A] (pairs : List (Pair A)) (hp : pairs.Nodup)
    (complete : ∀ q : Pair A,q∈pairs) (n k : ℕ)
    {R : Type} [CommMonoid R] (f : (Fin k → DifferenceGuess A n) → R) :
    ((guesses pairs n k).map f).prod=∏ g, f g := by
  classical
  have hu : (guesses pairs n k).toFinset=Finset.univ := by
    ext g; simp [guesses_complete pairs complete n k g]
  rw [← List.prod_toFinset f (guesses_nodup pairs hp n k),hu]

/-- The exact forward digit expression has the explicit loop ordering, with the
same inconsistent-pin zero terms and reduction modulo p as the frozen formula. -/
theorem digit_explicit [Fintype A] {σ : HomTransfer.Signature} {b p : ℕ} [NeZero p]
    (bound : p≤b) (pairs : List (Pair A)) (hp : pairs.Nodup)
    (complete : ∀ q : Pair A,q∈pairs) (n : ℕ)
    (S : HomTransfer.Relations σ (Fin n)) {P : Set (Fin n)} (pin : P → A)
    (j : ℕ) (o : HomCost.PinnedQuery σ A → Val b) :
    ((digitExpr bound S pin j).eval o).val =
      (((guesses pairs n (p^j-1)).map (fun g =>
        ((guessExpr S pin g).eval o).val % p)).sum) % p := by
  rw [digit_correct]
  unfold HomCost.digitTree
  simp only [HomCost.Tree.eval]
  congr 1
  rw [guesses_sum pairs hp complete]
  apply Finset.sum_congr rfl
  intro g _
  unfold guessExpr
  split <;> rfl

end HomArithmetic.ExplicitGuesses
#print axioms HomArithmetic.ExplicitGuesses.guesses_sum
#print axioms HomArithmetic.ExplicitGuesses.guesses_length

#print axioms HomArithmetic.ExplicitGuesses.digit_explicit
