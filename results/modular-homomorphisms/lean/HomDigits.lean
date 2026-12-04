import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.PiLex
import Mathlib.SetTheory.Cardinal.Finite

namespace HomDigits

/-- The binomial count of subsets of size `p ^ j` is the `j`th base-`p` digit modulo `p`. -/
theorem choose_prime_power_digit (p N j : ℕ) (hp : p.Prime) :
    (Nat.choose N (p ^ j) : ZMod p) = ((N / p ^ j % p : ℕ) : ZMod p) := by
  letI : Fact p.Prime := ⟨hp⟩
  induction j generalizing N with
  | zero => simp [ZMod.natCast_mod]
  | succ j ih =>
      have hd : p ^ (j + 1) / p = p ^ j := by
        rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
      have hm : p ^ (j + 1) % p = 0 := by
        rw [pow_succ, Nat.mul_mod_left]
      have h : Nat.choose N (p ^ (j + 1)) ≡ Nat.choose (N / p) (p ^ j) [MOD p] := by
        simpa [hd, hm] using
          (Choose.choose_modEq_choose_mod_mul_choose_div_nat
            (n := N) (k := p ^ (j + 1)) (p := p))
      rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 h, ih,
        Nat.div_div_eq_div_mul, pow_succ']

/-- The unique strictly increasing tuple of the given length using elements of `s`. -/
theorem unique_sorted_tuple {α : Type*} [LinearOrder α] (s : Finset α) {b : ℕ}
    (hb : s.card = b) :
    ∃! f : Fin b → α, (∀ i, f i ∈ s) ∧ StrictMono f :=
  ⟨s.orderEmbOfFin hb, ⟨s.orderEmbOfFin_mem hb, (s.orderEmbOfFin hb).strictMono⟩,
    fun _ hf => Finset.orderEmbOfFin_unique hb hf.1 hf.2⟩

/-- A sorted solution tuple is a tuple in the solution set with distinct increasing entries. -/
def SortedTuple {α : Type*} [LinearOrder α] (s : Finset α) (b : ℕ) :=
  {f : Fin b → α // (∀ i, f i ∈ s) ∧ StrictMono f}

/-- Sort a subset of size `b`; take the image of a sorted tuple to invert the map. -/
noncomputable def sortedTuplesEquiv {α : Type*} [LinearOrder α] (s : Finset α) (b : ℕ) :
    (↑(s.powersetCard b) : Type _) ≃ SortedTuple s b where
  toFun t :=
    let ht := Finset.mem_powersetCard.mp t.property
    ⟨t.val.orderEmbOfFin ht.2,
      ⟨fun i => ht.1 (t.val.orderEmbOfFin_mem ht.2 i), (t.val.orderEmbOfFin ht.2).strictMono⟩⟩
  invFun f := ⟨Finset.univ.image f.val, Finset.mem_powersetCard.mpr ⟨by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact f.property.1 i,
    by rw [Finset.card_image_of_injective _ f.property.2.injective,
      Finset.card_univ, Fintype.card_fin]⟩⟩
  left_inv t := by
    apply Subtype.ext
    exact t.val.image_orderEmbOfFin_univ (Finset.mem_powersetCard.mp t.property).2
  right_inv f := by
    apply Subtype.ext
    exact (Finset.orderEmbOfFin_unique _ (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i))
      f.property.2).symm

/-- The count of sorted solution tuples equals the ordinary binomial coefficient. -/
theorem card_sortedTuples {α : Type*} [LinearOrder α] (s : Finset α) (b : ℕ) :
    Nat.card (SortedTuple s b) = s.card.choose b := by
  rw [← Nat.card_congr (sortedTuplesEquiv s b), Nat.card_eq_fintype_card,
    Fintype.card_coe, Finset.card_powersetCard]

/-- A strictly ordered pair of maps has a unique first differing coordinate. -/
theorem unique_first_difference {α : Type*} [LinearOrder α] {n : ℕ}
    (f g : Fin n → α) (hlt : toLex f < toLex g) :
    ∃! i : Fin n, (∀ j, j < i → f j = g j) ∧ f i < g i := by
  obtain ⟨i, hp, hi⟩ := hlt
  refine ⟨i, ⟨hp, hi⟩, ?_⟩
  intro j hj
  obtain hj' | rfl | hi' := lt_trichotomy j i
  · exact (hj.2.ne (hp j hj')).elim
  · rfl
  · exact (hi.ne (hj.1 i hi')).elim

/-- The guessed first coordinate and its ordered values, checked against two maps. -/
structure FirstDifference {α : Type*} [LinearOrder α] {n : ℕ} (f g : Fin n → α) where
  coordinate : Fin n
  low : α
  high : α
  prefix_eq : ∀ j, j < coordinate → f j = g j
  low_eq : f coordinate = low
  high_eq : g coordinate = high
  ordered : low < high

theorem FirstDifference.less {α : Type*} [LinearOrder α] {n : ℕ} {f g : Fin n → α}
    (w : FirstDifference f g) : toLex f < toLex g := by
  refine ⟨w.coordinate, w.prefix_eq, ?_⟩
  change f w.coordinate < g w.coordinate
  rw [w.low_eq, w.high_eq]
  exact w.ordered

instance {α : Type*} [LinearOrder α] {n : ℕ} {f g : Fin n → α} :
    Subsingleton (FirstDifference f g) where
  allEq w w' := by
    have h := (unique_first_difference f g w.less).unique
      ⟨w.prefix_eq, w.low_eq ▸ w.high_eq ▸ w.ordered⟩
      ⟨w'.prefix_eq, w'.low_eq ▸ w'.high_eq ▸ w'.ordered⟩
    rcases w with ⟨i, x, y, hp, hx, hy, ho⟩
    rcases w' with ⟨i', x', y', hp', hx', hy', ho'⟩
    change i = i' at h
    subst i'
    subst x
    subst y
    subst x'
    subst y'
    rfl

noncomputable def firstDifference {α : Type*} [LinearOrder α] {n : ℕ} {f g : Fin n → α}
    (hlt : toLex f < toLex g) : FirstDifference f g := by
  let witness := unique_first_difference f g hlt
  let i := Classical.choose witness.exists
  let hi := Classical.choose_spec witness.exists
  exact ⟨i, f i, g i, hi.1, rfl, rfl, hi.2⟩

/-- `b + 1` solutions together with one guessed and checked witness at each adjacent pair. -/
def WitnessedTuple {α : Type*} [LinearOrder α] {n : ℕ}
    (s : Finset (Lex (Fin n → α))) (b : ℕ) :=
  Σ f : {f : Fin (b + 1) → Lex (Fin n → α) // ∀ i, f i ∈ s},
    ∀ i : Fin b, FirstDifference (ofLex (f.val i.castSucc)) (ofLex (f.val i.succ))

/-- Adding all first-difference witnesses preserves the exact count of sorted tuples. -/
noncomputable def witnessedTuplesEquiv {α : Type*} [LinearOrder α] {n : ℕ}
    (s : Finset (Lex (Fin n → α))) (b : ℕ) :
    SortedTuple s (b + 1) ≃ WitnessedTuple s b where
  toFun t := ⟨⟨t.val, t.property.1⟩,
    fun i => firstDifference (Fin.strictMono_iff_lt_succ.mp t.property.2 i)⟩
  invFun t := ⟨t.1.val, ⟨t.1.property, Fin.strictMono_iff_lt_succ.mpr (fun i => (t.2 i).less)⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv t := by
    rcases t with ⟨f, _⟩
    change Sigma.mk f _ = Sigma.mk f _
    congr 1
    exact Subsingleton.elim _ _

/-- The `j`th digit of the solution count equals the witness count modulo `p`. -/
theorem card_witnessedTuples_digit {α : Type*} [LinearOrder α] {n : ℕ}
    (s : Finset (Lex (Fin n → α))) (p j : ℕ) (hp : p.Prime) :
    (Nat.card (WitnessedTuple s (p ^ j - 1)) : ZMod p) =
      ((s.card / p ^ j % p : ℕ) : ZMod p) := by
  have hb : p ^ j - 1 + 1 = p ^ j := Nat.sub_add_cancel (Nat.succ_le_of_lt (pow_pos hp.pos _))
  rw [← Nat.card_congr (witnessedTuplesEquiv s (p ^ j - 1)), hb, card_sortedTuples]
  exact choose_prime_power_digit p s.card j hp

/-- A guess is a coordinate and two ordered target values, independent of any assignment. -/
structure DifferenceGuess (α : Type*) [LinearOrder α] (n : ℕ) where
  coordinate : Fin n
  low : α
  high : α
  ordered : low < high

/-- Each relation pair identifies two adjacent copies at one common-prefix coordinate. -/
def PrefixEq {α : Type*} [LinearOrder α] {n b : ℕ} (guess : Fin b → DifferenceGuess α n)
    (x y : Fin (b + 1) × Fin n) : Prop :=
  ∃ (i : Fin b) (j : Fin n), j < (guess i).coordinate ∧ x = (i.castSucc, j) ∧ y = (i.succ, j)

/-- Families in the solution set with a given table of checked guesses. -/
def MapsForGuesses {α : Type*} [LinearOrder α] {n b : ℕ} (s : Finset (Lex (Fin n → α)))
    (guess : Fin b → DifferenceGuess α n) :=
  { f : Fin (b + 1) → Fin n → α // (∀ i, toLex (f i) ∈ s) ∧
    ∀ i, (∀ j, j < (guess i).coordinate → f i.castSucc j = f i.succ j) ∧
      f i.castSucc (guess i).coordinate = (guess i).low ∧
      f i.succ (guess i).coordinate = (guess i).high }

/-- Assign one value per quotient class, impose both witness pins and check every copy. -/
def QuotientSolutions {α : Type*} [LinearOrder α] {n b : ℕ}
    (s : Finset (Lex (Fin n → α))) (guess : Fin b → DifferenceGuess α n) :=
  { f : Quot (PrefixEq guess) → α //
    (∀ i : Fin (b + 1), toLex (fun j => f (Quot.mk (PrefixEq guess) (i, j))) ∈ s) ∧
    ∀ i, f (Quot.mk (PrefixEq guess) (i.castSucc, (guess i).coordinate)) = (guess i).low ∧
      f (Quot.mk (PrefixEq guess) (i.succ, (guess i).coordinate)) = (guess i).high }

private theorem maps_agree_of_prefix {α : Type*} [LinearOrder α] {n b : ℕ}
    {s : Finset (Lex (Fin n → α))} {guess : Fin b → DifferenceGuess α n}
    (f : MapsForGuesses s guess) (x y : Fin (b + 1) × Fin n) (h : PrefixEq guess x y) :
    f.val x.1 x.2 = f.val y.1 y.2 := by
  obtain ⟨i, j, hj, rfl, rfl⟩ := h
  exact (f.property.2 i).1 j hj

/-- Pull back a quotient assignment to its copies; descend using the common-prefix equalities. -/
def quotientGuessesEquiv {α : Type*} [LinearOrder α] {n b : ℕ}
    (s : Finset (Lex (Fin n → α))) (guess : Fin b → DifferenceGuess α n) :
    QuotientSolutions s guess ≃ MapsForGuesses s guess where
  toFun f := ⟨fun i j => f.val (Quot.mk (PrefixEq guess) (i, j)), ⟨f.property.1,
    fun i => ⟨fun j hj => congrArg f.val (Quot.sound ⟨i, j, hj, rfl, rfl⟩), f.property.2 i⟩⟩⟩
  invFun f := ⟨Quot.lift (fun x => f.val x.1 x.2) (maps_agree_of_prefix f),
    ⟨f.property.1, fun i => (f.property.2 i).2⟩⟩
  left_inv f := by
    apply Subtype.ext
    funext q
    induction q using Quot.ind with
    | mk _ => rfl
  right_inv _ := Subtype.ext rfl

/-- The witness record partitions witness-bearing tuples by their table of coordinate/value guesses. -/
def witnessGuessesEquiv {α : Type*} [LinearOrder α] {n : ℕ}
    (s : Finset (Lex (Fin n → α))) (b : ℕ) :
    WitnessedTuple s b ≃ (Σ guess : Fin b → DifferenceGuess α n, MapsForGuesses s guess) where
  toFun t := ⟨fun i => ⟨(t.2 i).coordinate, (t.2 i).low, (t.2 i).high, (t.2 i).ordered⟩,
    ⟨fun i => ofLex (t.1.val i), ⟨t.1.property,
      fun i => ⟨(t.2 i).prefix_eq, (t.2 i).low_eq, (t.2 i).high_eq⟩⟩⟩⟩
  invFun t := ⟨⟨fun i => toLex (t.2.val i), t.2.property.1⟩,
    fun i => ⟨(t.1 i).coordinate, (t.1 i).low, (t.1 i).high,
      (t.2.property.2 i).1, (t.2.property.2 i).2.1, (t.2.property.2 i).2.2, (t.1 i).ordered⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A sorted tuple is recovered bijectively from a guess table and its pinned quotient solution. -/
noncomputable def quotientTuplesEquiv {α : Type*} [LinearOrder α] {n : ℕ}
    (s : Finset (Lex (Fin n → α))) (b : ℕ) :
    SortedTuple s (b + 1) ≃
      (Σ guess : Fin b → DifferenceGuess α n, QuotientSolutions s guess) :=
  (witnessedTuplesEquiv s b).trans ((witnessGuessesEquiv s b).trans
    (Equiv.sigmaCongrRight (fun guess => (quotientGuessesEquiv s guess).symm)))

/-- Counting all pinned quotient solutions across guess tables gives the digit modulo `p`. -/
theorem card_quotientSolutions_digit {α : Type*} [LinearOrder α] {n : ℕ}
    (s : Finset (Lex (Fin n → α))) (p j : ℕ) (hp : p.Prime) :
    (Nat.card (Σ guess : Fin (p ^ j - 1) → DifferenceGuess α n,
      QuotientSolutions s guess) : ZMod p) = ((s.card / p ^ j % p : ℕ) : ZMod p) := by
  have hb : p ^ j - 1 + 1 = p ^ j := Nat.sub_add_cancel (Nat.succ_le_of_lt (pow_pos hp.pos _))
  rw [← Nat.card_congr (quotientTuplesEquiv s (p ^ j - 1)), hb, card_sortedTuples]
  exact choose_prime_power_digit p s.card j hp

end HomDigits

#print axioms HomDigits.choose_prime_power_digit
#print axioms HomDigits.unique_sorted_tuple
#print axioms HomDigits.card_sortedTuples
#print axioms HomDigits.unique_first_difference
#print axioms HomDigits.card_witnessedTuples_digit
#print axioms HomDigits.card_quotientSolutions_digit
