import Std

/-!
Minimality of a concatenation of equal-sum petals.

A list represents occurrences, and List.Sublist selects arbitrary occurrences
while preserving their order. No injectivity of a projection on letters is
required. The ambient additive laws below also apply to an abelian group.
-/
namespace Petals

structure Addition (A : Type u) where
  zero : A
  add : A → A → A
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  assoc : ∀ a b c, add (add a b) c = add a (add b c)

def Addition.sum (M : Addition A) : List A → A
  | [] => M.zero
  | a :: as => M.add a (M.sum as)

def Addition.multiple (M : Addition A) (x : A) : Nat → A
  | 0 => M.zero
  | n + 1 => M.add x (M.multiple x n)

theorem Addition.sum_append (M : Addition A) (left right : List A) :
    M.sum (left ++ right) = M.add (M.sum left) (M.sum right) := by
  induction left with
  | nil => exact (M.zero_add _).symm
  | cons a left ih =>
    exact (congrArg (M.add a) ih).trans (M.assoc _ _ _).symm

/-- The order is the least strictly positive number of copies summing to zero. -/
structure ExactOrder (M : Addition A) (x : A) (p : Nat) : Prop where
  positive : 0 < p
  closes : M.multiple x p = M.zero
  least : ∀ n, 0 < n → M.multiple x n = M.zero → p ≤ n

structure Atom (M : Addition A) (w : List A) : Prop where
  nonempty : w ≠ []
  sum_zero : M.sum w = M.zero
  minimal : ∀ u : List A, u.Sublist w → M.sum u = M.zero → u = [] ∨ u = w

structure Projection (M : Addition A) (N : Addition Q) where
  apply : A → Q
  map_zero : apply M.zero = N.zero
  map_add : ∀ a b, apply (M.add a b) = N.add (apply a) (apply b)

theorem Projection.map_sum {M : Addition A} {N : Addition Q}
    (f : Projection M N) (w : List A) :
    f.apply (M.sum w) = N.sum (w.map f.apply) := by
  induction w with
  | nil => exact f.map_zero
  | cons a w ih =>
    exact (f.map_add _ _).trans (congrArg (N.add (f.apply a)) ih)

private theorem Projection.kills_sum {M : Addition A} {N : Addition Q}
    (f : Projection M N) (w : List A)
    (kills : ∀ a ∈ w, f.apply a = N.zero) : f.apply (M.sum w) = N.zero := by
  induction w with
  | nil => exact f.map_zero
  | cons a w ih =>
    change f.apply (M.add a (M.sum w)) = N.zero
    rw [f.map_add, kills a (.head _), ih (fun t ht => kills t (.tail a ht)), N.zero_add]

/-- A block retains its actual lifted letters and its own quotient projection. -/
structure Block (M : Addition A) (N : Addition Q) where
  letters : List A
  proj : Projection M N
  projectedAtom : Atom N (letters.map proj.apply)

/-- Each projection annihilates the letters in the other petal. -/
def Separated {M : Addition A} {N : Addition Q} (b c : Block M N) : Prop :=
  (∀ a ∈ c.letters, b.proj.apply a = N.zero) ∧
  (∀ a ∈ b.letters, c.proj.apply a = N.zero)

def word {M : Addition A} {N : Addition Q} : List (Block M N) → List A
  | [] => []
  | b :: bs => b.letters ++ word bs

-- These list proofs use only induction on occurrences.
private theorem map_sublist_plain (f : A → Q) {u w : List A} (h : u.Sublist w) :
    (u.map f).Sublist (w.map f) := by
  induction h with
  | slnil => exact .slnil
  | cons a _ ih => exact .cons (f a) ih
  | cons₂ a _ ih => exact .cons₂ (f a) ih

private theorem map_length_plain (f : A → Q) (w : List A) :
    (w.map f).length = w.length := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

private theorem append_length_plain (u w : List A) :
    (u ++ w).length = u.length + w.length := by
  induction u with
  | nil => exact (Nat.zero_add _).symm
  | cons _ _ ih => exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

/-- Any occurrence subsequence of a concatenation splits at the same boundary. -/
private theorem split_sublist (left right : List A) {u : List A}
    (pick : u.Sublist (left ++ right)) :
    ∃ front tail, u = front ++ tail ∧ front.Sublist left ∧ tail.Sublist right := by
  induction left generalizing u with
  | nil => exact ⟨[], u, rfl, .slnil, pick⟩
  | cons a left ih =>
    change u.Sublist (a :: (left ++ right)) at pick
    cases pick with
    | cons _ hs =>
      obtain ⟨front, tail, h, hf, ht⟩ := ih hs
      exact ⟨front, tail, h, .cons a hf, ht⟩
    | cons₂ _ hs =>
      obtain ⟨front, tail, h, hf, ht⟩ := ih hs
      exact ⟨a :: front, tail, congrArg (List.cons a) h, .cons₂ a hf, ht⟩

/-- Equality after projecting a subsequence preserves length, even if the
projection identifies different letters. A full-length subsequence is full. -/
theorem block_selection {M : Addition A} {N : Addition Q} (b : Block M N)
    {u : List A} (pick : u.Sublist b.letters) (hz : b.proj.apply (M.sum u) = N.zero) :
    u = [] ∨ u = b.letters := by
  have hz' := (b.proj.map_sum u).symm.trans hz
  rcases b.projectedAtom.minimal _ (map_sublist_plain _ pick) hz' with empty | full
  · exact .inl (List.map_eq_nil_iff.mp empty)
  · have eqLength := congrArg List.length full
    rw [map_length_plain, map_length_plain] at eqLength
    exact .inr (pick.eq_of_length eqLength)

/-- If a projection annihilates every petal in a list, it annihilates every
subsequence of their concatenation, with arbitrary choices in each petal. -/
private theorem kills_selected_word {M : Addition A} {N : Addition Q}
    (f : Projection M N) (bs : List (Block M N)) {u : List A}
    (pick : u.Sublist (word bs))
    (kills : ∀ b ∈ bs, ∀ a ∈ b.letters, f.apply a = N.zero) :
    f.apply (M.sum u) = N.zero := by
  induction bs generalizing u with
  | nil =>
    have hu := List.sublist_nil.mp pick
    rw [hu]
    exact f.map_zero
  | cons b bs ih =>
    obtain ⟨front, tail, rfl, hf, ht⟩ := split_sublist b.letters (word bs) pick
    have hzFront := f.kills_sum front (fun a ha => kills b (.head _) a (hf.subset ha))
    have hzTail := ih ht (fun c hc => kills c (.tail b hc))
    rw [M.sum_append, f.map_add, hzFront, hzTail, N.zero_add]

/-- Independent coordinates and projected atomicity make any selection whose
coordinates vanish a concatenation of whole blocks, in their original order. -/
theorem select_whole_blocks {M : Addition A} {N : Addition Q}
    (bs : List (Block M N)) (independent : bs.Pairwise Separated) {u : List A}
    (pick : u.Sublist (word bs))
    (zeroInEach : ∀ b ∈ bs, b.proj.apply (M.sum u) = N.zero) :
    ∃ kept : List (Block M N), kept.Sublist bs ∧ u = word kept := by
  induction bs generalizing u with
  | nil => exact ⟨[], .slnil, List.sublist_nil.mp pick⟩
  | cons b bs ih =>
    obtain ⟨sep, sepTail⟩ := List.pairwise_cons.mp independent
    obtain ⟨front, tail, rfl, hf, ht⟩ := split_sublist b.letters (word bs) pick
    have headZero := zeroInEach b (.head _)
    have ignoreTail := kills_selected_word b.proj bs ht (fun c hc => (sep c hc).1)
    rw [M.sum_append, b.proj.map_add, ignoreTail, N.add_zero] at headZero
    have tailZero (c : Block M N) (hc : c ∈ bs) : c.proj.apply (M.sum tail) = N.zero := by
      have hz := zeroInEach c (.tail b hc)
      have ignoreFront := c.proj.kills_sum front (fun a ha => (sep c hc).2 a (hf.subset ha))
      rw [M.sum_append, c.proj.map_add, ignoreFront, N.zero_add] at hz
      exact hz
    obtain ⟨kept, hkeep, htail⟩ := ih sepTail ht tailZero
    rcases block_selection b hf headZero with hfront | hfront
    · rw [hfront, htail]
      exact ⟨kept, .cons b hkeep, rfl⟩
    · rw [hfront, htail]
      exact ⟨b :: kept, .cons₂ b hkeep, rfl⟩

private theorem sum_of_whole_blocks {M : Addition A} {N : Addition Q}
    (x : A) (bs : List (Block M N)) (common : ∀ b ∈ bs, M.sum b.letters = x) :
    M.sum (word bs) = M.multiple x bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change M.sum (b.letters ++ word bs) = M.add x (M.multiple x bs.length)
    rw [M.sum_append, common b (.head _), ih (fun c hc => common c (.tail b hc))]

/-- At most p whole blocks can be kept. For positive count exact order gives
at least p, hence equality of counts and equality of the block subsequence. -/
theorem zero_selection {M : Addition A} {N : Addition Q} {x : A} {p : Nat}
    (ord : ExactOrder M x p) (bs : List (Block M N)) (count : bs.length = p)
    (independent : bs.Pairwise Separated) (common : ∀ b ∈ bs, M.sum b.letters = x)
    {u : List A} (pick : u.Sublist (word bs)) (hz : M.sum u = M.zero) :
    u = [] ∨ u = word bs := by
  have coords (b : Block M N) (_ : b ∈ bs) : b.proj.apply (M.sum u) = N.zero :=
    (congrArg b.proj.apply hz).trans b.proj.map_zero
  obtain ⟨kept, hkeep, rfl⟩ := select_whole_blocks bs independent pick coords
  have total := sum_of_whole_blocks x kept (fun c hc => common c (hkeep.subset hc))
  have hmultiple := total.symm.trans hz
  cases kept with
  | nil => exact .inl rfl
  | cons b tail =>
    have lower := ord.least _ (Nat.succ_pos tail.length) hmultiple
    rw [← count] at lower
    have same := hkeep.eq_of_length (Nat.le_antisymm hkeep.length_le lower)
    exact .inr (congrArg word same)

private theorem block_length {M : Addition A} {N : Addition Q} (b : Block M N)
    (outside : ∀ a ∈ b.letters, b.proj.apply a ≠ N.zero) : 2 ≤ b.letters.length := by
  cases h : b.letters with
  | nil =>
    have ne := b.projectedAtom.nonempty
    rw [h] at ne
    exact False.elim (ne rfl)
  | cons a tail =>
    cases tail with
    | nil =>
      have mem : a ∈ b.letters := h ▸ .head _
      have hz := b.projectedAtom.sum_zero
      rw [h] at hz
      change N.add (b.proj.apply a) N.zero = N.zero at hz
      exact False.elim (outside a mem ((N.add_zero _).symm.trans hz))
    | cons t rest => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))

private theorem length_of_word {M : Addition A} {N : Addition Q} (bs : List (Block M N))
    (long : ∀ b ∈ bs, 2 ≤ b.letters.length) : 2 * bs.length ≤ (word bs).length := by
  induction bs with
  | nil => exact Nat.le_refl 0
  | cons b bs ih =>
    change 2 * (Nat.succ bs.length) ≤ (b.letters ++ word bs).length
    rw [Nat.mul_succ, Nat.add_comm (2 * bs.length) 2, append_length_plain]
    exact Nat.add_le_add (long b (.head _)) (ih (fun c hc => long c (.tail b hc)))

/-- The petal concatenation is an ambient atom of length at least 2p. The
hypotheses specify p blocks, additive coordinate projections annihilating the
other petals, a projected atom with nonzero projected letters in each petal,
and a common lifted sum of additive order p. -/
theorem petal_atom {M : Addition A} {N : Addition Q} {x : A} {p : Nat}
    (ord : ExactOrder M x p) (bs : List (Block M N)) (count : bs.length = p)
    (independent : bs.Pairwise Separated) (common : ∀ b ∈ bs, M.sum b.letters = x)
    (outside : ∀ b ∈ bs, ∀ a ∈ b.letters, b.proj.apply a ≠ N.zero) :
    Atom M (word bs) ∧ 2 * p ≤ (word bs).length := by
  have lower := length_of_word bs (fun b hb => block_length b (outside b hb))
  rw [count] at lower
  refine ⟨⟨?_, ?_, fun _ => zero_selection ord bs count independent common⟩, lower⟩
  · have pLe : p ≤ 2 * p := by
      rw [Nat.two_mul]
      exact Nat.le_add_right _ _
    have pos := Nat.lt_of_lt_of_le ord.positive (Nat.le_trans pLe lower)
    intro empty
    rw [empty] at pos
    exact Nat.lt_irrefl 0 pos
  · rw [sum_of_whole_blocks x bs common, count]
    exact ord.closes

#print axioms block_selection
#print axioms select_whole_blocks
#print axioms zero_selection
#print axioms petal_atom

/-! A two-petal instance over F₂³. The first coordinate is the common core.
The shared hypotheses are inhabited, and the four occurrences give an atom. -/
namespace BinaryExample

def bit : Addition Bool where
  zero := false
  add := Bool.xor
  zero_add := Bool.false_xor
  add_zero := Bool.xor_false
  assoc := Bool.xor_assoc

def product (M : Addition A) (N : Addition Q) : Addition (A × Q) where
  zero := (M.zero, N.zero)
  add a b := (M.add a.1 b.1, N.add a.2 b.2)
  zero_add a := Prod.ext (M.zero_add a.1) (N.zero_add a.2)
  add_zero a := Prod.ext (M.add_zero a.1) (N.add_zero a.2)
  assoc a b c := Prod.ext (M.assoc a.1 b.1 c.1) (N.assoc a.2 b.2 c.2)

def ambient := product bit (product bit bit)

private theorem onPair {a b : X} {P : X → Prop} (ha : P a) (hb : P b) :
    ∀ c ∈ [a, b], P c := by
  intro c hc
  cases hc with
  | head => exact ha
  | tail _ hc =>
    cases hc with
    | head => exact hb
    | tail _ hc => cases hc

private theorem pairAtom : Atom bit [true, true] := by
  refine ⟨?_, rfl, ?_⟩
  · intro equal
    cases equal
  intro u pick hz
  cases u with
  | nil => exact .inl rfl
  | cons a u =>
    cases u with
    | nil =>
      have same : a = true := onPair (P := (· = true)) rfl rfl a (pick.subset (.head _))
      subst a
      cases hz
    | cons b rest =>
      exact .inr (pick.eq_of_length_le (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))))

def left : Block ambient bit where
  letters := [(false, true, false), (true, true, false)]
  proj := ⟨(fun v => v.2.1), rfl, fun _ _ => rfl⟩
  projectedAtom := pairAtom

def right : Block ambient bit where
  letters := [(false, false, true), (true, false, true)]
  proj := ⟨(fun v => v.2.2), rfl, fun _ _ => rfl⟩
  projectedAtom := pairAtom

theorem two_petals : Atom ambient (word [left, right]) ∧ 4 ≤ (word [left, right]).length := by
  let x := (true, false, false)
  have ord : ExactOrder ambient x 2 := by
    refine ⟨Nat.succ_pos 1, rfl, ?_⟩
    intro n pos hz
    cases n with
    | zero => exact False.elim (Nat.lt_irrefl 0 pos)
    | succ n =>
      cases n with
      | zero => cases hz
      | succ n => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n))
  have sep : [left, right].Pairwise Separated := by
    apply List.Pairwise.cons
    · intro c hc
      cases hc with
      | head => exact ⟨onPair rfl rfl, onPair rfl rfl⟩
      | tail _ hc => cases hc
    · exact .cons (fun _ h => nomatch h) .nil
  have common : ∀ b ∈ [left, right], ambient.sum b.letters = x := onPair rfl rfl
  have nonzero : true ≠ false := by decide
  have outside : ∀ b ∈ [left, right], ∀ a ∈ b.letters, b.proj.apply a ≠ bit.zero :=
    onPair (onPair nonzero nonzero) (onPair nonzero nonzero)
  exact petal_atom ord [left, right] rfl sep common outside

#print axioms two_petals

end BinaryExample

end Petals
