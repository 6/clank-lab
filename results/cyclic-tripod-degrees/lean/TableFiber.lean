import CrossedChains

namespace CyclicTripod

structure Block where
  nw : Int
  ne : Int
  sw : Int
  se : Int

namespace Block

def ofDiagonal (x t : Int) : Block := ⟨t, x - t, x - t, t⟩

def HasMargins (block : Block) (x : Int) : Prop :=
  (0 ≤ block.nw ∧ 0 ≤ block.ne ∧ 0 ≤ block.sw ∧ 0 ≤ block.se) ∧
  block.nw + block.ne = x ∧ block.sw + block.se = x ∧
  block.nw + block.sw = x ∧ block.ne + block.se = x

/-- Nonnegative four-cell blocks with the prescribed row and column margins
are determined by their northwest cell, which lies in the multiplicity box. -/
theorem margins_iff (block : Block) (x : Int) :
    block.HasMargins x ↔ (0 ≤ block.nw ∧ block.nw ≤ x) ∧ block = ofDiagonal x block.nw := by
  cases block with
  | mk nw ne sw se =>
    simp only [HasMargins, ofDiagonal, Block.mk.injEq]
    constructor
    · rintro ⟨⟨nwNonneg, neNonneg, _, _⟩, firstRow, secondRow, firstColumn, _⟩
      exact ⟨⟨nwNonneg, by omega⟩, True.intro, by omega, by omega, by omega⟩
    · rintro ⟨⟨lo, hi⟩, _, hne, hsw, hse⟩
      subst ne
      subst sw
      subst se
      exact ⟨⟨lo, by omega, by omega, lo⟩, by omega, by omega, by omega, by omega⟩

def middleCount (block : Block) : Int := block.ne + block.sw

end Block

def chainWeight (r j : Nat) : Int := (2 : Int) ^ (r - 1 - j)

def resetWeight (r : Nat) : Int := (2 : Int) ^ r - 1

/-- The input support consists of one four-cell block for each tagged unit
label in two chains of length `r`, and a four-cell reset block. -/
structure Table (r : Nat) where
  positive : Fin r → Block
  negative : Fin r → Block
  reset : Block

namespace Table

/-- The extension to natural-number indices is read only at indices below `r`. -/
def cellAt {r : Nat} (chain : Fin r → Block) (j : Nat) : Block :=
  if h : j < r then chain ⟨j, h⟩ else ⟨0, 0, 0, 0⟩

def ofDiagonals (r : Nat) (a b : Nat → Int) (c : Int) : Table r :=
  ⟨fun j => Block.ofDiagonal (chainWeight r j) (a j),
    fun j => Block.ofDiagonal (chainWeight r j) (b j),
    Block.ofDiagonal (resetWeight r) c⟩

def allOffDiagonal (r : Nat) : Table r := ofDiagonals r (fun _ => 0) (fun _ => 0) 0

def allDiagonal (r : Nat) : Table r := ofDiagonals r (chainWeight r) (chainWeight r) (resetWeight r)

def HasFirstSecondMargins {r : Nat} (table : Table r) : Prop :=
  (∀ j : Fin r, (table.positive j).HasMargins (chainWeight r j) ∧
    (table.negative j).HasMargins (chainWeight r j)) ∧ table.reset.HasMargins (resetWeight r)

/-- For a non-root unit label, the two middle cells of its own block and the
southeast cell of its predecessor contribute to its third-column count. -/
def HasInteriorThirdMargins {r : Nat} (chain : Fin r → Block) : Prop :=
  ∀ j, j + 1 < r → (cellAt chain (j + 1)).middleCount + (cellAt chain j).se =
    2 * chainWeight r (j + 1)

/-- The predecessors for the positive and negative roots are the last cells
of the opposite chains. The reset southeast and northwest cells contribute
to the positive and negative roots, respectively. -/
def HasUnitThirdMargins {r : Nat} (table : Table r) : Prop :=
  HasInteriorThirdMargins table.positive ∧ HasInteriorThirdMargins table.negative ∧
  (cellAt table.positive 0).middleCount + (cellAt table.negative (r - 1)).se + table.reset.se =
    2 * chainWeight r 0 ∧
  (cellAt table.negative 0).middleCount + (cellAt table.positive (r - 1)).se + table.reset.nw =
    2 * chainWeight r 0

private def sumPrefix (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => f 0 + sumPrefix (fun j => f (j + 1)) n

/-- The northwest cell of every unit block and the two middle cells of the
reset block contribute to the zero label. -/
def zeroThirdCount {r : Nat} (table : Table r) : Int :=
  sumPrefix (fun j => (cellAt table.positive j).nw + (cellAt table.negative j).nw) r +
    table.reset.ne + table.reset.sw

def HasThirdMargins {r : Nat} (table : Table r) : Prop :=
  table.HasUnitThirdMargins ∧ table.zeroThirdCount = 2 * resetWeight r

private theorem cellAt_diagonal {r j : Nat} (h : j < r) (a : Nat → Int) :
    cellAt (fun i : Fin r => Block.ofDiagonal (chainWeight r i) (a i)) j =
      Block.ofDiagonal (chainWeight r j) (a j) := by
  simp [cellAt, h]

private theorem ofDiagonals_congr {r : Nat} {a b a' b' : Nat → Int} {c c' : Int}
    (ha : ∀ j, j < r → a j = a' j) (hb : ∀ j, j < r → b j = b' j) (hc : c = c') :
    ofDiagonals r a b c = ofDiagonals r a' b' c' := by
  have hp : (fun j : Fin r => Block.ofDiagonal (chainWeight r j) (a j)) =
      (fun j : Fin r => Block.ofDiagonal (chainWeight r j) (a' j)) := by
    funext j
    rw [ha j j.isLt]
  have hn : (fun j : Fin r => Block.ofDiagonal (chainWeight r j) (b j)) =
      (fun j : Fin r => Block.ofDiagonal (chainWeight r j) (b' j)) := by
    funext j
    rw [hb j j.isLt]
  unfold ofDiagonals
  rw [hp, hn, hc]

private theorem eq_ofDiagonals_of_margins {r : Nat} (table : Table r)
    (margins : table.HasFirstSecondMargins) :
    table = ofDiagonals r (fun j => (cellAt table.positive j).nw)
      (fun j => (cellAt table.negative j).nw) table.reset.nw := by
  cases table with
  | mk pos neg reset =>
    simp only [ofDiagonals, Table.mk.injEq]
    refine ⟨funext ?_, funext ?_, ((Block.margins_iff _ _).mp margins.2).2⟩
    · intro j
      simpa only [cellAt, dite_eq_left j.isLt] using ((Block.margins_iff _ _).mp (margins.1 j).1).2
    · intro j
      simpa only [cellAt, dite_eq_left j.isLt] using ((Block.margins_iff _ _).mp (margins.1 j).2).2

private theorem firstSecond_ofDiagonals_iff (r : Nat) (a b : Nat → Int) (c : Int) :
    (ofDiagonals r a b c).HasFirstSecondMargins ↔ InMultiplicityBox r a b c := by
  constructor
  · rintro ⟨chain, reset⟩
    refine ⟨fun j hj => ⟨?_, ?_⟩, ((Block.margins_iff _ _).mp reset).1⟩
    · exact ((Block.margins_iff _ _).mp (chain ⟨j, hj⟩).1).1
    · exact ((Block.margins_iff _ _).mp (chain ⟨j, hj⟩).2).1
  · rintro ⟨chain, reset⟩
    refine ⟨fun j => ⟨?_, ?_⟩, (Block.margins_iff _ _).mpr ⟨reset, rfl⟩⟩
    · exact (Block.margins_iff _ _).mpr ⟨(chain j j.isLt).1, rfl⟩
    · exact (Block.margins_iff _ _).mpr ⟨(chain j j.isLt).2, rfl⟩

private theorem interior_ofDiagonals_iff (r : Nat) (a : Nat → Int) :
    HasInteriorThirdMargins (fun i : Fin r => Block.ofDiagonal (chainWeight r i) (a i)) ↔
      (∀ j, j + 1 < r → a j = 2 * a (j + 1)) := by
  unfold HasInteriorThirdMargins
  constructor
  · intro third j hj
    have margin := third j hj
    rw [cellAt_diagonal hj, cellAt_diagonal (j := j) (by omega)] at margin
    simp only [Block.middleCount, Block.ofDiagonal] at margin
    omega
  · intro step j hj
    rw [cellAt_diagonal hj, cellAt_diagonal (j := j) (by omega)]
    simp only [Block.middleCount, Block.ofDiagonal]
    have recurrence := step j hj
    omega

/-- Substituting the four cells of each block into the actual unit third-column
counts turns those margin equalities into the two recurrences and crossed resets. -/
theorem unitMargins_ofDiagonals_iff {r : Nat} (hr : 1 ≤ r) (a b : Nat → Int) (c : Int) :
    (ofDiagonals r a b c).HasUnitThirdMargins ↔ CrossedBalances r a b c := by
  have root : 0 < r := by omega
  have last : r - 1 < r := by omega
  simp only [HasUnitThirdMargins, ofDiagonals]
  simp only [interior_ofDiagonals_iff, cellAt_diagonal root, cellAt_diagonal last]
  simp only [Block.middleCount, Block.ofDiagonal, CrossedBalances]
  constructor
  · rintro ⟨positive, negative, firstRoot, secondRoot⟩
    exact ⟨positive, negative, by omega, by omega⟩
  · rintro ⟨positive, negative, firstRoot, secondRoot⟩
    exact ⟨positive, negative, by omega, by omega⟩

private theorem sumPrefix_congr (r : Nat) {f g : Nat → Int} (h : ∀ j, j < r → f j = g j) :
    sumPrefix f r = sumPrefix g r := by
  induction r generalizing f g with
  | zero => rfl
  | succ r ih =>
    simp only [sumPrefix]
    rw [h 0 (by omega), ih (fun j hj => h (j + 1) (by omega))]

private theorem sumPrefix_zero (r : Nat) : sumPrefix (fun _ => 0) r = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [sumPrefix, ih, Int.zero_add]

private theorem sumPrefix_double (r : Nat) (f : Nat → Int) :
    sumPrefix (fun j => f j + f j) r = 2 * sumPrefix f r := by
  induction r generalizing f with
  | zero => rfl
  | succ r ih =>
    simp only [sumPrefix, ih]
    omega

private theorem sum_chainWeights (r : Nat) : sumPrefix (chainWeight r) r = resetWeight r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have first : chainWeight (r + 1) 0 = (2 : Int) ^ r := by simp [chainWeight]
    have tail : (fun j => chainWeight (r + 1) (j + 1)) = chainWeight r := by
      funext j
      unfold chainWeight
      rw [show r + 1 - 1 - (j + 1) = r - 1 - j by omega]
    rw [sumPrefix, first, tail, ih]
    unfold resetWeight
    rw [Int.pow_succ]
    omega

private theorem off_zeroThirdMargin (r : Nat) :
    (allOffDiagonal r).zeroThirdCount = 2 * resetWeight r := by
  have h (j : Nat) (hj : j < r) :
      (cellAt (allOffDiagonal r).positive j).nw + (cellAt (allOffDiagonal r).negative j).nw = 0 := by
    simp [allOffDiagonal, ofDiagonals, cellAt, hj, Block.ofDiagonal]
  unfold zeroThirdCount
  rw [sumPrefix_congr r h, sumPrefix_zero]
  change (0 : Int) + (resetWeight r - 0) + (resetWeight r - 0) = _
  omega

private theorem diagonal_zeroThirdMargin (r : Nat) :
    (allDiagonal r).zeroThirdCount = 2 * resetWeight r := by
  have h (j : Nat) (hj : j < r) :
      (cellAt (allDiagonal r).positive j).nw + (cellAt (allDiagonal r).negative j).nw =
        chainWeight r j + chainWeight r j := by
    simp [allDiagonal, ofDiagonals, cellAt, hj, Block.ofDiagonal]
  unfold zeroThirdCount
  rw [sumPrefix_congr r h, sumPrefix_double, sum_chainWeights]
  change 2 * resetWeight r + (resetWeight r - resetWeight r) + (resetWeight r - resetWeight r) = _
  omega

/-- The fiber for the stated tagged block support and all three sets of
column margins consists of the two displayed complete tables. -/
theorem tableFiber_iff {r : Nat} (hr : 1 ≤ r) (table : Table r) :
    table.HasFirstSecondMargins ∧ table.HasThirdMargins ↔
      table = allOffDiagonal r ∨ table = allDiagonal r := by
  have reduced (a b : Nat → Int) (c : Int) :
      (ofDiagonals r a b c).HasFirstSecondMargins ∧ (ofDiagonals r a b c).HasUnitThirdMargins ↔
        IsEndpoint r a b c := by
    rw [firstSecond_ofDiagonals_iff, unitMargins_ofDiagonals_iff hr, and_comm]
    exact boxedCrossedBalances_iff hr a b c
  constructor
  · rintro ⟨firstSecond, unitThird, _⟩
    let a := fun j => (cellAt table.positive j).nw
    let b := fun j => (cellAt table.negative j).nw
    let c := table.reset.nw
    have shaped : table = ofDiagonals r a b c := eq_ofDiagonals_of_margins table firstSecond
    have endpoint : IsEndpoint r a b c := by
      apply (reduced a b c).mp
      rw [← shaped]
      exact ⟨firstSecond, unitThird⟩
    rcases endpoint with ⟨zero, reset⟩ | ⟨full, reset⟩
    · exact Or.inl (shaped.trans (ofDiagonals_congr (fun j hj => (zero j hj).1)
        (fun j hj => (zero j hj).2) reset))
    · exact Or.inr (shaped.trans (ofDiagonals_congr (fun j hj => (full j hj).1)
        (fun j hj => (full j hj).2) reset))
  · rintro (rfl | rfl)
    · have margins := (reduced (fun _ => 0) (fun _ => 0) 0).mpr
        (Or.inl ⟨fun _ _ => ⟨rfl, rfl⟩, rfl⟩)
      exact ⟨margins.1, margins.2, off_zeroThirdMargin r⟩
    · have margins := (reduced (chainWeight r) (chainWeight r) (resetWeight r)).mpr
        (Or.inr ⟨fun _ _ => ⟨rfl, rfl⟩, rfl⟩)
      exact ⟨margins.1, margins.2, diagonal_zeroThirdMargin r⟩

/-- The two tables have different northwest entries in the last positive-chain block. -/
theorem endpoints_ne {r : Nat} (hr : 1 ≤ r) : allOffDiagonal r ≠ allDiagonal r := by
  have last : r - 1 < r := by omega
  intro same
  have lastEntry := congrArg (fun table : Table r => (table.positive ⟨r - 1, last⟩).nw) same
  change (0 : Int) = chainWeight r (r - 1) at lastEntry
  unfold chainWeight at lastEntry
  rw [Nat.sub_self, Int.pow_zero] at lastEntry
  omega

end Table

#print axioms Block.margins_iff
#print axioms Table.unitMargins_ofDiagonals_iff
#print axioms Table.tableFiber_iff
#print axioms Table.endpoints_ne

end CyclicTripod
