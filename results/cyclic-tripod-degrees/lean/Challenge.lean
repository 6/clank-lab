import TableFiber

/-! The table statement in Section 3. A table has two chains of four-cell
blocks indexed by Fin r and one further block. The first two margins are
row and column sums within each block. The third margins count cells with
the same symbol in the two matrices of Section 2. -/

open CyclicTripod

example {r : Nat} (hr : 1 ≤ r) (table : Table r) :
    table.HasFirstSecondMargins ∧ table.HasThirdMargins ↔
      table = Table.allOffDiagonal r ∨ table = Table.allDiagonal r :=
  Table.tableFiber_iff hr table

example {r : Nat} (hr : 1 ≤ r) : Table.allOffDiagonal r ≠ Table.allDiagonal r :=
  Table.endpoints_ne hr

-- The first example in the paper has chain weights 4, 2, 1 and reset weight 7.
example : (chainWeight 3 0, chainWeight 3 1, chainWeight 3 2, resetWeight 3) =
    (4, 2, 1, 7) := by decide

example : (Table.allOffDiagonal 3).HasFirstSecondMargins ∧
    (Table.allOffDiagonal 3).HasThirdMargins :=
  (Table.tableFiber_iff (by decide) _).mpr (Or.inl rfl)

example : (Table.allDiagonal 3).HasFirstSecondMargins ∧
    (Table.allDiagonal 3).HasThirdMargins :=
  (Table.tableFiber_iff (by decide) _).mpr (Or.inr rfl)

/-- info: 'CyclicTripod.Table.tableFiber_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CyclicTripod.Table.tableFiber_iff

/-- info: 'CyclicTripod.Table.endpoints_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CyclicTripod.Table.endpoints_ne
