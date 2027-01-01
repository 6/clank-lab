# Lean development

Run `lake build` in this directory. The toolchain is Lean 4.35.0, selected by `lean-toolchain`. There are no other dependencies.

Start with [Challenge.lean](Challenge.lean). It writes out the game from scratch, states the two theorems, derives them from the development and fails to build if the axioms differ from `propext`, `Classical.choice` and `Quot.sound`. The proof uses no compiled evaluation: the table is checked by the kernel.

## Statements and correspondence

- `Challenge.infinite_board : ∃ σ, Holds σ` is Theorem 1(i). If Player 2 follows `σ`, then against every sequence of legal moves of Player 1 his replies are legal and Player 1 does not complete the target, as long as Player 2 has not completed it first.
- `Challenge.finite_board (N n : Nat) (h : Wins (· < n) N none none) : n ≤ 4*N` is Theorem 1(ii). `N` counts Player 1's own moves. A full board without a copy of the target is not a win for her.
- Connecting step 1, that the game is a draw, also needs that Player 2 has no winning strategy. This is the standard strategy-stealing argument and is not formalized.
- The target is an edge `xy` with four common neighbors, all six vertices different. This is $K_6\setminus K_4$.

## Layout

- `SR/Game.lean`: the definitions used in the proof. `Challenge.lean` proves that they agree with its own.
- `SR/Endgame.lean`: counting edges of a copy, and the endless threats (`D_step`).
- `SR/LemmaT.lean`: the position in which Player 2 owns an edge with two common neighbors (`T0_step`, `T1_step`, `T2_step`).
- `SR/Bits.lean`, `SR/Check.lean`: the test applied to each listed position, on graphs stored as numbers. `SR/Sound.lean` and `SR/Step.lean` prove that the test implies what is needed on the board.
- `SR/Data0.lean` to `SR/Data3.lean`, `SR/Table.lean`: the 8,055 listed positions with Player 2's replies. `SR/Run0.lean` to `SR/Run7.lean` apply the test to all of them.
- `SR/Main.lean`, `SR/Final.lean`: the two theorems.
- `SR/Sanity.lean`: a position that Player 1 wins at once, and five altered entries that the test rejects.
