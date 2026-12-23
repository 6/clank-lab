# Notes on the Lean files

Run `lake exe cache get` and then `lake build` in this directory. The manifest fixes the version of Mathlib.

- [Paper.lean](EPattern/Paper.lean) states every numbered result of the paper in the paper's form. Its `main` is Theorem 1, `corollary` is Corollary 2, and `border`, `errors`, `cover`, `separate`, `align`, `switch`, `select` and `copy` are the statements 3 and 5 to 11. The three parts of Proposition 12 are `similar_shape`, `similar_map` and `similar_undecidable`.
- [Challenge.lean](Challenge.lean) states the first two parts of Corollary 2 with the definitions written out, the reduction and its computability. It also checks the axioms used and tests the definitions on small inputs.
- [Defs.lean](EPattern/Defs.lean) defines patterns, languages and two-counter machines.
- [Build.lean](EPattern/Build.lean) contains the tests, the rows and the patterns `P` and `Q`.
- [Kinds.lean](EPattern/Kinds.lean), [Detect.lean](EPattern/Detect.lean) and [Honest.lean](EPattern/Honest.lean) prove Lemma 5. `detect` is part (a) and `honest` is part (b).
- [Core.lean](EPattern/Core.lean), [Active.lean](EPattern/Active.lean), [Selector.lean](EPattern/Selector.lean) and [Runs.lean](EPattern/Runs.lean) contain lemmas on words. `align` in the last file aligns the separators.
- [Cover.lean](EPattern/Cover.lean) and [Separate.lean](EPattern/Separate.lean) treat a single list of rows, and [Equivalence.lean](EPattern/Equivalence.lean) combines them in `cover`, `separate` and `language_eq_iff`.
- [Effective.lean](EPattern/Effective.lean) proves that `P` and `Q` are primitive recursive.
- [Main.lean](EPattern/Main.lean) proves the first two parts of Corollary 2.

## The cited theorem

No file declares an axiom. The proofs use at most Lean's standard three, `propext`, `Classical.choice` and `Quot.sound`.

Corollary 2 and Proposition 12(c) have one hypothesis, `halting`. It states [Theorem 6 of Dudenhefner](https://doi.org/10.4230/LIPIcs.FSCD.2022.16), due to Minsky, and is not proved here. A machine is a list of instructions. The entry `(c, none)` stands for `inc c` and `(c, some q)` for `dec c q` in Definition 2 of that paper, with `false` for the first counter. The initial configuration is arbitrary, as in Problem 5 there. A machine halts when Mathlib's `StateTransition.eval` of its step function is defined. The other numbered results do not have this hypothesis.

## A second kernel

Build [lean4export](https://github.com/leanprover/lean4export) at `12581a6b680d8478175596338eb2d53383a323e3` with this Lean toolchain and [nanoda](https://github.com/ammkrn/nanoda_lib) at `68d5ca9db226849b41a6fff59d796ff19d0a8840` with Rust 1.90. Set `EXPORT` and `CHECK` to the two programs. After `lake build` run

```sh
lake env "$EXPORT" Challenge -- Challenge.binary Challenge.uniform Challenge.reduction Challenge.effective EPattern.Paper.main EPattern.Paper.corollary EPattern.Paper.border EPattern.Paper.errors EPattern.Paper.cover EPattern.Paper.separate EPattern.Paper.align EPattern.Paper.switch EPattern.Paper.select EPattern.Paper.copy EPattern.Paper.similar_shape EPattern.Paper.similar_map EPattern.Paper.similar_undecidable > proof.ndjson
"$CHECK" kernel.json < proof.ndjson
```

The file [kernel.json](kernel.json) permits only the three axioms above.
