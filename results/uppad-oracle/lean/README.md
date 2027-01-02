# Lean formalization

The Lake project pins Lean 4.34.0 and Mathlib at revision
`5ed2965256430c3649e86755f9576b54eca72435`. From this directory run

```sh
lake exe cache get
lake build
```

The build treats warnings as errors. The proof uses only `propext`,
`Classical.choice` and `Quot.sound`. The following command prints the
type and axiom dependencies of the main conclusion.

```sh
printf 'import SourceText\n#check BlackBox.universal\n#print axioms BlackBox.universal\n' | lake env lean --stdin
```

## Where to start

* [SourceText](SourceText.lean) defines acceptance on a binary input and
  proves `BlackBox.universal`. The oracle precedes all choices of program,
  advice, tapes and polynomial bounds. The negated condition `UniformAt`
  requires a common law at each sufficiently large scale and a success
  guarantee on each of its hard inputs. The law can vary across scales.
* [Boundary](Boundary.lean) checks that different indices have distinct
  source texts and that every nonself pointer on the hard inputs has a
  matching inverse. It also combines the two conclusions for one oracle
  on the actual inputs in `BlackBox.fixed_all` and the finite estimate
  and its limit in `Challenge.ratio_all`.
* [Fixed](Fixed.lean) gives the quantitative statement `BlackBox.fixed`
  and bounds the interpreter clock. [Ordinary](Ordinary.lean) defines the
  tapes, instructions and interpreter. [Capacity](Capacity.lean) gives
  ordinary execution, bounds tape growth and eliminates a separate gate
  limit. [FormatBB](FormatBB.lean) encodes and parses binary requests.
* [Result](Result.lean) proves `BlackBox.boolean` for each binary transition
  rule and a finite truncation inequality. [Obstruction](Obstruction.lean)
  treats a related interface receiving source records. [Tape](Tape.lean)
  handles the joint success event and frames the strings.
  [Bridge](Bridge.lean), [Binary](Binary.lean) and [Gates](Gates.lean)
  simulate the run, including both target pointer circuits.
* [Records](Records.lean), [SyntaxBB](SyntaxBB.lean) and
  [BitsOracle](BitsOracle.lean) give the source syntax, length, semantics
  and the Boolean language. [Replay](Replay.lean) and [Direct](Direct.lean)
  handle adaptive calls and the one-table bound. [Machine](Machine.lean)
  compiles clocked programs to those trees.
* [Tail](Tail.lean) restricts a test to the event of many successes.
  [Freeze](Freeze.lean) and [Universal](Universal.lean) choose all scales
  simultaneously. [SeparationBB](SeparationBB.lean) proves the library
  bound and its converse. [Poly](Poly.lean) applies it to polynomial costs.

## Row bounds from version 1

[Separation](Separation.lean) defines a row as a predecessor and successor.
At index `b` the graph has 2^(b+1) vertices, with `none` as start. A sample
in `Ω n` is a pair of permutations, and `mass` counts samples. The proofs
cover the one-call bound, guessing strategy and stage argument.
[Ambiguity](Ambiguity.lean) counts solutions and generalizes the diagonal
argument. [Advice](Advice.lean) proves the shared advice estimate.
[Pack](Pack.lean) puts whole collections into oracle blocks.
[Challenge](Challenge.lean) restates these claims with axiom checks.
[Recurring](Recurring.lean) adds both recurring-entry corollaries, a finite
estimate for the ratio and its limit with rational tolerances.

Appendix K maps the paper's statements to declarations. The statements use
the displayed machine definitions. The discussion of other conventions
and prior results is in words.

## Independent kernel check

For version 2 we used
[lean4export](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680)
and [Nanoda](https://github.com/robsimmons/nanoda_lib/tree/68d5ca9db226849b41a6fff59d796ff19d0a8840)
to recheck 98 named declarations and their dependencies, 11,162 in all.
Lean and Nanoda each rejected seven deliberately substituted proofs.
The commands above replay the proof in Lean.
