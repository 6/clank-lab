# Checking the reduction

Run `lake build` here with Elan. The project uses Lean 4.34.0 and its
standard library. It has no external Lake dependencies.

[Challenge.lean](Challenge.lean) restates the classification with lists
over `Fin 3` and functions from the natural numbers. It checks the
statement by definitional equality with `Harju.main_of_inputs`, tests
the exception and square predicates and guards the axiom list.

[Harju.lean](Harju.lean) defines `Inputs` with three fields. The
[finite checks](../checks/README.md) supply the evidence for those
fields outside Lean. No parsing, search or evaluation of the files in
`data` takes place in the proof.

The dependencies are `propext`, `Classical.choice`, `Quot.sound` and
two published results taken as axioms.

- `Harju.thue` asserts the existence of a square-free right-infinite
  ternary word. See [Harju, Example 1](https://arxiv.org/abs/1911.09973v3).
- `Harju.bean` uses [Bean, Ehrenfeucht and McNulty, Theorem 1](https://doi.org/10.2140/pjm.1979.85.261)
  on the ternary or seven-letter source alphabet. The predicate `Test`
  combines preservation on square-free words of length at most three
  with the absence of one letter image as a factor of another. This
  implies nonempty images here because each alphabet has two distinct
  letters. The empty source word maps to the empty word.

The paper states both inputs and explains the correspondence.
