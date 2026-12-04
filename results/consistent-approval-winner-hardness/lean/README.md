# Formal statements and kernel replay

With elan installed, run these commands in this directory. The manifest pins Mathlib and its dependencies for Lean 4.19.0.

```sh
lake exe cache get
lake build
```

[TwoParty.lean](TwoParty.lean) builds the named voter blocks. Given a winner under the two axioms, `TwoParty.decide_on_ballots` proves that an exact cover exists precisely when the committee selects exactly one incident candidate for every element. It takes the triple sizes, containment and element coverage as hypotheses. The committee type enforces the seat count. `TwoParty.dhondt_exact_seats` proves the arithmetic equivalence for the two cross-party comparisons. [Challenge.lean](Challenge.lean) checks the signatures and enforces the axiom list for each result.

The formal statements do not refer to Turing machines, polynomial time or NP. The paper supplies Karp’s named input, the complexity reduction and the interpretation of the apportionment definitions. The only kernel axioms used are `propext`, `Classical.choice` and `Quot.sound`.

For independent kernel checking, build [lean4export](https://github.com/leanprover/lean4export/tree/bae5a4a9c1cddec1fd97a82907cb5be9da884b2d) and [nanoda](https://github.com/ammkrn/nanoda_lib/tree/68d5ca9db226849b41a6fff59d796ff19d0a8840) at the linked revisions. Put the executables on the search path. From this directory, after the Lake build, run the following.

```sh
lake env lean4export TwoParty -- TwoParty.decide_on_ballots TwoParty.dhondt_exact_seats > committee.ndjson
nanoda_bin nanoda.json
```

The independently replayed export contained 3,216 declarations. Its SHA-256 was `f6d0f36d97c5b3b340ee8b286077f99027895b6e7514693ec00daf38f156afb3`. The [configuration](nanoda.json) makes an unlisted axiom a hard error.
