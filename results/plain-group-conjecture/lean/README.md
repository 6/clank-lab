# Lean proof

Run `lake exe cache get` and `lake build` here. The Lean version, the Mathlib
revision and its dependencies are pinned in `lean-toolchain`, `lakefile.toml`
and `lake-manifest.json`.

[Challenge.lean](Challenge.lean) imports only Mathlib and contains the
definitions and the main statements.

- `Answer` says that the twelve rules strictly shorten, are confluent and
  present the free product of the amalgam of `ZMod 4` and `Equiv.Perm (Fin 3)`
  over `ZMod 2` with an infinite cyclic group, and that this group is not plain.
  Its first clause says that `ZMod 2` embeds in both factors.
- `Conjecture` is the equivalence conjectured by Madlener and Otto, for all groups
  and all finite alphabets. An inverse of a letter may be a longer word.
- `WeightConjecture` is the version for weight-reducing systems over any finite
  alphabet.

[Amalgam.lean](Amalgam.lean) states and proves the result on Carvalho's group, the
amalgam alone. Its alphabet has the generators `r`, `s`, `t` and a separate inverse
letter `R`, `S`, `T` for each, so it is closed under inverses, as in Conjecture 3.7
recorded by Diekert, Duncan and Miasnikov.

- `Amalgam.answer` says that thirteen rules lower the weight, where `r`, `R` and `s`
  have weight one, `S` and `t` two and `T` three, that they are confluent, that they
  present the amalgam with `R`, `S`, `T` inverse to `r`, `s`, `t`, and that the amalgam
  is not plain.
- `Amalgam.not_weightImpliesPlain` says that a finite confluent weight-reducing
  presentation on such an alphabet need not make a group plain, so (3) does not
  imply (1) there. The implication from (2) to (1), for alphabets closed under
  inverses, is not treated.

[Main.lean](Main.lean) proves `Counterexample.answer`,
`Counterexample.not_conjecture` and `Counterexample.not_weightConjecture`. It also states
and proves `Counterexample.no_inverse_letter`: in the monoid that the twelve rules present,
no letter is an inverse of `x` or of `y`, on either side. There the letters `r`, `s`, `R`,
`x`, `y` are numbered from `0` to `4`, and `numbered_eq` says that the rules are the same.
The build fails if any of these six theorems uses an axiom other than `propext`,
`Classical.choice` and `Quot.sound`.

- [Rewriting.lean](Rewriting.lean) proves confluence. The theorem `checked` tests
  every ordered pair of rules at every offset, `localJoin` extends this to all
  words, and `confluent` follows by induction on length.
- [FreeProduct.lean](FreeProduct.lean) proves the lemma on involutions in free
  products (`same_factor`) and its consequence for a plain group
  (`finite_order`).
- [Main.lean](Main.lean) constructs the isomorphism `equiv` with the free
  product and proves `not_plain`.
- [Weighted.lean](Weighted.lean) proves confluence for rules that lower a weight, by
  the method of `Rewriting.lean`. [Amalgam.lean](Amalgam.lean) uses it.
