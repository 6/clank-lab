# Lean proof

With [elan](https://github.com/leanprover/elan) installed, run from this directory:

```sh
lake exe cache get
lake build
```

The build takes a few minutes after the Mathlib download. It fails if a main result uses any axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

[Challenge.lean](Challenge.lean) states the main results with Mathlib's definitions, tests the definitions on small examples and lists the axioms used. A multiplication table on $n$ elements is a group structure on `Fin n`. [Lemmas.lean](Lemmas.lean) states the numbered lemmas and theorems of the paper.

| In the paper | In Lean |
| --- | --- |
| Theorem A | `Challenge.structure_theorem` |
| Corollary B | `Challenge.closed_set` |
| Theorem C | `Challenge.six_groups` |
| Lemmas 1 and 2 | `Lemmas.one`, `Lemmas.two` |
| Theorem 3 | `DQ.three_functions` in `DQ/Three.lean` |
| Lemma 4 | `Lemmas.eq_step` |
| Theorems 5 and 6 | `Lemmas.five`, `Lemmas.six` |
| Lemma 7 | `Lemmas.crossing` |

`Challenge.main` says that no chain joins any of the six groups to the cyclic group of order 64, so the conjecture is false. In `Challenge.Chain`, neighbors may also be isomorphic. This only makes a chain easier to find, so the result covers the published statement. `Challenge.six_distinct` says that the six groups are pairwise non-isomorphic.

The six groups are given by their tables. That they are SmallGroup(64, 32) to SmallGroup(64, 37) in the library of small groups is not part of the Lean proof, and no result above needs it. [The script in `checks`](../checks/README.md) confirms it with GAP.

| Files in `DQ` | Content |
| --- | --- |
| `Ineq`, `Case3`, `Avg`, `Step`, `Three` | sign functions on a 2-group with a central involution, and the theorem on three functions |
| `Strict`, `StepLt` | the strict form of one step |
| `Nu`, `Cross`, `Window`, `Five` | equality: the sign function is a half-circle window on a cyclic or dihedral quotient |
| `Cover` | from a pair of tables to a sign function |
| `Shape`, `Twist` | the two constructions and the structure theorem |
| `Index`, `Data`, `Check`, `Check0`, `Check1`, `Check2`, `Check4`, `Finite` | the finite check: the constructions with $m$ = 1, 2 and 4 on the six groups lead to no other group |
| `Final`, `Sanity` | the conjecture, its failure, and an example at order 4 |

## The finite check

`DQ.closed` says that a cyclic or dihedral construction on one of the six groups gives one of the six. It is a proof about all such constructions. It uses the theorems `grp_ok`, `main1`, `main2` and `main4`, which are finite computations that the Lean kernel runs (`decide +kernel`).

`Data` holds the six tables and a list of isomorphisms. The list isn't trusted. For every admissible choice of the quotient map and of $h$, the computation looks in the list for a bijection from one of the six groups to the new group and checks that it respects multiplication by the two generators. `DQ.hom_of_gen` then shows that it respects all products. The check proves that every case is covered. It doesn't count the different tables, and unused or repeated entries in the list would do no harm.

To see it fail, change one entry of the first table and build that part again:

```sh
sed -i 's/^  | 0 => 0x64d508/  | 0 => 0x64d509/' DQ/Data.lean
lake build DQ.Check0
```

Lean reports an error in `DQ/Check0.lean`, because the changed table isn't a group. Undo the change with the same command and the two numbers exchanged.

## A second kernel

We exported the results in the first table above, together with `Challenge.main` and `Challenge.six_distinct`, and checked them in [nanoda](https://github.com/robsimmons/nanoda_lib), a kernel written in Rust. We used [lean4export](https://github.com/leanprover/lean4export) v4.34.0 (`076e8e57707e813375e8f9da8bf989799ace9680`) and nanoda at `68d5ca9db226849b41a6fff59d796ff19d0a8840`. With both programs built and on the path, run after `lake build`:

```sh
lake env lean4export Challenge Lemmas -- \
  Challenge.structure_theorem Challenge.closed_set Challenge.six_groups Challenge.main Challenge.six_distinct \
  Lemmas.one Lemmas.two DQ.three_functions Lemmas.eq_step Lemmas.five Lemmas.six Lemmas.crossing > proof.ndjson
cat > nanoda.json <<'END'
{"export_file_path": "proof.ndjson", "use_stdin": false, "num_threads": 1,
 "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "unpermitted_axiom_hard_error": true,
 "nat_extension": true, "string_extension": true, "pp_declars": ["Challenge.main"], "pp_to_stdout": true,
 "print_success_message": true}
END
nanoda_bin nanoda.json
```

## Where Lean takes a different route

- `DQ.step_lt`, behind Lemma 4, treats correlations below 1. `Lemmas.eq_step` adds the other case.
- Step 1 of Section 4: `Cover` goes up the central series one step at a time, with the bound 3/10 instead of 0.39 and 11/100 instead of 0.106. It averages over two opposite choices of signs instead of independent ones.
- `Twist` treats the powers of $a$ once, for the cyclic and the dihedral case together (`DQ.core`).
