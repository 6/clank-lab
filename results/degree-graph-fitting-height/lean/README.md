# Lean statements

Run `lake build` in this directory after fetching the Mathlib cache, as described in the [result README](../README.md). The toolchain is Lean 4.34.0. The Lake manifest pins Mathlib at `5ed2965256430c3649e86755f9576b54eca72435`.

## Statements

[Challenge.lean](Challenge.lean) defines everything Mathlib lacks and states the results. Groups are finite and solvable.

| Lean | Paper |
| --- | --- |
| `degreeGraph G` | The character degree graph. Its vertices are the primes dividing the dimension of an irreducible complex representation. |
| `FittingHeightLE n G` | Fitting height at most `n`: dividing by the Fitting subgroup `n` times gives the trivial group. |
| `BoundedFittingHeight Γ` | One number bounds the Fitting height of every finite solvable group whose degree graph is isomorphic to `Γ`. |
| `two_universal_vertices` | Theorem 1.1. If the height is not at most four, two distinct vertices are joined to all others. |
| `lewis_conjecture` | Corollary 1.2, Lewis's Conjecture 5.5. |
| `Lewis.realize` | Proposition 8.1, in [Realize.lean](LewisFitting/Realize.lean). |
| `same_graph_large_height` | The version of Proposition 8.1 with isomorphic graphs. |
| `bounded_iff` | Theorem 8.2, Lewis's Theorem 5.4: the graph has bounded Fitting height if and only if it has at most one universal vertex. |

The lemmas of the paper are stated and proved in [Lemmas.lean](Lemmas.lean) and [LinePairs.lean](LinePairs.lean). Lemma 7.2 is in [Basic.lean](LewisFitting/Basic.lean).

| Lean | Paper | Hypotheses used |
| --- | --- | --- |
| `stabilizer_sylow` | Lemma 3.1 | `ito` |
| `restricted` | Lemma 3.2 | `ito`, `cdps36` |
| `outside_quotient` | Lemma 3.3 | `ito`, `cdps36` |
| `neighbors` | Lemma 4.1 | `ito`, `cdps36` |
| `neighbors_example` | The example after Lemma 4.1, a wreath product for any two distinct primes | none |
| `setting_exists` | The choice of the summand and of the primes `u` and `t` in Section 4 | none |
| `Setting.universal` | Lemma 4.2 | `ito`, `cdps36` |
| `Setting.active` | Lemma 4.3 | `ito`, `cdps36` |
| `Setting.scalar_subgroup` | Lemma 5.1 | all four |
| `Setting.abelian` | Lemma 6.1 | `ito`, `cdps36` |
| `Setting.pair` | Lemma 7.1 | `ito`, `cdps36` |
| `Lewis.collapse` | Lemma 7.2 | none |

In the theorems for Lemmas 4.1 to 7.1, `H` and `K` are groups with the conditions `hH`, that `H` is `G/F(G)`, and `hK`, that `K` is `H/F(H)`. `L` is `K ⧸ fitting K`. Where the paper lets `H` act on a module of `G`, or `K` on one of `H`, the conditions also name the projection maps. `GrpCat` is Mathlib's type of groups. Each of these theorems comes from one whose name ends in `At`, which writes the quotients out. `neighbors` comes from it through `nonneighbor`, which is about one nonneighbor.

Groups range over `Type`. Every finite group is isomorphic to one there, so this loses nothing.

## Assumptions

The theorems assume four published results as hypotheses. Each is a named argument, written out in Mathlib's own terms in [Challenge.lean](Challenge.lean), so it appears in full in the type of every theorem that uses it. They are not proved here. The only axioms are `propext`, `Classical.choice` and `Quot.sound`. The build checks this and fails if it changes.

| Hypothesis | Source | Form used |
| --- | --- | --- |
| `ito` | Itô; Isaacs, *Character Theory of Finite Groups*, Corollary 12.34 | Solvable groups only: a prime dividing no character degree has a normal abelian Sylow subgroup. |
| `cdps36` | [Casolo, Dolfi, Pacifici and Sanus](https://doi.org/10.1007/s11856-016-1387-5), Lemma 3.6 | Actions of finite solvable groups on finite abelian groups. |
| `cdps35` | The same paper, Lemma 3.5 | One prime, (a) implies (c), with the divisibility stated before it. |
| `zsigmondy` | [Zsigmondy](https://doi.org/10.1007/BF01692444) | Base greater than one and exponent greater than two, except 2 to the power 6. |

`same_graph_large_height` uses none of the four.

All four are published theorems, so they are true together. [Conditions.lean](Conditions.lean) gives an example for each showing that its conditions can be met. This is not a proof of the four.

## Files

| Files in `LewisFitting` | Content |
| --- | --- |
| `Basic`, `Restrictions`, `Characters`, `Summand` | Degrees, missing edges and the restrictions they impose (Section 3) |
| `CDPS`, `Nine`, `Primitive`, `Scalar`, `SylowPair` | Semilinear actions, the case of order nine, and the scalar subgroup (Section 5) |
| `Detection`, `Selection`, `Bottom`, `Bridge`, `Conclusion` | The universal prime and active primes (Section 4), and the assembly of the argument |
| `Orbit`, `Weights`, `Rational`, `Pairs`, `Twist` | Pairs of lines (Section 7) |
| `Modules`, `Dual`, `Evaluation`, `Gaschutz`, `Section`, `Reducible`, `Fitting` | The Fitting quotient as a module, and Gaschütz's theorem |
| `Induce`, `Little`, `Block`, `Lines`, `Omega`, `Occurrence`, `Constituent` | Induced representations, Clifford theory and lines of characters (Section 6) |
| `Ito`, `Central`, `Radical`, `Coprime`, `Gallagher`, `Divisor`, `Factor` | Invariant characters, coprime action and extension of characters |
| `Published` | The four published theorems, as the internal files carry them |
| `Theorem` | The main theorem for the internal definitions |
| `Product`, `Tower`, `Realize` | Characters of direct products, wreath products and Proposition 8.1 (Section 8) |

## Second kernel

The proofs of the theorems and lemmas above were exported with lean4export (commit `26cd00e9c7aee06dffe313226ada0edafb58a717`) and checked by nanoda, an independent implementation of Lean's kernel distributed with Lean 4.35.0. It accepted all 64,564 declarations with only the three axioms above permitted. It rejected the same file when `Quot.sound` was not permitted, and a copy in which the proof of `lewis_conjecture` was replaced by the proof of another theorem.

To repeat this after `lake build`, export the proofs with

```sh
lake env lean4export LinePairs -- Challenge.lewis_conjecture Challenge.two_universal_vertices Challenge.bounded_iff Challenge.same_graph_large_height Lewis.realize Lewis.collapse Challenge.stabilizer_sylow Challenge.restricted Challenge.outside_quotient Challenge.neighbors Challenge.neighbors_example Challenge.setting_exists Challenge.Setting.universal Challenge.Setting.active Challenge.Setting.scalar_subgroup Challenge.Setting.abelian Challenge.Setting.pair > proof.ndjson
```

and run `nanoda_bin config.json` with this configuration.

```json
{
  "export_file_path": "proof.ndjson",
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "num_threads": 2,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true
}
```

[Paper](../paper/paper.pdf)
