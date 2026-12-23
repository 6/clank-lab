# Lean proof

The project uses Lean 4.34.0 and Mathlib at commit
`5ed2965256430c3649e86755f9576b54eca72435`. `lean-toolchain`, `lakefile.toml`
and `lake-manifest.json` pin Lean and every dependency.

```sh
lake exe cache get
lake build
```

## Statements

| Paper | Lean | File |
|---|---|---|
| Theorem 1(a) | `idempotent_monoid_degree_three` | `Challenge.lean` |
| Theorem 1(b) | `idempotent_monoid_not_degree_two` | `Challenge.lean` |
| Lemma 2 | `IdempotentMonoid.minimal_congruence_binary` | `Binary.lean` |
| Lemma 3 | `IdempotentMonoid.exists_layered` | `Layers.lean` |
| Lemma 4 | `IdempotentMonoid.ColoredDigraph.exists_twoColor` | `TwoColors.lean` |
| Lemma 5 | `IdempotentMonoid.ColoredDigraph.exists_graph` | `Gadget.lean` |
| Proof of Theorem 1(b): a graph with at least two vertices and maximum degree at most 2 has an endomorphism that is not idempotent | `IdempotentMonoid.exists_not_idempotent` | `DegreeTwo.lean` |
| The only homomorphism from $H$ to $Q$ is the inclusion | `IdempotentMonoid.gadget_rigid` | `Gadget.lean` |
| The degrees of the vertices of $H$ | `IdempotentMonoid.gadget_degree` | `Gadget.lean` |

Theorem 1 uses only Mathlib's definitions. `G →g G` is the type of graph
homomorphisms from `G` to `G`, whose product is composition, and `≃*` is an
isomorphism of monoids.

The lemmas on digraphs use the definitions in `Digraph.lean`. A
`ColoredDigraph V K` has one relation `arc c` on `V` for each color `c` in `K`.
`D.End` is the monoid of maps `V → V` that preserve every relation. `D.Out v`
and `D.In v` are the arcs out of and into `v`, over all colors, so a loop
counts in both, and arcs of different colors count separately. "At most two" is stated as: among any three, two are equal.

In Lemma 2 the congruence `θ` is a `Setoid X`, `⊥` is equality, and `inv`,
`ne` and `min` say that `θ` is a congruence, nontrivial and minimal.

For Theorem 1(b) the paper shifts along a component, which is a path or a cycle.
Lean shifts along a maximal trail instead.

## The finite case check

`gadget_search` in `Gadget.lean` checks that the inclusion is the only
homomorphism from the 14-vertex graph $H$ to the 15-vertex graph $Q$. It goes
through the possible images of the vertices one after another and is evaluated
by the Lean kernel (`decide +kernel`). No compiled code is trusted.

The same fact has a short proof by hand, which Lean does not check. The graph $Q$
has no triangle, and its 5-cycles, listed by their vertices in order, are

- $A$: 0, 1, 2, 3, 4
- $B$: 0, 1, 6, 5, 4
- $C$: 1, 2, 8, 7, 6
- $D$: 7, 8, 9, 10, 11
- $E$: 9, 10, 11, 12, 13
- $X$: 9, 10, $q$, 12, 13

Let $h$ be a homomorphism from $H$ to $Q$. As $Q$ has no triangle, $h$ maps each
5-cycle of $H$ bijectively to a 5-cycle of $Q$. The three edges at 1 lead to 0, 2
and 6, and any two of them lie together in exactly one of $A$, $B$ and $C$. So
$h(0)$, $h(2)$ and $h(6)$ are distinct neighbors of $h(1)$, and any two of them
lie with $h(1)$ on a 5-cycle, as a path centered at $h(1)$. Only the vertex 1 has
three such neighbors: among any three edges at another vertex, some two lie in no
common 5-cycle. So $h(1)=1$, and $h$ permutes $A$, $B$ and $C$. The cycles $A$ and
$B$ share the path 1, 0, 4, while $C$ shares only one edge with each of them. So
$h$ maps $C$ to itself and fixes 0 and 4. Hence $h$ on these three cycles is
either the identity or the exchange of 2 with 6, 3 with 5 and 7 with 8. In both
cases $h$ maps $D$ to a 5-cycle through the edge from 7 to 8, which is $C$ or $D$.
Also $h(13)$ is a neighbor of 0, so it is 1, 4 or 13.

- Identity, $D$ to $C$. Then 9, 10, 11 go to 2, 1, 6, so $E$ goes to $C$ and 13
  goes to 8, which is not a neighbor of 0.
- Identity, $D$ to $D$. Then $h$ fixes 9, 10 and 11, so $E$ goes to $D$ or $E$.
  In the first case 13 goes to 8, which is not a neighbor of 0. In the second case
  $h$ is the inclusion.
- Exchange, $D$ to $C$. Then 9, 10, 11 go to 6, 1, 2, so $E$ goes to $C$ and 13
  goes to 7, which is not a neighbor of 0.
- Exchange, $D$ to $D$. Then 9, 10, 11 go to 11, 10, 9, so $E$ goes to $D$ or
  $E$ and 13 goes to 7 or 12, which are not neighbors of 0.

## Axioms

The build checks that both parts of Theorem 1, all the lemmas and
`exists_not_idempotent` use no axioms beyond `propext`,
`Classical.choice` and `Quot.sound`. No cited theorem is assumed.
