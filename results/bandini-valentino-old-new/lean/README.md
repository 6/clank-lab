# Lean proof

The project pins Lean 4.34.0 and Mathlib revision `5ed2965256430c3649e86755f9576b54eca72435`. Install [elan](https://lean-lang.org/install/) and run these commands from this directory.

```bash
lake exe cache get
sh check.sh
```

[Statements.lean](BandiniValentinoGeneralPrime/Statements.lean) defines the cochain space, Hecke operator and five claims. [Checks.lean](Checks.lean) checks these endpoints and prints their axiom dependencies.

| Theorem | Statement |
| --- | --- |
| `claimHeckePreserves` | The Hecke operator preserves finitely supported equivariant antisymmetric cochains. |
| `claimContraction` | The doubled height-weighted degree increases by at most $d k-(q-1)$. |
| `claimEigenvalueBound` | The same bound holds for twice the infinity degree of a Hecke eigenvalue in the Bandini–Valentino normalization. |
| `claimDeVriesEigenvalueBound` | In the de Vries normalization the bound is $d(k-2)-(q-1)$. |
| `claimNoExceptionalSquare` | On this cochain space, $T_P^2c=P^k c$ implies $c=0$ for every monic irreducible $P$. |

[The check script](check.sh) verifies the statement file and checks that the endpoints depend only on `propext`, `Classical.choice` and `Quot.sound`. The [paper](../paper/paper.pdf) gives the passage from cusp forms to cochains, including the cited residue theorem and prime-level trace criterion.
