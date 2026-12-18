# Lean 4 formalization for Stump's conjecture ($G_4$ and Reynolds reductions)

Self-contained Lake project pinned to Lean `v4.34.0` (`lean-toolchain`) and Mathlib `5ed2965256430c3649e86755f9576b54eca72435` (`lake-manifest.json`).

## Headline theorems

All four headline theorems are collected in `Challenge.lean` and checked with `#guard_msgs in #print axioms` to depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero `native_decide`:

- `Stump.reynolds_m1` (`Reynolds.lean`, Lemma 2(a)): bigraded $W$-module isomorphism $`M^{(1)}(W) = e_\varepsilon(R/\mathcal{I}) \cong D / B_+ D`$ for every finite matrix group $`W \subset \mathrm{GL}_\ell(\mathbb{C})`$.
- `Stump.reynolds_m2` (`Reynolds.lean`, Lemma 2(b)): bigraded $W$-module isomorphism $`M^{(2)}(W) = e_\varepsilon((\mathcal{A}/\mathcal{A}\mathcal{I}) \otimes \varepsilon) \cong (D^2 / B_+ D^2) \otimes \varepsilon`$ for every finite matrix group $`W \subset \mathrm{GL}_\ell(\mathbb{C})`$ with $\det(g)^2 = 1$.
- `Stump.prop_g4` (`G4Exact.lean`, Proposition 3): exact bidegree multiplicities $`\dim M^{(1)}(G_4)_{a,b} = \mathbf{1}_{(a,b) \in \mathcal{W}}`$ for all $(a,b) \in \mathbb{N}^2$, including the pure-invariant degree-9 cutoff (`Bidegree.lean`) and kernel-checked mod-1009 orbit-sum-product upper bounds (`G4Char.lean`, `G4Exact.lean`).
- `Stump.thm_main_g4` (`MainG4.lean`, Theorem 1(a)): for the explicit irreducible well-generated rank-two group $G_4 := \langle g_1, g_2 \rangle \subset \mathrm{GL}_2(\mathbb{C})$ (Lean `S`, `T` in `G4Defs.lean`) of order 24, basic degrees 4 and 6, $h = 6$, $N = 8$ reflections, $`N^* = 4`$ reflecting hyperplanes, and $\mathrm{Cat}^{(1)}(G_4) = 5$, proves exact dimension $6 \ne 5$, exact bigraded Hilbert series $t^4 + q^2 t^2 + q^2 t^4 + q^3 t + q^5 t + q^8$, both shifted $q$-specializations (and both swapped-shift readings), and non-palindromy.

## Building and kernel replay

From this directory (`lean/`):

```sh
lake exe cache get
lake build
```

To replay every module through Lean's built-in kernel checker (`leanchecker` ships with Lean 4.34.0; allow at least 16 GiB RAM, or 32 GiB with default concurrency):

```sh
LEAN_NUM_THREADS=2 lake env leanchecker -v \
  G4Defs Reduction Action GroupProof Reflection Projector FiniteDR Sep \
  Bound DegreesAction Degrees Disproof Reynolds Bidegree G4Char G4Exact MainG4 Challenge
```

## Outside Lean

Six steps are proved in writing (not checked in Lean): the Shephard–Todd classification identification of $G_4$ (Appendix B, Proposition 5) and all $H_3$ at $m = 2$ results (Theorem 1(b)–(c), Proposition 4(a)–(b), Corollary 1), with the finite $H_3$ computations checked by the exact-arithmetic Python scripts under `../checks/`.
