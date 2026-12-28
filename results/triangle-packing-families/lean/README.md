# Lean proof of Theorem 2

The project uses Lean 4.34.0 and Mathlib at commit `5ed2965256430c3649e86755f9576b54eca72435`. `lean-toolchain`, `lakefile.toml` and `lake-manifest.json` pin Lean and every dependency.

```sh
lake exe cache get
lake build
```

After the download the build takes about two minutes of processor time.

## Statements

`Challenge.lean` states the three parts of Theorem 2 and writes out every definition that Mathlib lacks.

| Paper | Lean |
| --- | --- |
| Theorem 2, T(2k) + 1 disks, k ≥ 734 | `Challenge.family_2k` |
| Theorem 2, T(2k + 1) + 1 disks, k ≥ 734 | `Challenge.family_2k1` |
| Theorem 2, T(3k + 1) + 2 disks, k ≥ 759 | `Challenge.family_3k1` |

`Fits n S` says that n points at mutual distances at least 1 fit in an equilateral triangle of side S. Each theorem gives a side S that fits, and says that every packing with the contacts of the 1995 pattern has a larger side.

## What the proof trusts

- Lean's three standard axioms, and `native_decide` for four computations: `table1_ok`, `table2_ok`, `odd_ok` and `cage_ok`. Lean's compiler is trusted there, and a checker outside Lean cannot replay these four. The build checks this list of axioms.
- The excess of a 1995 pattern is assumed to be at least 0. This follows from Oler's theorem.
- The 1995 patterns are given by their contacts (`Pattern`, `CagePattern`), including which of two possible places a disk takes. That these are the contacts of the 1995 packings is read from that paper and is not part of the proof.

`Controls.lean` has seven more `native_decide` tests: one layer that is accepted and six altered ones that are rejected. No theorem depends on them.

## Where the steps are

All files are in `TrianglePacking`.

| Paper | File | Lean |
| --- | --- | --- |
| Lemma 6, in the paper's scope: gain at least 0, and points on a grid. V is the paper's V, F = Vε, and the point (x, q√3) is the pair (2V(x − q), 2Vq) | `Layer.lean` | `fits_of_layer` |
| the exact check of a layer, and why it is enough | `Checker.lean`, `Sound.lean` | `check_sound` |
| Proposition 7, the 23 layers | `Data.lean`, `Build.lean`, `Main.lean` | `table1_ok`, `table2_ok` |
| Proposition 8, for p ≥ 1 | `Ripple.lean`, `Props.lean` | `Pattern.prop` |
| Proposition 9 | `Cage.lean`, `Props.lean` | `CagePattern.excess` |
| Lemma 10 | `Ripple.lean`, `Props.lean` | `z_lemma` |
| Theorem 2 | `Main.lean` | `family_2k`, `family_2k1`, `family_3k1` |

Theorem 1, the paper's main result, is not in Lean: its proof has been checked only by hand. Proposition 11 is not in Lean either; a program checks it.
