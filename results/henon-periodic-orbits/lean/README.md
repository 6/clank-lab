# The Lean proof

A Lake project for Lean 4 (`leanprover/lean4:v4.34.0`, pinned in `lean-toolchain`) with Mathlib
at commit `5ed2965256430c3649e86755f9576b54eca72435` (pinned in `lake-manifest.json`). With
[elan](https://github.com/leanprover/elan) installed, from this folder:

```sh
lake exe cache get
lake build
```

`lake build` builds the library `Henon` and the file `Challenge.lean`. With Mathlib's cache it
takes about three minutes of processor time, 7.5 GB of memory and 8 GB of disk. The proofs use no
`sorry`, no `native_decide` and no added axiom.

## What is proved in Lean and what is not

Lean proves the deduction of Theorem 1 of the paper from its Propositions 9 and 10, with Lemmas 3,
4, 6 and 8. The formal statement is `Henon.classical_of_parts`:

- `Claim (7 / 5) (3 / 10) 70`, its conclusion, is Theorem 1 of the paper: for every `1 ≤ p ≤ 70`
  and every `z` with `H^p z = z`, the matrix of the derivative of `H^p` at `z` has real
  eigenvalues `l₁`, `l₂` with `|l₁| > 1 > |l₂|`.
- Its hypothesis `cert` is Proposition 9: the leaves of the certificate, with the constants
  `m = 8`, `g = 3/2`, `σ = 10⁻⁷` on the square `[-3/2, 3/2]²`, have the properties of
  Definition 7.
- Its hypothesis `parts` is Proposition 10, in the form in which the computation was run: at each
  period the search was run on finitely many sets of leaves that together hold every C leaf, and
  every zero it found has `|tr| > 1 + (-b)^p`.

Lean does not check the computations. That the certificate file satisfies `cert` and that the
searches establish `parts` rests on the two programs in [`../checks/`](../checks/README.md) and on
the paper's appendices. `Henon.inputs_can_hold_block` shows that the hypotheses are not
contradictory, on a small example with all three kinds of leaf; it says nothing of the certificate
file.

## What `Challenge.lean` checks

`Challenge.lean` restates the theorems of the paper that are proved in Lean, with their full
types, and shows how each definition they use unfolds: the map `H`, its Jacobian matrix, the
product `DHpow` of Jacobian matrices and that it is the derivative of `H^p` in Mathlib's sense
(`HasFDerivAt`), `IsSaddle` through `Matrix.charpoly`, the block condition, a certificate and the
result of a search. Its `#guard_msgs` checks make the build fail unless each theorem depends on
exactly the axioms `propext`, `Classical.choice` and `Quot.sound`.

| The paper | Lean | File |
| --- | --- | --- |
| Theorem 1, from Propositions 9 and 10 | `classical_of_parts` | `Henon/Statements.lean` |
| The same for any parameters, constants and number of periods | `main_of_parts`, `main_of_inputs` | `Henon/Parts.lean`, `Henon/Transfer.lean` |
| Lemma 3, the bound on bounded orbits | `orbit_bound` | `Henon/Saddle.lean` |
| Lemma 4, the saddle criterion | `saddle_iff` | `Henon/Saddle.lean` |
| Lemma 6, the block lemma | `block_lemma` | `Henon/Block.lean` |
| Lemma 8, the chain lemma, and its rate (Theorem 2, given Proposition 9) | `chain_lemma`, `chain_rate` | `Henon/Chain.lean` |
| Section 4, the search divided into parts | `searched_of_parts`, `partIdx_union` | `Henon/Parts.lean` |
| `DHpow` is the derivative of `H^p` | `DHpow_hasFDerivAt` | `Henon/Checks.lean` |
| The hypotheses can hold together | `inputs_can_hold`, `inputs_can_hold_block` | `Henon/Checks.lean`, `Henon/Example.lean` |

`Henon/Defs.lean` holds the definitions and `Henon/Statements.lean` the eighteen theorems, each
with a one-line proof that names the same statement proved in one of the other files.

## How the statements match the paper

- An orbit is a two-sided sequence `x : ℤ → ℝ` with `x (n+1) = 1 - a x(n)² + b x(n-1)`; the point
  `z_n` is `pt x n = (x (n-1), x n)`, and `Pi a b x i k` is the paper's `Π(i, i + k)`.
- Vectors of the plane are functions `Fin 2 → ℝ` with the Euclidean length `nrm`, written out,
  because the norm that Mathlib puts on `Fin 2 → ℝ` is the maximum norm.
- The cone `K_n` is `Cone σ (uref a b m x n)`, the nonzero vectors `v` with
  `|u × v| ≤ σ |u| |v|`. For `0 ≤ σ < 1` this is the set of vectors whose line makes an angle at
  most `arcsin σ` with the line of `u`, as in the paper.
- In `Block`, the bound `N ≥ ‖P‖` is stated as `|P w| ≤ N |w|` for all `w`.
- In `Certificate`, `E`, `C` and `B ℓ` are the unions of the leaves with each label. The condition
  `ρ ≥ R` is stated as `a ρ² - (1 + b) ρ - 1 ≥ 0`, and the tiling as: every point of the square
  lies in `E`, in `C` or in some `B ℓ` with `ℓ ≥ 1`.
- The rate `|λ₁| ≥ g^(p/ℓ_max)` of Lemma 8 is stated without a real exponent, as
  `g^p ≤ |l₁|^ℓmax`.
- `Claim` speaks of the map `H(x, y) = (1 - a x² + y, b x)` and of `DHpow`, the product of its
  Jacobian matrices; the lemmas speak of sequences and of `Pi`. `Henon/Transfer.lean` passes from
  one to the other.
- Three hypotheses are kept in the statements though the Lean proofs do not use them: `1 ≤ m` in
  the chain lemma and the endpoints, `b < 1` in the block lemma, and `1 ≤ K` in
  `partIdx_disjoint`.

## More checks

```sh
lake env lean Axioms.lean     # prints axioms.out: the axioms of the eighteen theorems
lake env lean One.lean        # prints nothing
```

`One.lean` applies the endpoint to the two examples of `inputs_can_hold` and
`inputs_can_hold_block` and obtains, with nothing left to assume, that both fixed points of the
map are saddles.

## An independent kernel

The proofs were also checked with a kernel written apart from Lean's:

- [`lean4export`](https://github.com/leanprover/lean4export), commit
  `076e8e57707e813375e8f9da8bf989799ace9680` (its `lean-toolchain` is `leanprover/lean4:v4.34.0`;
  export format 3.1.0), built with `lake build lean4export`;
- [`nanoda_lib`](https://github.com/robsimmons/nanoda_lib), commit
  `68d5ca9db226849b41a6fff59d796ff19d0a8840` (0.4.6-beta), built with Rust 1.90.0,
  `cargo build --release --locked`.

```sh
lake env LEAN4EXPORT Henon -- $(sed -n 's/^#print axioms //p' Axioms.lean) > proofs.ndjson
NANODA_BIN kernel.json
```

Here `LEAN4EXPORT` and `NANODA_BIN` are the paths of the two programs, and `kernel.json` names
`proofs.ndjson` as `export_file_path` and `propext`, `Classical.choice` and `Quot.sound` as
`permitted_axioms`, with `unpermitted_axiom_hard_error`, `nat_extension` and `string_extension`
set to `true`. The export holds the eighteen theorems with every declaration they depend on (about
170 MB). nanoda checks each declaration, 30,396 in all, with no error, and refuses any axiom but
the three.

nanoda also prints the statements it checked. Its printer puts neighboring binders of different
types under one type in places (it prints `m` among the reals in `main_of_inputs`); the statement
checked is the one in the export, which is Lean's.
