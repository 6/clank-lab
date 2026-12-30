# Lean proofs for the kissing number bounds

Use Lean 4.34.0 through elan and the pinned Mathlib revision in `lakefile.toml`.
Run these commands in this directory:

```sh
lake exe cache get *.lean
lake build
```

[Challenge.lean](Challenge.lean) checks the axiom dependencies of
all ten paper steps (`ProductWitness.*`, `KissingSDP.signed_concentration`,
`KissingSDP.pair_density_existence`, `KissingSDP.slot_restriction`, and `KissingSDP.main_theorem`) together
with the core intermediate theorems. No custom axioms and no `sorry`s are used;
the only axioms are `propext`, `Classical.choice`, and `Quot.sound`.

| Module | Contents |
| --- | --- |
| [Product.lean](Product.lean) | Six appendix lemmas (`lem:support` through `lem:anchored`) in namespace `ProductWitness`. |
| [Tail.lean](Tail.lean) | General signed concentration proof (`signed_concentration_general`), including concrete Perron envelopes `salmonVFinite` / `salmonVLimit` and vertical rate/maximum `salmonq` / `salmonm`, a proved Jensen-formula subharmonicity and Perron domination theorem (`laplace_normLogMod_le_salmonVFinite`), a Mathlib proof of Plancherel on `L¹ ∩ L²(ℝ)`, tilted `L²` identities, and Laplace transform bounds. |
| [Density.lean](Density.lean) | General pair-density existence and spectral norm proof (`pair_density_existence_general`), via Banach–Alaoglu weak-star compactness, Radon–Nikodym normalization, Hilbert–Schmidt bounds, and spherical harmonic spectral norm control (`SphericalHarmonicsSetup`, deriving `∫ P_j dν = 0`, Funk–Hecke, and `‖T - J‖ ≤ ρ` from Salmon eq. (2.1) and Parseval). |
| [KernelTools.lean](KernelTools.lean) | Continuous PSD kernel uniform approximation by finite sums of continuous rank-one kernels (globally and on compact subsets), Carathéodory finite atomic measure compression on compact spaces, concrete spherical pair density `sphericalDensity` and normalized Gegenbauer polynomials `gegenbauerPoly` / `gegenbauerEval` (proving nonnegativity, measurability, boundedness, probability normalization, `P_0 = 1`, and polynomial span), proof that polynomials suffice for the spherical Delsarte infimum `D_n(s)`, and the concrete paper theorems `KissingSDP.signed_concentration` (`lem:tail`) and `KissingSDP.pair_density_existence` (`lem:density`, for `0 < s < 1`). |
| [KPoint.lean](KPoint.lean) | Concrete definitions of the Bekker–de Oliveira Filho (`Δ_k`) and de Laat et al. primal (3) and dual (4) `k`-point SDPs with test kernels (`BOKernel`, `DLKernel`) on independent anchors and all slots, restriction to compatible slots (`slot_restriction`), the resulting comparisons of both primal suprema and the dual infimum, anchored positivity for continuous PSD kernels on `I_1(Q)`, combinatorial union-sum disintegration (`bo_product_anchored_eq`), primal lower bounds, weak duality, `Δ_k ≤ dL_primal`, and the Delsarte polynomial upper bound. |
| [ThreePoint.lean](ThreePoint.lean) | Concrete definitions of the Bachoc–Vallentin polynomial blocks `bvY` and `bvS`, degree-`d` primal (§4) and dual (Theorem 4.2) three-point SDPs and their finite-degree infima, weak duality, product-measure feasibility uniformly in `d` via Gram factorization and Carathéodory compression, and the Delsarte polynomial upper bound. |
| [MainTheorem.lean](MainTheorem.lean) | Assembly of all modules into `F_S_pos_of_salmon` (`F_S(s) > 0`) and Theorem 1 (`thm:main`: `KissingSDP.main_theorem`), giving the uniform exponential lower bound up to `k ≤ exp(c n)` and all finite degrees `d`, and the exact exponential rate `F_S(s)` for all five relaxation families. |

External inputs from Salmon (`arXiv:2610.21263v1`), Bachoc–Vallentin
(`arXiv:math/0608426v4`), and classical spherical harmonic / potential theory
enter as explicit hypotheses. See the measure and Gegenbauer setup definitions and
`BVBlocksGram` in [MainTheorem.lean](MainTheorem.lean), the harmonic setup in [Density.lean](Density.lean) and
`main_theorem`. The latter assumes continuity and the rate limit, along
with `SalmonLemma3_9` and `SalmonTheorem4_8` from [Tail.lean](Tail.lean).
