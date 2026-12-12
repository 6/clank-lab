# Lean proof

The formal theorem is `SZ.recovery` in [CyclicResultants/Recovery.lean](CyclicResultants/Recovery.lean). [Challenge.lean](Challenge.lean) states the conclusion independently using Mathlib polynomials and the polynomial resultant. Here `0 < g`, the field is in Lean's `Type` universe and is algebraically closed of characteristic zero, and a monic reciprocal polynomial of degree `2 * g` lies in the open set when the polynomial `D` in its `g` free coefficients is nonzero. The recovery conclusion compares it with any monic reciprocal polynomial of that degree.

Install [elan](https://github.com/leanprover/elan), then run these commands from this directory.

```sh
lake exe cache get
lake build
```

The toolchain is Lean 4.34.0, and [lake-manifest.json](lake-manifest.json) pins Mathlib and its dependencies. The default build checks `Challenge` through the Lean kernel. The three guarded axiom reports require classical choice, propositional extensionality and quotient soundness. The [independent kernel check](../checks/README.md) replays the exported proof using Nanoda.
