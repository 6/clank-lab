# Arithmetic of the divided period

Run lake build in this directory. The project uses Lean’s standard library. Challenge.lean states the three arithmetic conclusions and checks the allowed axioms. The trace relation and the unit hypothesis enter as assumptions. The mathematical derivation of both is in the paper.

For an independent kernel replay, use [lean4export at the pinned revision](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680) and [nanoda at the pinned revision](https://github.com/ammkrn/nanoda_lib/tree/68d5ca9db226849b41a6fff59d796ff19d0a8840). Put both executables on the search path. After the Lake build, run the following here.

```
lake env lean4export DividedPeriod -- CubicPeriod.divided_transfer CubicPeriod.raw_period CubicPeriod.calibration > period.ndjson
nanoda_bin nanoda.json
```

The transfer and raw-period identities use propext and Quot.sound. The calibration is axiom-free. The nanoda configuration rejects additional axioms.
