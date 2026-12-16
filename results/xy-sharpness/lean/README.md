# Formal statements

Run `lake exe cache get` and `lake build` here. The lock file pins Mathlib.
Challenge restates the two main implications and checks the axiom reports.
Top (`Rotor.main_of_inputs`) is an unused earlier reduction on which the paper's
theorem does not depend. Five sums over walks. Visit derives
the drop and mark bounds. Tail proves convergence and both tail estimates
for the iterated five-angle integral. Certified gives the combined
comparison conditional on LocalInputs. Read that structure alongside the
paper for exactly which hypotheses remain.

For a separate kernel check build lean4export at
`12581a6b680d8478175596338eb2d53383a323e3` with this Lean toolchain
and [nanoda](https://github.com/ammkrn/nanoda_lib/tree/68d5ca9db226849b41a6fff59d796ff19d0a8840)
at `68d5ca9db226849b41a6fff59d796ff19d0a8840` with Rust 1.90.
Set EXPORT and CHECK to the paths of the lean4export and nanoda_bin binaries.
After the Lake build run

```sh
lake env "$EXPORT" Certified -- Rotor.Five.certified_comparison > proof.ndjson
"$CHECK" config.json < proof.ndjson
```

Repeat for Tail and Rotor.Five.gaussian_tails, Visit and
Rotor.Five.comparison_of_visits, Five and Rotor.Five.main_of_inputs,
and Top and Rotor.main_of_inputs. The configuration allows only
propext, Classical.choice and Quot.sound.
