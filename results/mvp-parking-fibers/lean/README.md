# Lean proof

With elan installed, run `lake build` in this directory. The pinned Lean version is 4.34.0. The package uses Lean's bundled libraries and has no external Lake dependencies.

[Challenge.lean](Challenge.lean) states Conjecture 6.1 with the split and double-swap outcomes defined by their car labels at each spot. Its theorems check the uniform strict comparison, the disproof and the three size-10 fiber counts. [MvpLargestFibre.lean](MvpLargestFibre.lean) defines the forward count, proves the last-car recurrence and derives the Motzkin formulas. The [finite checker](../checks/README.md) verifies the global maxima in the paper's table.

An independent replay of the exported proof used [lean4export](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680) and [tenet-jvm](https://github.com/keithadler/tenet-jvm/tree/53cf8a427d79c6d25de4dd223e2835ef6ea60f9a). With both pinned executables on the search path and Java 25 installed, run the following after the Lake build.

```sh
lake env lean4export Challenge -- \
  Challenge.split_beaten \
  Challenge.conjecture61_false \
  Challenge.counts_at_ten > proof.ndjson
JAVA_OPTS="-Xmx4g -XX:+UseParallelGC" tenet-jvm proof.ndjson
```

The three standard axioms are `propext`, `Classical.choice` and `Quot.sound`.
