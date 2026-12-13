# Distance certificate and kernel replay

After `lake build` in [lean](../lean/), run this command from that directory.

```sh
sh ../checks/check.sh
```

[certify.py](certify.py) regenerates the eight tables of shortest distances
on the 23 vertex classes by Floyd–Warshall. The script compares those
tables with [LabelsData.lean](../lean/LabelsData.lean). It then makes a
temporary copy of the table in which the first distance from class 0 to
class 1 is raised from two to three. Both the Python and Lean checks must
reject the change.

For a separate kernel replay, build
[lean4export](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680)
at the linked revision with `ELAN_TOOLCHAIN=leanprover/lean4:v4.34.0 lake build`,
and [Tenet JVM](https://github.com/keithadler/tenet-jvm/tree/53cf8a427d79c6d25de4dd223e2835ef6ea60f9a)
at the linked revision with `make` and JDK 21 or newer. From the result’s
`lean` directory, with the resulting executables on your path, run:

```sh
lake env lean4export Result -- KST.cover KST.exact_minima KST.counterexample \
  KST.graph_connected KST.graph_ne KST.graph_order KST.arcCount_eq > proof.ndjson
JAVA_OPTS="-Xmx2500m -XX:+UseSerialGC" tenet-jvm proof.ndjson
```

The final line should read `all declarations verified`.
