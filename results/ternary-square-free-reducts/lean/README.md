# Lean proof

From this directory, with Git, Python 3 and Lean installed through Elan, run
`lake env python3 fetch-cache.py` and `lake build`. Lean is pinned by `lean-toolchain`
and the libraries by `lake-manifest.json`. The build uses a 32 MiB Lean
thread stack. Allow several minutes to verify the certificate after
fetching and building the dependencies.

[Challenge.lean](Challenge.lean) states the theorem with an explicit
definition of square deletion and counts terminal words in the reflexive
transitive closure. It verifies the empty-word case and requires exactly
the axioms `propext`, `Classical.choice` and `Quot.sound` for the headline
theorem and its formal counterparts.

[Certificate.lean](Certificate.lean) checks the three finite properties
of the blocks by kernel computation. [Transfer.lean](Transfer.lean)
shows what follows from injectivity, lifting and projection.
[Projection.lean](Projection.lean) supplies those three inputs and
instantiates the theorem proved for four letters by Grytczuk and
Stankiewicz using Google DeepMind’s [formalization](https://github.com/google-deepmind/formal-papers-2020/tree/8a6ed7899a687e472cc8043fa3d0335e0d0c6752/arxiv/2011.12822).
