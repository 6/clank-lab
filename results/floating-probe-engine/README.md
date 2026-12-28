# Floating-probe engines never beat elastic thermoelectric engines at fixed power, answering a question of Whitney

[![Checks](https://github.com/6/clank-lab/actions/workflows/floating-probe-engine.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/floating-probe-engine.yml)

A [thermoelectric generator](https://en.wikipedia.org/wiki/Thermoelectric_generator) converts heat into electricity. An elastic filter lets electrons through without changing their energy. In 2015 [Robert Whitney](https://doi.org/10.1103/PhysRevB.91.115425) asked whether letting them exchange energy in a floating reservoir could save heat at a given output. He obtained bounds at low and maximum power. We consider noninteracting electrons in the Landauer–Büttiker model of scattering, with equal transmission in both directions between each pair of terminals. One floating reservoir acts as a thermal probe where electrons come to equilibrium. All heat leaks are passive, including any direct leak from hot to cold. The probe draws zero net charge and zero total heat, counting the leaks. Give each end of the elastic filter the larger of the generator's two external channel counts. This may enlarge the smaller end. For every positive power the generator delivers, a filter of that size can match the output at the original voltage with no more heat from the hot bath.

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25686586](https://doi.org/10.5281/zenodo.25686586)

## Abstract

We study thermoelectric generators with reciprocal Landauer–Büttiker scattering of noninteracting electrons and one floating probe that brings electrons to thermal equilibrium. All heat leaks are passive, including the direct hot–cold leak. The probe draws zero net charge and zero total heat, counting the leaks. With the larger external channel count available at each end, an elastic filter can match any attainable positive output power at the original bias using no more heat from the hot bath. We use both balances to fit the current into the channels left by direct transmission. Lean checks the theorem from the definitions.

This work has not yet been reviewed by experts. The proof, Lean formalization, checks and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

With Git, [elan](https://github.com/leanprover/elan) and an internet connection, run the following from this folder. Allow time for the toolchain and Mathlib downloads. The build took about 20 seconds with dependencies cached on an ARM64 machine.

```sh
cd lean
lake exe cache get
lake build
```

Lean proves Theorem 1 from the current formulas and channel inequalities. The paper explains how counting holes as missing electrons and omitting reflection give those formulas and inequalities, how the filter fits the elastic model and why the best elastic efficiency bounds the generator's efficiency. These interpretations are outside the formal proof.

Every theorem of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. An independent AI reader compared the main result's wording with its Lean statement.

## Credits

[Whitney](https://doi.org/10.1103/PhysRevB.91.115425) found the optimal energy window for an elastic generator at fixed power. His model of relaxation specifies both balances at the floating reservoir and the size of the elastic device used for comparison. [Sachiraj Mishra and Colin Benjamin](https://doi.org/10.1103/PhysRevB.110.235430) studied efficiency at maximum power in quantum Hall and quantum spin Hall devices with a voltage and temperature probe.

We use the equal particle and energy currents on the two sides of the probe to construct an elastic filter. The proof fits the extra current into the channels left by the direct path. We formalized the construction in Lean using Mathlib's integration theory.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamFloatingProbeEngine2026,
  author = {Graham, Peter},
  title = {{Floating-probe engines never beat elastic thermoelectric engines at fixed power, answering a question of Whitney}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/floating-probe-engine-v2/results/floating-probe-engine}},
  doi          = {10.5281/zenodo.25686586}
}
```
