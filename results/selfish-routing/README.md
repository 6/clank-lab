# Selfish routing can be arbitrarily slower than coordinated routing with zero-time cycles

[![Checks](https://github.com/6/clank-lab/actions/workflows/selfish-routing.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/selfish-routing.yml)

Traffic keeps entering a network at a fixed rate. Everyone takes a quickest route given the queues. How long until the first unit of traffic arrives, compared with a coordinator who can choose routes and departure times up to the same rate? This ratio is a [price of anarchy](https://en.wikipedia.org/wiki/Price_of_anarchy). Martin Skutella conjectured in 2006 that a constant bounds it. [Correa, Cristi and Oosterwijk](https://doi.org/10.1287/moor.2021.1173) proved a bound in a special case. Using their edge equations, we show that the ratio can exceed any number when a whole loop of roads may take zero time without queues. The question remains open if every loop takes positive time.

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25719215](https://doi.org/10.5281/zenodo.25719215)

## Abstract

When traffic keeps entering a network at a constant rate, selfish routing can take arbitrarily many times as long as coordinated routing to deliver the first unit of traffic. We use the fluid-queue equilibrium equations of Correa, Cristi and Oosterwijk on each arc and allow directed cycles whose uncongested (free) travel times sum to zero. We leave open whether the ratio is bounded if every cycle must take positive time. We prescribe arrival times and use Farkas's lemma to find suitable arc capacities. Lean checks the construction, the equilibrium rates and the comparison with coordinated schedules.

An AI model from OpenAI wrote the proofs, the Lean formalization and the text. An AI model from Anthropic checked the Lean statements against the paper. An AI model from Google reviewed this paper, and some of the wording it suggested was adopted.

This work has not yet been reviewed by experts. The paper, the Lean formalization and their reviews were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

Every theorem, lemma and corollary of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. An independent AI reader compared the main results' wording with their Lean statements.

Install [elan](https://github.com/leanprover/elan) and Git. From this folder run

```sh
cd lean
lake exe cache get
lake build
```

Allow about ten minutes on two cores after the downloads. The build checks all three statements. Theorem 1 constructs the network and a continuing flow. Lemma 2 recovers equilibrium rates. Corollary 3 builds a coordinated schedule and compares the equilibrium time with the infimum over feasible schedules. [The guide to the proof](lean/README.md) links each statement to its Lean file.

## Credits

José Correa, Andrés Cristi and Tim Oosterwijk record Martin Skutella's conjecture and bound the ratio when the fixed path rates used to construct a quickest flow add up to the full source rate. Their equilibrium definition follows [Roberto Cominetti, José Correa and Omar Larré](https://doi.org/10.1287/opre.2015.1348), who assume every cycle takes positive time. [Correa](https://www.dii.uchile.cl/~jcorrea/papers/Manuscripts/2022CCOcounterexample.pdf) showed that faster departures can delay completion for a fixed volume of traffic. [Synth Laboratories](https://github.com/synth-laboratories/econ/blob/2a23798df0de6337417194e5e3be2640c8a9d197/solutions/FE200/v1/manuscript.md) gave another example.

[Ronald Koch and Martin Skutella](https://doi.org/10.1007/s00224-010-9299-y) compared volumes by a deadline. [Martin Macko, Kate Larson and Ľuboš Steskal](https://doi.org/10.1007/s00224-013-9462-3) compared individual travel times after removing roads. The coordinated schedule uses [Ford and Fulkerson's method](https://doi.org/10.1287/opre.6.3.419) of repeating flows over time. We count each traversal of a road against its capacity. We use Lean and Mathlib throughout.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamSelfishRouting2026,
  author = {Graham, Peter},
  title = {{Selfish routing can be arbitrarily slower than coordinated routing with zero-time cycles}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/selfish-routing-v2/results/selfish-routing}},
  doi          = {10.5281/zenodo.25719215}
}
```
