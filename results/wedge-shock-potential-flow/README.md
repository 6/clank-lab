# The critical wedge angle for regular shock reflection in potential flow

[![Checks](https://github.com/6/clank-lab/actions/workflows/wedge-shock-potential-flow.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/wedge-shock-potential-flow.yml)

When a [shock wave](https://en.wikipedia.org/wiki/Shock_wave) hits a wedge, it bounces off, and the pattern grows steadily in time. If the wedge is steep enough, the incoming and the reflected shock meet on its surface; this is called regular reflection. John von Neumann conjectured in the 1940s that it occurs for every wedge angle larger than the detachment angle, the smallest angle at which it is possible near the meeting point. Gui-Qiang G. Chen and Mikhail Feldman proved this in 2018 for [potential flow](https://en.wikipedia.org/wiki/Potential_flow), a standard model of a gas, when the gas behind the incoming shock moves no faster than sound. When it moves faster, their theorem stops at a critical angle, where the reflected shock may touch the tip of the wedge, and they left open whether that ever happens. We find the critical angle: it is the larger of the detachment angle and the largest angle by which a steady shock can turn the gas behind the incoming shock. In this model a gas is described by its [adiabatic exponent](https://en.wikipedia.org/wiki/Heat_capacity_ratio), usually taken as 7/5 for air. For every exponent of at least 7/5 the critical angle is the detachment angle. For exponent 5/4 and every sufficiently strong shock it is larger, and at the critical angle the shock does touch the tip.

Written proof, with a Lean proof from cited theorems; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25614715](https://doi.org/10.5281/zenodo.25614715)

## Abstract

When a plane shock meets a symmetric wedge head on, von Neumann's detachment conjecture predicts a regular reflection at every wedge angle above the detachment angle. For self-similar potential flow, Chen and Feldman proved this when the flow behind the incident shock is subsonic or sonic; when it is supersonic, their construction stops at a critical angle, where the reflected shock may reach the vertex of the wedge, and they left open whether this ever happens above detachment. We show that the critical angle is the larger of the detachment angle and the steady detachment angle, the largest angle by which a steady shock can turn the flow behind the incident shock. Above the detachment angle and up to the steady detachment angle, no solution of their class has a reflected shock that stays off the vertex. It follows that for adiabatic exponents of at least $7/5$ regular reflection persists down to detachment for every incident shock, while for exponent $5/4$ and every sufficiently strong shock the reflected shock does reach the vertex at an angle above detachment. The proof uses a maximum principle against the uniform state behind a steady shock, and a blow-up at the vertex. The results are proved in Lean from published theorems, the nonexistence without any.

This work has not yet been reviewed by experts. The proofs, computations, Lean formalization and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

Every theorem, lemma and corollary of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. An independent AI reader compared the main results' wording with their Lean statements. 5 Lean statements are too long to print with our definitions written out in full, so that form of each is left out of the check's output: critical_angle, admissible_above, critical_eq_detachment, attached_at_critical and limit_velocities_boundary. The Lean files state each with the definitions by name.

These steps are outside Lean, and the paper gives them in words:

- Three conditions in the Lean definition of an admissible solution are derived by hand from Chen and Feldman's definition (Appendix C): on which side of the shock the flow region lies, that the shock can be parametrized with a tangent, and its direction where it meets the axis.
- The Lean data include the speeds of the gas and of the incoming shock. That the exponent and the two densities determine both is a short calculation. The Lean definition of the critical angle leaves out the case of a flat wall, which doesn't change the angle (Appendix C).
- Corollary 3 asserts an attached solution only with the properties listed in Appendix C. Chen and Feldman's theorem, which gives this solution, has more, such as the entropy condition.
- After Corollary 2 the paper adds one sentence, that a regular reflection exists for every angle above detachment. It combines the corollary with an existence theorem of Chen and Feldman.

With [elan](https://github.com/leanprover/elan) installed, run from this folder:

```sh
cd lean
lake exe cache get
lake build
```

The first command downloads Lean and the compiled Mathlib library, which takes a few minutes. The build takes about ten minutes of processor time, and one file needs up to 7.3 GB of memory. [Challenge.lean](lean/Challenge.lean) states each result, and the [Lean notes](lean/README.md) list the cited theorems it assumes.

One short program checks the inequalities behind the example a second time, in exact arithmetic. It takes about a second and needs only Python.

```sh
python3 checks/example_check.py
```

## Credits

The problem, the notion of an admissible solution, the existence theorem above the critical angle and the estimates we use are due to Chen and Feldman, in their book [The Mathematics of Shock Reflection-Diffraction and von Neumann's Conjectures](https://doi.org/10.1515/9781400885435). That the reflected shock should touch the tip when the wedge angle is below the largest steady turning angle is an old working rule in shock-tube studies, used by G. Ben-Dor and by T. C. J. Hu. Q. Wang and J. Zhou ([2023](https://doi.org/10.1007/s42967-022-00207-z)) proposed attached patterns below the critical angle and argued for the same threshold heuristically.

V. Elling ([2009](https://doi.org/10.1137/080724769)) had shown that regular reflection can fail above the detachment angle at a corner of a different shape. The proof compares the flow with a uniform state, a device used by Elling and by M. Bae, Chen and Feldman, and studies the limits of the velocity at the tip with a theorem of Yu. G. Reshetnyak. The proofs, the Lean files and the text were written by models from Anthropic and OpenAI, and also checked by models from Google. The formal proof uses Lean and [Mathlib](https://github.com/leanprover-community/mathlib4).

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamWedgeShockPotentialFlow2026,
  author = {Graham, Peter},
  title = {{The critical wedge angle for regular shock reflection in potential flow}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/wedge-shock-potential-flow-v1/results/wedge-shock-potential-flow}},
  doi          = {10.5281/zenodo.25614715}
}
```
