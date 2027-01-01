# Proof of Kurokawa's conjecture on singular motions of control moment gyros

[![Checks](https://github.com/6/clank-lab/actions/workflows/kurokawa-gyros.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/kurokawa-gyros.yml)

Some satellites turn themselves with single-gimbal [control moment gyroscopes](https://en.wikipedia.org/wiki/Control_moment_gyroscope), spinning wheels that are tilted about fixed axes perpendicular to their spin. Here all wheels have the same constant, nonzero angular momentum. In some settings, called singular, all the available torques lie in one plane. The usual remedy is to tilt the wheels while their total angular momentum stays the same. In 2007 Haruhisa Kurokawa conjectured that, with more than three wheels and any three axes pointing in independent directions, such a motion can never stay stuck in singular settings all the way along. We prove this, extending work of Wu Zhong, Wu Hongxin and Chou Wusheng on symmetric pyramids. It is enough that no two axes are parallel, and then each total momentum has only finitely many singular settings.

Checked in Lean from the definitions; not yet reviewed by experts.

Every theorem and corollary of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. An independent AI reader compared the main results' wording with their Lean statements.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25854351](https://doi.org/10.5281/zenodo.25854351)

## Abstract

Single-gimbal control moment gyros steer a satellite by tilting spinning wheels, here all of the same constant angular momentum, about fixed axes perpendicular to their spin. An array of such gyros is singular when the torques it can produce do not span space. We prove Kurokawa's conjecture that an array of more than three gyros, any three with linearly independent axes, cannot move continuously through singular settings while its total angular momentum stays constant. More generally, each total momentum has only finitely many singular settings as soon as no two axes are parallel, which Wu, Wu and Chou proved for arrays mounted symmetrically in a pyramid. The proof passes to complex momenta and shows that the equations for singular settings have no solutions at infinity, and both statements are checked in Lean.

This work has not yet been reviewed by experts. The proof, the Lean formalization and the text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

Install [elan](https://github.com/leanprover/elan) and Git. From this folder run

```sh
cd lean
lake exe cache get
lake build
```

Allow a few minutes after downloads. The build checks both theorems and Kurokawa's conjecture with their definitions written out in [Challenge.lean](lean/Challenge.lean), and the axioms they use. The [proof guide](lean/README.md) links the steps to the Lean files.

## Credits

Haruhisa Kurokawa posed the conjecture in a [survey of single-gimbal control moment gyros](https://doi.org/10.2514/1.27316). [Wu Zhong, Wu Hongxin and Chou Wusheng](https://journal26.magtechjournal.com/kjkxjs/CN/abstract/abstract9119.shtml) proved in 2000 that each total momentum has finitely many singular settings when the axes form a symmetric pyramid.

[Hyungjoo Yoon](https://hdl.handle.net/1853/4850) described the problem of null motions that stay singular in a 2004 thesis, conjectured that the standard pyramid of four gyros has none and asked for a proof. The formal proof uses [Lean](https://lean-lang.org/) and its library [Mathlib](https://github.com/leanprover-community/mathlib4).

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamKurokawaGyros2026,
  author = {Graham, Peter},
  title = {{Proof of Kurokawa's conjecture on singular motions of control moment gyros}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/kurokawa-gyros-v1/results/kurokawa-gyros}},
  doi          = {10.5281/zenodo.25854351}
}
```
