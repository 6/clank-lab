# An answer to Goto and Koma's question on pure ground states of a lattice Nambu–Jona-Lasinio model

[![Checks](https://github.com/6/clank-lab/actions/workflows/njl-pure-ground-state.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/njl-pure-ground-state.yml)

The [Nambu–Jona-Lasinio model](https://en.wikipedia.org/wiki/Nambu%E2%80%93Jona-Lasinio_model) describes interacting fermions. Yukimi Goto and Tohru Koma put a version of the model on a cubic lattice. At strong coupling they found a lowest-energy state with two positive averages. One changes sign when the two particle flavors are rotated into each other, the other under [parity](https://en.wikipedia.org/wiki/Parity_(physics)), which reflects space. But the state could be a mixture of [pure states](https://en.wikipedia.org/wiki/Quantum_state#Pure_states), with the two positive averages coming from different parts of the mixture. In 2024 they asked whether one pure ground state breaks both symmetries. Using their bound on order in finite volumes, we prove that one does. Every limit of their trial states is mixed. In every decomposition into pure states, a positive share have both averages positive and therefore break that flavor rotation and parity.

![The axes show the spatial means of S₁ and P₂. In the left sketch different pure states supply the two positive means of their mixture. On the right a pure state itself lies in the blue region, where both means are positive.](data/pure-states.svg)

Written proof, with every numbered result checked in Lean from one cited bound; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25887735](https://doi.org/10.5281/zenodo.25887735)

## Abstract

We answer a question of Goto and Koma by proving that their three-dimensional two-flavor lattice Nambu–Jona-Lasinio model has a pure infinite-volume ground state that breaks both flavor symmetry and parity. The result holds throughout their strong-coupling range $g>0$, $|\kappa|/g\le\alpha_0$. Every infinite-volume limit of their trial states is mixed, and every pure decomposition of such a limit gives positive weight to pure ground states with both order parameters positive. For existence we choose a pure component in which four spatial means exist and one is positive, then apply chiral and flavor rotations. To study a trial limit, we compare its images under products of these rotations with the limit itself and two small flavor rotations of it. Lean checks every numbered result from the fermion algebra and Hamiltonian, assuming only Goto and Koma's long-range order bound.

This work has not yet been reviewed by experts. The proofs, Lean formalization, code and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

With [Elan](https://github.com/leanprover/elan) installed, run these commands from this folder. The project uses Lean 4.34.0 and Mathlib. The build takes a few minutes after the Mathlib cache has been downloaded.

```sh
cd lean
lake exe cache get
lake build
```

Every theorem, proposition and lemma of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. An independent AI reader compared the main results' wording with their Lean statements; some supporting lemmas' wording was not separately compared.

Lean checks every numbered result of the paper for the model itself. The fermion algebra, the Hamiltonian, the finite-volume states, pure states and ground states are all defined in the Lean files. The only hypothesis taken from elsewhere is Goto and Koma's inequality (4.1), a published bound that we do not prove again. [Challenge.lean](lean/Challenge.lean) writes the main theorem out in full.

These parts are outside Lean: the proof of (4.1), the comparison of the Lean definitions with Goto and Koma's model, the symmetry tests following Theorem 1 (the flavor rotation $i\tau_2$ reverses the mean of $S_1$ and parity reverses that of $P_2$), and the argument with the generator of time translations in Lemma 9. Lean proves Lemma 9 directly. The [Lean notes](lean/README.md) match each result of the paper to its Lean theorem.

## Credits

[Yukimi Goto and Tohru Koma](https://doi.org/10.1142/S0129055X26500200) introduced this model, proved the long-range order bound we use and asked the question ([preprint](https://arxiv.org/abs/2412.19244v3)). They credit Horsch and von der Linden for the idea behind their trial states and Sinya Aoki for asking whether their methods could prove parity violation. [Aoki, Boettcher and Gocksch](https://doi.org/10.1016/0370-2693(94)90957-1) found a phase breaking both symmetries in the large-N limit of a related model with Wilson fermions. Our use of a pure decomposition to find a state with two properties follows [Koma](https://arxiv.org/abs/1712.09018v4), who did this for a Heisenberg antiferromagnet assuming nonzero spontaneous magnetization.

The proof also uses Choquet's theorem on extreme points, Birkhoff's ergodic theorem and the theory of ground states in the book of Ola Bratteli and Derek Robinson. The Lean files use Mathlib and prove the forms of these theorems that we need.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamNjlPureGroundState2026,
  author       = {Graham, Peter},
  title        = {{An answer to Goto and Koma's question on pure ground states of a lattice Nambu--Jona-Lasinio model}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/njl-pure-ground-state-v1/results/njl-pure-ground-state}},
  doi          = {10.5281/zenodo.25887735}
}
```
