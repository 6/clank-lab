# The Turán density of the tight five-cycle

[![Checks](https://github.com/6/clank-lab/actions/workflows/tight-cycle-c5-turan.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/tight-cycle-c5-turan.yml)

A tight five-cycle has five cyclically consecutive triples on five vertices. Its avoidance density is $2\sqrt3-3$, settling [Mubayi–Pikhurko–Sudakov's 2011 conjecture](https://opikhurko.warwick.ac.uk/E/MubayiPikhurkoSudakov11aim.pdf) via [Bodnár–León–Liu–Pikhurko reduction](https://arxiv.org/abs/2506.03223v1).

Checked in Lean from the definitions, with compiled evaluation; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.24384465](https://doi.org/10.5281/zenodo.24384465)

## Abstract

The tight five-cycle is the three-uniform hypergraph whose edges are the five cyclically consecutive triples on five distinct vertices. We prove that its Turán density is $2\sqrt3-3$. This answers the conjecture usually attributed to Mubayi and Rödl, explicitly stated by Mubayi, Pikhurko and Sudakov. Mubayi and Rödl's recursive construction gives the lower bound. The upper bound follows the reduction of Bodnár, León, Liu and Pikhurko, whose theorem concerns forbidding both the tight four-cycle and the tight five-cycle, or a tight cycle of length at least seven not divisible by three. We establish the two estimates needed for the five-cycle alone by exact rational certificates, using weighted link inequalities to include configurations containing a complete four-vertex hypergraph. We give the finite counting argument that turns the certificates into these estimates and then into the density bound. The whole proof, including this counting argument, is checked in Lean; its finite computations run as compiled code, so the check trusts Lean's compiler as well as its kernel.

This work has not yet been reviewed by experts. The proofs, the Lean formalization and the text were produced by AI models (from OpenAI and Anthropic), working under the author's direction.

## Check it

Python 3.12+, C++17/OpenMP, GMP; [instructions](checks/README.md).

```sh
python3 -m pip install -r checks/requirements.txt
python3 -I checks/quickcheck.py --cpus 2
```

## Credits

Dhruv Mubayi and Vojtěch Rödl [asked for the Turán density of the pentagon](https://homepages.math.uic.edu/~mubayi/papers/hypturan.pdf) and gave lower and upper bounds in [their 2002 paper](https://doi.org/10.1006/jcta.2002.3284) (Theorem 1.9). Their recursive construction (Construction 1) gives the lower bound proved sharp here. In 2011, Dhruv Mubayi, Oleg Pikhurko and Benny Sudakov stated the exact value $2\sqrt3-3$ as [Conjecture 7](https://opikhurko.warwick.ac.uk/E/MubayiPikhurkoSudakov11aim.pdf). The proof uses Alexander Razborov's [flag algebras](https://doi.org/10.2178/jsl/1203350785), whose earlier [bound of 0.4683](https://doi.org/10.1137/090747476) it improves to the exact value. In prior work posted on October 24, 2026, Bernard Lidický and Jan Volec [obtained the numerical flag-algebra upper bound 0.465031](https://arxiv.org/abs/2610.33850) for the same density. It builds most directly on Levente Bodnár, Jared León, Xizhi Liu and Oleg Pikhurko's [*The Turán density of short tight cycles*](https://arxiv.org/abs/2506.03223), whose partition reduction and [certificate notebook](https://github.com/bodnalev/supplementary_files/blob/5766324d010da24a66271c0fbe38460cd377985b/no_cl/no_c5_k4.ipynb) it follows, computed with Bodnár's [FlagAlgebraToolbox](https://arxiv.org/abs/2601.06590). Kamčev, Letzter and Pokrovskiy [settled long tight cycles](https://arxiv.org/abs/2209.08134); Falgas-Ravry and Vaughan's [Turán H-densities](https://arxiv.org/abs/1201.4326) and Huang's [directed stars](https://arxiv.org/abs/1303.3101) give the bound behind the construction's blowups; and Jeong, Park, Hyun, Oum and Yang [formalize flag algebras in Lean](https://arxiv.org/abs/2607.23500). Lean and [mathlib](https://github.com/leanprover-community/mathlib4) supply formal mathematics.

Many other works informed approaches tried along the way or are close to this one; [the checking guide](checks/README.md#further-credits) credits each of them with a link.

Correction: An earlier version of this README attributed the explicit conjecture to the 2002 paper and linked its citation to version 1. The theorem and its checks are unchanged.

Apache-2.0 (see the repository's LICENSE), except the third-party material listed in [THIRD_PARTY.md](THIRD_PARTY.md).

## Cite

```bibtex
@misc{GrahamTightCycleC5Turan2026,
  author       = {Graham, Peter},
  title        = {{The Turán density of the tight five-cycle}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/tight-cycle-c5-turan-v3/results/tight-cycle-c5-turan}},
  doi          = {10.5281/zenodo.24384465}
}
```
