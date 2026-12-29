# Disproof of Gompf's conjecture on Cappell–Shaneson matrices

[![Checks](https://github.com/6/clank-lab/actions/workflows/gompf-matrices.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/gompf-matrices.yml)

A Cappell–Shaneson matrix is a 3 × 3 array of integers A satisfying det A = det(A − I) = 1, where I is the identity matrix. Each such matrix gives a way to build a [homotopy sphere](https://en.wikipedia.org/wiki/Homotopy_sphere) in four dimensions. In 2010 Robert Gompf asked whether a few simple moves can turn any one of these arrays into any other. Min Hoon Kim and Shohei Yamada answered yes for a large range of values of the [trace](https://en.wikipedia.org/wiki/Trace_(linear_algebra)), the sum along the main diagonal. This paper takes an example from Kazunori Iwaki's list just outside that range. Starting from that trace-70 example, no sequence of moves can bring the trace into the range from −64 through 69.

Written proof, with Lean and computer checks; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25755269](https://doi.org/10.5281/zenodo.25755269)

## Abstract

In 2010 Robert Gompf asked whether conjugacy and certain matrix multiplications connect all Cappell–Shaneson matrices, which are used to construct homotopy 4-spheres. We disprove this conjecture in Section 1 by combining a reduction proved in Lean with a certificate checked by exact integer arithmetic. Every matrix reachable from a trace-70 example listed by Iwaki has trace at least 70 or at most −65. This excludes the entire interval from −64 through 69, where Kim and Yamada proved that all Cappell–Shaneson matrices are equivalent. We group moves into arithmetic progressions of traces and show how to eliminate excursions beyond a fixed trace interval, however high they go. The smooth types of the associated homotopy 4-spheres remain undecided.

This work has not yet been reviewed by experts. The proofs, the Lean formalization, computations, code and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

With [elan](https://github.com/leanprover/elan), Python with assertions enabled and a POSIX shell, run these commands from this folder. Allow about ten minutes after installing the tools. The Lean toolchain is pinned and both Python programs use only the standard library.

```sh
(cd lean && lake build)
sh checks/run.sh
```

[Challenge.lean](lean/Challenge.lean) checks the reduction from the finite tests to the trace bound and the disproof, along with the uniform estimates. [Reduction.lean](lean/Reduction.lean) defines the moves. The certificate lemma uses [atlas.py](checks/atlas.py) to check [the list of rays](data/rays.txt). Each program should report 2020 rays and 15578 cases, then reject a copy missing the first ray. The second program uses a different algorithm and shares authorship with the first.

The [comparison of the loops with the finite tests](checks/README.md) and the application of Theorem 1 to Lemma 3 in Connecting step 1 are written arguments. Lean does not verify the Python computation. The result distinguishes matrices under Gompf's moves. It leaves open whether the corresponding spheres have different smooth structures.

The passage headed "Connecting step" in the paper is a short linking argument. It was checked by a separate AI session that had no part in writing it, not by machine proof. Every theorem and lemma of our own is proved in Lean and replayed by the Lean kernel, or checked by exact certificates verified by python3 checks/atlas.py data/rays.txt in the build job (not covered by the kernel replay). The Lean proof of a statement can take a different route from the printed one. An independent AI reader compared the main result's wording with its Lean statement; the supporting lemmas' wording was not separately compared. 2 Lean statements are too long to print with our definitions written out in full, so that form of each is left out of the check's output: reduction and estimates. The Lean files state each with the definitions by name.

## Credits

[Robert E. Gompf](https://doi.org/10.2140/agt.2010.10.1665) proposed the moves and posed Conjecture 3.6. [Min Hoon Kim and Shohei Yamada](https://doi.org/10.5666/KMJ.2023.63.3.373) proved the trace symmetry and the result through trace 69. [Kazunori Iwaki](https://arxiv.org/abs/2404.05096) extended the positive results and recorded the example used here in Table 2. [John Clyde (VentiMath)](https://github.com/VentiMath/exotic-s4/tree/606b4a82f3f864084f81a9031013b6dbe218be7a) gave certificates of equivalence for families of matrices in 2026.

This proof uses arithmetic progressions of traces to control paths of arbitrary length. It uses [Lean](https://lean-lang.org/) for the reduction and integer calculations in [Python](https://www.python.org/) to check the finite part. The cited results provide context and the starting example. The reduction uses no external theorem as an assumption.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamGompfMatrices2026,
  author = {Graham, Peter},
  title = {{Disproof of Gompf's conjecture on Cappell--Shaneson matrices}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/gompf-matrices-v1/results/gompf-matrices}},
  doi          = {10.5281/zenodo.25755269}
}
```
