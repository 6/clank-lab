# Disproof of the Graham–Lubachevsky tightness conjecture for disk packings in triangles

[![Checks](https://github.com/6/clank-lab/actions/workflows/triangle-packing-families.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/triangle-packing-families.yml)

How large must an [equilateral triangle](https://en.wikipedia.org/wiki/Circle_packing_in_an_equilateral_triangle) be to hold $n$ equal disks that don't overlap? When $n$ is a [triangular number](https://oeis.org/A000217) $T(m) = m(m+1)/2$, the best packing is the one used to rack pool balls, as Norman Oler proved in 1961. What happens if one more disk has to fit, and all disks may be rearranged? Paul Erdős and Oler already asked in 1961 how much the triangle must then grow. In 1995 Ronald Graham and Boris Lubachevsky stated their belief that the triangle must then grow by at least a fixed amount, however many disks there are. Fan Chung and Ronald Graham restated it as [an explicit conjecture](https://doi.org/10.1016/j.jcta.2009.02.005) in 2009. We show that this is false: for any fixed number of extra disks, the growth needed tends to zero as $m$ grows. It does so even if the number of extra disks changes with $m$, in any way, as long as it stays small compared with $m$, and not otherwise.

Graham and Lubachevsky also conjectured, in 1995, the best packings for seven infinite families of $n$. Our result shows that three of these conjectures fail for all large $k$: those for $n = T(2k)+1$, $n = T(2k+1)+1$ and $n = T(3k+1)+2$. Explicit packings show the failure for every $k$ from 734, 734 and 759 on, respectively. For smaller $k$ we show one more failure, at $n = T(1440)+1$ ($k = 720$ in the first family). Otherwise the question stays open there, apart from small cases settled by others. So do their conjectures for $n = 4T(k)$ and $n = 2T(k+1)+2T(k)-1$, which this work doesn't touch.

Computer-assisted; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25726649](https://doi.org/10.5281/zenodo.25726649)

## Abstract

Let $T(m)=m(m+1)/2$, the number of equal disks in a full triangular packing with $m$ rows. How much must the side of the smallest equilateral triangle around them grow if $c$ more disks are added and all disks may be rearranged? For disks of diameter $1$, we show that this cost tends to zero for growing $m$ exactly when $c/m$ does. Already for one extra disk this disproves a belief of Graham and Lubachevsky (1995), which Chung and Graham made an explicit conjecture in 2009, that the cost stays above a positive constant. Explicit packings, checked in exact integer arithmetic, improve on those that Graham and Lubachevsky conjectured to be optimal for $T(2k)+1$ and $T(2k+1)+1$ disks when $k\ge734$, and for $T(3k+1)+2$ disks when $k\ge759$. To let the cost tend to zero, we ripple blocks of disks so that a narrow slit between two lattice pieces turns into a wider one, and repeat this until a zigzag chain with one extra disk fits.

This work has not yet been reviewed by experts. The proofs, Lean formalization, computations, code and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

Requirements: Python 3, and a C++ compiler with 128-bit integers.

```sh
python3 -m pip install -r checks/requirements.txt
python3 checks/check_all.py
```

This takes about a minute. It checks 23 layers and the example with 1,037,521 disks in integer arithmetic, and the lower bounds for the 1995 patterns in interval arithmetic. [What each program checks](checks/README.md).

The failure of the three conjectures for every $k$ from 734, 734 and 759 on is also proved in Lean. This needs [elan](https://github.com/leanprover/elan) and a few minutes:

```sh
cd lean
lake exe cache get
lake build
```

The Lean proof trusts Lean's compiler for four finite computations, and takes one consequence of Oler's theorem as an assumption. [What it states and what it trusts](lean/README.md).

6 steps were waived by the owner and are not machine-checked. Apart from those steps, every proposition and lemma of our own is proved in Lean and replayed by the Lean kernel, or checked by a program run in the build job, `python3 checks/check_all.py` (not covered by the kernel replay). The Lean proof of a statement can take a different route from the printed one. Some supporting results' wording was not separately compared.

The six steps are Theorems 1 and 2, Lemmas 3–5 and Proposition 9. What has been checked, and how:

- Theorem 1, on the cost of extra disks, is our main result. Theorem 1 and Lemmas 3–5 were checked only by hand. They are not in Lean, and no program checks them. Independent AI models that did not write them read the proof three times, once in an earlier version for a fixed number of extra disks and twice in the present form, and found it correct ([what they covered](checks/README.md#outside-the-programs)).
- Lean's kernel checks Lemma 6, Proposition 8 and Lemma 10, with the standard axioms.
- Theorem 2, on the three families, and Proposition 9, on one of the 1995 patterns, are proved in Lean, but with `native_decide`, which trusts Lean's compiler. That is why they count among the six. Proposition 7 uses two compiled table checks, Proposition 9 uses the compiled cage bound, and Theorem 2 uses all three and the check of the odd ripple.
- Separate programs check Propositions 7 and 11. Proposition 11, the example with 1,037,521 disks, is outside Lean.

## Credits

The belief that one more disk has a fixed cost, the conjectured packings and the rippled row are due to Ronald Graham and Boris Lubachevsky (1995). Fan Chung and Ronald Graham stated the first as an explicit conjecture in the concluding remarks of a [2009 paper](https://doi.org/10.1016/j.jcta.2009.02.005), next to the Erdős–Oler conjecture, on one disk fewer, which our work doesn't affect. Our packings take over their rippled row, make it many rows thick, and add a narrow slit with a chain of disks that skips the place where it slows down. That the full triangle is optimal for $T(m)$ disks is Norman Oler's theorem. The question how much one more disk costs goes back to a conversation of Paul Erdős with Oler, who printed it in the [same 1961 paper](https://doi.org/10.4153/CMB-1961-018-7).

J. B. M. Melissen proved the smallest cases of the three families, with 4, 7, 11 and 12 disks, and R. Milano had proved the case of 4 before. For 16 disks, J. B. M. Melissen and P. C. Schuur found the two best arrangements. In 2026 [Moki and Julio](https://github.com/Hashirama1337s/moki-julio-circle-packing/tree/v2.7/proofs/triangle16) enclosed the optimum there in a very short interval, and [seshat1789](https://github.com/seshat1789/leaps-in-bounds/tree/a555521cea9d99b2f292b0d30cf6640f100028ac/research) announced a proof that both arrangements are optimal, and also a proof for 17 disks and a local one for 22. In December 2026 Juan Hernandez announced computer-assisted proofs, in two preprints reviewed by AI, that the best 1995 packings are optimal for [22 to 26](https://doi.org/10.5281/zenodo.25694954) and [29 to 31](https://doi.org/10.5281/zenodo.25701052) disks. There is no conflict with our result, which says nothing about such small sizes.

We compared Paolo Amore's [numerical packings](https://doi.org/10.5281/zenodo.7574070) of up to 400 disks with the 1995 patterns in these three families, and none is better. The alternating triangles in our layers are those of Molnár's strip packings, studied by Zoltán Füredi. Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamTrianglePackingFamilies2026,
  author = {Graham, Peter},
  title = {{Disproof of the Graham--Lubachevsky tightness conjecture for disk packings in triangles}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/triangle-packing-families-v2/results/triangle-packing-families}},
  doi          = {10.5281/zenodo.25726649}
}
```
