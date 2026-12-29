# Disproof of the Graham–Lubachevsky tightness conjecture for disk packings in triangles

[![Checks](https://github.com/6/clank-lab/actions/workflows/triangle-packing-families.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/triangle-packing-families.yml)

How large must an [equilateral triangle](https://en.wikipedia.org/wiki/Circle_packing_in_an_equilateral_triangle) be to hold $n$ equal disks that don't overlap? When $n$ is a [triangular number](https://oeis.org/A000217) $T(m) = m(m+1)/2$, the best packing is the one used to rack pool balls, as Norman Oler proved in 1961. What happens if one more disk has to fit, and all disks may be rearranged? Paul Erdős and Oler already asked in 1961 how much the triangle must then grow. In 1995 Ronald Graham and Boris Lubachevsky stated their belief that the triangle must then grow by at least a fixed amount, however many disks there are. Fan Chung and Ronald Graham restated it as [an explicit conjecture](https://doi.org/10.1016/j.jcta.2009.02.005) in 2009. We show that this is false: for any fixed number of extra disks, the growth needed tends to zero as $m$ grows. It does so even if the number of extra disks changes with $m$, in any way, as long as it stays small compared with $m$, and not otherwise.

Graham and Lubachevsky also conjectured, in 1995, the best packings for seven infinite families of $n$. Our result shows that three of these conjectures fail for all large $k$: those for $n = T(2k)+1$, $n = T(2k+1)+1$ and $n = T(3k+1)+2$. Explicit packings show the failure for every $k$ from 734, 734 and 759 on, respectively. For smaller $k$ we show one more failure, at $n = T(1440)+1$ ($k = 720$ in the first family). We give no other explicit counterexample below these thresholds and do not treat their families $n = 4T(k)$ and $n = 2T(k+1)+2T(k)-1$.

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25743547](https://doi.org/10.5281/zenodo.25743547)

## Abstract

In 1995 Graham and Lubachevsky predicted that adding one disk to a full triangular packing of unit-diameter disks forces the side of the smallest enclosing equilateral triangle to grow by at least a fixed positive amount. We disprove this prediction, made an explicit conjecture by Chung and Graham in 2009, and verify both our theorems in Lean. For $T(m)=m(m+1)/2$ disks in $m$ rows, the increase in side length needed to fit $c(m)$ more disks with rearrangement tends to zero as $m$ grows if and only if $c(m)/m\to0$. Explicit packings, checked in exact integer arithmetic, improve on those that Graham and Lubachevsky conjectured to be optimal for $T(2k)+1$ and $T(2k+1)+1$ disks when $k\ge734$, and for $T(3k+1)+2$ disks when $k\ge759$. We raise alternate blocks of disks to widen a narrow gap in stages until a zigzag chain fits one extra disk.

This work has not yet been reviewed by experts. The proofs, Lean formalization, computations, code and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

Requirements: Python 3, and a C++ compiler with 128-bit integers.

```sh
python3 -m pip install -r checks/requirements.txt
python3 checks/check_all.py
```

This takes about a minute. It checks 23 layers and the example with 1,037,521 disks in integer arithmetic, and the lower bounds for the 1995 patterns in interval arithmetic. [What each program checks](checks/README.md).

### Formal verification

Lean 4.34.0 checks all eleven numbered statements, including Proposition 7 and all three families of Theorem 2, using only `propext`, `Classical.choice` and `Quot.sound`. Only seven separate tests use `native_decide`. The build also checks Propositions 7 and 11 independently with the Python and C++ programs. Both propositions have Lean proofs.

Every theorem, proposition and lemma of our own is proved in Lean and replayed by the Lean kernel, or checked by a program run in the build job, `python3 checks/check_all.py` (not covered by the kernel replay). The Lean proof of a statement can take a different route from the printed one. An independent AI reader compared the main results' wording with their Lean statements; some supporting results' wording was not separately compared.

Two steps lie outside Lean. We identify the contacts in the 1995 drawings by inspection. We also convert disks of fixed diameter one to centers at least one unit apart. Moving each wall inward by half a unit shortens the side by $\sqrt{3}$ for both packings, so the increase is unchanged.

With [elan](https://github.com/leanprover/elan) installed, run

```sh
cd lean
lake exe cache get
lake build
```

See the [statements, dependencies and axiom output](lean/README.md).

## Credits

The belief that one more disk has a fixed cost, the conjectured packings and the rippled row are due to Ronald Graham and Boris Lubachevsky (1995). Graham also asked about adding one point at CCCG in 2008, as [Demaine and O’Rourke record in Question 2 on page 78](https://erikdemaine.org/papers/CCCG2008Open/paper.pdf#page=4). Fan Chung and Ronald Graham stated the first as an explicit conjecture in the concluding remarks of a [2009 paper](https://doi.org/10.1016/j.jcta.2009.02.005), next to the Erdős–Oler conjecture, on one disk fewer, which our work doesn't affect. Our packings take over their rippled row, make it many rows thick, and add a narrow slit with a chain of disks that skips the place where it slows down. That the full triangle is optimal for $T(m)$ disks is Norman Oler's theorem. The question how much one more disk costs goes back to a conversation of Paul Erdős with Oler, who printed it in the [same 1961 paper](https://doi.org/10.4153/CMB-1961-018-7).

J. B. M. Melissen proved the smallest cases of the three families, with 4, 7, 11 and 12 disks, and R. Milano had proved the case of 4 before. For 16 disks, J. B. M. Melissen and P. C. Schuur found the two best arrangements. In 2026 [Moki and Julio](https://github.com/Hashirama1337s/moki-julio-circle-packing/tree/v2.7/proofs/triangle16) enclosed the optimum there in a very short interval, and [seshat1789](https://github.com/seshat1789/leaps-in-bounds/tree/a555521cea9d99b2f292b0d30cf6640f100028ac/research) announced a proof that both arrangements are optimal, and also a proof for 17 disks and a local one for 22. In December 2026 Juan Hernandez announced computer-assisted proofs, in two preprints reviewed by AI, that the best 1995 packings are optimal for [22 to 26](https://doi.org/10.5281/zenodo.25694954) and [29 to 31](https://doi.org/10.5281/zenodo.25701052) disks. There is no conflict with our result, which says nothing about such small sizes.

Paolo Amore published [numerical packings](https://doi.org/10.5281/zenodo.7574070) of up to 400 disks. The alternating triangles in our layers are those of Molnár's strip packings, studied by Zoltán Füredi. Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamTrianglePackingFamilies2026,
  author = {Graham, Peter},
  title = {{Disproof of the Graham--Lubachevsky tightness conjecture for disk packings in triangles}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/triangle-packing-families-v4/results/triangle-packing-families}},
  doi          = {10.5281/zenodo.25743547}
}
```
