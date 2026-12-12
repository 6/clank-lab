# Every periodic orbit of period at most 70 for the classical Hénon map is a saddle

[![Checks](https://github.com/6/clank-lab/actions/workflows/henon-periodic-orbits.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/henon-periodic-orbits.yml)

The [Hénon map](https://en.wikipedia.org/wiki/H%C3%A9non_map) sends a point (x, y) of the plane to (1 − ax² + y, bx). In 1976 Michel Hénon studied it for a = 1.4 and b = 0.3 and saw that a starting point either escapes to infinity or is drawn onto a curved set with infinitely many layers, the Hénon attractor, which became one of the best-known pictures of [chaos](https://en.wikipedia.org/wiki/Chaos_theory). It has never been proved that the points drawn onto it keep moving chaotically. The alternative is that almost every one of them ends on a stable cycle: a [periodic orbit](https://en.wikipedia.org/wiki/Periodic_point), possibly of enormous period, that attracts every point near it. In 2014 Zbigniew Galias and Warwick Tucker conjectured that this is what happens, and in 2015 they found stable cycles for parameter values within 10⁻²¹ of Hénon's. A periodic orbit is a saddle when nearby points are pushed away from it along one direction and pulled toward it along another; a saddle is not stable. Galias proved in 2001 that Hénon's trapping region, a quadrilateral around the attractor that no orbit leaves, contains exactly 109,033 periodic orbits of period at most 30, and a 2026 record by Guilherme Silveira, not refereed, claims that the orbits of period 31 are all saddles. We prove that every periodic orbit of period at most 70, anywhere in the plane, is a saddle, so a stable cycle, if there is one, has period at least 71. This does not decide whether the attractor is chaotic.

The number of periodic orbits grows too fast to find them all at period 70. The proof shows instead, with one finite computation valid for all periods at once, that a periodic orbit of any period that is not a saddle must pass through a set of total area less than 3.4·10⁻⁷, and then finds every periodic orbit of period at most 70 that passes through that set. In the figure, the gray curve is the attractor and the red marks are the 854 small squares that contain the set; the set itself fills less than three millionths of their area.

<img src="data/attractor.svg" width="650" alt="The Hénon attractor, a curve folded into a boomerang shape with several close layers, drawn in gray, with small red squares scattered along its whole length.">

Computer-assisted; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25123675](https://doi.org/10.5281/zenodo.25123675)

## Abstract

For the Hénon map $`H(x,y)=(1-ax^2+y,\,bx)`$ at the classical parameter values $a=1.4$, $b=0.3$ we prove that every periodic point of period at most $70$, anywhere in the plane, is a hyperbolic saddle: over one period the derivative expands one direction and contracts another. So no periodic orbit of period at most $70$ attracts the trajectories near it. It is not known whether the trajectories that Hénon observed accumulate on a chaotic attractor or approach an attracting periodic orbit of high period; Galias and Tucker found such orbits at parameter values extremely close to the classical ones. Galias proved in 2001 that Hénon's trapping region contains exactly 109033 periodic orbits of period at most $30$, with an interval operator applied to the equations of a periodic orbit. Our search applies such an operator too, but does not find all periodic orbits. We subdivide a square that contains every pair of consecutive $x$-coordinates of a periodic orbit. Interval bounds prove expansion in a cone of directions along every periodic orbit, of any period, whose pairs avoid an exceptional set of area less than $3.4\cdot10^{-7}$. A second search finds every periodic orbit of period at most $70$ with a pair in that set and checks its derivative. Two independently written programs carry out the computations, and the deduction of the theorem from what they establish is formalized in Lean.

This work has not yet been reviewed by experts. The proofs, computations, code and text, including the Lean formalization, were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

A C compiler and a C++ compiler, Python 3 and the FLINT library with MPFR ([requirements](checks/requirements.txt), [guide](checks/README.md)). From this folder:

```sh
sh checks/run.sh
sh checks/run.sh --period 62 10 64 WORK
```

The first command takes about half a minute. It builds both programs, tests the first program's interval arithmetic against exact arithmetic, writes two small certificates, has the second program accept them and refuse altered copies, compares the two programs' lists of periodic orbits on one of them, and checks that the recorded searches at periods 59 to 70 cover every part of the certificate. The second takes about a minute, with WORK a new directory: it writes the certificate of the paper and repeats one part of the search at period 62 with both programs. Any part of any period from 59 to 70 can be repeated this way. `sh checks/run.sh --replay WORK` checks the certificate with the second program and repeats the searches at periods 1 to 58 with both, in about 20 minutes and 1 GB of disk. The whole search at periods 59 to 70 takes about 46 processor hours; these commands do not repeat it, and its outputs are in `data/`.

The Lean proof needs about 8 GB of memory and 8 GB of disk and builds in a few minutes:

```sh
cd lean
lake exe cache get
lake build
```

`lake build` checks the proofs, the statements in `lean/Challenge.lean` and their axioms. Lean checks the deduction of the theorem from the results of the two programs, not the computations themselves; [the Lean guide](lean/README.md) says what is proved there.

## Credits

Michel Hénon introduced the map and its classical parameter values in 1976. Zbigniew Galias found all periodic orbits of period at most 30 in Hénon's trapping region in 2001, by applying an interval operator to the system of equations of a periodic orbit; our search for the orbits through the exceptional set uses that method. Ofer Biham and Wolfgang Wenzel introduced in 1989 a numerical method that finds periodic orbits from symbol sequences. Galias and Warwick Tucker conjectured in 2014 that the classical attractor is a periodic sink, located sinks at parameter values extremely close to the classical ones in 2015, and published counts of periodic orbits up to period 50, found by the method of Biham and Wenzel, which they do not treat as rigorous; our enumeration of all orbits up to period 36 confirms their counts for periods 31 to 36. Guilherme Silveira posted in March 2026 a classification of the orbits of period 31 as saddles and an interval-arithmetic study of orbits of periods 13 to 42; the paper cites both and gives our count at period 31. [Galias 2001](https://doi.org/10.1142/S0218127401003516) · [Biham and Wenzel 1989](https://doi.org/10.1103/PhysRevLett.63.819) · [Galias and Tucker 2014](https://doi.org/10.1063/1.4865110) · [Galias and Tucker 2015](https://doi.org/10.1063/1.4913945) · [Silveira, period 31](https://doi.org/10.5281/zenodo.18823974)

Suzanne Lynch Hruska proved hyperbolicity of complex Hénon maps by a cone condition checked by computer on a model made of boxes, and Zin Arai proved hyperbolicity of real Hénon maps on large parameter regions by another criterion, quasihyperbolicity. R. Arias Cantillo, R. J. Álvarez Bilbao and D. Rojas Rodríguez used invariant cone fields in 2026 for a horseshoe of the map at b = 0.3 and large a. Sarah Day, Rafael Frongillo and Rodrigo Treviño proved that the classical map has positive topological entropy, and removed a neighborhood of the fold of the attractor in one of their bounds. The computations use outward-rounded interval arithmetic, the Krawczyk operator, Arb and FLINT; the deduction of the theorem from the computations' results is formalized in Lean 4 with Mathlib. [Further credits](checks/README.md#further-credits)

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamHenonPeriodicOrbits2026,
  author       = {Graham, Peter},
  title        = {{Every periodic orbit of period at most 70 for the classical Hénon map is a saddle}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/henon-periodic-orbits-v1/results/henon-periodic-orbits}},
  doi          = {10.5281/zenodo.25123675}
}
```
