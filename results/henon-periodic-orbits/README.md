# Every periodic orbit of period at most 70 for the classical Hénon map is a saddle

[![Checks](https://github.com/6/clank-lab/actions/workflows/henon-periodic-orbits.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/henon-periodic-orbits.yml)

The [Hénon map](https://en.wikipedia.org/wiki/H%C3%A9non_map) sends a point (x, y) of the plane to (1 − ax² + y, bx). In 1976 Michel Hénon studied it for a = 1.4 and b = 0.3 and saw that a starting point either escapes to infinity or is drawn onto a curved set with infinitely many layers, the Hénon attractor, which became one of the best-known pictures of [chaos](https://en.wikipedia.org/wiki/Chaos_theory). It has never been proved that the points drawn onto it keep moving chaotically. The alternative is that almost every one of them ends on a stable cycle: a [periodic orbit](https://en.wikipedia.org/wiki/Periodic_point), possibly of enormous period, that attracts every point near it. In 2014 Zbigniew Galias and Warwick Tucker conjectured that this is what happens, and in 2015 they found stable cycles for parameter values within 10⁻²¹ of Hénon's. A periodic orbit is a saddle when nearby points are pushed away from it along one direction and pulled toward it along another; a saddle is not stable. Galias proved in 2001 that Hénon's trapping region, a quadrilateral around the attractor that no orbit leaves, contains exactly 109,033 periodic orbits of period at most 30, and a 2026 record by Guilherme Silveira, not refereed, claims that the orbits of period 31 are all saddles. In December 2026, before this result was posted, contributors to the Left to Solve project posted computer programs, not yet checked there, that rule out stable cycles of period up to 102 (see [Credits](#credits)). We prove, by a different method and with a certificate that a second, separately written program checks, that every periodic orbit of period at most 70, anywhere in the plane, is a saddle. The computation to period 102, if correct, already implies this and shows that a stable cycle, if there is one, has period at least 103. None of this decides whether the attractor is chaotic.

The number of periodic orbits grows too fast to find them all at period 70. The proof shows instead, with one finite computation valid for all periods at once, that a periodic orbit of any period that is not a saddle must pass through a set of total area less than 3.4·10⁻⁷, and then finds every periodic orbit of period at most 70 that passes through that set. In the figure, the gray curve is the attractor and the red marks are the 854 small squares that contain the set; the set itself fills less than three millionths of their area.

<img src="data/attractor.svg" width="650" alt="The Hénon attractor, a curve folded into a boomerang shape with several close layers, drawn in gray, with small red squares scattered along its whole length.">

Computer-assisted; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25262751](https://doi.org/10.5281/zenodo.25262751)

## Abstract

For the Hénon map $`H(x,y)=(1-ax^2+y,\,bx)`$ at the classical parameter values $a=1.4$, $b=0.3$ we prove that every periodic point of period at most $70$, anywhere in the plane, is a hyperbolic saddle. Whether the bounded trajectories that Hénon observed approach an attracting periodic orbit (a sink) of high period is open; Galias and Tucker found sinks at parameter values extremely close to the classical ones. Earlier, the Left to Solve contributor jaykobdetar posted an unrefereed computation that excludes sinks of period up to $102$ with $x$-coordinates in a strip; if it is correct, our bounds on coordinates and our exclusion of eigenvalues $\pm1$ make every periodic point of period at most $102$ in the plane a saddle. Using interval arithmetic, Galias found exactly 109033 periodic orbits of period at most $30$ in Hénon's trapping region. To reach period $70$ without counting every orbit, we prove by expansion in a cone of directions that a periodic orbit of any period is a saddle unless a pair of its consecutive $x$-coordinates lies in a set of area less than $3.4\cdot10^{-7}$; an interval search finds every orbit of period at most $70$ with a pair in that set and proves it a saddle. Two independently written programs carry out the computations, and the deduction of the theorem from them is formalized in Lean.

This work has not yet been reviewed by experts. The proofs, computations, code and text, including the Lean formalization, were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

Use the [checker in this version](checks/README.md) for single parts. The paper links to the version 2 supplement, whose checker could print `PASS` with an undecided box. Version 3 corrects that error. The theorem and the archived computations are unchanged.

A C compiler and a C++ compiler, Python 3 and the FLINT library with MPFR ([requirements](checks/requirements.txt), [guide](checks/README.md)). From this folder:

```sh
sh checks/run.sh
sh checks/run.sh --period 62 10 64 WORK
```

The first command takes about half a minute: it builds both programs, tests them on two small certificates, checks that the recorded searches at periods 59 to 70 cover every part of the certificate, and recomputes the paper's two tables and the whole-plane counts of its Appendix E from the recorded rows in `data/`. The second takes about a minute, with WORK a new directory: it writes the certificate of the paper and repeats one part of the search at period 62 with both programs; any part of periods 59 to 70 can be repeated this way. `sh checks/run.sh --replay WORK` checks the certificate with the second program and repeats the searches at periods 1 to 58 with both, in about 20 minutes and 1 GB of disk. The whole search at periods 59 to 70 takes about 46 processor hours; these commands do not repeat it, and its outputs are in `data/`.

The Lean proof needs about 8 GB of memory and 8 GB of disk and builds in a few minutes:

```sh
cd lean
lake exe cache get
lake build
```

`lake build` checks the proofs, the statements in `lean/Challenge.lean` and their axioms. Lean checks the deduction of the theorem from the results of the two programs, not the computations themselves; [the Lean guide](lean/README.md) says what is proved there.

## Credits

Michel Hénon introduced the map and its classical parameter values in 1976. Zbigniew Galias found all periodic orbits of period at most 30 in Hénon's trapping region in 2001, by applying an interval operator to the system of equations of a periodic orbit; our search for the orbits through the exceptional set uses that method. Ofer Biham and Wolfgang Wenzel introduced in 1989 a numerical method that finds periodic orbits from symbol sequences. Galias and Warwick Tucker conjectured in 2014 that the classical attractor is a periodic sink, located sinks at parameter values extremely close to the classical ones in 2015, and published counts of periodic orbits up to period 50, found by the method of Biham and Wenzel, which they do not treat as rigorous; our enumeration of all orbits up to period 36 confirms their counts for periods 31 to 36. Guilherme Silveira posted in March 2026 a classification of the orbits of period 31 as saddles and an interval-arithmetic study of orbits of periods 13 to 42; the paper cites both and gives our count at period 31. [Galias 2001](https://doi.org/10.1142/S0218127401003516) · [Biham and Wenzel 1989](https://doi.org/10.1103/PhysRevLett.63.819) · [Galias and Tucker 2014](https://doi.org/10.1063/1.4865110) · [Galias and Tucker 2015](https://doi.org/10.1063/1.4913945) · [Silveira, period 31](https://doi.org/10.5281/zenodo.18823975)

Before this result was posted (December 12, 2026, 12:11 UTC), contributors to the Left to Solve repository [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents) posted AI-assisted programs, with written arguments and error analyses, that exclude stable cycles (sinks) whose x-coordinates lie in a strip containing Hénon's trapping region: futurum-dev through period 56 (December 7, [#223606](https://github.com/lefttosolve2/open-math-agents/pull/223606)), the first we found to reduce a sink to a phase of its orbit with a bounded rescaled tangent solution; laurilehtinen through period 64 (December 10, [#242178](https://github.com/lefttosolve2/open-math-agents/pull/242178)); wtho704 through period 68 (December 10, [#244384](https://github.com/lefttosolve2/open-math-agents/pull/244384)); and jaykobdetar through period 102 (December 12, 02:55 UTC, [#262446](https://github.com/lefttosolve2/open-math-agents/pull/262446)). On December 15, 2026, the Left to Solve [problem page](https://lefttosolve.com/physics/p/classical-henon-map-attracting-periodic-orbit) listed no checked contributions, and we have not checked their arguments. Every periodic orbit of the map lies in that strip, and none has a multiplier ±1 (the paper, Appendix E), so the computation to period 102, if correct, gives our theorem's statement to period 102, before us. We learned of this work after posting and take nothing from it.

The computations use outward-rounded interval arithmetic, the Krawczyk operator, Arb and FLINT; the deduction of the theorem from the computations' results is formalized in Lean 4 with Mathlib. [Further credits](checks/README.md#further-credits) lists the earlier Left to Solve submissions, a partial check of one of them by gwr0-0, our reruns of three, and related work by Hruska, Arai, Arias Cantillo and coauthors, and Day, Frongillo and Treviño.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamHenonPeriodicOrbits2026,
  author       = {Graham, Peter},
  title        = {{Every periodic orbit of period at most 70 for the classical Hénon map is a saddle}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/henon-periodic-orbits-v3/results/henon-periodic-orbits}},
  doi          = {10.5281/zenodo.25262751}
}
```
