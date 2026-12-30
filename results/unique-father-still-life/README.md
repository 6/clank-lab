# A finite still life solving two strong variants of Conway's unique father problem

[![Checks](https://github.com/6/clank-lab/actions/workflows/unique-father-still-life.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/unique-father-still-life.yml)

In [Conway's Game of Life](https://en.wikipedia.org/wiki/Conway%27s_Game_of_Life), a [still life](https://en.wikipedia.org/wiki/Still_life_(cellular_automaton)) is a finite nonempty pattern of live cells that stays unchanged from one generation to the next. In 1972, John Conway asked whether a still life can have only itself as a one-step predecessor, ignoring distant fading debris. In [2022](https://doi.org/10.4230/LIPIcs.ICALP.2022.131), Ville Salo and Ilkka Törmä constructed a finite still life containing a forced interior subpattern that appears in every whole-plane predecessor, while leaving open whether all live cells of the still life, or all integer lattice points in their convex hull, can be forced in every predecessor. Building on their formulation and self-forcing *kynnös* agar, we construct an explicit fourfold-rotationally symmetric non-strict still life of 444 live cells inside a 38-by-38 box whose every whole-plane predecessor agrees with it on all 444 live cells and all 588 dead lattice points in its convex hull, settling both open variants.

Computer-assisted; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25792761](https://doi.org/10.5281/zenodo.25792761)

<img src="data/still_life_444.svg" alt="The 444-cell fourfold-rotationally symmetric still life in dark blue, its 588 forced dead convex-hull cells in light blue, its 12-vertex convex hull boundary in red, and the padded image and preimage windows." width="650">

## Abstract

In 1972, John Conway asked whether Conway's Game of Life admits a finite still life whose only predecessor is itself up to distant fading debris, and Ville Salo and Ilkka Törmä later proved a subpattern version while leaving open whether every live cell, or every lattice point in the convex hull of the live cells, can be forced in every whole-plane predecessor. We resolve both open strengthenings affirmatively by constructing an explicit fourfold-rotationally symmetric finite still life of 444 live cells inside a $38 \times 38$ bounding box. For every whole-plane configuration (finite or infinite) whose one-step Game of Life image equals this still life, every one of its 444 live cells must already be live and every one of the 588 dead lattice points in its convex hull must already be dead. Separate Python code verifies stability and the convex hull directly, while the forcing assertions reduce to a finite window with free exterior boundary whose Boolean constraint systems are refuted by DRAT proofs verified by DRAT-trim. The configuration is a non-strict still life, so it does not settle the corresponding question for island-strict still lifes.

This work has not yet been reviewed by experts. The proofs, computations, code and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

Python 3.12 or later (standard library only), C and C++ compilers, `make`, `curl`, `sha256sum`, `tar`, and HTTPS access are required; [checks/tools.txt](checks/tools.txt) lists the pinned upstream sources. From this folder, run:

```sh
make -C checks verify
```

The command downloads and builds pinned CaDiCaL and DRAT-trim in a temporary directory, audits both local Game of Life encodings on all 1,024 single-cell states, checks stability, rotational symmetry, RLE agreement, the four non-strictness splits, the hull-only example, the convex hull, and both paper tables directly, calibrates on the 2-by-2 block (direct whole-plane 3-cell predecessor check plus local SAT calibration), generates and DRAT-verifies all four unsatisfiability proofs for both variants, and runs deliberate corruption controls that must fail. Allow about two to three minutes. The [checking notes](checks/README.md) detail what the SAT certificates cover and what separate code checks.

The passage headed "Connecting step" in the paper is a short linking argument. It was read in review, before the last fixes, by an AI model from a different company than the one whose model wrote it, or by a separate AI session that had no part in writing it, not by machine proof. Every theorem of our own is checked by exact certificates verified by make -C checks verify in the build job; none is proved in Lean. In review, before the last fixes, an independent AI reader compared the main result's wording with its certificate.

Specifically, direct Python evaluation verifies Theorem 1(a) (still-life stability and population 444) and the convex-hull count (1,032 = 444 + 588), DRAT-trim verifies the four SAT unsatisfiability proofs behind Theorem 1(b) and (c), and Connecting step 1 links those finite-window refutations to every whole-plane predecessor.

## Credits

The unique father problem was posed by John H. Conway in *Lifeline* (1972) and restated in a 1992 email to Dean Hickerson. This work builds directly on Ville Salo and Ilkka Törmä's [*What can oracles teach us about the ultimate fate of life?*](https://doi.org/10.4230/LIPIcs.ICALP.2022.131), which proved the subpattern version using the *kynnös* agar and explicitly formulated both stronger variants settled here. We also credit ConwayLife forum contributors for weak-form population reductions, Matthias Merzenich's [January 2022 discussion](https://conwaylife.com/forums/viewtopic.php?p=142094) on formalizing a "complete" still life, and [LifeWiki](https://conwaylife.com/wiki/Problem) for documenting open problems. Our claim is limited to the two precise Salo–Törmä variants, and separately this non-strict still life does not establish the island-strict case.

Unsatisfiability proofs are generated with [CaDiCaL](https://github.com/arminbiere/cadical) by Armin Biere and collaborators and verified with [DRAT-trim](https://github.com/marijnheule/drat-trim) by Nathan Wetzler, Marijn J. H. Heule, and Warren A. Hunt, Jr. Additional references appear in [Further credits](checks/README.md#further-credits). Apache-2.0 (see the repository's LICENSE), except the third-party material listed in [THIRD_PARTY.md](THIRD_PARTY.md).

## Cite

```bibtex
@misc{GrahamUniqueFatherStillLife2026,
  author       = {Graham, Peter},
  title        = {{A finite still life solving two strong variants of Conway's unique father problem}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/unique-father-still-life-v1/results/unique-father-still-life}},
  doi          = {10.5281/zenodo.25792761}
}
```
