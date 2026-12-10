# A sharp lower bound for diameters of type-B reduced-word graphs

[![Checks](https://github.com/6/clank-lab/actions/workflows/type-b-word-diameter.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/type-b-word-diameter.yml)

A [signed permutation](https://en.wikipedia.org/wiki/Hyperoctahedral_group) rearranges a list and can change the signs of its entries. One can reach it by swapping neighboring entries and flipping the sign of the first entry. There are often many shortest ways to do this. A braid move changes one such sequence into another. In 2009 Victor Reiner and Yuval Roichman asked how many moves the furthest two sequences need. Their proposed lower bound counts intersections of mirrors in the geometry of signed permutations. Building on their distance bound and Christian Gaetz and Yibo Gao's pattern method, we prove that at least one third of this count is always needed. Equality occurs for the list $(-3,-2,-1)$. [Reiner and Roichman](https://arxiv.org/abs/0906.4768) · [Gaetz and Gao](https://doi.org/10.1090/proc/15912)

Computer-assisted; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25059085](https://doi.org/10.5281/zenodo.25059085)

## Abstract

For a signed permutation $w$, let $G(w)$ be the graph of reduced words joined by braid moves. Reiner and Roichman conjectured that its diameter lies between $|L_2(w)|/3$ and $|L_2(w)|$. Here $L_2(w)$ consists of the codimension-two flats of the type-$`B`$ reflection arrangement for which every containing hyperplane separates the fundamental chamber $C$ from $wC$. We prove the lower bound in every rank. Their rank-three example attains equality. The upper bound remains open.

Reiner and Roichman showed that the distance between two reduced words is at least the number of flats where their galleries cross the containing hyperplanes in opposite orders. Gaetz and Gao proved the type-$`A`$ lower bound $|L_2(w)|/2$ and a type-$`B`$ bound of $|L_2(w)|/4$ minus half the occurrence counts of two signed patterns. We give four galleries whose crossing orders at each flat depend only on the signed pattern on the coordinates supporting it. Each flat uses at most four coordinates. A finite check shows that three pairs of galleries differ in order on at least $|L_2(w)|$ flats in total, counting a flat once per pair. Each pair contributes at most the diameter.

This work has not yet been reviewed by experts. The proofs, computations, code and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

From this directory, run the following command with Python 3.10 or later. It takes a few seconds, uses the standard library and tests all 440 signed patterns with exact arithmetic. The written proof shows why these patterns suffice in every rank. The checks directory gives the expected totals and a change to the certificate that makes the check fail. [Check details](checks/README.md)

```sh
python3 checks/check_galleries.py
```

<img src="data/commuting-paths.svg" width="630" alt="After the same two steps, flipping the first sign and swapping the last two entries may be taken in either order. Both paths then reach the same list.">

In Reiner and Roichman's sharp example, both sequences start with 01 and end with 10. The diagram shows the moves between them. Interchanging the middle steps is the single braid move between the two shortest sequences.

## Credits

Victor Reiner and Yuval Roichman posed the type-B conjecture, gave the sharp three-letter example, and proved that each disagreement about the order of crossings around a codimension-two flat forces a move. Christian Gaetz and Yibo Gao proved the lower bound for ordinary permutations. They compared words through the small patterns a permutation contains, isolated the signed lower inequality as a question, and used Rodica Simion's signed patterns to obtain their partial lower bound. [Reiner and Roichman](https://arxiv.org/abs/0906.4768) · [Gaetz and Gao](https://doi.org/10.1090/proc/15912)

We use the crossing-order bound for three pairs of paths. Two choices of coordinates give paths for which deleting entries from a signed permutation preserves the comparisons. The checker uses Python's exact fractions and integer arithmetic to test each signed pattern. OpenAI and Anthropic models contributed to the mathematics, code and text under the author's direction. [Further credits](checks/README.md#further-credits)

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamTypeBWordDiameter2026,
  author       = {Graham, Peter},
  title        = {{A sharp lower bound for diameters of type-B reduced-word graphs}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/type-b-word-diameter-v1/results/type-b-word-diameter}},
  doi          = {10.5281/zenodo.25059085}
}
```
