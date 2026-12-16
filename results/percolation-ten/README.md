# The triangle condition for nearest-neighbor bond percolation in ten dimensions

[![Checks](https://github.com/6/clank-lab/actions/workflows/percolation-ten.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/percolation-ten.yml)

In [bond percolation](https://en.wikipedia.org/wiki/Percolation_theory), each link between neighboring lattice sites is independently kept with the same probability. At the threshold for an infinite cluster, how common are large clusters? In 1990, [Hara and Slade](https://doi.org/10.1007/BF02108785) recorded the prediction that a sum called the triangle diagram stays finite above six dimensions. [Fitzner and van der Hofstad](https://doi.org/10.1214/17-EJP56) reached eleven dimensions and higher in 2017. We prove finiteness for nearest-neighbor bond percolation in ten dimensions (dimensions seven through nine remain open). By the triangle criterion of Aizenman, Newman and Barsky, the chance that a given site belongs to a cluster of at least $n$ sites is then proportional to $1/\sqrt{n}$ up to constant factors.

Computer-assisted; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25306699](https://doi.org/10.5281/zenodo.25306699)

## Abstract

We prove the critical triangle condition for independent nearest-neighbor bond percolation on $\mathbb{Z}^{10}$. By the theorem of Barsky and Aizenman, the probability that the critical cluster of the origin has at least $n$ sites is then of order $n^{-1/2}$. Hara and Slade proved the triangle condition in sufficiently high dimensions (later announcing $d\ge19$), and Fitzner and van der Hofstad proved it for $d\ge11$; dimensions $7$, $8$ and $9$ remain open. Instead of the lace expansion, we track how fast the reciprocal of the expected cluster size $\chi(p)$ decreases as edges open at constant rate. If this rate stays bounded away from zero up to $p_c$, a smoothed four-point loop diagram has finite integral and so does the triangle sum, reducing the proof to a polynomial inequality and path-counting estimates at $p=1/19$. Two independent programs verify the finite inequalities by exact arithmetic and rigorous outward rounding.

This work has not yet been reviewed by experts. The proof, computations, code and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

Use Python 3.10 or newer with the standard library. Allow a few minutes for both computations on one core. From this directory run

```bash
python3 -B checks/verify.py
```

Each program prints PASS on success. They verify the finite inequalities. The paper proves the reduction to those inequalities, including the random cluster exposures and infinite-volume limits.

## Credits

Takashi Hara and Gordon Slade used the lace expansion to establish the triangle condition in sufficiently high dimensions for nearest neighbors (later announcing $d\ge19$) and above six dimensions for sufficiently spread-out bonds. Robert Fitzner and Remco van der Hofstad obtained an infrared bound for nearest neighbors in dimensions eleven and higher. [Arthur Blanc-Renaudie](https://arxiv.org/abs/2609.20764) proved a competing semi-decidability criterion reducing critical two-point asymptotics for $d>6$ to an explicit pointwise bound at one subcritical parameter with sufficiently large susceptibility. We reach ten by estimating how quickly the inverse susceptibility can change and verifying an explicit integrated and Fourier criterion at $p=1/19$.

Michael Aizenman and Charles Newman, and David Barsky and Aizenman, derived mean-field consequences of the triangle condition. [Tom Hutchcroft](https://doi.org/10.1007/s10955-022-02967-7) gives upper bounds with explicit constants in terms of the triangle diagram. We use sharpness due to Aizenman and Barsky and to Mikhail Menshikov, in the form proved by [Hugo Duminil-Copin and Vincent Tassion](https://doi.org/10.1007/s00220-015-2480-z). We also use the Harris–FKG inequality, the van den Berg–Kesten inequality and Russo’s formula. See [Further credits](checks/README.md#further-credits) for recent work on these models.

License: Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamPercolationTen2026,
  author = {Graham, Peter},
  title = {{The triangle condition for nearest-neighbor bond percolation in ten dimensions}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/percolation-ten-v2/results/percolation-ten}},
  doi          = {10.5281/zenodo.25306699}
}
```
