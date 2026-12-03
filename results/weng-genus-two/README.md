# Riemann hypothesis for higher-rank zeta functions of curves of genus two

[![Checks](https://github.com/6/clank-lab/actions/workflows/weng-genus-two.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/weng-genus-two.yml)

For an algebraic curve over a finite field, Lin Weng defined a zeta function that counts vector bundles of a given rank. In 2012 Weng asked whether all its zeros lie on a particular circle in the complex plane. For each genus-two curve, Zhan Shi proved this once the rank is sufficiently large. We prove it for every genus-two curve over every finite field, starting at rank one. [Algebraic curves](https://en.wikipedia.org/wiki/Algebraic_curve) · [Finite fields](https://en.wikipedia.org/wiki/Finite_field) · [Weng's question, §1.2](https://arxiv.org/abs/1202.3183) · [Shi's Theorem 33](https://hdl.handle.net/2324/7443550)

<img src="data/roots.svg" width="650" alt="Twelve reciprocal zeros of ranks one through three for a genus-two curve over the field of three elements, four on each of three concentric circles.">

For the smooth curve $y^2=x^5+x^2+1$ over the field of three elements, the four reciprocal zeros in ranks one, two and three have absolute values $\sqrt{3}$, $3$ and $3\sqrt{3}$, respectively. The rank determines the radius. [Exact finite calculations](checks/README.md)

Written proof, with Lean and computer checks; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.24781021](https://doi.org/10.5281/zenodo.24781021)

## Abstract

For a curve $X$ over a finite field $\mathbb{F}_q$, Lin Weng's zeta function of rank $n$ is a power series in $T=q^{-ns}$. For $\ell\ge0$, its coefficient of $T^\ell$ sums $(q^{h^0(X,E)}-1)/|\mathrm{Aut}(E)|$ over the semistable vector bundles $E$ on $X$ of rank $n$ and degree $n\ell$ defined over $\mathbb{F}_q$. For $n=1$ it is the usual zeta function of $X$. When $X$ has genus two it is a rational function of $T$ whose numerator has degree four. We prove Weng's Riemann hypothesis for every smooth projective geometrically connected curve of genus two over every finite field and every rank $n\ge1$: every zero of this numerator has modulus $q^{-n/2}$. Zhan Shi proved this on each fixed curve for all sufficiently large ranks. For curves of every genus, Hiroyuki Yoshida proved the rank-two case and Weng the rank-three case. Starting from the formula of Sergey Mozgovoy and Markus Reineke in the form given by Weng and Don Zagier, we show that the required estimate on the two middle coefficients holds for every genus-two curve over every finite field once $n\ge13$, and once $n\ge4$ when $q\ge64$. Direct estimates and an exact finite calculation cover the remaining ranks. Lean proves that the zeros of the numerator of the Weng–Zagier expression have modulus $q^{-n/2}$, assuming three geometric inputs and the outcome of the finite calculation. Outside Lean, we use the published theorem of Mozgovoy–Reineke and Weng–Zagier identifying this expression with the bundle sum. The calculation itself is run by Lean's executable evaluator and reproduced by two independent programs.

This work has not yet been reviewed by experts. The proofs, computations, code, Lean formalization and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

Run the two independent exact calculations and their fault tests with Python 3.10 or later. They use the standard library and take about half a minute.

```sh
python3 -B checks/verify.py --full
```

With Elan installed, run the following in the result folder. After the Mathlib cache is available, the proof and all-field replay take a few minutes and use about 3.4 GiB of memory. The Lean theorem assumes three geometric results stated in the paper and the result of the finite calculation. The public challenge file names all four hypotheses. [Lean statement](lean/Challenge.lean) · [Reproduction details](lean/README.md)

```sh
cd lean
lake exe cache get $(awk '$1 == "import" && $2 ~ /^Mathlib/ {print $2} $1 == "public" && $2 == "import" && $3 ~ /^Mathlib/ {print $3}' *.lean | sort -u)
lake build
lake env lean --run finite/Replay.lean --all
```

## Credits

Lin Weng formulated the conjecture for the pure higher-rank zeta functions Weng introduced. Joint work of Weng and Don Zagier proves it in every rank for elliptic curves. For curves of every genus, Hiroyuki Yoshida proved the rank-two case and Weng the rank-three case. For genus two, Zhan Shi's Theorem 20 and doctoral Theorem 33 establish the result in sufficiently large rank for each fixed curve. [Weng](https://arxiv.org/abs/1202.3183) · [Weng and Zagier](https://doi.org/10.1073/pnas.1912023117) · [Yoshida's appendix](https://arxiv.org/abs/1203.2305) · [Weng's Theorem 4.3](https://arxiv.org/abs/2201.03703) · [Shi's preprint](https://arxiv.org/abs/2511.06729) · [Shi's thesis](https://hdl.handle.net/2324/7443550)

Sergey Mozgovoy and Markus Reineke expressed the geometric zeta in terms of the ordinary zeta of the curve, and proved the counting miracle in every genus, which Kotaro Sugahara also proved. Weng and Zagier gave the composition and pole formulas used here and a statement of the semistable mass formula. We use Shi's formulas for the quartic to obtain a rank bound independent of the curve, then check the small-field remainder by two exact calculations. [Mozgovoy and Reineke](https://doi.org/10.5802/jep.6) · [Weng and Zagier](https://doi.org/10.1073/pnas.1912501117) · [Further credits](checks/README.md)

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamWengGenusTwo2026,
  author       = {Graham, Peter},
  title        = {{Riemann hypothesis for higher-rank zeta functions of curves of genus two}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/weng-genus-two-v1/results/weng-genus-two}},
  doi          = {10.5281/zenodo.24781021}
}
```
