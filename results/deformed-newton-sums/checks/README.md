# Checking the examples

From the result folder run `python3 checks/relations.py` with Python 3.9 or later. The program expands the normalized moments in ordinary labeled variables over the rational numbers. In weight $k$, it forms one column per partition of $k$. Separate symmetry means that one monomial coefficient per orbit suffices to compute the rank. Gaussian elimination uses exact fractions.

| Alphabet sizes | Parameters $(q,t)$ | First relation | Image rank in that weight |
| --- | --- | ---: | ---: |
| $(1,1)$ | $(2,1/2)$ | 3 | 2 of 3 |
| $(1,1)$ | $(4,1/2)$ | 4 | 4 of 5 |
| $(2,2)$ | $(2,2)$ | 9 | 29 of 30 |
| $(2,2)$ | $(2,-1/2)$ | 8 | 21 of 22 |

The first example has $qt=1$, and its first relation has degree three. The second has $qt^2=1$ with least pair $(1,2)$ outside the rank bounds. Etingof and Rains proved the series and freeness at every such two-variable point with $q\ne t^{\pm1}$. [Theorem 2.4(i)](https://arxiv.org/abs/1507.07485v1) The third has the direct equality $q=t$. Both retain the fat-hook series and its first missing rectangle. In the fourth example the least inverse exponents are $(2,2)$. The program also expands the elementary symmetric functions by Newton's identities and checks every coefficient of the displayed degree-eight polynomial. The proof for general ranks and parameters is in the [paper](../paper/paper.pdf).

## Further credits

Sergeev and Veselov’s Theorem 5.6 gives the rectangular first Macdonald relation of weight $(r+1)(s+1)$ off all positive inverse curves. It accounts for the third row of the table. Their remark after Corollary 5.7 factors the sums on $q^mt=1$ through $N=r+ms$ variables. This gives $e_{N+1}$ as a relation after rescaling the sums. Exchanging the two lists covers $m=1$ in the notation of the paper. In the rational theory, Sergeev and Veselov conjectured generic freeness over the first sums and described the analogous Jack kernel and finite-alphabet factorizations. [Macdonald kernel, Theorem 5.6](https://arxiv.org/abs/0707.3129v2) · [Rational freeness question, Section 4](https://arxiv.org/abs/math-ph/0303025v1) · [Jack kernel, Theorem 2 and Remark 2](https://arxiv.org/abs/math-ph/0307036v2)

Macdonald's *Symmetric Functions and Hall Polynomials*, second edition, Chapter VI, supplies the difference operators, scalar product and norms used in the proof. The spectral argument specializes identities between operators to points where individual Macdonald polynomials can have poles.

On $q^mt=1$ with $s=1$ and $r\ge m\ge2$, the admissible basis of Feigin, Jimbo, Miwa and Mukhin excludes any finite-variable relation through degree $N+1$ at the generic point. For $s=m=2$, $r\ge2$, the two-pair Macdonald ideal of Kasatani, Miwa, Sergeev and Veselov has least degree $(N-1)(N-3)>N+1$. In each case the unique first relation for the power sums thus comes from $e_{N+1}$ in $N$ variables. Appendix C gives the parameter translations. Kasatani developed the related representation-theoretic filtration. [Shifted diagonals, Theorem 2.4](https://arxiv.org/abs/math/0209042v1) · [Coincident root loci, Theorems 2.2, 5.2 and 7.1](https://arxiv.org/abs/math/0404079v1) · [Wheel submodules, Theorem 3.11](https://arxiv.org/abs/math/0501272v1)

Hallnäs, Langmann, Noumi and Rosengren proved kernel identities for the higher deformed operators. Theorem 4.4 of Brookner, Corwin, Etingof and Sam proves the generic rational freeness conjectured by Sergeev and Veselov. Their Conjecture 4.8 predicts the exceptional set of rational parameters. [Deformed difference operators](https://arxiv.org/abs/2105.01936v1) · [Invariant subspace arrangements](https://arxiv.org/abs/1410.5096v2)
