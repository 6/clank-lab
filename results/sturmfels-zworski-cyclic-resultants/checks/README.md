# Independent kernel check

After [building the Lean project](../lean/README.md), run the following from the directory containing `checks` and `lean`. The replay needs elan, Python 3, curl, tar, sha256sum and a network connection to fetch the pinned lean4export source and Nanoda toolchain.

```sh
sh checks/check-kernel.sh
```

The script uses [lean4export](https://github.com/leanprover/lean4export) to extract `SZ.recovery` and the declarations on which it depends. It checks that the export contains the proof bodies of the main result and its principal lemmas. [Nanoda](https://github.com/ammkrn/nanoda_lib) from the Lean 4.35.0 toolchain rechecks the exported proof with only the three standard Lean axioms permitted. The script also replaces the final theorem's proof with its proposition and requires Nanoda to reject that file with a type error.

## References

- Christopher J. Hillar and Lionel Levine, *Polynomial recurrences and cyclic resultants*, Proceedings of the American Mathematical Society 135 (2007), 1607–1618. Conjecture 1.2 records the prediction of Bernd Sturmfels and Maciej Zworski. Theorem 1.1 proves the generic bound of `2 * 3^g` cyclic resultants in the monic reciprocal case. [Paper](https://doi.org/10.1090/S0002-9939-06-08672-2)
- Shiva Chidambaram and Timo Keller, *Point counts of abelian varieties over finite fields determining their zeta function* (2026). Page 2 of version 2 states the generic reciprocal prediction with `g + 1` cyclic resultants. Their Theorem 1.1 proves recovery from `g` point counts for abelian varieties over sufficiently large finite fields. [Preprint, version 2](https://arxiv.org/abs/2606.28989v2)
- David Fried, *Cyclic resultants of reciprocal polynomials*, in Holomorphic Dynamics, Lecture Notes in Mathematics 1345 (1988), 124–128. Fried proved recovery from the absolute values of the full nonzero cyclic-resultant sequence for real reciprocal polynomials of even degree with positive leading coefficient. [Paper](https://doi.org/10.1007/BFb0081399)
- Christopher J. Hillar, *Cyclic resultants*, Journal of Symbolic Computation 39 (2005), 653–669. This work establishes reconstruction from the full sequence in the generic setting and describes ambiguities for general polynomials. [Paper](https://doi.org/10.1016/j.jsc.2005.01.001)
- Kiran S. Kedlaya, *Quantum computation of zeta functions of curves*, Computational Complexity 15 (2006), 1–19. Section 9 of the preprint proves recovery for a class of reciprocal polynomials with arithmetic hypotheses. [Preprint](https://arxiv.org/abs/math/0411623)
- Taro Hayashi and Ryoichi Suzuki, *Optimal Sample Complexity for Genus-Two Zeta Functions from Noisy Random Euler Products* (2026). Their observation model uses noisy random Euler products for genus-two curves. [Preprint](https://arxiv.org/abs/2611.16358)
