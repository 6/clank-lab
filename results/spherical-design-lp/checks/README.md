# Checking the signs

From the result directory, install the Python requirement and run

```sh
python3 -m pip install -r checks/requirements.txt
python3 checks/check.py
```

The default check uses rational arithmetic and outward-rounded dyadic interval arithmetic with integer endpoints. Its symbolic identities use SymPy. The finite checker itself uses the Python standard library. The paper derives the recurrences and both infinite tail bounds. [Paper, appendices C–F](../paper/paper.pdf)

1. `check_identity.py` verifies the two exceptional scalar identities and the positive-coefficient expansion supplied by `moment_certificate.py`. `check_from_definitions.py` obtains the kernel, quotient and moments independently from coordinate moments at sample parameters.
2. `check_constants.py` verifies rational inequalities for the analytic estimates, including the five long middle-degree ranges.
3. `check_finite.py` reads each row of the certificate as six integers `e a b tail first last`. The row covers every dimension from `a` to `b` inclusive, every degree from `first` to `last` inclusive and every degree from `tail` onwards. The checker enforces both the dimension partition and the join between the finite degrees and the tail. It computes the sign enclosures from the recurrences and resolves boundary zeros by exact rational division. [Certificate](../data/finite.manifest)

For $2\le e\le63$ and $e^2+2\le d\le4095$, the expected totals are 168,485 parameter pairs, 6,964 dimension intervals, 4,100,171 finite degree checks and 62 exact zeros. The simplex proves the case $e=1$ in every dimension under consideration.

## Independent implementation

On a system where GNU C++ provides native IEEE binary128 `long double` (for example GNU/Linux on AArch64), install a C++17 compiler and the GMP development headers and run `python3 checks/check.py --direct`. Allow several additional minutes. The C++ checker separately isolates all the Jacobi nodes, encloses their positive weights and the normalized Gegenbauer values with directed rounding, and computes a tail bound for each individual parameter pair. It uses the manifest only to choose which degrees to check. Exact GMP arithmetic resolves the boundary zeros. [C++ checker](independent_checker.cpp)

## Further credits

Levenshtein’s quadrature underlies the endpoint rule. Boyvalenkov, Danev and Boumova introduced the code test functions in Theorem 3.1. Nikova adapted the criterion in Theorem 4.15 and derived Corollary 4.20 from their Theorem 4.9. Theorem 4.19 gives the limit at fixed parameters, and the remark on p. 61 gives eventual nonnegativity. Nikova and Nikov’s workshop Theorem 2.2 gives the improvement criterion. [Levenshtein](https://doi.org/10.1007/BF00053379) · [Boyvalenkov, Danev and Boumova](https://doi.org/10.1109/18.532903) · [Nikova, Chapter 4](https://doi.org/10.6100/IR515726) · [Nikova and Nikov](https://www.researchgate.net/publication/2327500_Necessary_and_sufficient_conditions_for_improving_the_Delsarte_bound_for_tau-designs)

Boyvalenkov and Nikova gave polynomial improvements for some spherical designs. At strength four their bounds in dimensions three and four are 10 and 15. Yudin obtained further lower bounds by linear programming. Boumova’s Theorems 3.5.9(c) and 3.5.15 connect the adjacent endpoint rules and give the sign at degree $2e+3$. The tail proof uses the classical Laplace integral for Gegenbauer polynomials. [Boyvalenkov and Nikova, 1994](https://doi.org/10.1007/3-540-57843-9_21) · [1998, p. 155](https://www.math.bas.bg/infres/MathBalk/MB-12/MB-12-151-160.pdf) · [Yudin](https://doi.org/10.1070/IM1997v061n03ABEH000132) · [Boumova](https://doi.org/10.6100/IR552987) · [NIST DLMF, Eq. 18.10.4](https://dlmf.nist.gov/18.10.E4)

Uchral Nyam-Osor’s computational work gives lower bounds from three-point constraints and exclusions for specified cardinalities. These can address existence questions left open by two-point optimality. [Three-point linear program](https://doi.org/10.5281/zenodo.23615048) · [New lower bounds](https://doi.org/10.5281/zenodo.24021605)
