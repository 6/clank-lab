# Reproduce the finite checks

Run the commands below in the result directory. Python 3 uses only its standard library. Use Singular with its standard elim.lib library. The reference run used Singular 4.4.1, conda-forge package singular-4.4.1.5-pl5321h5343e90_2 for linux-aarch64 (package SHA-256 0a32ebbe41a4c4040386f0436de8a3811feba9d5a55563f9b8bc7c9ea875c38e). Set SINGULAR to the path of the executable if needed. Allow about six minutes with the 60-second auxiliary elimination limit.

```sh
python3 -I checks/classification.py "${SINGULAR:-Singular}" 5 60 > classes.txt
python3 -I checks/construction.py classes.txt > construction.txt
sha256sum classes.txt construction.txt
sed -n '/^n=/s/ elim=.*//p' classes.txt | sha256sum
```

| Output | SHA-256 |
| --- | --- |
| All classification lines and the total, reference run | a98719d83599aedfc05fa3379f07312c0e192004c67466b584e0b76b1dfa6225 |
| Construction and small-graph screen | 3417dfb39e75074475b42dbf9121006aa96e6754e755fcbffbad0a6e4d4c96db |
| Classification rows with the auxiliary timing field removed, final command | 4f0e8e27fd8c849f0dd7de1741a443d8b28b5eba545b170c1e59a6bcf0b9df65 |

The wrapper runs both scripts and checks the class total. The auxiliary test independently eliminates edge coefficients and noise variances from the structural equations. It agreed in 338 cases and timed out in four. Its time limit applies separately to each class. Hardware and load can therefore change the first hash. All primary ideal computations must finish.

## Covariance ideals

The checker enumerates every forward-edge mask in a topological order and identifies graphs under all vertex permutations. The numbers of classes for one through five vertices are 1, 2, 6, 31 and 302. Their toric counts are 1, 2, 6, 24 and 123. For each graph the script computes a reduced Gröbner basis over the rationals. It checks that all basis elements are binomials or structural zero variables exactly when every nonadjacent pair has a separator of size at most one. It also compares ideals by reduction in both directions whenever every supported pair has a unique shortest trek. In all 342 cases toricity agrees with existence of that map and equality of ideals. There are 178 graphs with a shortest-trek map and 156 with equality. The separator computation uses the undirected moral graph of the ancestors of the endpoints and conditioning set.

Here is the saturation argument underlying the primary computation. For vertex $j$ with parent set $P$, invert the parent principal minor and recover its regression coefficients from $\Sigma_{PP}^{-1}\Sigma_{Pj}$. Each earlier nonparent $i$ must satisfy $\sigma_{ij}=\Sigma_{iP}\Sigma_{PP}^{-1}\Sigma_{Pj}$. Clearing denominators gives the determinant with row list $(P,i)$ and column list $(P,j)$. On the open set where all parent minors are invertible, adding column $j$ in topological order freely adjoins the parent covariances and diagonal and determines every other entry of that column. Equivalently the recovered regression coefficients and residual variance reconstruct the whole covariance matrix on this chart. The localized quotient is a localization of a polynomial ring, and the chart contains the identity covariance. Contracting to the full ring by saturation gives the prime model ideal. Empty parent minors equal one. All equations have rational coefficients, and extending scalars to the complex numbers preserves the computed reduced basis.

## Subdivision witnesses

The second checker enumerates all simple treks, tests the separator criterion for nonadjacent pairs, checks triangle-freeness, deletes every singleton and edge clique, and deletes every subset of sinks. It tests the proposed grid branch sets for connectivity, disjointness and each required adjacency.

| Base | Vertices after subdivision | Supported off-diagonal pairs | Sink subsets |
| --- | ---: | ---: | ---: |
| Petersen | 25 | 92 | 64 |
| Heawood | 35 | 126 | 128 |
| Nine-index grid example | 45 | 162 | 512 |

Every toric class through five vertices passes at least one necessary signature in the small-graph screen (with complete graphs handled separately). Passing such a screen does not establish a valid recursive decomposition. The general graph obstruction and the separator equivalence have written proofs in the paper.

## Negative controls

Each of the following commands is expected to exit unsuccessfully. In order they permit two conditioning vertices, substitute a longest trek, turn all midpoints into sources, and use a base with a four-cycle. The checks respectively detect a false toric classification, unequal ideals, a separating sink set and multiple treks.

```sh
python3 -I checks/classification.py "${SINGULAR:-Singular}" 4 2 sep2
python3 -I checks/classification.py "${SINGULAR:-Singular}" 4 2 longest
python3 -I checks/construction.py allsource
python3 -I checks/construction.py k33
```

## Further credits

Sullivant's Proposition 2.3 gives the simple-trek parametrization. Sullivant, Talaska and Draisma's Proposition 2.2 gives the Gaussian rank test, Theorem 2.4 states the independence criterion, and Theorem 2.8 characterizes rank constraints by trek separation. Lauritzen explains directed separation in §3.2.2 of *Graphical Models*. Spirtes, Glymour and Scheines give Gaussian completeness in Theorem 3.5 (p. 47) of the second edition of *Causation, Prediction, and Search*. [Trek separation](https://doi.org/10.1214/09-AOS760) · [Spirtes, Glymour and Scheines](https://mitpress.mit.edu/9780262527927/causation-prediction-and-search/)

The reduced-basis test uses Proposition 1.1 and Corollary 2.6 of Eisenbud and Sturmfels. Boege, Kubjas, Misra and Solus give a saturation theorem in Theorem 4.7 for Gaussian DAGs, including colored models. Garrote-López, Kushnerchuk and Solus give a sufficient poset criterion for toricity up to linear change in Theorem 4.33 and treat constant-colored directed trees in Proposition 6.1 of their companion paper. [Binomial ideals](https://doi.org/10.1215/S0012-7094-96-08401-X) · [Gaussian DAG saturation](https://arxiv.org/abs/2404.04024) · [Poset parametrizations](https://arxiv.org/abs/2607.17777v1) · [Directed trees](https://arxiv.org/abs/2608.08325v1)
