# Lean statements and hypotheses

[Challenge.lean](Challenge.lean) states the paper’s theorem as the proposition `SphericalDesignLP.FisherOptimality`. It defines the normalized Gegenbauer recurrence, the Fisher number, and admissibility for finitely supported real coefficients. The two conclusions are an upper bound for every auxiliary polynomial and the existence of one supported through degree $2e$ that attains it. Two unit tests check the Fisher number 27 and the value $P_2(1/4)=-1/8$ in ambient dimension six. The proof of the concrete proposition is the hand argument and the finite certificate in the paper. The Lean project states it without a theorem assembling the conditional results below. [Theorem and appendices](../paper/paper.pdf)

| Lean conclusion | Inputs established in the paper |
| --- | --- |
| `RadauLP.Inputs.main_of_inputs` bounds every admissible ratio and constructs a maximizing square. | Any real polynomial basis with $\deg P_j=j$ and $P_j(1)=1$, and positive Radau quadrature with nodes in the interval, the specified endpoint weight, exactness through $2e$ and nonnegative higher moments. [RadauLP.lean](RadauLP.lean) |
| `Nikova.long_middle_positive_of_spectral_bounds` proves positivity of the coefficient sum for $k\ge16$, including its infinite tail and all five numerical ranges. | The coefficient representation, weighted summability, moment envelope and spectral bounds on the logarithm of the quotient. [MiddleDegree.lean](MiddleDegree.lean) |
| `NikovaTail.laplace_power_bound` and `NikovaTail.pole_plus_interior_pos_of_laplace` bound a complex integral and give strict positivity for $\ell\ge4e$, $e\ge2$. | The spherical-coordinate law, normalized Laplace integral, support, positive quadrature data, and numerical envelopes for the two moments. [TailCore.lean](TailCore.lean) · [TailIntegral.lean](TailIntegral.lean) |

The hand argument supplies the concrete quadrature and endpoint mass, Jacobi interlacing and spectral estimates, the power-series identity, short degrees and the spherical moment envelopes. The smaller dimensions have their own exact certificate. [Certificate](../checks/README.md)

From this directory, with elan and Git installed, run

```sh
lake exe cache get RadauLP.lean MiddleDegree.lean TailCore.lean TailIntegral.lean
lake build
```

The toolchain is Lean 4.34.0. The Lake manifest pins Mathlib to [5ed2965](https://github.com/leanprover-community/mathlib4/commit/5ed2965256430c3649e86755f9576b54eca72435). The build checks that the four conditional theorems use only `propext`, `Classical.choice` and `Quot.sound`.
