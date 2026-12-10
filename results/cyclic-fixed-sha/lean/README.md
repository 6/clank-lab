# What Lean checks

[Challenge.lean](Challenge.lean) states the checked implications. The abstract fields in those statements stand for the cyclic fields in [the paper](../paper/paper.pdf). Groups are represented by lists of the exponents of their cyclic factors, up to permutation. The Lean results use core Lean and their axiom reports allow only `propext`, `Classical.choice` and `Quot.sound`. Run `lake build` here to reproduce the checks.

## Hypotheses in the conditional theorems

| Field of `Inputs` | Arithmetic hypothesis |
| --- | --- |
| `prime` | The integer $p$ is prime. |
| `select` | The tame-prime construction supplies one prime for each pair of factors. |
| `fieldData` | For $n>t$, the field $L_n$ cut out by the product character is cyclic, totally real, and of degree $p^n$. It has the prescribed good tame support and is totally ramified at $p$. |
| `ordinary`, `nonanomalous`, `symbolUnit` | The reductions of $a_p$, $a_p-1$ and the modular symbol value $c$ are nonzero. |
| `initial`, `first`, `step` | The Hecke calculation supplies the initial values and recurrence for modular-symbol sums modulo $p$. |
| `pureFromSymbols` | Birch–Stevens and evenness turn the nonzero primitive differences into nonzero central values for powers with trivial tame part. |
| `exceptions` | Rohrlich supplies a finite list containing the orders of the exceptional characters for each choice of tame support. |
| `factor`, `kato` | Artin factorization gives analytic rank zero. Kato gives finiteness of the Mordell–Weil group and of the $p$-primary Tate–Shafarevich group. |
| `descent`, `wild` | Local norm descent identifies the fixed and local lists. The norm at $p$ is onto in the constructed fields. |
| `localNormType`, `width` | The tame prime for $(a,b)$ gives cyclic factors of exponents $a,b$, with the factor at $b=0$ trivial. Every tame prime in the comparison class contributes at most two factors. |

The CM statement uses `select` with pairs of equal exponents and replaces `width` with `squareLocal`. This hypothesis says that each field in the comparison class has a local type formed by doubling a list whose length is at most the number of tame primes. [CmSquare.lean](CmSquare.lean) checks the two matrix calculations separately.

## Field and character data

In `Objects`, `blocks` lists the pairs of cyclic-factor exponents of a chosen set of tame primes, `primeSupport` lists those primes, `tameOrderExponent` records the base $p$ logarithm of the order of the tame character, and `diagonal` gives the field $L_n$.

For an abstract field, `logDegree` is the base $p$ logarithm of its degree. The fields `tameCount` and `tameSupport` give the number and list of primes ramified away from $p$. The predicates `cyclicReal`, `goodSupport`, `totalAtP` and `wildNormOnto` express a totally real cyclic extension of degree a power of $p$, no ramification at the bad primes, total ramification at $p$, and surjectivity of the norm at $p$, respectively. The predicates `rankZero`, `finiteMW` and `finitePrimarySha` record analytic rank zero and the two finiteness conclusions. The lists `fixedType` and `localType` encode the cyclic factors of the fixed group and the sum of local norm quotients. The predicate `centralNonzero` records nonvanishing for a character power at the specified primes and level.
