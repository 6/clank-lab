# Reproducing the checks

The two certificate programs use only the standard library. Run these commands from the result directory with Python 3.8 or later.

```sh
python3 -I checks/check_local.py
python3 -I checks/independent_local.py
```

The curve 11a1 has equation $y^2+y=x^3-x^2-10x-20$. At $p=3$, below the theorem's range, the rows illustrate the local pairs $(2,1)$, $(2,0)$ and $(2,2)$ in that order. Here $C_m$ denotes a cyclic group of order $m$.

| Prime $q$ | Points on the reduced curve | $E(\mathbb F_q)/9E(\mathbb F_q)$ |
| ---: | ---: | --- |
| 523 | 540 | $C_9\oplus C_3$ |
| 613 | 630 | $C_9$ |
| 62497 | 62370 | $C_9\oplus C_9$ |

The first program counts the points, checks the given generators on the curve, enumerates their subgroup and compares its size with the full power of three dividing the point count. The second completes the square in the curve equation and samples points with a fixed seed until the subgroup has that certified size. It recovers the exponents from the kernels of multiplication by powers of three and checks the quotient size from the image of multiplication by nine.

At $q=523$, an order-nine point $P$ and an order-three point $Q$ must generate 27 points to certify the first row. Substituting $3P$ for $Q$ preserves both point orders and reduces the generated subgroup to nine points. Both commands below deliberately exit with status 1. The first reports nine points where 27 are required. The second prints the sizes of both subgroups before rejecting the dependent pair.

```sh
python3 -I checks/check_local.py --mutate
python3 -I checks/independent_local.py --witness523
```

For the Lean checks, run `lake build` in [lean](../lean) using the version in [lean-toolchain](../lean/lean-toolchain). The [challenge](../lean/Challenge.lean) checks the theorem's type, three small examples and the axiom reports. Lean assumes the initial values $T_0=c$, $T_1=(a_p-1)c$ and the recurrence $T_{m+2}=a_pT_{m+1}$ modulo $p$. From them it proves the closed form and the nonvanishing of each primitive difference $T_m-T_{m-1}$ for $m\ge2$ when $a_p$, $a_p-1$ and $c$ are units. It also proves the character-power orders, optimal pairing and prime-count lower bound. The theorem then deduces the fixed support, the fields in all sufficiently large degrees and minimality from explicit arithmetic hypotheses. The [paper](../paper/paper.pdf) proves those hypotheses. The three numerical examples certify only the local groups in the table.

The module [CmSquare](../lean/CmSquare.lean) proves the two matrix calculations for curves with complex multiplication over the integers. If $p^k$ divides $\alpha\beta-1$, then for each $j\le k$, $p^j$ divides $\alpha-1$ exactly when it divides $\beta-1$, so a diagonal Frobenius of determinant one has a square fixed module. For an odd prime $p$, an antidiagonal matrix with $-xy=q$ and $p\mid q-1$ fixes no nonzero vector modulo $p^k$. The module also proves that one prime for each cyclic factor of $B$ packs to the doubled list of exponents, and that a list of odd length is never doubled. Its theorem `cm_main_of_inputs` deduces Corollary 3 (realization of every $B\oplus B$ on as many tame primes as $B$ needs generators, minimality, and the square obstruction) from the same kind of stated arithmetic inputs as `main_of_inputs`, which gives Corollary 2. The square shape of every local term is one of those inputs (`squareLocal`); the two matrix lemmas support it on paper but are not connected to it in Lean. Theorem 1 itself, the description of all fixed groups through the Galois image, is a written proof and is not formalized. The challenge states both corollaries and checks the axioms of the new declarations.

## The Frobenius statistics

The counts in Appendix C of the paper illustrate local terms only, below the theorem's range. They come from three programs. Two use PARI/GP 2.17.2 through the Python package pinned in [requirements.txt](requirements.txt). The third uses only the standard library. Together they take a few seconds.

```sh
python3 -m pip install -r checks/requirements.txt
python3 -I checks/frobenius_types.py
python3 -I checks/first_primes.py
python3 -I checks/sl2_types.py 7 1
```

The first program counts the types $(s,s')$ of $E(\mathbb F_q)/p^kE(\mathbb F_q)$ for good primes $q\le 2\cdot10^6$ with $q\equiv1 \bmod p^k$ and $k\le2$, on the curve of conductor 121 at $p=7$ and on $y^2=x^3-x$ at $p=5$ and $p=13$. It reports every type for the curve with complex multiplication as a square. The second finds the smallest primes giving each type quoted in the paper. The third enumerates $\mathrm{SL}_2(\mathbb Z/p^k\mathbb Z)$ and prints the exact proportions of fixed-module types; with arguments `7 2` it takes under a second.

## Rebuilding the paper

From the result directory, the following commands reproduce the bundled PDF with pdfTeX 1.40.28 from TeX Live 2025 (Debian). The timestamp is midnight UTC on the paper's date. The two passes resolve the cross-references, and the last command compares the PDFs byte for byte.

```sh
cd paper
out=$(mktemp -d)
export SOURCE_DATE_EPOCH=1796083200 FORCE_SOURCE_DATE=1
pdflatex -halt-on-error -interaction=nonstopmode -output-directory="$out" paper.tex
pdflatex -halt-on-error -interaction=nonstopmode -output-directory="$out" paper.tex
cmp paper.pdf "$out/paper.pdf"
```

## Prior work and arithmetic inputs

Serre's Théorème 2 (1972) gives the full mod $p$ image for curves without complex multiplication and all but finitely many $p$, and Cojocaru, with an appendix by Kani, bounds the exceptions effectively in terms of the conductor. Serre's lemma in IV-23 of *Abelian ℓ-adic representations and elliptic curves* lifts this to the full $p$-adic image. Deuring's criterion gives the splitting of $p$ in the field of complex multiplication at ordinary primes. Cassels proved that the Cassels–Tate pairing of an elliptic curve is alternating, which makes a finite primary Tate–Shafarevich group a square. Lubin and Rosen's Theorem 1 gives the ordinary formal norm quotient used at $p$, and PARI/GP 2.17.2 computed the Frobenius statistics. We know of no earlier reference for Corollary 3; its proof is an elementary matrix calculation, and it may well be known to experts. [Cassels](https://doi.org/10.1515/crll.1962.211.95) · [Lubin–Rosen](https://doi.org/10.1016/0021-8693(78)90271-5) · [PARI/GP](https://pari.math.u-bordeaux.fr/) [Serre 1972](https://doi.org/10.1007/BF01405086) · [Cojocaru](https://doi.org/10.4153/CMB-2005-002-x) · [Deuring](https://doi.org/10.1007/BF02940746)

Ray's Theorem 4.7 and Remark 4.8 give full primary vanishing for a density-one set of primes on a fixed non-CM rank-zero curve with finite base Tate–Shafarevich group. Ray's Proposition 5.7 shows that at Ray's primes a ramified good $q\ne p$ with $p\mid |E(\mathbb F_q)|$ forces nonzero primary classes if the rank stays zero and the ramified primes away from $p$ are good. Ray's Theorem 5.2 gives Selmer growth under residual surjectivity. Corollary 5.5 gives nonzero primary classes in degree $p$ for $p\ge7$ assuming the David–Fearnley–Kisilevsky conjecture. The numbering is that of the second arXiv version. [Ray, numbered version](https://arxiv.org/abs/2109.00830v2) · [Published paper](https://doi.org/10.1007/s11139-023-00701-9)

Mazur and Rubin's Theorem 1.2, with an appendix by Larsen, gives stability of rational points at a positive-density set of primes for simple abelian varieties with all geometric endomorphisms defined over the base. Fischer and Nordentoft's Theorem 1.1 proves rank stability for prescribed abelian Galois groups with sufficiently large prime divisors. Their orderly primes (Definition 2.1 and the proof of Theorem 5.3), as in Kriz and Nordentoft's Definition 4.1, exclude eigenvalue one on $E[p]$. Ray's Definition 4.12 does likewise. Our tame primes have prescribed fixed subgroups on $E[p^a]$. [Mazur–Rubin](https://arxiv.org/abs/1503.04642) · [Fischer–Nordentoft](https://arxiv.org/abs/2606.31646) · [Kriz–Nordentoft, v3](https://arxiv.org/abs/2310.20678v3)

The proof of González–Avilés's Theorem 4.4 gives the descent sequence used for the fixed group. Condition (A) follows from the Mordell–Weil order prime to $p$, and the real-place obstruction in (B) is 2-primary. González–Avilés's later work treats norm and capitulation. Brau's Theorem 1.2 treats cyclic degree $p$ for semistable curves with trivial base $p$-Selmer group and good reduction at all primes above $p$. Proposition 5.9(i) gives the ordinary non-anomalous norm case in degree $p$. [González–Avilés on invariant classes](https://arxiv.org/abs/math/9804163) · [Norm and capitulation](https://arxiv.org/abs/1803.03574) · [Brau](https://arxiv.org/abs/1401.3304)

Vavasour and Wuthrich's Lemmas 28 and 37 and Proposition 29 give the descent sequence. Propositions 9 and 15 compute the good tame factors. Proposition 11 and Corollary 12 give surjectivity at a totally ramified ordinary non-anomalous prime above $p$. Their Theorem 2 already gives a lower bound for nonzero primary growth from ramified primes in cyclic degree $p$ when the primitive twist has nonzero central value. The paper is to appear in *Algebra & Number Theory*. Mazur's Corollaries 4.30 and 4.37, as presented in Appendix B of Mazur and Rubin, compute the formal norm. Milne's *Arithmetic Duality Theorems*, Theorem I.6.13 and Remark I.6.14(b), gives the base-field Cassels–Tate sequence. [Vavasour–Wuthrich](https://arxiv.org/abs/2306.13365v2) · [Mazur](https://doi.org/10.1007/BF01389815) · [Mazur–Rubin on norms](https://doi.org/10.4007/annals.2007.166.579) · [Milne](https://www.jmilne.org/math/Books/ADTnot.pdf)

Balakrishnan, Müller and Stein, §2.2 and (2.5), give the plus-symbol normalization and twist identity for even characters. Manin–Drinfeld supplies integrality up to a common scalar. Kriz and Nordentoft's Proposition 3.2 gives the primitive Birch–Stevens formula. Rohrlich's Theorem 1 gives finite exceptions on fixed ramification support, restated for imprimitive values in Kato §13.5(2). Kato's Theorem 14.2(2), its subsequent convention and Corollary 14.3 give characterwise finiteness. At the base, Miller's Theorem 4.4 records the rank-zero finiteness theorem from modularity, Gross–Zagier and Kolyvagin. [Modular symbols](https://arxiv.org/abs/1210.2739) · [Birch–Stevens formula](https://arxiv.org/abs/2310.20678v3) · [Rohrlich](https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0281/LOG_0061.pdf) · [Kato](https://www.numdam.org/item/AST_2004__295__117_0/) · [Miller](https://doi.org/10.1112/S1461157011000180)

For a fixed abelian variety over a global field of characteristic different from $p$, Ouyang and Xie's 2022 Theorems 4.11 and 5.4 make $p^k$-rank arbitrarily large in cyclic extensions of degree $p^k$. Their potential group (Definition 5.1) is Creutz's potential Tate–Shafarevich group, the intersection with the restriction image from the base Weil–Châtelet group, introduced in Creutz's §1 after Clark and Sharif. Its primary part is the fixed group in our setting. Their 2024 paper and Matsuno's Theorem A instead fix the extension and vary the curve. Matsuno's Lemma 4.2 and Corollary 3.3 use the tame local mechanism, and Proposition B obtains unbounded 2-rank in quadratic fields for a fixed elliptic curve. Beneish, Kundu and Ray study rank jumps and primary growth in cyclic prime degree. [Ouyang–Xie 2022](https://doi.org/10.1112/S0010437X22007734) · [Ouyang–Xie 2024](https://doi.org/10.1007/s00209-024-03527-3) · [Matsuno](https://doi.org/10.4310/MRL.2009.v16.n3.a6) · [Beneish–Kundu–Ray](https://doi.org/10.1017/S1446788723000034)

Clark and Sharif's Theorem 3 gives at least $r$ elements of order $P$ over an extension of degree $P$, which need not be Galois. Creutz's Theorems 1.3 and 1.4 give growth of potential Tate–Shafarevich groups and, in prime degree, an upper bound on the order of the same group as our fixed group, in terms of the base group and ramified primes with local $p$-torsion. Česnavičius proves Selmer growth in cyclic $p^n$-extensions, including for the invariant part (Theorem 5.6 and Remark 5.10), and separately relates Selmer and class groups. [Clark–Sharif](https://doi.org/10.2140/ant.2010.4.151) · [Creutz](https://doi.org/10.1016/j.jnt.2011.05.013) · [Česnavičius on growth](https://arxiv.org/abs/1408.1151) · [Class groups](https://arxiv.org/abs/1307.4261)

Kloosterman obtains unbounded $p$-rank with both field and curve varying. For a fixed curve with rational 2-torsion of order two and no cyclic 4-isogeny over its 2-torsion field, Shiga's Theorem 1.1 makes the ratio of the order of 4-torsion in the quadratic field's Tate–Shafarevich group to the order of 2-torsion in the rational twist's group arbitrarily large. Moore studies multiplicities of a relative quotient in Frobenius extensions away from the kernel order. Hachimori and Matsuno give a Kida-type formula for the Selmer $\lambda$-invariant. Ozaki realizes each finite $p$-group as the Galois group of the maximal unramified $p$-extension of a number field. Flynn and Shnidman, with an appendix by Fisher, obtain large prime-rank in higher-dimensional abelian varieties. [Kloosterman](https://arxiv.org/abs/math/0303143) · [Shiga](https://doi.org/10.3836/tjm/1502179452) · [Moore](https://doi.org/10.5281/zenodo.24619329) · [Hachimori–Matsuno](https://tus.elsevierpure.com/en/publications/an-analogue-of-kidas-formula-for-the-selmer-groups-of-elliptic-cu/) · [Ozaki](https://arxiv.org/abs/0705.2293) · [Flynn–Shnidman](https://arxiv.org/abs/2209.08088)

Vvedenskiĭ treats local elliptic class fields. Coates, Jianing Li and Yongxiong Li study the complex multiplication curves of Gross. Wanlin Li and Sun Woo Park study rank stability in prime cyclic extensions of function fields. Koymans and Smith determine the distribution of the 3-Selmer groups of cubic twists, and Wu and Zhu study the full 3-primary group for rank-two twists of the Fermat cubic. OpenAI's October 2026 catalog manuscript concerns the leading-term formula under a low Selmer-corank hypothesis. [Vvedenskiĭ](https://doi.org/10.1070/IM1973v007n01ABEH001924) · [Coates–Li–Li](https://arxiv.org/abs/2008.10310) · [Li–Park](https://arxiv.org/abs/2611.03535) · [Koymans–Smith](https://arxiv.org/abs/2405.09311) · [Wu–Zhu](https://arxiv.org/abs/2611.29541) · [OpenAI manuscript](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/exact-bsd-low-selmer-corank.pdf)

## The whole group

Section 6 of the paper (Theorem 9 and Corollary 10) has one Lean module and one optional program.

`lake build` in [lean](../lean) also compiles [WholeSha](../lean/WholeSha.lean) and prints the axioms of its four theorems. It proves the lifting step: for odd $p$, $x-1=p^ia$ with $i\ge1$ gives $x^p-1=p^{i+1}au$ with $p\mid u-1$. Its iterate counts the $p^{v-1}$ places above $q$ in the cyclotomic layers. The two other theorems give both directions of the multiplicity count in Corollary 10. Theorem 9 itself is not formalized.

```sh
python3 -I -m pip install -r checks/requirements.txt
python3 -I checks/whole_sha_theta.py quick    # levels n <= 2, about a minute
python3 -I checks/whole_sha_theta.py          # all levels, about 25 CPU minutes
```

The program uses PARI/GP through the package pinned in [requirements.txt](requirements.txt). For each orbit of characters of the field $L_n$ that are ramified at a tame prime, it computes the exact modular-symbol sum and its $p$-adic valuation. It prints these with the value predicted by Theorem 9 and the explicit threshold $n_1$. Where $n\ge n_1$, agreement verifies the $p$-part of the Birch–Swinnerton-Dyer formula over $L_n$, as in the table of the paper's appendix of numerical examples. Below $n_1$ the rows illustrate the theorem only. It also prints the local inputs: the number of places above $q$ in the fourth cyclotomic layer, and the growth of the $p$-adic valuation of the number of points of $E$ over $\mathbb F_{q^{p^i}}$.

Greenberg's Theorem 4.1 with Lemmas 4.2 and 4.3 in *Iwasawa theory for elliptic curves* (1999) gives the Euler characteristic that makes the Selmer group over the cyclotomic $\mathbb Z_p$-extension vanish, and Lemmas 3.3 and 3.4 of the same notes, after Mazur, bound the kernels in the control theorem (numbering of the arXiv preprint math/9809206). Milne's Theorem I.4.10 in *Arithmetic Duality Theorems* gives the Poitou–Tate sequence used to compute the invariant part over the larger field. For the examples, Grigorov, Jorza, Patrikis, Stein and Tarniţă's Theorem 4.3 and Rubin's Theorem 11.1 give the triviality of the base groups at 7 and 13. Hachimori and Matsuno's Theorem 3.1 gives the $\lambda$-invariant of the Selmer group over the cyclotomic $\mathbb Z_p$-extension of the larger field. Greenberg's 2011 Memoir, Theorem 1, proves projectivity of non-primitive Selmer groups at the infinite level; Burns, Macias Castillo and Wuthrich's Remark 2.4 says that descending such structure to finite level "appears to be difficult"; and Kurihara's Theorem 0.1 and Pollack's Theorem 1.1 determine the groups over the cyclotomic layers at supersingular primes. We have not found Theorem 9 or Corollary 10 stated before; the method is standard once the Selmer group over the cyclotomic $\mathbb Z_p$-extension vanishes. [Greenberg 1999](https://doi.org/10.1007/BFb0093453) · [Greenberg 2011](https://sites.math.washington.edu/~greenber/NewMod.pdf) · [Kurihara](https://doi.org/10.1007/s002220100206)
