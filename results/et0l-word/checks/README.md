# Further credits

Anatoly Anisimov proved that a group has a regular word problem exactly when
it is finite, [doi:10.1007/BF01071030](https://doi.org/10.1007/BF01071030).

Robert Gilman and Michael Shapiro, *On groups whose word problem is solved by a
nested stack automaton*, [arXiv:math/9812028](https://arxiv.org/abs/math/9812028),
Theorem 1.1, prove virtual freeness for accessible groups whose word problem
is accepted by a deterministic nested stack automaton with limited erasing,
accepting by final state and empty stack.

Laura Ciobanu and Murray Elder, *The complexity of solution sets to equations in
hyperbolic groups*, [doi:10.1007/s11856-021-2232-z](https://doi.org/10.1007/s11856-021-2232-z),
write that hyperbolic groups are suspected to have no ET0L word problem unless they
are virtually free.

Graham Campbell, *Parallel hyperedge replacement string languages*,
[doi:10.4204/EPTCS.334.4](https://doi.org/10.4204/EPTCS.334.4), records as open
whether a hyperbolic group that is not virtually free can have an ET0L word
problem. Campbell's Conjecture 4.4 also concerns multiple context-free languages,
which this work does not treat.

Takao Yuyama's repository
[ai-assisted-math-proofs](https://github.com/takao-yuyama/ai-assisted-math-proofs/tree/83ce6af241e5f56513569142e0b1369b6e9d7e488cf0bbbbf39a79b9abb71581)
also announces, with a Lean proof, that groups with EDT0L word problem are
finite. Its author states that independent human review is pending.

For the connection with Yuyama's result on MIX, take standard generators
$x,y$ of $\mathbb{Z}^2$. Map $a,b,c$ to $x,y,y^{-1}x^{-1}$ respectively.
The two coordinates are the counts of $a$ and $b$ minus the count of $c$,
so the inverse image of the word problem is MIX, the words with all three
counts equal.

In the EDT0L proof all remaining tables of a derivation are replaced by those of another
derivation with the same finite record, and the record keeps every output of length at
most one.

Max Rabkin, *Ogden's lemma for random permitting- and forbidding-context and ET0L
languages*, Master's dissertation, University of the Witwatersrand, 2012,
[hdl:10539/12711](https://hdl.handle.net/10539/12711), Theorem 6.3, reuses the tables
that finish an earlier word of a derivation for a later one with the same set of symbols
and the same set of marked symbols.

For closure of ET0L languages under inverse homomorphisms see Karel Culik II,
[doi:10.1080/00207167408803079](https://doi.org/10.1080/00207167408803079). V. Araújo and Pedro V. Silva characterized virtually free groups by polygons in
the Cayley graph, [doi:10.1142/S0219498817501808](https://doi.org/10.1142/S0219498817501808).
Yago Antolín gave the earlier path criterion for vertices in *On Cayley graphs of
virtually free groups*, [doi:10.1515/gcc.2011.012](https://doi.org/10.1515/gcc.2011.012),
Theorem 4.7, (B9) and (A3).

## Search limits

We used Hamann's statement of the cut theorem, with the correction explained
in Appendix F. We did not consult Dicks and Dunwoody's book directly. We
read Araújo and Silva only in preprint. We did not check Ehrenfeucht and
Rozenberg (1976), Rabkin (LATA 2012) or Rozenberg and Salomaa (1980) for
earlier uses of the table argument.

Semantic Scholar and CORE limited our queries. One zbMATH query failed,
GitHub code search gave no usable output and the MathDB title index was a
day old. We may have missed earlier uses of the table argument or recent
work on the conjecture.
