# Computational checks

Run the [bundle check](../README.md#check-it) to verify the [certificate](cert.json). The [Python checker](check_bruteforce.py) constructs the tree as an adjacency list, enumerates independent sets for the smaller witnesses, and uses forest recurrences for the larger ones. The [C++17 checker](check_cpp.cpp) uses independent polynomial recurrences on the spine and computes the size of a smallest maximal independent set by a graph recurrence. The [corruption tests](test_corruptions.py) require both programs to reject four invalid certificates.

Both checkers enumerate the small spine vectors up to reversal. They check the minimum-order strict witnesses at rank five and over all ranks, and check the finite comparisons for ranks three and four through order fifteen. The paper gives the arguments for arbitrary caterpillars and for the infinite witness family.

## Further credits

- Fred Holroyd and John Talbot formulate the intersecting-family conjecture for ranks at most half the size of a smallest maximal independent set. We use their range to locate the caterpillar counterexamples. [Holroyd and Talbot, 2005](https://doi.org/10.1016/j.disc.2004.08.028)
- Glenn Hurlbert and Vikram Kamat compare two leaf stars in their tree family in Theorem 3.3. Their trees still branch after the leaves are deleted. [Hurlbert and Kamat, 2022](https://glennhurlbert.github.io/Papers/IFISTpub.pdf)
- Cinna Davis gives quantitative constructions, with AI assistance, for the related general-graph problem about the degree of the star center. [Davis, 2026](https://itsdavis.com/solved-conjectures/docs/research-results/estrugo-pastine-star-center-degree/)
- Daniel Iľkovič and Jun Yan locate the centers of largest independent-set stars in perfect rooted trees. [Iľkovič and Yan, 2026](https://arxiv.org/abs/2601.16953)
