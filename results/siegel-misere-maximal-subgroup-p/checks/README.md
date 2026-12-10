# Checking the quotient

Run `sh run.sh` from this directory with Python 3 and a POSIX shell, using the default Python mode with assertions enabled. The local JSON file has one row per class, numbered 0 through 55. The seven columns give the class after adding A, B, J, C, D, F or X, in the notation of the paper. J is the size-three Nim heap. The empty position has label 0. The field `p` lists the losing classes.

The transition checker starts from the empty game and closes pairs of a class and the set of its option classes under adding a generator. It tests the terminal rule and the outcome recursion on all 267 pairs. It compares principal ideals to find the maximal subgroup. The exponent checker computes periods as maps on all classes and uses 18,900 vectors to cover all pile counts, including successors obtained by deleting one pile. It finds the units of the local monoid. Both distinguish every pair of labels by some added game. Both reject marking the identity of the four-element subgroup as losing.

The representatives 2X, 2X+A, 2X+D and 2X+A+D have labels 48, 49, 50 and 52. The outcome flip affects label 48. Each script can also be called directly with a JSON certificate path.

## Further credits

The class/option-set update is Plambeck and Siegel’s transition algebra (Definition 5.3 and Lemma 5.4 of preprint v5). Their reduction by indistinguishability gives the translation test. Siegel’s characterization by valid transition tables is an earlier treatment of certifying finite quotients from moves. The accompanying programs implement the two finite arguments in the paper. [Plambeck and Siegel](https://doi.org/10.1016/j.jcta.2007.07.008) · [Siegel, Theorem 7.4](https://library.slmath.org/books/Book63/files/131105-Siegel.pdf).
