# Witness check

The [witness](witness.txt) is a word of 846 symbols from the alphabet
`0,1,2`. It has 80 distinct square-free reducts. From the result directory,
run `sh checks/verify.sh` with a C++17 compiler and standard Unix tools.
On a typical Linux machine the check takes a few seconds.

The witness is the image under the paper's length-18 morphism of
`cbabcbabacabacdbcacbcacabacabcbacabcabacacbcacb`. The source joins
two ternary words from Grytczuk and Stankiewicz's Table 1 at the fresh
separator `d`. The first is their four-reduct word with `a` and `c`
exchanged. The second is the factor at positions 8–39 of their 81-reduct
word, counting from 1, and has 20 reducts.
The check enumerates all 1,280 reachable words of the encoded witness,
of which 80 are square-free.

For every suffix of a word, the enumerator computes the length of the
longest common prefix with each of its own suffixes. For an offset `p`,
a common prefix of length at least `p` detects a square with half-length
`p`. The program visits all distinct words obtained by deleting one
copy of any such square. It collects the words with no further step
and lists them in lexicographic order. The check also compares the
complete terminal list for `012101212` to its two expected reducts.

## Further credits

Peter Leupold defines the unrestricted operation in §2 of
*Duplication roots*. Example 10 and Propositions 11–12 of *Reducing
Repetitions* give exponential bounds, and p. 233 reports unsuccessful
trials to replace the fourth-letter separator. [Duplication roots](http://www.wortspieler.org/Dateien/Pubs/DupRoot.pdf) · [Reducing Repetitions](https://www.stringology.org/event/2009/p21.html)

Jarosław Grytczuk and Szymon Stankiewicz use the square-free
length-18 ternary morphism of Lemma 1 and the lifting observation
in their proof of Theorem 1 (§2.1). Their Theorem 2 gives an
exponential lower bound, their Theorem 3 gives the four-letter
construction (§2.2), and they pose the ternary questions in §3.
The present four-to-three encoding also projects steps back to the
source word, preserving exact counts. [Square-free reducts of words](https://arxiv.org/abs/2011.12822v1)

The formal proof uses Google DeepMind's *Lean 4 formalization of
'Square-free reducts of words' (arXiv:2011.12822)* from December 2, 2026
for the four-letter theorem. The reduction definitions and the Lean
predicates for Problem 1 and Conjecture 1 come from PaperLib.
[Pinned development](https://github.com/google-deepmind/formal-papers-2020/tree/8a6ed7899a687e472cc8043fa3d0335e0d0c6752/arxiv/2011.12822) · [Pinned PaperLib](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Combinatorics/Words/SquareReduction.lean)
