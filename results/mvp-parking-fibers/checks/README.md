# Finite census

Run `python3 checks/check.py` from the result directory. It requires Python 3 and a C++17 compiler (GCC or Clang). Set `CXX` to choose the compiler. With GCC on one contemporary CPU core the census takes around half a minute. No downloaded data or Python packages are needed.

The first car prefers zero on a circle with one extra spot. Each choice of preferences of the remaining cars is simulated once. Rotating the sole vacant spot to the end of the street gives a unique MVP parking function on the line. The program counts the normalized outcome and checks the total, all maximizing permutations at sizes 1 through 10, and the three stated fiber sizes at 10. Section 4 of the paper gives the rotation argument. [Paper](../paper/paper.pdf)

## Further credits

The Google DeepMind formal-papers catalog stated the conjecture in Lean, and MathDB problem 360018 indexed it as open. [Lean statement](https://github.com/google-deepmind/formal-papers-2023/tree/d677a8a3c21d9bace5e1e1eca3a54e2c5d7d8cb4/arxiv/2309.11788) · [MathDB problem 360018](https://mathdb.com/p/360018)

Alexander Clifton, Pamela E. Harris and Maryam Khaqan study parking rules inspired by Monopoly and backgammon in *Parking Functions inspired by board games*. Zixuan He studies intermediate cascading depths in *Bounded-window fibers of cascading parking*. [Clifton, Harris and Khaqan](https://arxiv.org/abs/2611.29890v1) · [Bounded-window fibers](https://doi.org/10.5281/zenodo.24668578)

For general background on Motzkin numbers, see Donaghey and Shapiro's *Motzkin numbers* (1977) and Flajolet and Sedgewick's *Analytic Combinatorics* (2009).
