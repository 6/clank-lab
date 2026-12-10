# Checking the junction

From the result directory, run `python3 checks/check_junction.py`. The input defaults to [the junction certificate](../data/junction.json). Each anchor and path point must be a list of exactly two integer coordinates. The checker measures the Manhattan distance from each anchor to every other anchor and to the four unbounded wall rays. It checks the unit steps on each path and counts occupied neighbors at each path site. The four accepted lengths are 8, 8, 10 and 10.

```sh
python3 checks/check_junction.py
python3 checks/test_junction.py
```

The second command removes the support at the origin and adds an anchor too close to another in separate copies. It also tries a Boolean, an integer-valued float and an extra coordinate at an anchor and on a path. All eight changed inputs must be rejected for their stated reasons.

The [Lean replay](../lean/README.md) checks the general first-arrival count and the move-budget comparison. The remaining geometric and complexity arguments are in the [paper](../paper/paper.pdf).

## Further credits

Demaine, Demaine and Verrill posed the optimization question in section 6(i) of their 2002 paper and gave the cubic canonicalization underlying the solvability argument. Read the latter with Galliot, Gravier and Sivignon's corrected equal-span Theorem 3.1. Demaine and Demaine asked the square-grid question again in 2018. [Coin-moving puzzles](https://library.slmath.org/books/Book42/files/decoins.pdf) · [Coin-sliding font puzzles](https://erikdemaine.org/papers/CoinSlidingFont_G4G13/) · [The square-grid correction](https://library.slmath.org/books/Book71/files/GONC6-16.pdf)

Garey and Johnson's Theorem 1 supplies NP-completeness of rectilinear Steiner tree and their construction has polynomial coordinate range. Hanan gives the grid property for length-minimizing trees. Călinescu, Dumitrescu and Pach's Theorem 5 and Dumitrescu and Jiang's Theorem 4 both use Steiner-tree lengths in reconfiguration with travel-path constraints. The coin rule here permits arbitrary jumps and counts the support needed to establish each new landing site. [Garey and Johnson](https://doi.org/10.1137/0132071) · [Hanan](https://doi.org/10.1137/0114025) · [Călinescu, Dumitrescu and Pach](https://doi.org/10.1137/060652063) · [Dumitrescu and Jiang](https://adriandumitrescu.org/coins3.pdf)
