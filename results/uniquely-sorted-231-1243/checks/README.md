# Further credits

Colin Defant, Michael Engen and Jordan A. Miller introduced uniquely sorted permutations and characterized them using descents and valid hook configurations. Colleluori’s forest criterion connects the stack-sorting condition to admissible forests in the 231-avoiding class. [Stack-sorting, set partitions, and Lassalle’s sequence](https://doi.org/10.1016/j.jcta.2020.105275)

Defant also enumerated valid hook configurations for the pattern pair in Theorem 10.2 of *Motzkin Intervals and Valid Hook Configurations*. That result counts configurations with all numbers of hooks together. The uniquely sorted case of length $2k+1$ calls for configurations with exactly $k$ hooks. [Theorem 10.2](https://arxiv.org/html/1904.10451#S10)

The Lean development imports the public code accompanying Colleluori’s paper. Its version is fixed in the Lake manifest. The build checks `Defant1243.card_unique_avoiders` and audits the axioms used by that theorem.
