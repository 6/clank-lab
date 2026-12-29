# Integer bounds

Run `python3 checks/bounds.py` from the result directory with Python 3.9 or later. The script loops over degrees 6 through 100 and every allowed value of the excess c. It compares the index formulas, tests the length and diagonal cutoffs, the line estimates at their base cases, the second-row cutoff, the two section estimates and the dimensions in the plane interpolation. The test uses the largest possible exterior degree in the duality estimate. It does not compute cohomology, test the maps or prove an infinite family.

The [Lean proofs](../lean/Bounds.lean) cover all integer parameters in Appendix G, including the numerical consequences of the Bott and Kostant crossing rules. The rules themselves, the cohomology calculations, interpolation, resolutions and all comparisons of maps remain written arguments.

## Scope of the proof audit

An AI reader from a different model family checked four source arguments line by line for degrees eight and above. These concern the normal differential, the comparison of second differentials, the lifts of whole terms and the exceptional tail. The reader found no gap, conditional on earlier results. In particular, the reader only spot-checked the vanishing on a plane and its two consequences in Lemma 3.

In degrees five, six and seven the reader checked the Bott and Kostant inequalities and the line calculation at $c=d-4$. For $u=d+1$ equal to six or seven and $a=5,6$, Appendix A uses $|\theta|\le 2S_0+a+1\le 4u-5<3(u+2)$. The reader did not audit the separate proofs for those degrees or the assembled paper. Theorem 1 starts at degree six. For degree five the paper cites Joha’s Theorem 1.

## Further credits

Bruns, Conca and Römer studied both the plane case and products of Koszul cycles. Elena Rubei proved the fourth step for cubics and gave a dimension test. Vu treated cubics and quartics. Euisung Park studied regularity and Veronese maps, and Jinhyung Park noted a bound for projective three-space. [Kemeny's withdrawn preprint](https://arxiv.org/abs/2311.03625v4) concerns the linear strand. [Haase and Zhang](https://arxiv.org/abs/2511.18994v3) study multigraded Betti numbers. The proof uses Harris's uniform position principle and Kostant's theorem on Lie algebra cohomology.
