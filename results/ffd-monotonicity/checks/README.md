# Checks

Run every check from the result's folder with

```sh
sh checks/check.sh
```

It needs Python 3.9 or later and nothing else. It takes under a second and ends with `PASS: 3 of 3 checks`.

## Files

- `data/witness.txt`: the certificate, 45 lines of integers. Line 1 has the number of bins 14, the optimum 8792 and the two capacities 10048 and 10073. Line 2 has the 40 costs, from largest to smallest; the labels 1 to 40 follow this order. Then come three blocks of 14 lines, one line of labels for each bin: the optimal partition, the packing at 10048 and the packing at 10073. The last line is the label left over at 10073.
- `checks/check_bins.py`: fills one bin after another, as in the paper by Huang and Segal-Halevi.
- `checks/check_items.py`: places one chore after another in the first bin where it fits. It was written separately and shares no code with the first program.
- `checks/check_corruptions.py`: changes the certificate in seven ways, one at a time, and requires both programs to reject each change with the intended message.
- `checks/check.sh`: the entry point.

## What the checks establish

1. The capacities are exactly $8/7$ and $1439/1256$ times 8792.
2. The first block puts each chore in exactly one bin, no bin costs more than 8792, and the largest chore costs 8792. So the optimum is 8792.
3. First Fit Decreasing at 10048 gives the second block and leaves nothing. At 10073 it gives the third block and leaves chore 40, of cost 1680.
4. The packing is the same at every integer capacity from 10048 to 10072. The second program runs all of them (from 9898 on). The first runs 10048 and 10072 and checks that every bin costs at most 9898, so no choice changes in between.
5. The 14 bins of the third block are First Fit Valid at capacity 10048. For each bin the programs list every set of cost at most 10048 that can be formed from the chores still available and compare its sorted costs with those of the bin. Only the second bin, of costs 5418 and 4655, is strictly larger than all of them.

Both programs first reproduce the ten-job example of Coffman, Garey and Johnson, which First Fit Decreasing packs into three bins at capacity 60 but not at 61.

## Outside the programs

The paper proves the theorem by hand. Four steps are not in the programs: that monotonicity implies weak monotonicity (Lemma 8 of Huang and Segal-Halevi), the paper's argument that the bins at 10073 are First Fit Valid at 10048 (their Proposition 1; the programs test this directly instead), that for integer costs a real capacity acts like its integer part, and that the programs follow the definitions of Huang and Segal-Halevi.

## Further credits

- Matteo Fischetti, [The exact worst-case approximation ratio of MULTIFIT for every number of machines](https://doi.org/10.5281/zenodo.25508660) (version 6, December 2026), an unrefereed AI-generated preprint. It writes out the 12-machine instance from which the example here was developed. It also shows that a 39-job instance of Friesen fits into 11 bins at capacity 78, the optimum, but not at 80.
- Donald Friesen, [Tighter bounds for the Multifit processor scheduling algorithm](https://doi.org/10.1137/0213013) (1984), for the 39-job instance and for an earlier, replicated form of the 12-machine one.
- Rad Niazadeh, Pranav Nuti, Eric Fithian, Pete Westbrook, Jiechen Zhang and Michael Cho posted an AI-generated [counterexample with a chore of cost zero](https://github.com/AI-in-Math-OR/open-problems-in-or/blob/6bbcbd322a31bda9c1d8598c10d1bd8b2e5368b8/data/llm_math_export/solution_progress/W4383533394_p0/solutions/8.pdf) on August 25, 2026. It refutes the conjecture when zero costs are allowed, for all $n \ge 2$ and $\alpha \ge 1$. Its editors' note says that it does not apply to positive costs or to weak monotonicity.
- Jugal Garg, Xin Huang and Erel Segal-Halevi, [Improved maximin share approximations for chores by bin packing](https://doi.org/10.1609/aaai.v39i13.33518) (2025), proved monotonicity for positive factored and bivalued costs.
