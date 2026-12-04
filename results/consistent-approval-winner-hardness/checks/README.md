# Finite election checks

Run `python3 checks/check.py` from the result directory with Python 3. The program builds 58 small instances with two or three seats, including 29 with a cover, 18 without a cover after preprocessing, and 11 with an uncovered element. For the covered instances it enumerates committees and compares exact covers with the incidence test on winning committees. It uses exact rational scores for PAV and the Sainte-Laguë Thiele weights. A separate intersection test permits every committee on a no instance with no common winner. This tests the freedom left by the proof. [Checker](check.py)

Five controls remove the complementary voters, use a score that fails two-party agreement, allow at most one incidence, omit blocks, or remove the extra copies needed to ensure party capacity. The finite checks illustrate the proof for arbitrary committee sizes and rules in the paper.

## Further credits

Skowron, Faliszewski and Lang prove hardness for ordered weights satisfying monotonicity and nonconstancy. Dong and Lederer characterize committee scoring rules with further axioms. Sánchez-Fernández, Fernández García, Fisteus and Brill give a polynomial-time maximin support extension of D’Hondt. [Ordered weights, Theorem 2](https://www.lamsade.dauphine.fr/~lang/papers/sfl15.pdf) · [Scoring rules](https://doi.org/10.1609/aaai.v38i9.28824) · [Maximin support, Theorems 2 and 3](https://arxiv.org/abs/1609.05370v2)

Frank and Peters give a polynomial-time rule for full justified representation. Dong proves hardness for the conjunction of justified representation and Pareto optimality. These results address other examples in Question 5. Brill, Gölz, Peters, Schmidt-Kraepelin and Wilker study approval-based apportionment where voters approve parties. Baychkov studies affordability for PAV variants. Jung studies core stability of priceable PAV winners. [Full justified representation](https://arxiv.org/abs/2608.05397) · [Pareto optimality](https://arxiv.org/abs/2609.08357) · [Approval-based apportionment](https://doi.org/10.1609/aaai.v34i02.5553) · [PAV variants](https://arxiv.org/abs/2611.33521) · [Priceable PAV](https://doi.org/10.5281/zenodo.24779905)
