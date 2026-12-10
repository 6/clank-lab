# Finite move lists

Run the following command from the result directory.

```sh
python3 checks/check.py --macros data/macros.json --bases data/basis.json
```

Each entry of `basis.json` gives leaf counts, an initial hole, a terminal peg and jump triples. The checker numbers a site in row order, tests its two edges against an explicit undirected product graph and updates the occupied sites. It checks the terminal singleton and records when each row and column contains a peg and a vacancy.

In `macros.json` the hub has sites 0 through 3 and the active leaf column has sites 4 through 7. The hole and the parity of the number of unreserved columns select a row. The four lists are setup, forward (the type-A step in Table 2), backward (the type-B step) and finish. The checker verifies each intermediate move, the equality of the recurring hub patterns, the two emptied rows of each processed column and the final reserved column. It also checks that every required row appears exactly once. The appendix prints the same move lists.
