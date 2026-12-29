# Finite tests

Use Python 3.12 in a fresh virtual environment. From this directory run

```sh
python3 -m pip install -r requirements.txt
python3 check.py
```

The tests use NetworkX 3.7 and exact integers and sets. Run with assertions
enabled. A failed assertion stops the check. The counts below describe
finite tests of particular steps. They do not establish Theorem 1.

* [sync.py](sync.py) checks the two synchronization arguments for height
  words of up to ten steps. It tests 7,300 spanning pairs, including
  798 pairs of strict crossings, and 9,271 pairs for avoidance.
* [algebra.py](algebra.py) tests covers by lines and points in affine
  planes over the fields of orders 2, 3 and 5, with at most 4, 4 and 5
  fibers respectively. In compatible covers with different directions,
  the line fibers alone already give a proper cover closed under the
  ternary difference operation. It also tests the rooted depth bound
  on 1,622 binary operations on the sides of small trees, omitting
  shapes with more than ten ordered pairs of distinct same-side vertices.
* [walks.py](walks.py) tries all orientations of one representative of
  each unrooted tree on two through nine vertices, allowing isomorphic
  repeats. For every start it explores pairs of equal-height walks
  leaving along different edges. Each state retains both positions and
  the remaining choices of root in each band component. Revisiting an
  identical state adds no possible continuations. The final cumulative
  counts include 15,942 orientations, 512,116 path projections, 173,343
  transfers and 119,044 states. No one-sided first return survives.
  The line marked `weakened` shows that testing only bands with
  the starting height as an extreme allows a one-sided return on nine vertices.

## Further credits

The historical attribution of Open Problem 1 to Hell, Nešetřil and Zhu
follows [Bodirsky, Bulín, Starke and Wernthaler, Section 1.2](https://arxiv.org/pdf/2205.07528#page=4).
[Larose's survey](https://doi.org/10.4230/DFU.Vol7.15301.267) discusses
the complexity question. Barto, Kozik, Maróti and Niven treated special
triads, and Barto and Bulín treated special polyads. We use the hardness
result of Bulatov, Jeavons and Krokhin and the connection to treewidth
duality due to Feder and Vardi. See the paper for references.

A second argument uses the same addition identity and splicing step.
It follows the whole path between the two marked projections and
folds return walks to transfer a partition between the endpoints.
That argument is separate from the proof here. Its folding and
transfer steps have no Lean formalization in this companion.
