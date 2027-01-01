# Which groups the six tables are

The Lean proof gives the six groups by their multiplication tables. To identify them in the library of small groups, install [GAP](https://www.gap-system.org/) with the package [SmallGrp](https://gap-packages.github.io/smallgrp/) and run from this folder:

```sh
python3 -I identify.py ../lean/DQ/Data.lean | gap -q
```

It prints `[ 64, 32 ]` to `[ 64, 37 ]`, in this order, within a few seconds. We used GAP 4.16.1 with SmallGrp 1.7.0. The disproof does not depend on this step.
