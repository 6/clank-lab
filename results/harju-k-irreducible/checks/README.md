# Checking the finite inputs

Run `sh checks/verify.sh` from the result directory. Requirements
are in [requirements.txt](requirements.txt). The script builds
[check.cc](check.cc) in a temporary directory and also runs
[check.py](check.py). Neither implementation calls a search program
or uses the other implementation. Both must print

```text
base=145 residues=1421 short=1708 rows=24 missing=7 leaves=18,30,60,264,42,78,108
```

Both must also reject a damaged marker, a missing trim, a missing
word and an interchange of the two end lengths that keeps their sum.
These tests exercise four rejection paths.

## Reading the certificate

Indices start at zero. Each row of [codes.txt](../data/codes.txt)
gives a morphism by listing its letter images. Every image must be
nonempty and ternary. For each morphism test both directions of
factor containment between distinct images, then concatenate images
for every square-free source word of length at most three. At these
lengths it suffices to exclude equal neighbors in the source. The
result must always be square-free.

- `Inputs.small` uses all the `base k` lines, which precede the tail
  lines. The images are in order 0, 1, 2. They share a length L for
  each k. Test all internal deletions of length k on each ordered
  pair of different images. Every result must contain a square.
  In [routes.txt](../data/routes.txt), `trim k d row p q` chooses a
  base line for residue d modulo L. Check the end lengths and their
  sum modulo L. Repeat the deletion test with the first image
  shortened to its last p letters, then separately with the second
  shortened to its first q letters. The line `word k n row a b start`
  selects n letters at offset start in the image of aba. Test this
  word directly for square-freeness and all its deletions for squares.
  Compare the two sets of keys with the full required ranges.
- `Inputs.rows` uses `tail r` lines in order M(0), M(1), M(2), D,
  X(0), X(1), X(2) within each line. Check all 24 values of r and
  all seven lengths. For each ordered pair of distinct marker images
  A, B, Python splices the first j letters of A to B starting at index
  j−1, for j from 1 to 24. C++ obtains exactly these words by all
  interior deletions of 23 letters in AB. Each must contain a square.
- `Inputs.missing` uses no data file. For the seven pairs in the
  paper's order, Python tests every ternary word. C++ extends every
  square-free prefix in all three ways, pruning prefixes containing
  a square. The leaf counts above count square-free words before
  testing deletions. Each must admit a deletion preserving
  square-freeness.

Python searches for a nonempty substring immediately followed by
itself with a regular expression and backreference. C++ compares
substrings directly. The two programs check evidence for
[the Lean hypotheses](../lean/Harju.lean) outside the proof assistant.

## Further credits

Uwe Grimm and Manuela Heuer give a convenient formulation of the
morphism criterion in [Theorem 1](https://arxiv.org/abs/0811.2119).
Zixuan He's [work on disposable interior factors](https://doi.org/10.5281/zenodo.24808650)
concerns deletions that preserve square-freeness. Here every interior
deletion of the prescribed length creates a square. The paper also
distinguishes the question about repeated reductions in
*Square-free reducts of ternary words*, where each step deletes
one copy of an adjacent repeat.
