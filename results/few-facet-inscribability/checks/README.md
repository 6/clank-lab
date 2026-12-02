# Rational certificates

From the bundle root, install the packages in `checks/requirements.txt` with Python 3.12 and run `sh checks/verify.sh`. The two lines on standard output have SHA-256 `9288d843d3fb46a0d8e34fe3e14a72b0fbfaa28ed3690867e8990be23003214e`.

```text
verified dimension 6, 9 inequalities, 23 vertices
179 rational constructions verified in dimensions 2 through 8
```

To retain the outputs, use the following commands in a writable copy of the bundle.

```sh
cd checks
python3 -I probe.py certificate > certificate.json
python3 -I certificate.py < certificate.json > verdict.txt
OPENBLAS_NUM_THREADS=1 python3 -I accept_check.py 20261202 > cases.jsonl
python3 -I exact_rows.py < cases.jsonl > exact.jsonl
sha256sum certificate.json verdict.txt exact.jsonl
```

| File | SHA-256 of standard output |
|---|---|
| certificate.json | `896cfd41b90df6acc22f03f878c5b879efa164645a42227aacf3f5bec65dfe58` |
| verdict.txt | `93f07bb3e4d9235f4ba78dd8ca554917f6ae8787c903decdb97a3d6902f12e92` |
| exact.jsonl | `65fa805d219120109f673f10a253ca9bf96bc602914430347c5b30308f10fb17` |

The generator finds the basic supports in a six-dimensional rational section. Its verifier independently enumerates the vertices from tight facet sets, checks a strictly interior point and a positive dependence proving boundedness, and checks the quadric and chart exactly. The arguments `geometry --control cross` and `geometry --control repeat` to `probe.py` give failing controls for vertex incidence and strict definiteness.

The second checker starts from inequalities, implements the rank-zero, rank-one and rank-two formulas and restores pyramid coordinates. It verifies every certificate by exact arithmetic. Among the 179 cases, 75 are nonsimple, 60 have zero Gale columns and 39 have repeated same-sign positions. The JSON lines also describe a separate numerical search with rational verification and examples beyond the bound. A solver's failure to find a certificate is inconclusive. Floating-point margins can change the raw transcript across machines. The raw output SHA-256 in the environment above was `6fb058545ae0d4154b88fb5af17a1aa2386aaca0c037ceccdd6876ad3499ba9e`. The portable transcript retains every field of the 179 construction rows except the numerical search diagnostic. For formula controls, add `no-H` or `flip-cross` after the seed. Removing the correction loses all 39 repeated-position examples. Changing the mixed-term sign loses every rank-two example.

## Further credits

Grünbaum posed the conjecture in the last sentence of §13.5, p. 288. Steiner's Question 77 and the three-dimensional work of Hodgson, Rivin and Smith are discussed in Padrol and Ziegler's survey. Gonska and Ziegler's Theorem 1 characterizes the inscribable stacked polytopes by the degrees in the dual tree. [Grünbaum](https://doi.org/10.1007/978-1-4613-0019-9_13) · [Padrol and Ziegler](https://arxiv.org/abs/1511.03458) · [Rivin](https://doi.org/10.2307/2118652) · [Gonska and Ziegler](https://arxiv.org/abs/1111.5322)

Chen and Padrol's Theorem 2 gives large cyclic obstructions. Doolittle, Labbé, Lange, Sinn, Spreer and Ziegler's Corollary 3.12 gives the sharp obstruction in dimensions at least four. Our distance-form method builds on an earlier unreviewed post by himbodhisattva, written primarily by GPT-5.6-sol. It claims the cyclic case for equally spaced points using a signed distance matrix and an adjacent-index correction. Panina's proof of Proposition 2.12(2) relates cyclic polytopes to the other simplicial types by face figures. [Chen and Padrol](https://arxiv.org/abs/1508.03537) · [Doolittle and coauthors](https://doi.org/10.1112/mtk.12051) · [Earlier cyclic construction](https://himbodhisattva.com/blog/circumscribed-cyclic-polytopes/) · [Panina](https://armj.math.stonybrook.edu/html-articles/Files-2015-2024/17-70/index.html)

Firsching gave computational inscribability results and exhibited the corner-cut cube in dimension three. Székely and Rizzo relate one-dimensional distance sums to distribution functions. Chen, Gouveia, Hare and Wiebe study inscribability by rank minimization on slack matrices. [Firsching](https://arxiv.org/abs/1508.02531) · [Corner-cut cube](https://mathoverflow.net/a/373138) · [Székely and Rizzo](https://doi.org/10.1016/j.jspi.2013.03.018) · [Chen, Gouveia, Hare and Wiebe](https://arxiv.org/abs/2502.01878)
