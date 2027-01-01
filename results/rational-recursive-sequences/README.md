# Proof of a conjecture of Clemente, Donten-Bury, Mazowiecki and Pilipczuk on rational recursive sequences over the rationals

[![Checks](https://github.com/6/clank-lab/actions/workflows/rational-recursive-sequences.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/rational-recursive-sequences.yml)

A sequence of rational numbers is rational recursive if it is one coordinate
of a system of one or more sequences, each updated in one step by a fixed
[rational function](https://en.wikipedia.org/wiki/Rational_function) of the
current values. The values must never hit a zero of a denominator. It is
simple rational recursive if, for some fixed $M$, one fixed rational
function of the preceding $M$ terms gives every term after the first $M$,
again never dividing by zero. For example, $n!$ satisfies
$u_{n+2}=u_{n+1}^2/u_n+u_{n+1}$. In 2022 Lorenzo Clemente, Maria
Donten-Bury, Filip Mazowiecki and Michał Pilipczuk conjectured that the two
classes are the same. They proved the symbolic version, with indeterminate
starting values. For actual rational starting values a symbolic rule can
divide by zero, even infinitely often. Teguia Tabuguia found this for a
holonomic sequence and stated later holonomic and $C^2$-finite results for
almost every sequence. We prove the conjecture over the rational numbers: each coordinate
of such a system satisfies one fixed rational rule in its $M$ preceding
terms whose denominator never vanishes along the sequence.

![The factorials 1, 1, 2, 6, 24, 120 shown twice. Top: they are one coordinate of a pair of sequences updated together, u(n+1) = (v(n) + 1) u(n) and v(n+1) = v(n) + 1, with v(n) = n. Bottom: the same numbers follow one rule on the two preceding terms alone, u(n+2) = u(n+1) squared over u(n), plus u(n+1); the first step gives 1 squared over 1 plus 1 = 2.](factorial.svg)

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

## Abstract

We prove that over $\mathbb{Q}$ auxiliary sequences can always be eliminated from a rational recurrence. If points $x_n\in\mathbb{Q}^k$ satisfy $x_{n+1,i}=P_i(x_n)/Q_i(x_n)$ for polynomials $P_i,Q_i$ over $\mathbb{Q}$, with $Q_i(x_n)\ne 0$ for all $n$ and $i$, then each coordinate $u_n=x_{n,i_0}$ satisfies $u_{n+M}=\tilde N(u_n,\dots,u_{n+M-1})/\tilde D(u_n,\dots,u_{n+M-1})$ for all $n\ge 0$, for some depth $M$ and one pair of polynomials $\tilde N,\tilde D$ with $\tilde D$ nonzero at every window. This proves over $\mathbb{Q}$ Conjecture 1 of Clemente, Donten-Bury, Mazowiecki, and Pilipczuk, that rational recursive and simple rational recursive sequences are the same. The proof works with vanishing ideals of sets of orbit points: Noetherianity gives a tail of the orbit and a polynomial $G$ such that, wherever $G$ is nonzero on the tail, there are recursions of every large depth with nonzero denominator at that window whose cleared form holds at every window. The gaps between such points are bounded, and a sum of squares over $\mathbb{Q}$ combines the denominators into one. Lean 4 checks this proof of the main theorem.

This work has not yet been reviewed by experts. The proofs, Lean formalization and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

Every theorem and lemma of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. An independent AI reader compared the main result's wording with its Lean statement; some supporting lemmas' wording was not separately compared.

With [Elan](https://github.com/leanprover/elan) installed, run these
commands from this folder. The project pins its Lean and Mathlib
versions. Allow a few minutes plus the initial downloads.

```sh
(cd lean && lake exe cache get && lake build)
```

The build checks every proof and prints the axioms each main theorem uses.
The main theorem is `Ratrec.cdmp_conjecture1` in [Main.lean](lean/Main.lean).
Its hypotheses are polynomials $P_i,Q_i$ in $k$ variables and a sequence of
points $x_n\in\mathbb{Q}^k$ with $Q_i(x_n)\ne0$ and
$x_{n+1,i}=P_i(x_n)/Q_i(x_n)$. Its conclusion is that each coordinate
sequence is `SimpleRatrec`, defined in [Ratrec.lean](lean/Ratrec.lean): one
pair of polynomials whose denominator is nonzero at every window.
[Challenge.lean](lean/Challenge.lean) restates the theorem with Mathlib's
definitions only, in the division form of the paper, and checks its axioms. The Lean
proof follows the complete ideal-theoretic proof in the paper's appendix.
The geometric outline in the main text and its depth-four example for the
arctan coefficients are not checked in Lean. Nor is the short written
reduction of other observations of the orbit to the main theorem, which
adjoins the observation as a new coordinate. Three short connections to the
wording of the conjecture are written out in the paper rather than in Lean:
rational functions regular along the orbit can be written as fractions in
lowest terms, the depth can be made positive, and every simple rational
recursive sequence is rational recursive.

An independent kernel checker also replays the main theorem; the
[checks page](checks/README.md) gives the commands.

## Credits

The question is Conjecture 1 of
[Clemente, Donten-Bury, Mazowiecki and Pilipczuk](https://doi.org/10.4230/LIPIcs.STACS.2023.24),
who also proved its symbolic version and identified the obstruction at
actual initial values. The holonomic and $C^2$-finite cases were studied by
[Teguia Tabuguia and Worrell](https://doi.org/10.1007/978-3-031-69070-9_18)
and by [Teguia Tabuguia](https://arxiv.org/abs/2412.20630v2), whose arctan
example shows how a fixed recursion can fail infinitely often.

The proof uses standard commutative algebra: Noetherian stabilization of
ideals, minimal primes, a generic freeness argument with Dickson's lemma,
and faithfully flat descent for field extensions. The formal proof uses Lean 4
and the Mathlib library, and was replayed by an independent kernel checker. An AI model from Google
drafted the paper, and one from OpenAI revised it.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamRationalRecursiveSequences2026,
  author       = {Graham, Peter},
  title        = {{Proof of a conjecture of Clemente, Donten-Bury, Mazowiecki and Pilipczuk on rational recursive sequences over the rationals}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/rational-recursive-sequences-v1/results/rational-recursive-sequences}}
}
```
