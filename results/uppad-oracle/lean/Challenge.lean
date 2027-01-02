import Pack

/-!
# Headline statements

Each original row theorem, restated with the definitions of `Separation.lean`
and proved by the library theorem named in its body. `lake build` checks every
statement and, through `#guard_msgs`, that each uses only Lean's three
standard axioms.

Conventions. A table on a vertex type `V` gives each vertex its row
`(predecessor, successor)`. The source block `b` has `2^(b+1)` vertices and
`n = size b = 2^b - 1` matched pairs; `none` is the start vertex. `Ω n` is the
set of pairs of permutations that orders the `A` and `B` vertices, and
`graph x k` is the table of the hard family with the first `k` matched pairs
deleted. `mass` counts the elements satisfying a predicate, as a rational.
-/

namespace Challenge
open Separation Finset
open scoped Classical

/-- The solution condition of End-of-Line (Ghosh, Goldberg and Hollender,
Definition 2.7): a sink, or a source other than the start. -/
theorem sol_iff {V : Type} (s : V) (x : Table V) (v : V) :
    Sol s x v ↔ ((x (x v).2).1 ≠ v ∨ ((x (x v).1).2 ≠ v ∧ v ≠ s)) := Iff.rfl

/-- Every table of the hard family at level one has exactly three solutions. -/
theorem three_solutions {n : ℕ} (x : Ω n) (hn : 1 ≤ n) :
    (univ.filter (Sol none (graph x 1))).card = 3 := by
  simpa using level (k := 1) x hn

/-- Lemma 1: a finite table whose start has itself as predecessor and another
vertex as successor has a vertex `w` with `P(S(w)) ≠ w`. -/
theorem forward_witness {W : Type} [Finite W] (s : W) (z : Table W)
    (hp : (z s).1 = s) (hs : (z s).2 ≠ s) : ∃ w, (z (z w).2).1 ≠ w :=
  solution_exists s z hp hs

/-- Lemma 2: a solution of a table of the hard family is a solution of every
table that agrees with it on that vertex's row. -/
theorem own_row {n : ℕ} {z : Table (V n)} {x : Ω n} {k : ℕ} {v : V n}
    (h : Sol none (graph x k) v) (e : z v = graph x k v) : Sol none z v :=
  transfers h e

/-- Lemma 3: for every base oracle there are at most `p + 2t + d + 1` rows of
the source block such that every successful run on a hard table agreeing with
the base on them (and elsewhere) decodes to a solution of the base. -/
theorem protect {b l p t d : ℕ} (a : Attempt b l p t d) (o : Oracle) :
    ∃ Q : Finset (V (size b)), Q.card ≤ p + 2*t + d + 1 ∧
    ∀ u, a.success u → (∃ x k, u b = graph x k) → (∀ i, i ≠ b → o i = u i) →
      (∀ v ∈ Q, o b v = u b v) → Sol none (o b) (a.label u) :=
  a.protect o

/-- Theorem 1, for one fixed random tape and any fixed other blocks:
`n · Pr[success] ≤ 2(p + 2t + d + 1)` over the uniform level-one table. -/
theorem one_call {b l p t d : ℕ} (a : Attempt b l p t d) (o : Oracle) (hb : 0 < b) :
    mass (fun x : Ω (size b) => a.success (Function.update o b (graph x 1))) * size b ≤
      (Fintype.card (Ω (size b)) : ℚ) * (2 * ↑(p + 2*t + d + 1)) :=
  a.average o hb

/-- Theorem 2: one oracle against a whole list of randomized machines. -/
theorem one_oracle (M : ℕ → Machine) :
    ∃ o : Oracle, ∀ i : ℕ, ∃ b ≥ i, 0 < b ∧ (∃ x, o b = graph x 1) ∧
      (mass (fun c => ((M i).run b c).success o) / Fintype.card (Fin ((M i).coins b+1))) *
        size b ≤ (2:ℚ) * ↑((M i).p b + 2*(M i).t b + (M i).d b + 1) :=
  exponential M

/-- Proposition 1 (sharpness): the guessing attempt with decoding budget `q`
fails on exactly `(n-1)^(q+1)` of its `(n+1)^(q+1)` tapes, on every level-one table. -/
theorem guessing {b : ℕ} (x : Ω (size b)) (hb : 0 < b) {o : Oracle}
    (ho : o b = graph x 1) (q : ℕ) :
    Fintype.card {f : Draws (size b) (q+1) // ¬(trial b q f).success o} = (size b - 1)^(q+1)
    ∧ Fintype.card (Draws (size b) (q+1)) = (size b + 1)^(q+1) :=
  matching x hb ho q

/-- Theorem 3: shared advice. `m` inputs see the tables through views in which
every row depends on at most one row of the tuple. -/
theorem shared_advice {m b l p t d h : ℕ} {D C : Type} [Fintype D] [Fintype C]
    [Nonempty C] [Nonempty D] (hb : 0 < b) (E : ∀ j : Fin m, Batch.View m b j)
    (T : D → C → Fin m → Attempt b l p t d)
    (hc : Fintype.card D ≤ 2^h) (hq : 2*(m*(p+2*t+d+1)) ≤ size b) :
    ∃ x : Batch.Space m (size b), ∀ a,
      (∑ c, ∑ i, ind ((T a c i).success ((E i).see (Batch.full x)))) / Fintype.card C ≤
        2 * ((h:ℚ)+1) :=
  Batch.simultaneous hb E T hc hq

/-- Theorem 4(i), the diagonalization for recurring advice programs: for every list of advice programs
there is one oracle in which each program meets a bad even width `b ≥ i`. -/
theorem advice_oracle (E : ∀ k, Batch.Layout k) (M : ∀ _ : ℕ, ∀ k, Batch.Program k) :
    ∃ o : Oracle, ∀ i, ∃ b ≥ i, 0 < b ∧ b % 2 = 0 ∧ (M i b).bad (E b) o :=
  Batch.common E M

/-- Theorem 4(ii), the hard input: at a bad width, every advice string has an input
on which the success probability is at most `8(p + 2t + d + 1)(h + 1)/n`. -/
theorem advice_input {b : ℕ} (e : Batch.Layout b) (P : Batch.Program b) {o : Oracle}
    (ho : P.bad e o) (hq : 2*(P.p+2*P.t+P.d+1) ≤ size b) (a : P.D) :
    ∃ i : P.I, P.rate e o a i * size b ≤ 8 * ↑(P.p+2*P.t+P.d+1) * ((P.h:ℚ)+1) :=
  P.small e ho hq a

end Challenge

/-- info: 'Challenge.sol_iff' does not depend on any axioms -/
#guard_msgs in #print axioms Challenge.sol_iff
/-- info: 'Challenge.three_solutions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.three_solutions
/-- info: 'Challenge.forward_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.forward_witness
/-- info: 'Challenge.own_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.own_row
/-- info: 'Challenge.protect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.protect
/-- info: 'Challenge.one_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.one_call
/-- info: 'Challenge.one_oracle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.one_oracle
/-- info: 'Challenge.guessing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.guessing
/-- info: 'Challenge.shared_advice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.shared_advice
/-- info: 'Challenge.advice_oracle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.advice_oracle
/-- info: 'Challenge.advice_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.advice_input
