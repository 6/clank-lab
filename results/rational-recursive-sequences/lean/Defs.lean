import Ratrec

/-!
# Shared interfaces for the unconditional headline (LEAN-PLAN.md)

Builders of pieces L1–L8 state their results against these definitions.
Do not change them without the lead.
-/

namespace Ratrec

/-- The length-`m` window of `u` starting at `n`. -/
def window (u : ℕ → ℚ) (m n : ℕ) : Fin m → ℚ := fun i => u (n + i)

/-- Sequence-level regularity at depth `m`, time `n`: one polynomial
recursion for `u (j+m)` valid at every time `j`, with denominator nonzero at
time `n`. -/
def Good (u : ℕ → ℚ) (m n : ℕ) : Prop :=
  ∃ N D : MvPolynomial (Fin m) ℚ,
    MvPolynomial.eval (window u m n) D ≠ 0 ∧
    ∀ j, MvPolynomial.eval (window u m j) D * u (j + m) =
      MvPolynomial.eval (window u m j) N

/-- A ratrec system over `ℚ`: coordinates `P i / Q i`, the orbit `x`, with
every denominator nonzero along the orbit. -/
structure RatrecData (k : ℕ) where
  P : Fin k → MvPolynomial (Fin k) ℚ
  Q : Fin k → MvPolynomial (Fin k) ℚ
  x : ℕ → Fin k → ℚ
  hQ : ∀ n i, MvPolynomial.eval (x n) (Q i) ≠ 0
  hx : ∀ n i, x (n + 1) i = MvPolynomial.eval (x n) (P i) / MvPolynomial.eval (x n) (Q i)

/-- The polynomials vanishing at the orbit points `x n`, `n ∈ S`. -/
def vanish {k : ℕ} (x : ℕ → Fin k → ℚ) (S : Set ℕ) :
    Ideal (MvPolynomial (Fin k) ℚ) where
  carrier := {p | ∀ n ∈ S, MvPolynomial.eval (x n) p = 0}
  add_mem' := by
    intro a b ha hb n hn
    simp [ha n hn, hb n hn]
  zero_mem' := by
    intro n _
    simp
  smul_mem' := by
    intro c a ha n hn
    simp [ha n hn]

theorem mem_vanish {k : ℕ} (x : ℕ → Fin k → ℚ) (S : Set ℕ) (p : MvPolynomial (Fin k) ℚ) :
    p ∈ vanish x S ↔ ∀ n ∈ S, MvPolynomial.eval (x n) p = 0 := Iff.rfl

/-- "Every tail of the orbit is Zariski dense in the tail closure", stated
algebraically: every tail has the same vanishing ideal. -/
def TailDense {k : ℕ} (x : ℕ → Fin k → ℚ) : Prop :=
  ∀ N : ℕ, vanish x {n | N ≤ n} = vanish x Set.univ

/-- The same system started at time `N`. -/
def RatrecData.shift {k : ℕ} (d : RatrecData k) (N : ℕ) : RatrecData k where
  P := d.P
  Q := d.Q
  x := fun n => d.x (n + N)
  hQ := fun n i => d.hQ (n + N) i
  hx := fun n i => by
    have := d.hx (n + N) i
    simpa [Nat.add_right_comm] using this

/-- The headline statement (piece L8 proves it). -/
def Headline : Prop :=
  ∀ (k : ℕ) (d : RatrecData k) (i0 : Fin k), SimpleRatrec (fun n => d.x n i0)

end Ratrec
