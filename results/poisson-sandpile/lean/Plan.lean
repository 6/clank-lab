import Dyadic
import PoissonField
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.BorelCantelli

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
namespace Sandpile.Lattice
open Sandpile.Delay
variable {d : ℕ}
noncomputable section

open Classical Sandpile.Packing

open Sandpile.Boxes Sandpile.Hierarchy
open Sandpile.Endpoints Sandpile.Charges
namespace Scale


structure Plan (d : ℕ) where
  A : ℕ
  B : ℕ
  dim : 10 ≤ d
  large : 16 ≤ A
  top : d ≤ 2^A
  base : 200 ≤ B

namespace Plan
variable (g : Plan d)

def a : ℕ → ℕ
  | 0 => 0
  | j+1 => a j + (if j=0 then g.B else 2^((g.A+a j)*d))
def n (j : ℕ) := 2^(g.a j)
def E (j : ℕ) := if j=0 then g.B else 2^((g.A+g.a j)*d)
def L (j : ℕ) := 2^(g.E j)
def v (j : ℕ) := if j=0 then 4 else g.A+g.a j
def h (_g : Plan d) (j : ℕ) := if j=0 then 1 else d
def modQ (p : Pass) : ℤ := if p.2 then 8*(g.n p.1:ℤ) else 4*(g.n p.1:ℤ)
def planes (j : ℕ) (z : ℤ) := (2*(g.n j:ℤ)) ∣ z

theorem succ (j : ℕ) : g.a (j+1) = g.a j + g.E j := by rw [a,E]
theorem next (j : ℕ) : g.n (j+1) = g.n j * g.L j := by unfold n L; rw [succ,pow_add]
theorem unit (j : ℕ) : 0 < g.n j := by unfold n; positivity
theorem large_v (j : ℕ) : 4 ≤ g.v j := by unfold v; have := g.large; split <;> omega

theorem exp_big {j : ℕ} (hj : 0 < j) :
    1000*((g.A+g.a j)*d) ≤ g.E j := by
  have := g.dim
  have := g.large
  let k := (g.A+g.a j)*d
  have hk : 160 ≤ k := by unfold k; nlinarith
  rw [E,ite_eq_right (by omega)]
  change 1000*k ≤ 2^k
  have m := two (show 11+(k-11) ≤ k by omega)
  rw [pow_add] at m; have := low (k-11); omega

theorem floorE (j : ℕ) : F (g.v j) (g.h j)+2 ≤ g.E j := by
  by_cases e : j=0
  · subst j; simpa [F,v,h,E] using (show 82 ≤ g.B by have := g.base; omega)
  · have z := g.exp_big (show 0 < j by omega)
    simp only [v,h,ite_eq_right e,F]; have := g.large; have := g.dim
    nlinarith

theorem grow (j : ℕ) : 2 ≤ g.E j := by have := g.floorE j; omega

theorem trend (j : ℕ) : j ≤ g.a j := by
  induction j with
  | zero => omega
  | succ j ih => rw [succ]; have := g.grow j; omega

theorem factor {j k : ℕ} (l : j < k) : 4*(g.n j:ℤ) ∣ g.n k := by
  have a : g.a (j+1) ≤ g.a k := by
    apply monotone_nat_of_le_succ (f := g.a) _ l
    intro i; rw [succ]; omega
  have := g.grow j; rw [succ] at a
  have m := pow_dvd_pow (2:ℕ) (show 2+g.a j ≤ g.a k by omega)
  rw [pow_add] at m
  exact_mod_cast m

theorem chain {p q : Pass} (ne : p ≠ q) :
    (g.modQ p ∣ g.modQ q ∧ g.modQ p ∣ g.modQ q / 2) ∨
    (g.modQ q ∣ g.modQ p ∧ g.modQ q ∣ g.modQ p / 2) := by
  have step (i k : Pass) (lt : i.1 < k.1) :
      g.modQ i ∣ g.modQ k ∧ g.modQ i ∣ g.modQ k / 2 := by
    obtain ⟨t,ht⟩ := g.factor lt
    have m : 8*(g.n i.1:ℤ) ∣ 2*(g.n k.1:ℤ) := ⟨t,by rw [ht]; ring⟩
    have w : g.modQ i ∣ 2*(g.n k.1:ℤ) := by
      apply dvd_trans _ m
      unfold modQ; split
      · exact dvd_refl _
      · exact ⟨2,by ring⟩
    constructor
    · apply dvd_trans w; unfold modQ; split
      · exact ⟨4,by ring⟩
      · exact ⟨2,by ring⟩
    · apply dvd_trans w; unfold modQ; split
      · exact ⟨2,by omega⟩
      · exact ⟨1,by omega⟩
  rcases lt_trichotomy p.1 q.1 with lt|eq|gt
  · exact Or.inl (step p q lt)
  · obtain ⟨i,t⟩ := p; obtain ⟨k,b⟩ := q
    dsimp at eq; subst k
    have m : 4*(g.n i:ℤ) ∣ 8*(g.n i:ℤ) ∧ 4*(g.n i:ℤ) ∣ 8*(g.n i:ℤ)/2 :=
      ⟨⟨2,by ring⟩,⟨1,by omega⟩⟩
    cases t <;> cases b
    · exact False.elim (ne rfl)
    · exact Or.inl m
    · exact Or.inr m
    · exact False.elim (ne rfl)
  · exact Or.inr (step q p gt)

theorem on_plane (p : Pass) (z : ℤ) (c : colour (g.modQ p) z) : g.planes p.1 z := by
  have m := Int.emod_add_mul_ediv z (g.modQ p)
  rw [c] at m
  unfold planes; rw [← m]
  apply dvd_add
  · unfold modQ; split
    · exact ⟨2,by omega⟩
    · exact ⟨1,by omega⟩
  · apply dvd_mul_of_dvd_left
    unfold modQ; split
    · exact ⟨4,by ring⟩
    · exact ⟨2,by ring⟩
#print axioms chain

end Plan
end Scale
end
end Sandpile.Lattice
