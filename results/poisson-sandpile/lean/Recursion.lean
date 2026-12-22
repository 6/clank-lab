import Unions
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
variable {μ : Measure (Bits d)} [IsProbabilityMeasure μ]

namespace Schedule
variable {u : Schedule d} {s r j : ℕ} {x y : Site d} {a b : Bits d}

variable {p f : ℝ}

def cost (u : Schedule d) (j : ℕ) (t : Bool) (q : ℝ) :=
  (7 * (T (u.N (j,t)) (u.R (j,t)) : ℝ))^d * q

structure Estimates (u : Schedule d) (s : ℕ) (p f : ℝ) where
  q : ℕ → ℝ
  w : ℕ → ℝ
  b : ℕ → ℝ
  pad : u.Padding
  pos : ∀ j, 0 ≤ q j
  wp : ∀ j, 0 ≤ w j
  qsmall : ∀ j, 0 < j → q j ≤ Real.exp (-↑j)
  init : (u.n 1 : ℝ)^d * ((2*d)^(s/2)*p^(s/2)) ≤ q 1/2
  first : ∀ j, 0 < j → (u.cost j false (q j))^(u.N (j,false)) ≤ w j
  small : ∀ j, 0 < j → u.cost j false (q j) ≤ Real.exp (-↑j)
  big : ∀ j, 0 < j → u.cost j true (w j) ≤ Real.exp (-↑j)
  second : ∀ j, 0 < j →
    (u.L j : ℝ)^d * (u.cost j true (w j))^(u.N (j,true)) ≤ q (j+1)/2
  rate : ∀ j m k : ℕ, s ≤ m → u.L j ^ m ≤ k * u.loss j ^ m →
      b j ≤ k * f^(u.n j ^ d)
  seed : ∀ j, (2:ℝ)^d * (u.L j:ℝ)^d * Real.exp (-(b j)) ≤ q (j+1)/2

namespace Estimates
variable (e : u.Estimates s p f) (h : Rates μ r p f)

include h in
theorem transfer (pos : 0 < j)
    (bd : ∀ i, μ.real {a | u.X s r j a i} ≤ e.q j) (x : Site d) :
    μ.real {a | u.input (u.X s r j a) (j,true) x} ≤ e.w j := by
  have m := local_marks e.pad s r j
  exact (carry_bound (u.data (j,false)) (u.X s r j) h.toIndependent m
    (fun _ _ far => u.disjoint far (e.pad.first j)) (e.pos j) bd x).trans (e.first j pos)

include h in
theorem promote_bound (pos : 0 < j)
    (bd : ∀ i, μ.real {a | u.X s r j a i} ≤ e.q j) (x : Site d) :
    μ.real {a | u.promote j (u.X s r j a) x} ≤ e.q (j+1)/2 := by
  have m := local_marks e.pad s r j
  have dis := fun i k (far : ¬Near (10*u.D (j,true)) i k) =>
    u.disjoint (j := j) far (show (2+u.rad j false)+(2+u.rad j false) ≤ 10*u.D (j,true)
      by have := e.pad.second j; omega)
  have out := carry_bound (u.data (j,true)) (fun a => u.input (u.X s r j a) (j,true))
    h.toIndependent m.carry dis (e.wp j) (e.transfer h pos bd)
  have c : 0 ≤ u.cost j true (e.w j) :=
    mul_nonneg (pow_nonneg (by positivity) _) (e.wp _)
  refine (list_bound (tile (u.L j) x) (fun i => {a | u.out j (u.X s r j a) i})
    (pow_nonneg c (u.N (j,true))) ?_ (fun i _ => out i)).trans ?_
  · rintro a ⟨i,hi,v⟩; exact ⟨i,(in_tile (by have := u.pos j; omega)).mpr hi,v⟩
  · rw [tile_len,Nat.cast_pow]; exact e.second j pos

include h in
theorem marks_bound (sum : s+r=d) (room : 9 ≤ s) (j : ℕ) (x : Site d) :
    μ.real {a | u.X s r j a x} ≤ e.q j := by
  induction j generalizing x with
  | zero => simpa [X,marks] using e.pos 0
  | succ j ih =>
    let E : Event d := {a | (j = 0 ∧ u.defect (readField a) s x) ∨
      u.promote j (u.X s r j a) x}
    let F : Event d := {a | u.miss (readField a) r j (u.X s r j a) x}
    have left : μ.real E ≤ e.q (j+1)/2 := by
      by_cases eq : j = 0
      · subst j
        have le : E ⊆ {a | u.defect (readField a) s x} := by
          rintro a (t|⟨y,_,v⟩)
          · exact t.2
          · exact False.elim v.1.1
        exact (measureReal_mono le).trans ((u.defect_bound h s x).trans e.init)
      · have le : E ⊆ {a | u.promote j (u.X s r j a) x} :=
          fun _ t => Or.resolve_left t fun v => eq v.1
        exact (measureReal_mono le).trans (e.promote_bound h (by omega) ih x)
    have right := (miss_bound e.pad h sum room j x (e.rate j)).trans (e.seed j)
    have sub : {a | u.X s r (j+1) a x} ⊆ E ∪ F := by
      intro a t; simp only [Set.mem_ofPred_eq,X,marks] at t
      exact or_assoc.mpr t
    apply (measureReal_mono sub).trans
    apply (measureReal_union_le E F).trans
    exact (add_le_add left right).trans_eq (add_halves _)

include h e in
theorem coverage (sum : s+r=d) (room : 9 ≤ s) (x : Site d) (pos : 0 < j) :
    μ.real {a | (u.slice j (u.X s r j a)).blocked x} ≤
      Real.exp (-↑j) + Real.exp (-↑j) := by
  have bd := e.marks_bound h sum room j
  have s1 := box_bound (u.data (j,false)) (u.X s r j) (e.pos j) bd x
  have s2 := box_bound (u.data (j,true)) (fun a => u.input (u.X s r j a) (j,true))
    (e.wp j) (e.transfer h pos bd) x
  exact (measureReal_union_le {a | (u.small j (u.X s r j a)).has x}
    {a | (u.big j (u.X s r j a)).has x}).trans
      (add_le_add (s1.trans (e.small j pos)) (s2.trans (e.big j pos)))

#print axioms coverage
end Estimates

end Schedule
end
end Sandpile.Lattice
