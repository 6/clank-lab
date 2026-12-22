import BitEvents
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

variable {α : Type} {f : α → Event d} {W : α → Finset (Key d)}
def many (f : α → Event d) (l : List α) : Event d := {a | ∀ i ∈ l, a ∈ f i}

theorem reads_many (l : List α) (h : ∀ i, Reads (f i) (W i)) :
    Reads (many f l) (l.toFinset.biUnion W) := by
  intro a b eq
  apply forall_congr'
  intro i; apply forall_congr'
  intro hi; exact h i a b fun k hk => eq k (Finset.mem_biUnion.mpr
    ⟨i,List.mem_toFinset.mpr hi,hk⟩)

theorem prod_many (ind : Independent μ) (l : List α) (h : ∀ i, Reads (f i) (W i))
    {R : α → α → Prop} (sep : l.Pairwise R) (dis : ∀ i j, R i j → Disjoint (W i) (W j)) :
    μ.real (many f l) = (l.map fun i => μ.real (f i)).prod := by
  induction l with
  | nil => simp [many]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.pairwise_cons.mp sep
    have m : many f (i::l) = f i ∩ many f l := by ext; simp [many]
    rw [m,(h i).mul (reads_many l h) _ ind,ih hl,List.map_cons,List.prod_cons]
    exact Finset.disjoint_left.mpr fun k hk hu => by
      obtain ⟨j,hj,he⟩ := Finset.mem_biUnion.mp hu
      exact Finset.disjoint_left.mp (dis i j (hi j (List.mem_toFinset.mp hj))) hk he

theorem bd_many (ind : Independent μ) (l : List α) (h : ∀ i, Reads (f i) (W i))
    {R : α → α → Prop} (sep : l.Pairwise R) (dis : ∀ i j, R i j → Disjoint (W i) (W j))
    {p : ℝ} (bd : ∀ i, μ.real (f i) ≤ p) : μ.real (many f l) ≤ p^l.length := by
  rw [prod_many ind l h sep dis]
  clear sep
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,List.length_cons,pow_succ']
    exact mul_le_mul (bd i) ih (List.prod_nonneg (by simp [measureReal_nonneg]))
      (measureReal_nonneg.trans (bd i))

variable (p : PassData) (M : Bits d → Region d)

theorem carry_bound {W' : Site d → Finset (Key d)} (ind : Independent μ)
    (localM : ∀ i, Reads {a | M a i} (W' i))
    (dis : ∀ i j, ¬Near (10*p.D) i j → Disjoint (W' i) (W' j))
    {q : ℝ} (hq : 0 ≤ q) (bd : ∀ i, μ.real {a | M a i} ≤ q) (x : Site d) :
    μ.real {a | p.carry (M a) x} ≤ (((7 * (T p.N p.R : ℝ))^d)*q)^p.N := by
  let f := fun l : List (Point d) => {a | Separated (10*p.D) l ∧ ∀ i ∈ l, M a i}
  refine (list_bound (tests p.N p.R x) f (pow_nonneg hq p.N)
    (fun a ha => carried_subset_union p.scale p.cap ha) ?_).trans ?_
  · intro l hl
    by_cases h : Separated (10*p.D) l
    · have v := bd_many ind l localM h dis bd
      rw [(test_geometry.mp hl).1] at v
      exact (measureReal_mono (fun a (ha : a ∈ f l) => ha.2)).trans v
    · have e : f l = ∅ := by simp [f,h]
      rw [e,measureReal_empty]; exact pow_nonneg hq _
  · rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hq _)
    exact_mod_cast test_count x p.cap (show 0 < p.R by have := p.large; omega)

theorem box_bound {q : ℝ} (hq : 0 ≤ q) (bd : ∀ i, μ.real {a | M a i} ≤ q)
    (x : Site d) :
    μ.real {a | (p.family (M a)).has x} ≤ (7 * (T p.N p.R : ℝ))^d*q := by
  refine (list_bound (box (2*T p.N p.R) x) (fun i => {a | M a i}) hq
    (fun a ha => p.has_mark ha) (fun i _ => bd i)).trans ?_
  rw [box_length]
  apply mul_le_mul_of_nonneg_right _ hq
  have t : 0 < T p.N p.R := Nat.mul_pos (Nat.mul_pos (by decide) p.cap)
    (by have := p.large; omega)
  exact_mod_cast Nat.pow_le_pow_left (show 2*(2*T p.N p.R)+1 ≤ 7*T p.N p.R by omega) d

#print axioms carry_bound

end
end Sandpile.Lattice
