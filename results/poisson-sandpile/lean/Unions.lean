import FlagTests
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

theorem miss_bound (pad : u.Padding) (h : Rates μ r p f)
    (sum : s+r=d) (room : 9 ≤ s) (j : ℕ) (x : Site d) {b : ℝ}
    (rate : ∀ m k : ℕ, s ≤ m → u.L j ^ m ≤ k * u.loss j ^ m →
      b ≤ k * f^(u.n j ^ d)) :
    μ.real {a | u.miss (readField a) r j (u.X s r j a) x} ≤
      (2:ℝ)^d * (u.L j:ℝ)^d * Real.exp (-b) := by
  let qs := (Finset.univ : Finset (Fin d → Prop)).toList
  let l := qs ×ˢ (tile (u.L j) x)
  let g := fun t : (Fin d → Prop) × Site d => {a | j < r ∧
    weight t.1 = (↑(r-(j+1):ℕ):ℤ) ∧ a ∈ u.Failed s r j x t.1 t.2}
  refine (list_bound l g (Real.exp_pos (-b)).le ?_ ?_).trans ?_
  · rintro a ⟨lt,bad⟩
    unfold Stage.Seeded at bad
    push Not at bad
    obtain ⟨Q,wt,z,hz,fail⟩ := bad
    refine ⟨(Q,z), List.mem_product.mpr ⟨by simp [qs],
      (in_tile (by have := u.pos j; omega)).mpr hz⟩,lt,wt,?_⟩
    rintro ⟨y,st,fl⟩; exact fail y st fl
  · rintro ⟨Q,z⟩ ht
    by_cases e : j < r ∧ weight Q = (↑(r-(j+1):ℕ):ℤ)
    · have hz := (in_tile (show 0 < u.L j by have := u.pos j; omega)).mp
        (List.mem_product.mp ht).2
      exact (measureReal_mono (fun a (ha : a ∈ g (Q,z)) => ha.2.2)).trans
        (fail_bound pad h e.1 sum room Q e.2 z hz rate)
    · have he : g (Q,z) = ∅ := Set.eq_empty_of_forall_notMem fun _ t => e ⟨t.1,t.2.1⟩
      rw [he,measureReal_empty]; exact (Real.exp_pos _).le
  · unfold l; rw [List.length_product]; simp [qs,tile_len]

theorem defect_site (h : Rates μ r p f) (s : ℕ) (x : Site d) :
    μ.real {a | s < 2*badCount (readField a).P x} ≤
      (2*(d:ℝ))^(s/2)*p^(s/2) := by
  let l := tuples (adj x) (s/2)
  let g := fun t : List (Site d) => {a | t.Nodup ∧ a ∈ many (bit 0) t}
  refine (list_bound l g (pow_nonneg h.pp (s/2)) ?_ ?_).trans ?_
  · intro a ha
    let w := (adj x).filter (fun y => decide ((readField a).P y))
    have e : s < 2*w.length := ha
    refine ⟨w.take (s/2),mem_tuples.mpr ⟨List.length_take_of_le (by omega),
      fun i hi => List.mem_of_mem_filter (List.mem_of_mem_take hi)⟩,
      ((adj_nodup x).filter _).take,?_⟩
    intro i hi
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take hi)).2
  · intro t ht
    by_cases nd : t.Nodup
    · exact (measureReal_mono (fun a (ha : a ∈ g t) => ha.2)).trans_eq
        ((bit_eq h.toIndependent h.pbit nd).trans (by rw [(mem_tuples.mp ht).1]))
    · have he : g t = ∅ := Set.eq_empty_of_forall_notMem fun _ e => nd e.1
      rw [he,measureReal_empty]; exact pow_nonneg h.pp _
  · simp [l,tuples_length]

theorem defect_bound (u : Schedule d) (h : Rates μ r p f) (s : ℕ) (x : Site d) :
    μ.real {a | u.defect (readField a) s x} ≤
      (u.n 1 : ℝ)^d * ((2*d)^(s/2)*p^(s/2)) := by
  refine (list_bound (tile (u.n 1) x) (fun i => {a | s < 2*badCount (readField a).P i})
    (mul_nonneg (pow_nonneg (by positivity) _) (pow_nonneg h.pp _)) ?_
    (fun i _ => defect_site h s i)).trans ?_
  · rintro a ⟨i,hi,w⟩; exact ⟨i,(in_tile (u.unit 1)).mpr hi,w⟩
  · simp [tile_len]
#print axioms miss_bound
#print axioms defect_bound

end Schedule
end
end Sandpile.Lattice
