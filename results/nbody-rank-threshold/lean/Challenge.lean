import Complete

/- The variables of the motion are positions and velocities.
   The only cited input uses positions and momenta. -/
open Filter MeasureTheory Set
open scoped Topology
noncomputable section
namespace Challenge

variable {n d : ℕ}
abbrev Q (n d : ℕ) := Fin n → EuclideanSpace ℝ (Fin d)
abbrev Phase (n d : ℕ) := Q n d × Q n d

def orbit (m : Fin n → ℝ) (x : ℝ → Phase n d) (t : ℝ) :=
  Function.Injective (x t).1 ∧
    HasDerivAt x ((x t).2, fun i => ∑ j, if i = j then 0 else
      (m j / ‖(x t).1 j - (x t).1 i‖ ^ 3) • ((x t).1 j - (x t).1 i)) t

def L (m : Fin n → ℝ) (z : Phase n d) : Matrix (Fin d) (Fin d) ℝ :=
  let c := (∑ i, m i)⁻¹ • ∑ i, m i • z.1 i
  fun a b => ∑ i, m i * (((z.1 i - c) a) * z.2 i b - ((z.1 i - c) b) * z.2 i a)

theorem endpoint (hn : 3 ≤ n) (hd : 2 ≤ d) (m : Fin n → ℝ) (hm : ∀ i, 0 < m i)
    (x : ℝ → Phase n d) (T : ℝ) (ht : T ≠ 0)
    (hx : ∀ t ∈ uIcc 0 T \ {T}, orbit m x t)
    (he : ¬ ∃ y, y 0 = x 0 ∧ ∀ t ∈ uIcc 0 T, orbit m y t)
    (hr : 2 * (n - 3) < (L m (x 0)).rank) :
    ∃ q : Q n d, ¬ Function.Injective q ∧
      Tendsto (fun t => (x t).1) (𝓝[uIcc 0 T \ {T}] T) (𝓝 q) ∧
      ∀ i j k l, i ≠ j → k ≠ l → q i = q j → q k = q l →
        (k,l) = (i,j) ∨ (k,l) = (j,i) :=
  RankThreshold.simple_binary (z := x 0) (x := x) (T := T) hn hd hm ⟨rfl, ht, hx, he⟩ hr

theorem almost_everywhere (hn : 3 ≤ n) (hd : 2 * n - 4 ≤ d)
    (m : Fin n → ℝ) (hm : ∀ i, 0 < m i) :
    ∀ᵐ z : Phase n d, Function.Injective z.1 → ∃ x, x 0 = z ∧ ∀ t, orbit m x t :=
  RankThreshold.global hn hd hm

example (m : Fin 8 → ℝ) (hm : ∀ i, 0 < m i) :
    ∀ᵐ z : Phase 8 12, Function.Injective z.1 → ∃ x, x 0 = z ∧ ∀ t, orbit m x t :=
  almost_everywhere (by decide) (by decide) m hm

/-- info: 'Challenge.endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms endpoint

/-- info: 'RankThreshold.global_of_fk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RankThreshold.global_of_fk

/-- info: 'Challenge.almost_everywhere' depends on axioms: [propext, Classical.choice, Quot.sound, RankThreshold.fk_full_volume] -/
#guard_msgs in
#print axioms almost_everywhere
end Challenge
