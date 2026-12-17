import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.Real.Lemmas

/- Conditional reduction for Heinonen–Semmes 8, d = 1. -/
open MeasureTheory Metric
namespace LineCase
universe u

variable {X : Type u} [MetricSpace X]

def Regular (f : X → ℝ) : Prop :=
  ∃ (C : ℝ) (M : ℕ), 1 ≤ C ∧
    (∀ x y, dist (f x) (f y) ≤ C * dist x y) ∧
    ∀ t r : ℝ, 0 < r → ∃ S : Finset X, S.card ≤ M ∧
      ∀ x, dist (f x) t < r → ∃ z ∈ S, dist x z < C * r

def Growth [MeasurableSpace X] (μ : Measure X) (q : ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (x : X) (r : ℝ), 0 < r → (∃ a b : X, r < dist a b) →
    ENNReal.ofReal (r ^ q / C) ≤ μ (ball x r) ∧ μ (ball x r) ≤ ENNReal.ofReal (C * r ^ q)

def Bounds {n : ℕ} (a b : ℝ) (g : X → Fin n → ℝ) (x y : X) : Prop :=
  a * dist x y ≤ dist (g x) (g y) ∧ dist (g x) (g y) ≤ b * dist x y

def Embeds (X : Type u) [MetricSpace X] : Prop :=
  ∃ (n : ℕ) (a b : ℝ), 0 < a ∧ 0 < b ∧ ∃ g : X → Fin n → ℝ, ∀ x y, Bounds a b g x y

def Claim : Prop :=
  ∀ (X : Type u) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (q : ℝ) (f : X → ℝ),
    0 < q → Growth μ q → Regular f → Embeds X

def Samples (X : Type u) [MetricSpace X] : Prop :=
  ∃ (n : ℕ) (a b : ℝ), 0 < a ∧ 0 < b ∧
    ∀ S : Finset X, ∃ g : X → Fin n → ℝ, ∀ x ∈ S, ∀ y ∈ S, Bounds a b g x y

/-- Only nearly coincident projections require new scalar coordinates. -/
def Profiles (f : X → ℝ) : Prop :=
  ∃ (n : ℕ) (η a b : ℝ), 0 < η ∧ 0 < a ∧ 0 < b ∧
    ∀ S : Finset X, ∃ p : X → Fin n → ℝ, ∀ x ∈ S, ∀ y ∈ S,
      (∀ i, dist (p x i) (p y i) ≤ b * dist x y) ∧
      (dist (f x) (f y) < η * dist x y → ∃ i, a * dist x y ≤ dist (p x i) (p y i))

structure Inputs : Prop where
  dimension : ∀ (X : Type u) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (q : ℝ) (f : X → ℝ),
    1 < q → Growth μ q → Regular f → Subsingleton X
  chains : ∀ (X : Type u) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (q : ℝ) (f : X → ℝ),
    0 < q → q < 1 → Growth μ q → Regular f → Samples X
  profiles : ∀ (X : Type u) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (f : X → ℝ), Growth μ 1 → Regular f → Profiles f

theorem samples_of_profiles {f : X → ℝ} (hf : Regular f) (hp : Profiles f) : Samples X := by
  obtain ⟨C, _, _, lip, _⟩ := hf
  obtain ⟨n, η, a, b, hη, ha, hb, h⟩ := hp
  have hmax := hb.trans_le (le_max_right C b)
  refine ⟨n+1, min η a, max C b, lt_min hη ha, hmax, ?_⟩
  intro S
  obtain ⟨p, hp⟩ := h S
  let g : X → Fin (n+1) → ℝ := fun x => Fin.cons (α := fun _ => ℝ) (f x) (p x)
  refine ⟨g, ?_⟩
  intro x hx y hy
  obtain ⟨hu, hl⟩ := hp x hx y hy
  constructor
  · by_cases hs : dist (f x) (f y) < η * dist x y
    · obtain ⟨i, hi⟩ := hl hs
      exact (mul_le_mul_of_nonneg_right (min_le_right η a) dist_nonneg).trans
        (hi.trans (dist_le_pi_dist (g x) (g y) i.succ))
    · exact (mul_le_mul_of_nonneg_right (min_le_left η a) dist_nonneg).trans
        ((le_of_not_gt hs).trans (dist_le_pi_dist (g x) (g y) 0))
  · apply (dist_pi_le_iff (mul_nonneg hmax.le dist_nonneg)).2
    intro i
    cases i using Fin.cases with
    | zero => exact (lip x y).trans (mul_le_mul_of_nonneg_right (le_max_left C b) dist_nonneg)
    | succ j => exact (hu j).trans (mul_le_mul_of_nonneg_right (le_max_right C b) dist_nonneg)

/-- A single dimension and a single pair of constants work on the whole space. -/
theorem of_samples (hs : Samples X) : Embeds X := by
  classical
  obtain ⟨n, a, b, ha, hb, h⟩ := hs
  refine ⟨n, a, b, ha, hb, ?_⟩
  rcases isEmpty_or_nonempty X with he | ho
  · exact ⟨0, fun x => isEmptyElim x⟩
  obtain ⟨o⟩ := ho
  let box := Set.univ.pi fun x : X => closedBall (0 : Fin n → ℝ) (b * dist x o)
  have hc : IsCompact box := isCompact_univ_pi fun x => isCompact_closedBall _ _
  let pair := fun (x y : X) => {g : X → Fin n → ℝ | Bounds a b g x y}
  have hp : ∀ x y, IsClosed (pair x y) := by
    intro x y
    have hd := (continuous_apply (A := fun _ : X => Fin n → ℝ) x).dist (continuous_apply y)
    exact (isClosed_le continuous_const hd).inter (isClosed_le hd continuous_const)
  let T := fun S : Finset X => box ∩ ⋂ x ∈ (S : Set X), ⋂ y ∈ (S : Set X), pair x y
  have ht : ∀ S, IsCompact (T S) := fun S => hc.inter_right
    (isClosed_biInter fun x _ => isClosed_biInter fun y _ => hp x y)
  have anti : Antitone T := by
    intro S U hSU g hg
    simp only [T, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_coe] at hg ⊢
    exact ⟨hg.1, fun x hx y hy => hg.2 x (hSU hx) y (hSU hy)⟩
  have hd : Directed (· ⊇ ·) T := fun S U =>
    ⟨S ∪ U, anti Finset.subset_union_left, anti Finset.subset_union_right⟩
  have hn : ∀ S, (T S).Nonempty := by
    intro S
    obtain ⟨g, hg⟩ := h (insert o S)
    let k : X → Fin n → ℝ := fun x => if x ∈ S then g x - g o else 0
    refine ⟨k, ?_⟩
    simp only [T, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_coe]
    constructor
    · intro x _
      rw [mem_closedBall]
      by_cases hx : x ∈ S
      · simpa [k, hx, dist_eq_norm] using (hg x (Finset.mem_insert_of_mem hx) o (Finset.mem_insert_self ..)).2
      · simpa [k, hx] using mul_nonneg hb.le (dist_nonneg (x := x) (y := o))
    · intro x hx y hy
      simpa [pair, Bounds, k, hx, hy, dist_sub_right] using
        hg x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    T hd hn ht (fun S => (ht S).isClosed)
  refine ⟨g, fun x y => ?_⟩
  have hxy := Set.mem_iInter.mp hg {x, y}
  simp only [T, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_coe] at hxy
  exact hxy.2 x (by simp) y (by simp)

theorem main_of_inputs : Inputs.{u} → Claim.{u} := by
  intro H X _ _ _ μ q f hq hμ hf
  rcases lt_trichotomy q 1 with h | rfl | h
  · exact of_samples (H.chains X μ q f hq h hμ hf)
  · exact of_samples (samples_of_profiles hf (H.profiles X μ f hμ hf))
  · have := H.dimension X μ q f h hμ hf
    exact ⟨1, 1, 1, zero_lt_one, zero_lt_one, 0, fun x y => by
      rw [Subsingleton.elim x y]
      simp [Bounds]⟩

end LineCase
