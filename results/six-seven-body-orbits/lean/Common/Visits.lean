import Common.Ending
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! Interface between the visit construction, ordinary pieces and the final
increase estimate. Bounds are stated on the pieces that survive excision.
The construction may also keep the witnesses to first and last crossings. -/
noncomputable section
namespace SixSeven
open NBody Set MeasureTheory Filter
open scoped ENNReal Topology

variable {n r : ℕ}

structure Visit (n : ℕ) where
  entry : ℝ
  exit : ℝ
  triple : Triple n

def left (V : Fin r → Visit n) : Fin (r+1) → ℝ := Fin.cons 0 (fun i => (V i).exit)
def right (V : Fin r → Visit n) (stop : ℝ) : Fin (r+1) → ℝ :=
  Fin.snoc (fun i => (V i).entry) stop

variable [Setting] {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)

namespace Triple
/-- Move all three entries to the same center. In the merged energy the
three internal interactions vanish by the zero value of the Lean kernel
at zero. No equation of motion is evaluated at this collapsed state. -/
def collapse (t : Triple n) (q : Config (Fin n)) : Config (Fin n) :=
  fun l => if l = t.i ∨ l = t.j ∨ l = t.k then t.cm hm q else q l

def Hstar (t : Triple n) (q u : Config (Fin n)) : ℝ :=
  totalEnergy m q u - totalEnergy m (t.collapse hm q) (t.collapse hm u)

def Same (t w : Triple n) : Prop := ∀ l, t.Outside l ↔ w.Outside l

def OuterBound (t : Triple n) (q : Config (Fin n)) (R : ℝ) : Prop :=
  ‖t.cm hm q‖ ≤ R ∧ ∀ l, t.Outside l → ‖q l‖ ≤ R
end Triple

def Ordinary (v : ℝ) (q u : Config (Fin n)) : Prop :=
  (∀ i j, i ≠ j → -(v^2) ≤ binding hm q u i j) ∧
  ∀ t : Triple n, h n v ≤ t.S hm q

structure VisitBounds (v C : ℝ) (q u : ℝ → Config (Fin n)) (b : Visit n) : Prop where
  enters : b.triple.S hm (q b.entry) = 2 * s n v
  leaves : b.triple.S hm (q b.exit) = 2 * s n v
  deep : ∃ τ ∈ Ioo b.entry b.exit, b.triple.S hm (q τ) ≤ h n v
  inside : ∀ τ ∈ Icc b.entry b.exit, b.triple.S hm (q τ) ≤ 2 * s n v
  separated : ∀ τ ∈ Icc b.entry b.exit, b.triple.Qge hm (q τ) (qScale n v)
  spin : ∀ τ ∈ Icc b.entry b.exit, ∀ i j,
    |b.triple.spin hm (q τ) (u τ) i j| ≤ C * lam n v
  positions : ∀ τ ∈ Icc b.entry b.exit, b.triple.OuterBound hm (q τ) (C*v)
  velocities : ∀ τ ∈ Icc b.entry b.exit, b.triple.OuterBound hm (u τ) (C*v)
  momentum : ∀ τ ∈ Icc b.entry b.exit, h n v ≤ b.triple.S hm (q τ) →
    ∀ w : Triple n, b.triple.Same w → w.Closest (q τ) → ‖w.p hm (u τ)‖ ≤ C*v

/-- The final ordinary piece may be a single point with a strict energy
overshoot at restart. The earlier ordinary inequalities do not apply there. -/
structure Schedule (v C δ T stop : ℝ) (q u : ℝ → Config (Fin n))
    (V : Fin r → Visit n) : Prop where
  ordered : ∀ i, left V i ≤ right V stop i
  visits : ∀ i, VisitBounds hm v C q u (V i)
  stop_mem : stop ∈ Icc 0 T
  regular : Regular m q u (Icc 0 stop)
  ordinary : ∀ i, left V i < stop → ∀ τ ∈ Icc (left V i) (right V stop i),
    Ordinary hm v (q τ) (u τ)
  stopped : ∃ i j, i ≠ j ∧ binding hm (q stop) (u stop) i j ≤ -(v^2)
  count : (r : ℝ) ≤ C * (1 + T*v / s n v)
  variation : (∑ i, eVariationOn
      (fun τ => (V i).triple.Hstar hm (q τ) (u τ) / v^2)
      (Icc (V i).entry (V i).exit)) ≤ ENNReal.ofReal δ

def VisitsEstimate (M T : ℝ) : Prop :=
  ∃ (C : ℝ) (δ : ℝ → ℝ) (bad : ℝ → Set (FullPhase (Fin n))),
    0 < C ∧ Tendsto δ atTop (𝓝 0) ∧ Tendsto (fun v => volume (bad v)) atTop (𝓝 0) ∧
    ∀ᶠ v in atTop, ∀ z ∈ Ending m M T, z ∉ bad v →
      ∃ (r : ℕ) (V : Fin r → Visit n) (stop : ℝ) (q u : ℝ → Config (Fin n)),
        (q 0, u 0) = z ∧ Schedule hm v C (δ v) T stop q u V

end SixSeven
