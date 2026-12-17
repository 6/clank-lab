import Dimension
import Mathlib.MeasureTheory.Measure.Real

/- Local and geometric data before signing. -/
open Finset MeasureTheory Metric
open scoped Classical
namespace LineCase
noncomputable section
universe u
variable {X : Type u} [MetricSpace X] [MeasurableSpace X]

structure Frame (X : Type u) [MetricSpace X] (f : X → ℝ) (F : Finset X) (P : ℕ) (K : ℝ) where
  N : ℕ
  s : ℕ → ℝ
  pos : ∀ i, 0 < s i
  anti : Antitone s
  scale : ∀ i j, s (i+j) = s i / 2^j
  cut : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ∃ k < N, s k ≤ dist x y ∧ dist x y < 2*s k
  S : ℕ → Finset X
  ends : ∀ i, N ≤ i → S i = ∅
  par : ℕ → X → X
  parent : ∀ i, ∀ x ∈ S (i+1), par i x ∈ S i
  shift : ∀ i, ∀ x ∈ S (i+1), dist x (par i x) ≤ s i
  U : ℕ → X → X → Prop
  nested : ∀ i, ∀ c ∈ S (i+1), ∀ x, U (i+1) c x → U i (par i c) x
  central : ∀ i, ∀ c ∈ S i, ∀ x, dist x c < 4*s i → U i c x
  boundary : ∀ i, ∀ c ∈ S i, ∀ x y, dist x y < 2*s i →
    U i c x → ¬U i c y → 4*s i ≤ dist (f x) (f c)
  rad : ∀ i, ∀ c ∈ S i, ∀ x, U i c x → dist x c ≤ K*s i
  top : ∀ x ∈ F, ∀ c ∈ S 0, dist x c ≤ K*s 0
  packing : ∀ x ∈ F, ∀ i, ((S i).filter fun c => dist x c ≤ (2*K+2)*s i).card ≤ P

variable {F : Finset X} {P : ℕ} {K : ℝ} {f : X → ℝ}

def Remote (μ : Measure X) (f : X → ℝ) (x y : X) (r R B v : ℝ) : Prop :=
  ∃ A : Set X, MeasurableSet A ∧ A ⊆ f ⁻¹' Set.uIcc (f x) (f y) ∧
    (∀ z ∈ A, r ≤ dist x z ∧ dist x z ≤ R) ∧ |v| ≤ B * μ.real A

structure Event (μ : Measure X) (f : X → ℝ) (U : X → Prop) (c : X) (s δ K B : ℝ) where
  p : X → ℝ
  J : ℝ
  bounded : ∀ x, |p x| ≤ 1
  jump : |J| ≤ 1
  left : ∀ x, f x ≤ f c - s → p x = 0
  right : ∀ x, f c + s ≤ f x → p x = J
  localFee : ∀ x y, U x → U y → dist x y < δ*s →
    Remote μ f x y (δ*s) ((3*K+4)*s) B (s * (p x - p y))

def Event.zero (μ : Measure X) (f : X → ℝ) (U : X → Prop) (c : X) (s δ K B : ℝ) :
    Event μ f U c s δ K B where
  p := fun _ => 0
  J := 0
  bounded := by simp
  jump := by simp
  left := by simp
  right := by simp
  localFee := fun _ _ _ _ _ => ⟨∅, MeasurableSet.empty, Set.empty_subset _, by simp, by simp⟩

/-- All profiles for one label, before applying the scale residue. -/
def Label (D : Frame X f F P K) (μ : Measure X) (δ B : ℝ) :=
  ∀ i c, Event μ f (D.U i c) c (D.s i) δ K B

def Separates (D : Frame X f F P K) (μ : Measure X) (δ B τ : ℝ) {n : ℕ}
    (E : Fin n → Label D μ δ B) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, ∀ k < D.N, D.s k ≤ dist x y → dist x y < 2*D.s k →
    dist (f x) (f y) < τ*D.s k →
    ∃ a, ∃ c ∈ D.S k, D.U k c x ∧ D.U k c y ∧
      |(E a k c).p x - (E a k c).p y| = 1 ∧
      ∀ z ∈ D.S k, z ≠ c → D.U k z x → D.U k z y →
        (E a k z).p x = (E a k z).p y

end
end LineCase
