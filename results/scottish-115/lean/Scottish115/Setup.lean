import Scottish115.Statement
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.Linarith

/-! Geometric data and finite-time conditions from the hand proof.
We use the ambient Euclidean distance on the unit sphere. -/

noncomputable section
namespace Scottish115

abbrev HopfSphere := ↥(Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)

/-- A conjugate of a finite-order scalar rotation. The identity has order one. -/
def Model (f : S3 ≃ₜ S3) : Prop :=
  ∃ (H : HopfSphere ≃ₜ S3) (u : ℂ), (∃ k : ℕ, 0 < k ∧ u ^ k = 1) ∧
    ∀ z : HopfSphere, (H.symm (f (H z))).val = u • z.val

variable {X : Type*} [MetricSpace X]

def ShortPath (f : X ≃ₜ X) (p : X) (r : ℝ) : Prop :=
  ∃ c : Path p (f p), ∀ t, dist (c t) p < r ∧ dist (f (c t)) p < r ∧
    dist (f.symm (c t)) p < r ∧ dist (f.symm (f.symm (c t))) p < r

theorem ShortPath.endpoint {f : X ≃ₜ X} {p : X} {r : ℝ} (h : ShortPath f p r) :
    dist (f p) p < r := by
  obtain ⟨c, hc⟩ := h
  simpa only [c.target] using (hc 1).1

def move (g : X ≃ₜ X) (b : Bool) : X → X := if b then g else g.symm

def Hits (g : X ≃ₜ X) (x : X) (b : Bool) (N : ℕ) (ε : ℝ) : Prop :=
  ∀ y : X, ∃ j ≤ N, dist ((move g b)^[j] x) y < ε

/-- The sign can depend on the initial point. -/
def Avoids (g : X ≃ₜ X) (S K : Set X) (N : ℕ) : Prop :=
  ∀ x ∈ K, ∃ b : Bool, ∀ j ≤ N, (move g b)^[j] x ∉ S

def pair (f : X ≃ₜ X) : C(X, X) × C(X, X) :=
  (⟨f, f.continuous⟩, ⟨f.symm, f.symm.continuous⟩)

variable [CompactSpace X]

def D (f g : X ≃ₜ X) : ℝ := dist (pair f) (pair g)

theorem move_dist_le (f g : X ≃ₜ X) (b : Bool) (x : X) :
    dist (move f b x) (move g b x) ≤ D f g := by
  rw [D, Prod.dist_eq]
  cases b
  · exact le_trans (ContinuousMap.dist_apply_le_dist (f := (pair f).2) (g := (pair g).2) x)
      (le_max_right _ _)
  · exact le_trans (ContinuousMap.dist_apply_le_dist (f := (pair f).1) (g := (pair g).1) x)
      (le_max_left _ _)

def Good (p q : S3) (f : S3 ≃ₜ S3) (r : ℝ) : Prop :=
  Model f ∧ ShortPath f p r ∧ ShortPath f q r

def Initial : Prop := ∀ p q : S3, ∃ f : S3 ≃ₜ S3, Good p q f (1/20)

/-- Comparison map, exceptional set and uniform time horizon chosen before the width. -/
def Prepare : Prop :=
  ∀ (p q : S3) (f : S3 ≃ₜ S3) (r : ℝ), 0 < r → r < 1/10 → Good p q f r →
    ∀ K : Set S3, IsCompact K → (∀ x ∈ K, 4*r ≤ dist x p ∧ 4*r ≤ dist x q) →
      ∀ ε : ℝ, 0 < ε → ∃ (G : S3 ≃ₜ S3) (S : Set S3) (N : ℕ),
        IsClosed S ∧ Avoids G S K N ∧ (∀ x b, Hits G x b N (ε/2)) ∧
        ∀ t : ℝ, 0 < t → ∃ h : S3 ≃ₜ S3, Good p q h t ∧ D h f < 6*r ∧
          ∀ x ∉ S, ∀ b, move h b x = move G b x

def Stable : Prop :=
  ∀ (G : S3 ≃ₜ S3) (S K : Set S3) (N : ℕ) (ε : ℝ), IsCompact K → IsClosed S →
    0 < ε → Avoids G S K N → (∀ x b, Hits G x b N (ε/2)) →
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ h : S3 ≃ₜ S3, (∀ x ∉ S, ∀ b, move h b x = move G b x) →
      ∀ u : S3 ≃ₜ S3, D u h < ρ → ∀ x ∈ K, ∃ b, Hits u x b N ε

/-- Lemma 2. The same tolerance works for arbitrarily small next radii. -/
def Step : Prop :=
  ∀ (p q : S3) (f : S3 ≃ₜ S3) (r : ℝ), 0 < r → r < 1/10 → Good p q f r →
    ∀ K : Set S3, IsCompact K → (∀ x ∈ K, 4*r ≤ dist x p ∧ 4*r ≤ dist x q) →
      ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (ρ : ℝ), 0 < ρ ∧
        ∀ t : ℝ, 0 < t → ∃ h : S3 ≃ₜ S3, Good p q h t ∧ D h f < 6*r ∧
          ∀ u : S3 ≃ₜ S3, D u h < ρ → ∀ x ∈ K, ∃ b, Hits u x b N ε

end Scottish115
