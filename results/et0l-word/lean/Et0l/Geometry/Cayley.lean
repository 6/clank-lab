import Et0l.Defs

/-!
# Balls, ends and subgroups in a Cayley graph: definitions

`φ` lists a finite generating set closed under inverses (`IsSymmGen`). The distance of `g` and `h`
is `wlen φ (g⁻¹ * h)`. These definitions are shared by all files on the geometry of the paper.
-/

namespace Et0l

variable {A G : Type*} [Group G]

/-- `g` and `h` are joined by a walk in the Cayley graph whose vertices all have distance greater
than `r` from `x`. For `g = h` nothing is required. -/
def Joined (φ : A → G) (x : G) (r : ℕ) : G → G → Prop :=
  Relation.ReflTransGen fun u v =>
    r < wlen φ (x⁻¹ * u) ∧ r < wlen φ (x⁻¹ * v) ∧ ∃ a, v = u * φ a

/-- One-ended: infinite, and all elements far from `1` are joined outside a given ball. -/
def OneEnded (φ : A → G) : Prop :=
  Infinite G ∧ ∀ r, ∃ Δ, ∀ g h, Δ < wlen φ g → Δ < wlen φ h → Joined φ 1 r g h

/-- No finitely generated subgroup is one-ended. -/
def NoOneEnded (G : Type*) [Group G] : Prop :=
  ∀ (K : Subgroup G) (m : ℕ) (σ : Fin m → K), IsSymmGen σ → ¬ OneEnded σ

/-- `σ` lists generators of the subgroup `K`, and `K` is undistorted. -/
def UndistGen (φ : A → G) (K : Subgroup G) {m : ℕ} (σ : Fin m → K) : Prop :=
  IsSymmGen σ ∧ ∃ C : ℕ, ∀ h : K, wlen σ h ≤ C * (wlen φ (h : G) + 1)

/-- `K` is finitely generated and undistorted. -/
def Undist (φ : A → G) (K : Subgroup G) : Prop := ∃ (m : ℕ) (σ : Fin m → K), UndistGen φ K σ

/-- The property `𝒞(r, Δ)` of the paper: outside the ball of radius `Δ` about `x`, each coset
of `K` lies in one component of the complement of the ball of radius `r` about `x`. -/
def SeesOne (φ : A → G) (K : Subgroup G) (r Δ : ℕ) : Prop :=
  ∀ x g : G, ∀ h ∈ K, ∀ h' ∈ K, Δ < wlen φ (x⁻¹ * (g * h)) → Δ < wlen φ (x⁻¹ * (g * h')) →
    Joined φ x r (g * h) (g * h')

end Et0l
