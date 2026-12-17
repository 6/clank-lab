import Roots

namespace Width.Star
open Finset GreedyRanks
open scoped Classical
noncomputable section

variable {m : ℕ} (ξ : Fin m → List ℂ)

/-- Only the null-vector equation for the affine marks is retained. -/
def multiple (a : V ξ → ℕ) (K : Finset (V ξ)) (δ : V ξ → ℕ) (b : ℕ) :=
  2 ≤ b ∧ (∀ v ∈ K, a v = b * δ v) ∧
    ∀ v ∈ K, 2 * δ v = ∑ w, if E ξ v w ∧ w ∈ K then δ w else 0

def cut (K : Finset (V ξ)) (j k : V ξ) :=
  j ∉ K ∧ k ∈ K ∧ E ξ j k ∧
    ∀ x y, x ∉ K → y ∈ K → E ξ x y → x = j ∧ y = k

/-- The alternatives in the original numbering of Geometry 8.1. -/
def exceptional (a : V ξ → ℕ) :=
  (∃ δ b, multiple ξ a univ δ b) ∨
  (∃ K j k, cut ξ K j k ∧ a j = 1 ∧ a k = 1) ∨
  (∃ K j k δ b, cut ξ K j k ∧ a j = 1 ∧ multiple ξ a K δ b ∧ δ k = 1)

structure Inputs : Prop where
  /-- Crawley-Boevey, Geometry of the moment map, Theorem 8.1 (pp. 22–23).
  If α ∈ Fλ ∖ Σλ then, after passage to an equivalent pair followed by
  restriction to its support, one of the following holds.
  I. Extended Dynkin with minimal positive imaginary root δ, and either
  λ·δ = 0 and α = mδ, or in characteristic p > 0, λ·δ ≠ 0 and α = mpδ.
  In both cases m ≥ 2.
  II and III use a partition J,K with just one crossing arrow between
  j ∈ J and k ∈ K and αⱼ = 1. In II, αₖ = 1 and ∑ᵢ∈K λᵢαᵢ = 0.
  In III the K subquiver is extended Dynkin with extending vertex k,
  minimal positive imaginary root δ, λ·δ = 0 and α restricted to K
  equal to mδ for m ≥ 2.
  Here the field is ℂ, λ = 0 (no admissible reflections, F₀ the fundamental
  region), and support is full. We restrict to s > 0 and dᵢ ≥ 2. The
  conclusion retains the null-root equations and in III the condition δₖ = 1. -/
  geometry : ∀ {s : ℕ}, 0 < s → ∀ (l : Fin s → List ℂ) (a : V l → ℕ),
    (∀ i, 2 ≤ (l i).length) → (∀ v, 0 < a v) → fundamental l a → ¬member l 0 a → exceptional l a
  /-- Crawley-Boevey, On matrices in prescribed conjugacy classes,
  arXiv:math/0103101v5, Theorem 1 (pp. 1–2). Over an algebraically closed
  field take s classes of n × n matrices, with annihilators ∏ⱼ(X − ξᵢⱼ)
  of lengths dᵢ ≥ 2, repetitions allowed. Set α₀ = n, αᵢⱼ = rank of the
  first j factors evaluated on a representative, λ₀ = −∑ᵢ ξᵢ₁ and
  λᵢⱼ = ξᵢⱼ − ξᵢ,ⱼ₊₁ for 1 ≤ j < dᵢ. An irreducible tuple summing to zero
  exists iff α ∈ Σλ. In that case every solution is conjugate to it for
  a real root, and there are infinitely many nonconjugate irreducible
  solutions for an imaginary root. Here ℂ, n,s > 0. We use sufficiency
  and forget irreducibility. -/
  classes : ∀ {n s : ℕ}, 0 < n → 0 < s →
    ∀ (l : Fin s → List ℂ) (A : Fin s → Challenge.MatrixN n),
      (∀ i, 2 ≤ (l i).length) → (∀ i, pre (A i) (l i) (l i).length = 0) →
      member l (param l) (α l A) →
      ∃ B : Fin s → Challenge.MatrixN n, (∀ i, conj (A i) (B i)) ∧ ∑ i, B i = 0

variable {ξ}
theorem harmonic {a δ : V ξ → ℕ} {K : Finset (V ξ)} {b : ℕ}
    (h : multiple ξ a K δ b) (v) (hv : v ∈ K) :
    2 * a v = ∑ w, if E ξ v w ∧ w ∈ K then a w else 0 := by
  rw [h.2.1 v hv, mul_left_comm, h.2.2 v hv, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  split
  · rename_i hw; exact (h.2.1 w hw.2).symm
  · exact mul_zero _

theorem annihilate {n : ℕ} {A : Fin m → Challenge.MatrixN n} (h : Chains ξ A) (i : Fin m) :
    pre (A i) (ξ i) (ξ i).length = 0 := by
  have hs := h.stop i
  rw [r, Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot,
    ← Matrix.toLin'_apply', LinearEquiv.map_eq_zero_iff] at hs
  exact hs
end
end Width.Star
