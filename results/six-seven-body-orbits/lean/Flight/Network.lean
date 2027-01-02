import Flight.ComparisonCost

/-! # Impulse accounting on the finite interaction graph -/

noncomputable section
namespace SixSeven.Flight
open NBody Set
open scoped Classical
variable {ι : Type} [Setting] [Fintype ι]

structure Network (ι : Type) where
  mass : ι ⊕ Bool → ℝ
  x : ℝ → ι ⊕ Bool → Space
  u : ℝ → ι ⊕ Bool → Space
  z : ℝ → ι ⊕ Bool → Space
  err : ℝ → ι ⊕ Bool → Space
  tail : ℝ → ι ⊕ Bool → Space
  center : Space

namespace Network
variable (p : Network ι)

def start : Snapshot ι := ⟨p.x 0,p.u 0,p.center⟩

def diff (x : ℝ → ι ⊕ Bool → Space) (i j : ι ⊕ Bool) (t : ℝ) := x t i - x t j

def others (i j k : ι ⊕ Bool) (t : ℝ) :=
  if j = k then 0 else pull p.mass (p.x t) i k

def rest (i j : ι ⊕ Bool) (t : ℝ) := (∑ k, p.others i j k t) + p.err t i

lemma split (i j : ι ⊕ Bool) (hl : link i j) (t : ℝ) :
    drag p.mass (p.x t) i + p.err t i =
    p.mass j • grav (p.x t j-p.x t i) + p.rest i j t := by
  have he (k : ι ⊕ Bool) : pull p.mass (p.x t) i k =
      (if j = k then p.mass j • grav (p.x t j-p.x t i) else 0) + p.others i j k t := by
    by_cases h : j = k
    · subst k; simp [others,Flight.pull,hl]
    simp [others,h]
  unfold drag rest
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ j),add_assoc]

structure Motion (b : ℝ) : Prop where
  position : ∀ t ∈ Icc 0 b, ∀ i, HasDerivAt (fun r => p.x r i) (p.u t i-p.tail t i) t
  velocity : ∀ t ∈ Icc 0 b, ∀ i, HasDerivAt (fun r => p.u r i)
    (drag p.mass (p.x t) i + p.err t i) t
  corrected : ∀ t ∈ Icc 0 b, ∀ i, HasDerivAt (fun r => p.z r i) (p.u t i) t
  initial : p.z 0 = p.x 0

structure Bounds (b K : ℝ) : Prop where
  mass : ∀ i, |p.mass i| ≤ K
  pull : ∀ i j, link i j → Cost b (fun t => Flight.pull p.mass (p.x t) i j) (K / p.start.J i j)

variable {p} {b K R D : ℝ} {i j : ι ⊕ Bool}

lemma Motion.restrict (h : p.Motion b) {a : ℝ} (ha : a ≤ b) : p.Motion a :=
  ⟨fun t ht => h.position t ⟨ht.1,ht.2.trans ha⟩,
    fun t ht => h.velocity t ⟨ht.1,ht.2.trans ha⟩,
    fun t ht => h.corrected t ⟨ht.1,ht.2.trans ha⟩,h.initial⟩

lemma Motion.turn (h : p.Motion b) (hl : link i j) :
    Turn b (-(p.mass i+p.mass j)) (diff p.x i j) (diff p.u i j) (diff p.tail i j)
      (fun t => p.rest i j t - p.rest j i t) := by
  constructor
  · intro t ht
    exact ((h.position t ht i).fun_sub (h.position t ht j)).congr_deriv (by unfold diff; abel)
  intro t ht
  refine ((h.velocity t ht i).fun_sub (h.velocity t ht j)).congr_deriv ?_
  rw [p.split i j hl,p.split j i hl.symm,diff,← neg_sub (p.x t i) (p.x t j),grav_neg]
  module

lemma Motion.correction (h : p.Motion b) (hb : 0 ≤ b)
    (ht : Cost b (diff p.tail i j) D) :
    ‖diff p.z i j b - diff p.x i j b‖ ≤ D := by
  have hd := ht.change (g := fun t => diff p.z i j t - diff p.x i j t) hb (by
    intro t ht
    refine (((h.corrected t ht i).fun_sub (h.corrected t ht j)).fun_sub
      ((h.position t ht i).fun_sub (h.position t ht j))).congr_deriv ?_
    unfold diff; abel)
  simpa only [diff,h.initial,sub_self,sub_zero] using hd

lemma Bounds.neighbors (h : p.Bounds b K) (hb : 0 ≤ b) (hK : 0 ≤ K)
    (hR : 0 ≤ R) (hn : ∀ k, link i k → j ≠ k → 1/(p.start.J i k) ≤ R)
    (he : Cost b (fun t => p.err t i) R) :
    Cost b (p.rest i j) ((Fintype.card (ι ⊕ Bool)*K+1)*R) := by
  have hp (k) : Cost b (p.others i j k) (K*R) := by
    unfold others
    by_cases hj : j = k
    · simp only [hj,↓reduceIte]; exact Cost.zero (E := Space) b (by positivity)
    by_cases hl : link i k
    · simp only [hj,↓reduceIte]
      exact (h.pull i k hl).mono (by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (hn k hl hj) hK)
    simp only [hj,Flight.pull,hl,↓reduceIte]
    exact Cost.zero (E := Space) b (by positivity)
  exact ((Cost.sum hb hp).add he hb).mono (le_of_eq (by ring))

lemma Bounds.all (h : p.Bounds b K) (hb : 0 ≤ b) (hK : 0 ≤ K)
    (hR : 0 ≤ R) (hn : ∀ k, link i k → 1/(p.start.J i k) ≤ R)
    (he : Cost b (fun t => p.err t i) R) :
    Cost b (fun t => drag p.mass (p.x t) i + p.err t i) ((Fintype.card (ι ⊕ Bool)*K+1)*R) := by
  have hp (k) : Cost b (fun t => Flight.pull p.mass (p.x t) i k) (K*R) := by
    by_cases hl : link i k
    · exact (h.pull i k hl).mono (by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (hn k hl) hK)
    simp only [Flight.pull,hl,↓reduceIte]
    exact Cost.zero (E := Space) b (by positivity)
  exact ((Cost.sum hb hp).add he hb).mono (le_of_eq (by ring))

end Network
end SixSeven.Flight
