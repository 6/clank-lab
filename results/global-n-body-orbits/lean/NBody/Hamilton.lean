import NBody.Kernel
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# The Hamiltonian of the paper and its gradients
-/

noncomputable section

namespace NBody

open Set
open scoped RealInnerProductSpace Topology Gradient

/-- `H = ∑ |pᵢ|²/(2mᵢ) - ∑_{i<j} mᵢ mⱼ |qᵢ - qⱼ|^(-α)`. -/
def hamiltonian {N d : ℕ} (α : ℝ) (m : Fin N → ℝ) (q p : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, ‖p i‖^2 / (2 * m i) -
    ∑ i, ∑ j ∈ Finset.Ioi i, m i * m j * ‖q i - q j‖ ^ (-α)

/-- Hamilton's equations at all real times, without collisions. The time derivative of `qᵢ` is the
gradient of `H` in `pᵢ`, and that of `pᵢ` is minus the gradient of `H` in `qᵢ`. -/
structure GlobalSolution {N d : ℕ} (α : ℝ) (m : Fin N → ℝ)
    (q p : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) : Prop where
  collisionFree : ∀ t, Function.Injective (q t)
  position : ∀ t i, HasDerivAt (fun s => q s i)
    (∇ (fun x => hamiltonian α m (q t) (Function.update (p t) i x)) (p t i)) t
  momentum : ∀ t i, HasDerivAt (fun s => p s i)
    (-∇ (fun x => hamiltonian α m (Function.update (q t) i x) (p t)) (q t i)) t

section Gradients
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

lemma gradient_sum {κ : Type*} (s : Finset κ) {f : κ → V → ℝ} {g : κ → V} {x : V}
    (h : ∀ i ∈ s, HasGradientAt (f i) (g i) x) :
    HasGradientAt (fun y => ∑ i ∈ s, f i y) (∑ i ∈ s, g i) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]
  exact HasFDerivAt.fun_sum fun i hi => (h i hi).hasFDerivAt

lemma gradient_norm_sq (c : ℝ) (x : V) :
    HasGradientAt (fun y => ‖y‖^2 / (2*c)) ((1/c) • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.mul_const (1/(2*c))
  have he : (fun y : V => ‖y‖^2 / (2*c)) = fun y => ‖y‖^2 * (1/(2*c)) := by
    funext y; ring
  rw [he]
  convert h using 1
  ext y
  simp
  ring

lemma gradient_power (α : ℝ) {x y : V} (h : x ≠ y) :
    HasGradientAt (fun z => ‖z - y‖ ^ (-α)) ((-(α * ‖x - y‖ ^ (-(α+2)))) • (x - y)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hp : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have h₁ := ((hasFDerivAt_id x).sub_const y).norm_sq
  have h₂ := h₁.rpow_const (p := -α/2) (Or.inl (by simpa using (pow_pos hp 2).ne'))
  have he (z : V) : (‖z - y‖^2) ^ (-α/2) = ‖z - y‖ ^ (-α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    push_cast
    ring
  have h₃ : (‖x - y‖^2) ^ (-α/2 - 1) = ‖x - y‖ ^ (-(α+2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    push_cast
    ring
  simp only [id_eq, he, h₃] at h₂
  convert h₂ using 1
  ext z
  simp
  ring

end Gradients

variable {N d : ℕ} {α : ℝ} {m : Fin N → ℝ} {q p : Fin N → EuclideanSpace ℝ (Fin d)}

lemma gradient_momentum (i : Fin N) :
    HasGradientAt (fun x => hamiltonian α m q (Function.update p i x)) ((1 / m i) • p i) (p i) := by
  have h : ∀ j ∈ Finset.univ, HasGradientAt
      (fun x => ‖Function.update p i x j‖^2 / (2 * m j))
      (if j = i then (1 / m i) • p i else 0) (p i) := by
    intro j _
    by_cases hj : j = i
    · subst hj
      simpa using gradient_norm_sq (m j) (p j)
    · simpa [hj] using hasGradientAt_const (p i) (‖p j‖^2 / (2 * m j))
  have hs := gradient_sum _ h
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hs
  rw [hasGradientAt_iff_hasFDerivAt] at hs ⊢
  exact hs.sub_const _

/-- One term of the interaction as a function of the position of body `i`. -/
lemma gradient_pair (hq : Function.Injective q) (i a b : Fin N) (hab : a ≠ b) :
    HasGradientAt (fun x => m a * m b *
        ‖Function.update q i x a - Function.update q i x b‖ ^ (-α))
      ((if a = i then (m i * m b * -(α * ‖q b - q i‖ ^ (-(α+2)))) • (q i - q b) else 0) +
        if b = i then (m i * m a * -(α * ‖q a - q i‖ ^ (-(α+2)))) • (q i - q a) else 0) (q i) := by
  have key (c : Fin N) (hc : c ≠ i) : HasGradientAt (fun x => m i * m c * ‖x - q c‖ ^ (-α))
      ((m i * m c * -(α * ‖q c - q i‖ ^ (-(α+2)))) • (q i - q c)) (q i) := by
    have h := gradient_power α (hq.ne hc.symm)
    rw [hasGradientAt_iff_hasFDerivAt] at h ⊢
    have h' := h.const_mul (m i * m c)
    convert h' using 1
    rw [norm_sub_rev (q c)]
    simp [mul_smul]
  by_cases ha : a = i
  · subst ha
    simpa [hab.symm] using key b hab.symm
  by_cases hb : b = i
  · subst hb
    have h := key a hab
    simpa [hab, norm_sub_rev (q a), mul_comm (m a)] using h
  · simpa [ha, hb] using hasGradientAt_const (q i) (m a * m b * ‖q a - q b‖ ^ (-α))

lemma gradient_position (hq : Function.Injective q) (i : Fin N) :
    HasGradientAt (fun x => hamiltonian α m (Function.update q i x) p)
      (-(m i • ∑ j ∈ Finset.univ.erase i, (m j * (α * ‖q j - q i‖ ^ (-(α+2)))) • (q j - q i)))
      (q i) := by
  have h := gradient_sum Finset.univ fun a _ => gradient_sum (Finset.Ioi a) fun b hb =>
    gradient_pair (α := α) (m := m) hq i a b (Finset.mem_Ioi.mp hb).ne
  rw [hasGradientAt_iff_hasFDerivAt] at h ⊢
  have h' := h.const_sub (∑ i, ‖p i‖^2 / (2 * m i))
  unfold hamiltonian
  convert h' using 1
  rw [← map_neg]
  congr 1
  rw [neg_inj]
  let w (j : Fin N) := (m j * (α * ‖q j - q i‖ ^ (-(α+2)))) • (q j - q i)
  have hw (j : Fin N) : (m i * m j * -(α * ‖q j - q i‖ ^ (-(α+2)))) • (q i - q j) = m i • w j := by
    simp only [w]
    module
  simp only [hw, Finset.sum_add_distrib]
  have h₁ : ∑ a : Fin N, ∑ b ∈ Finset.Ioi a, (if a = i then m i • w b else 0) =
      ∑ b ∈ Finset.Ioi i, m i • w b := by
    rw [Finset.sum_eq_single i] <;> simp +contextual
  have h₂ : ∑ a : Fin N, ∑ b ∈ Finset.Ioi a, (if b = i then m i • w a else 0) =
      ∑ a ∈ Finset.Iio i, m i • w a := by
    simp only [Finset.sum_ite_eq', Finset.mem_Ioi]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext a; simp
  rw [h₁, h₂, Finset.smul_sum, add_comm (∑ b ∈ Finset.Ioi i, m i • w b), ← Finset.sum_union]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext a
    simp [lt_or_lt_iff_ne]
  · rw [Finset.disjoint_left]
    intro a ha hb
    exact lt_asymm (Finset.mem_Iio.mp ha) (Finset.mem_Ioi.mp hb)

end NBody
