import RankThreshold
import Interfaces
import Mathlib.Topology.Instances.Matrix

/-!
# Isolation from the angular rank threshold

The determinant of a fixed minor after a fixed change of bases separates the
conserved matrix from lower rank matrices. We use the resulting entrywise
gap on the approximant obtained by merging the shortest two edges.
-/

noncomputable section
namespace RankThreshold
open Set

variable {n d : ℕ}

namespace Isolation

/-- Closedness in the finite product of entries. At each matrix outside the
locus, pass to rank normal form and keep that change of bases fixed nearby. -/
private theorem closed_rank_le (k : ℕ) :
    IsClosed {A : Fin d → Fin d → ℝ | (Matrix.of A).rank ≤ k} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro P hP
  let L := Matrix.of P
  have hL : k < L.rank := lt_of_not_ge hP
  obtain ⟨V, U, e, _, _, hform⟩ := L.exists_rank_normal_form
  let ι : Fin L.rank → Fin d := fun i => e.symm (.inl i)
  let minor := fun A : Fin d → Fin d → ℝ => (V * Matrix.of A * U).submatrix ι ι
  have hcont : Continuous fun A => (minor A).det := by
    have ho : Continuous (fun A : Fin d → Fin d → ℝ => Matrix.of A) :=
      continuous_id.matrixOf
    exact (((continuous_const.matrix_mul ho).matrix_mul continuous_const).matrix_submatrix
      ι ι).matrix_det
  refine ⟨{A | (minor A).det ≠ 0}, ?_, isOpen_ne_fun hcont continuous_const, ?_⟩
  · intro A hA
    have hr : (minor A).rank = L.rank := by
      rw [Matrix.rank_of_det_ne_zero hA, Fintype.card_fin]
    have hle : (minor A).rank ≤ (Matrix.of A).rank :=
      (Matrix.rank_submatrix_le _ ι ι).trans
        ((Matrix.rank_mul_le_left _ U).trans (Matrix.rank_mul_le_right V _))
    exact not_le_of_gt (hL.trans_le (hr ▸ hle))
  · have hi : minor P = 1 := by
      change (V * L * U).submatrix ι ι = 1
      rw [hform]
      ext i j
      simp [Matrix.submatrix_apply, ι]
    change (minor P).det ≠ 0
    rw [hi, Matrix.det_one]
    exact one_ne_zero

private theorem rank_gap {k : ℕ} {L : Matrix (Fin d) (Fin d) ℝ} (hL : k < L.rank) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A : Matrix (Fin d) (Fin d) ℝ, A.rank ≤ k →
      ∀ η : ℝ, (∀ i j, (L i j - A i j)^2 ≤ η) → δ ≤ η := by
  let P : Fin d → Fin d → ℝ := fun i j => L i j
  have hp : P ∈ {A : Fin d → Fin d → ℝ | (Matrix.of A).rank ≤ k}ᶜ :=
    not_le_of_gt hL
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (closed_rank_le k).isOpen_compl P hp
  refine ⟨ε^2, by positivity, ?_⟩
  intro A hA η hη
  by_contra! ht
  refine hball (show (fun i j => A i j) ∈ Metric.ball P ε from ?_) hA
  rw [Metric.mem_ball, dist_comm, dist_pi_lt_iff hε]
  intro i
  rw [dist_pi_lt_iff hε]
  intro j
  rw [Real.dist_eq]
  by_contra! hge
  have hs := pow_le_pow_left₀ hε.le hge 2
  rw [sq_abs] at hs
  exact ht.not_ge (hs.trans (hη i j))

/-- Choose the first two edges in order of distance, removing both orientations
of the first one. Any two distinct unoriented edges bound the second distance. -/
private theorem shortest_two (r : Fin n → Fin n → ℝ) {u v w y : Fin n}
    (huv : u ≠ v) (hwy : w ≠ y) (h₁ : (w,y) ≠ (u,v)) (h₂ : (w,y) ≠ (v,u)) :
    ∃ i j k l : Fin n, i ≠ j ∧ k ≠ l ∧ (k,l) ≠ (i,j) ∧ (k,l) ≠ (j,i) ∧
      (∀ a b, a ≠ b → r i j ≤ r a b) ∧
      (∀ a b, a ≠ b → (a,b) ≠ (i,j) → (a,b) ≠ (j,i) → r k l ≤ r a b) ∧
      r k l ≤ max (r u v) (r w y) := by
  let E := Finset.univ.filter (fun e : Fin n × Fin n => e.1 ≠ e.2)
  let f := fun e : Fin n × Fin n => r e.1 e.2
  have memE (a b : Fin n) : (a,b) ∈ E ↔ a ≠ b := by simp [E]
  obtain ⟨⟨i,j⟩, hij, hmin⟩ := Finset.exists_min_image E f ⟨(u,v), (memE u v).2 huv⟩
  let F := E.filter (fun e => e ≠ (i,j) ∧ e ≠ (j,i))
  have memF (a b : Fin n) : (a,b) ∈ F ↔ a ≠ b ∧ (a,b) ≠ (i,j) ∧ (a,b) ≠ (j,i) := by
    unfold F
    rw [Finset.mem_filter, memE]
  have alt : (u,v) ∈ F ∨ (w,y) ∈ F := by
    rw [memF, memF]
    by_cases h : (u,v) = (i,j)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact Or.inr ⟨hwy, h₁, h₂⟩
    by_cases h' : (u,v) = (j,i)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
      exact Or.inr ⟨hwy, h₂, h₁⟩
    exact Or.inl ⟨huv, h, h'⟩
  have hF : F.Nonempty := alt.elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)
  obtain ⟨⟨k,l⟩, hkl, hnext⟩ := Finset.exists_min_image F f hF
  obtain ⟨hne, h₃, h₄⟩ := (memF k l).1 hkl
  refine ⟨i, j, k, l, (memE i j).1 hij, hne, h₃, h₄,
    fun a b h => hmin _ ((memE a b).2 h),
    fun a b h ha hb => hnext _ ((memF a b).2 ⟨h, ha, hb⟩), ?_⟩
  exact alt.elim (fun h => le_max_of_le_left (hnext _ h))
    (fun h => le_max_of_le_right (hnext _ h))

/-- Both kinetic contributions are controlled by the second distance and
the floored binding. -/
private theorem kinetic_error {r R b C K K' : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hb : 1 ≤ b) (hC : 0 < C)
    (hK : K ≤ C * (1 + 1/r)) (hK' : K' ≤ C * (b + 1/R)) :
    r^2 * K + (r + R)^2 * K' ≤ 5 * C * (R^2 * b + R) := by
  have hR := hr.trans_le hrR
  have hb' : 0 < b := by linarith
  calc
    _ ≤ r^2 * (C * (1 + 1/r)) + (r + R)^2 * (C * (b + 1/R)) :=
      add_le_add (mul_le_mul_of_nonneg_left hK (sq_nonneg _))
        (mul_le_mul_of_nonneg_left hK' (sq_nonneg _))
    _ = C * (r^2 * 1 + r) + (r + R)^2 * (C * (b + 1/R)) := by
      field_simp
    _ ≤ C * (R^2 * b + R) + (R + R)^2 * (C * (b + 1/R)) := by gcongr
    _ = _ := by field_simp; ring

/-- Turn the error estimate into a lower bound for the squared distance
times the binding. -/
private theorem distance_bound {R b D δ : ℝ}
    (hb : 1 ≤ b) (hD : 0 < D) (hδ : 0 < δ)
    (h : δ ≤ D * (R^2 * b + R)) :
    min 1 (δ / (2 * D)) ^ 2 ≤ R^2 * b := by
  have hl : min 1 (δ / (2 * D)) ≤ 1 := min_le_left _ _
  have hu : min 1 (δ / (2 * D)) ≤ δ / (2 * D) := min_le_right _ _
  have hp : 0 ≤ min 1 (δ / (2 * D)) := by positivity
  rcases le_total R (R^2 * b) with hr | hr
  · have ha : δ / (2 * D) ≤ R^2 * b := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hr hD.le]
    refine le_trans ?_ (hu.trans ha)
    rw [sq]
    exact mul_le_of_le_one_right hp hl
  · have ha : δ / (2 * D) ≤ R := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hr hD.le]
    exact (pow_le_pow_left₀ hp (hu.trans ha) 2).trans (le_mul_of_one_le_right (sq_nonneg _) hb)

end Isolation

/-- Isolation of every pair of distinct unoriented edges, uniformly up to
the excluded endpoint in either time direction. -/
theorem orbitIsolation_of_kinetic {m : Fin n → ℝ} {z : State n d}
    {x : ℝ → State n d} {T : ℝ} (_hn : 3 ≤ n) (_hd : 2 ≤ d)
    (hm : ∀ i, 0 < m i) (h : FiniteEnd m z x T) (hk : OrbitKinetic m x T)
    (hrank : 2 * (n - 3) < (angular m z).rank) : OrbitIsolation m x T := by
  obtain ⟨C, hC, hK⟩ := hk
  obtain ⟨δ, hδ, hgap⟩ := Isolation.rank_gap hrank
  have hn : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hM : 0 < ∑ i, m i := Finset.sum_pos (fun i _ => hm i) Finset.univ_nonempty
  let D := 16 * (∑ i, m i) * (5 * C)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨min 1 (δ / (2 * D)) ^ 2, by positivity, ?_⟩
  intro t ht u v w y huv hwy h₁ h₂
  obtain ⟨i, j, k, l, hij, hkl, h₃, h₄, hmin, hnext, hmax⟩ :=
    Isolation.shortest_two (fun a b => ‖(x t).1 a - (x t).1 b‖) huv hwy h₁ h₂
  have hpos (a b : Fin n) (hab : a ≠ b) : 0 < ‖(x t).1 a - (x t).1 b‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (fun he => hab ((h.2.2.1 t ht).1 he)))
  have hr := hpos i j hij
  have hR := hpos k l hkl
  have hb := one_le_B m (x t)
  have herr := Isolation.kinetic_error hr (hmin k l hkl) hb hC
    ((hK t ht).1 _ hr hmin) ((hK t ht).2 i j hij _ hR hnext)
  obtain ⟨A, hA, happrox⟩ := Merge.angular_low_rank_approx hm hij hkl h₃ h₄ (x t)
  rw [h.angular_eq ht] at happrox
  have hbound := (hgap A hA _ happrox).trans
    (mul_le_mul_of_nonneg_left herr (by positivity))
  rw [← mul_assoc (16 * ∑ i, m i) (5 * C)] at hbound
  exact (Isolation.distance_bound hb hD hδ hbound).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le hmax 2) (zero_le_one.trans hb))

end RankThreshold
