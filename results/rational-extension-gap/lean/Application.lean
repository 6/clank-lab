import Transfer
import SeedInput

namespace FieldGap

/-- The standard rational incidence certificate stores exactly these arrays.
Bottom signs are interleaved and the stabilizer is the first upper column. -/
structure HostData where
  D : Fin 96 → PairIndex → ℚ
  H : PairIndex → Fin 96 → ℚ
  w : ℕ → PairIndex ⊕ UpperIndex → ℚ

structure Checked (d : HostData) : Prop where
  dn : ∀ i p, 0 ≤ d.D i p
  hn : ∀ p i, 0 ≤ d.H p i
  diag : ∀ p, (∑ i, d.H p i * d.D i p) ≠ 0
  cross : ∀ p q, p ≠ q →
    (∑ i, d.H p i * d.D i q) = 0 ∨ (∑ i, d.H q i * d.D i p) = 0
  nn : ∀ t < 833, ∀ j, 0 ≤ d.w t j
  pos : ∀ t < 833, ∃ j, d.w t j ≠ 0
  sep : ∀ t < 833, ∀ i, ∃ j, retained seed d.D i j = 0 ∧ d.w t j ≠ 0

noncomputable def realD (d : HostData) (i : Fin 96) (p : PairIndex) : ℝ := d.D i p
noncomputable def realW (d : HostData) (t : ℕ) (j : PairIndex ⊕ UpperIndex) : ℝ := d.w t j

theorem cast_retained (d : HostData) (i : PairIndex ⊕ Fin 96) (j : PairIndex ⊕ UpperIndex) :
    retained realSeed (realD d) i j = ((retained seed d.D i j : ℚ) : ℝ) := by
  rcases i with ⟨⟨(a|a),b⟩⟩ | i <;> rcases j with j | (j|j) <;>
    simp [retained, Block, halfRows, stabilize, realSeed, realD, apply_ite]

/-- Both ranks use the same rational host. All hypotheses of Checked are
finite arithmetic checks on its 96 top rows and 833 omitted rows. -/
theorem seed_gap (d : HostData) (h : Checked d) :
    ExactRank (iterMatrix (retained realSeed (realD d)) (realW d) 833) 1686 ∧
    ExactRank (iterMatrix (retained seed d.D) d.w 833) 1687 := by
  constructor
  · let H (p : PairIndex) (i : Fin 96) : ℝ := d.H p i
    have row (p q) : (∑ i, H p i * realD d i q) = ((∑ i, d.H p i * d.D i q : ℚ) : ℝ) := by
      change _ = (Rat.castHom ℝ) _
      rw [map_sum]
      apply Finset.sum_congr rfl; intro i _; exact (map_mul (Rat.castHom ℝ) _ _).symm
    refine instance_rank realSeed ckmsw_2017_theorem_3_1.1 (realD d) ?_ H ?_ ?_ ?_ (realW d) ?_ ?_ ?_
    · intro i p; unfold realD; exact_mod_cast h.dn i p
    · intro p i; dsimp [H]; exact_mod_cast h.hn p i
    · intro p; rw [row]; exact_mod_cast h.diag p
    · intro p q neq
      rw [row,row]
      rcases h.cross p q neq with hl | hr
      · left; exact_mod_cast hl
      · right; exact_mod_cast hr
    · intro t ht j; unfold realW; exact_mod_cast h.nn t ht j
    · intro t ht; obtain ⟨j,hj⟩ := h.pos t ht
      exact ⟨j,by unfold realW; exact_mod_cast hj⟩
    · intro t ht i
      obtain ⟨j,z,p⟩ := h.sep t ht i
      exact ⟨j,by simp [cast_retained,z],by unfold realW; exact_mod_cast p⟩
  · exact instance_rank seed ckmsw_2017_theorem_3_1.2 d.D h.dn d.H h.hn h.diag h.cross
      d.w h.nn h.pos h.sep

end FieldGap
