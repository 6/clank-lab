import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-! Fermions on the space of square-summable functions of finite mode sets.
The canonical anticommutation relations are proved from the definition. -/
namespace NJL.Fock
open scoped ENNReal
noncomputable section

abbrev Space (I : Type) := lp (fun _ : Finset I => ℂ) 2

section weight
variable {I : Type}

theorem memlp (w : Finset I → ℂ) (hw : ∀ S, ‖w S‖ ≤ 1) (e : Equiv.Perm (Finset I))
    (f : Space I) : Memℓp (fun S => w S * f (e S)) 2 := by
  have hf : Summable fun S => ‖f S‖ ^ (2 : ℝ≥0∞).toReal := (lp.memℓp f).summable (by norm_num)
  refine memℓp_gen (((e.summable_iff (f := fun S => ‖f S‖ ^ (2 : ℝ≥0∞).toReal)).mpr hf).of_nonneg_of_le
    (fun S => by positivity) fun S => ?_)
  refine Real.rpow_le_rpow (norm_nonneg _) ?_ (by norm_num)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hw S)

/-- Permute the finite mode sets, then multiply by a weight bounded by one. -/
def op (w : Finset I → ℂ) (hw : ∀ S, ‖w S‖ ≤ 1) (e : Equiv.Perm (Finset I)) :
    Space I →L[ℂ] Space I :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun S => w S * f (e S), memlp w hw e f⟩
      map_add' := fun f g => by
        ext S
        exact mul_add _ _ _
      map_smul' := fun c f => by
        ext S
        exact mul_left_comm _ _ _ } 1 (fun f => by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    have hf : Summable fun S => ‖f S‖ ^ (2 : ℝ≥0∞).toReal := (lp.memℓp f).summable hp
    rw [one_mul]
    refine lp.norm_le_of_tsum_le hp (norm_nonneg _) ?_
    rw [lp.norm_rpow_eq_tsum hp, ← e.tsum_eq (fun S => ‖f S‖ ^ (2 : ℝ≥0∞).toReal)]
    refine Summable.tsum_le_tsum (fun S => ?_) ((lp.memℓp _).summable hp) (e.summable_iff.mpr hf)
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp.le
    change ‖w S * f (e S)‖ ≤ _
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw S))

@[simp] theorem op_apply (w : Finset I → ℂ) (hw : ∀ S, ‖w S‖ ≤ 1)
    (e : Equiv.Perm (Finset I)) (f : Space I) (S : Finset I) :
    op w hw e f S = w S * f (e S) := rfl

theorem star_op (w : Finset I → ℂ) (hw : ∀ S, ‖w S‖ ≤ 1) (e : Equiv.Perm (Finset I)) :
    star (op w hw e) = op (fun S => star (w (e.symm S)))
      (fun S => by rw [norm_star]; exact hw _) e.symm := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro f g
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, ← e.tsum_eq]
  refine tsum_congr fun S => ?_
  simp only [op_apply, RCLike.inner_apply, Equiv.symm_apply_apply, map_mul, RCLike.star_def,
    Complex.conj_conj]
  ring

end weight

variable {I : Type} [LinearOrder I]

/-- The Jordan–Wigner sign, counting the occupied modes before i. -/
def sgn (i : I) (S : Finset I) : ℂ := (-1) ^ (S.filter (· < i)).card

theorem sgn_sq (i : I) (S : Finset I) : sgn i S * sgn i S = 1 := by
  rw [sgn, ← mul_pow]
  norm_num

theorem sgn_star (i : I) (S : Finset I) : star (sgn i S) = sgn i S := by
  simp [sgn]

theorem sgn_norm (i : I) (S : Finset I) : ‖sgn i S‖ = 1 := by simp [sgn]

theorem sgn_insert {i j : I} {S : Finset I} (h : j ∉ S) :
    sgn i (insert j S) = (if j < i then -1 else 1) * sgn i S := by
  unfold sgn
  rw [Finset.filter_insert]
  split_ifs with hj
  · rw [Finset.card_insert_of_notMem (by simp [h]), pow_succ]
    ring
  · rw [one_mul]

/-- Change the occupation of one mode. -/
def flip (i : I) : Equiv.Perm (Finset I) :=
  Function.Involutive.toPerm (fun S => if i ∈ S then S.erase i else insert i S) (by
    intro S
    by_cases h : i ∈ S
    · simp [h]
    · simp [h])

theorem flip_mem {i : I} {S : Finset I} (h : i ∈ S) : flip i S = S.erase i := ite_eq_left h
theorem flip_not {i : I} {S : Finset I} (h : i ∉ S) : flip i S = insert i S := ite_eq_right h
@[simp] theorem flip_symm (i : I) : (flip i).symm = flip i := rfl
@[simp] theorem flip_flip (i : I) (S : Finset I) : flip i (flip i S) = S := (flip i).symm_apply_apply S

@[simp] theorem mem_flip_self (i : I) (S : Finset I) : i ∈ flip i S ↔ i ∉ S := by
  by_cases h : i ∈ S
  · simp [flip_mem h, h]
  · simp [flip_not h, h]

theorem mem_flip {i j : I} (h : i ≠ j) (S : Finset I) : i ∈ flip j S ↔ i ∈ S := by
  by_cases hj : j ∈ S
  · simp [flip_mem hj, h]
  · simp [flip_not hj, h]

theorem flip_comm (i j : I) (S : Finset I) : flip i (flip j S) = flip j (flip i S) := by
  rcases eq_or_ne i j with rfl | h
  · rfl
  · ext k
    rcases eq_or_ne k i with rfl | hi
    · rw [mem_flip_self, mem_flip h, mem_flip h, mem_flip_self]
    · rcases eq_or_ne k j with rfl | hj
      · rw [mem_flip hi, mem_flip_self, mem_flip_self, mem_flip hi]
      · rw [mem_flip hi, mem_flip hj, mem_flip hj, mem_flip hi]

theorem sgn_flip_self (i : I) (S : Finset I) : sgn i (flip i S) = sgn i S := by
  by_cases h : i ∈ S
  · conv_rhs => rw [← Finset.insert_erase h]
    rw [flip_mem h, sgn_insert (Finset.notMem_erase i S), ite_eq_right (lt_irrefl i), one_mul]
  · rw [flip_not h, sgn_insert h, ite_eq_right (lt_irrefl i), one_mul]

theorem sgn_flip (i j : I) (S : Finset I) :
    sgn i (flip j S) = (if j < i then -1 else 1) * sgn i S := by
  by_cases h : j ∈ S
  · conv_rhs => rw [← Finset.insert_erase h]
    rw [flip_mem h, sgn_insert (Finset.notMem_erase j S), ← mul_assoc]
    split_ifs <;> norm_num
  · rw [flip_not h, sgn_insert h]

/-- Annihilation of mode i. -/
def a (i : I) : Space I →L[ℂ] Space I :=
  op (fun S => if i ∈ S then 0 else sgn i S)
    (fun S => by split_ifs <;> simp [sgn_norm]) (flip i)

theorem a_apply (i : I) (f : Space I) (S : Finset I) :
    a i f S = (if i ∈ S then 0 else sgn i S) * f (flip i S) := rfl

theorem star_apply (i : I) (f : Space I) (S : Finset I) :
    star (a i) f S = (if i ∈ S then sgn i S else 0) * f (flip i S) := by
  rw [a, star_op, op_apply, flip_symm]
  by_cases h : i ∈ S <;> simp [h, sgn_flip_self, sgn_star, -RCLike.star_def]

theorem sign_swap {i j : I} (h : i ≠ j) :
    (if i < j then (-1 : ℂ) else 1) = - (if j < i then (-1 : ℂ) else 1) := by
  rcases lt_or_gt_of_ne h with h | h <;> simp [h, not_lt_of_gt h]

theorem anti (i j : I) : a i * a j + a j * a i = 0 := by
  ext f S
  change a i (a j f) S + a j (a i f) S = 0
  simp only [a_apply]
  rcases eq_or_ne i j with rfl | h
  · by_cases hi : i ∈ S <;> simp [hi]
  · rw [flip_comm j i, sgn_flip j i, sgn_flip i j, sign_swap h]
    simp only [mem_flip h, mem_flip h.symm]
    split_ifs <;> ring

theorem cross (i j : I) :
    a i * star (a j) + star (a j) * a i = if i = j then 1 else 0 := by
  ext f S
  change a i (star (a j) f) S + star (a j) (a i f) S = _
  simp only [a_apply, star_apply]
  rcases eq_or_ne i j with rfl | h
  · rw [ite_eq_left rfl, flip_flip, sgn_flip_self]
    change _ = f S
    by_cases hi : i ∈ S <;> simp [hi, ← mul_assoc, sgn_sq]
  · rw [ite_eq_right h, flip_comm j i, sgn_flip j i, sgn_flip i j, sign_swap h]
    change _ = (0 : ℂ)
    simp only [mem_flip h, mem_flip h.symm]
    split_ifs <;> ring

#print axioms anti
#print axioms cross
end
end NJL.Fock
