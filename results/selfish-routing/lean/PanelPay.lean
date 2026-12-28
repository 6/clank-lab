import Panel
import NeighRead

/-! A replay of two positive levels pays the forward difference and
the signed crossing from the same two nonnegative cut prices. -/
namespace Traffic.V2.Panel
noncomputable section
open Function LevelWeights Curl

variable {g : Grid} {A : Panel g.m} {s : Params} {Y : Prices g.m}
    {u q : ℕ} {r N M : ℝ}

theorem read_forward (h : A.i ≠ A.j) (ht : s.τ = A.τ) :
    A.forward Y.price u q = s.change Y (A.row u q) A.i A.j := by
  have he : A.row (u+1) q = A.row u q + bump A.i s.τ := by
    funext k
    by_cases hk : k = A.j
    · simp [hk,row,bump,Ne.symm h]
    by_cases hi : k = A.i
    · simp [hi,row,bump,h,ht,add_mul]
    simp [row,bump,hk,hi]
  rw [forward,J,J,he]
  rfl

theorem read_reverse (ht : s.τ = A.τ) :
    A.reverse Y.price u q = -s.change Y (A.row u q) A.j A.i := by
  have he : A.row u (q+1) = A.row u q + bump A.j s.τ := by
    funext k
    by_cases hk : k = A.j
    · simp [hk,row,bump,ht,add_mul]
    simp [row,bump,hk]
  rw [reverse,I,I,he,← neg_sub]
  rfl

theorem pay {m : ℕ} (P : Panel m) (F : Profile m → Profile m)
    (hr : 0 < r) (ht : 0 < P.τ) (hu : r ≤ u*P.τ) (hq : r ≤ q*P.τ)
    (hn : 0 ≤ N) (hm : 0 ≤ M) (hf : P.forward F u q ≤ N) (hb : P.reverse F u q ≤ M) :
    P.forward F u q ≤ 1/r * (q*P.τ*N + u*P.τ*M) ∧
    P.cross F u q ≤ 1/r * (q*P.τ*N + u*P.τ*M) := by
  have ha : N ≤ 1/r * (q*P.τ*N) := by
    rw [one_div,inv_mul_eq_div,le_div_iff₀ hr,mul_comm N]
    exact mul_le_mul_of_nonneg_right hq hn
  have hc : M ≤ 1/r * (u*P.τ*M) := by
    rw [one_div,inv_mul_eq_div,le_div_iff₀ hr,mul_comm M]
    exact mul_le_mul_of_nonneg_right hu hm
  rw [mul_add]
  refine ⟨(hf.trans ha).trans (le_add_of_nonneg_right (hm.trans hc)),?_⟩
  apply add_le_add _ (hb.trans hc)
  have hd : r ≤ ((u+1:ℕ):ℝ)*P.τ := by push_cast; linarith
  have hq' := hr.le.trans hq
  refine (mul_le_mul_of_nonneg_left hf (div_nonneg hq' (hr.le.trans hd))).trans ?_
  rw [← mul_assoc,div_eq_mul_one_div,mul_comm (1/r)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hr hd) hq') hn

end
end Traffic.V2.Panel

#print axioms Traffic.V2.Panel.read_forward
#print axioms Traffic.V2.Panel.read_reverse
#print axioms Traffic.V2.Panel.pay
