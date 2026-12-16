import DiscRate
import SymFrame

/- Reflection exchanges the two semicircles. -/
namespace Marin.Paths
noncomputable section
open Rigidity
open Explicit (Mat)
set_option maxHeartbeats 1000000

variable (r : Root) (m : ℂ)
local notation "J" => permutation ℂ 0

lemma shifted_trace (p : Mirror) : ∃ c : ℂ, c ≠ 0 ∧
    ∀ t, traceS r p 1 (t+1) = c * traceS r (flipM 0 p) 1 t := by
  obtain ⟨c,h⟩ := form_scale r 0 (flipM 0 p)
  rw [show conj (gen 0) (flipM 0 p) = p from (flipM 0).left_inv p] at h
  have e (t : ℝ) : traceS r p 1 (t+1) = c * traceS r (flipM 0 p) 1 t := by
    simp only [traceS,one_mul,turn_add,h]
  refine ⟨c,fun eq => trace_ne r p (0+1) ?_,e⟩
  rw [e,eq,zero_mul]

lemma shifted_velocity (p t) : halfVelocity r p (t+1) = halfVelocity r (flipM 0 p) t := by
  obtain ⟨c,ne,h⟩ := shifted_trace r p
  have d (a s) := ((smooth_S r a 1).differentiable le_rfl s).hasDerivAt
  have l := (d p (t+1)).scomp t ((hasDerivAt_id' t).add_const 1)
  have g := (d (flipM 0 p) t).const_mul c
  simp only [Function.comp_def,h,one_smul] at l
  rw [halfVelocity,halfVelocity,h,l.unique g,mul_div_mul_left _ _ ne]

lemma ray_shift (t) : ray (t+1) = -ray t := by
  simp [ray,add_mul,Complex.exp_add,Complex.exp_pi_mul_I]

theorem rate_flip (t) : J * discRate r m (-ray t) = discRate r m (ray t) * J := by
  rw [← ray_shift,ray_rate,ray_rate,rate_sum,rate_sum,Finset.sum_mul,Finset.mul_sum,
    ← Equiv.sum_comp (flipM 0)]
  apply Finset.sum_congr rfl
  intro p _
  simp only [shifted_velocity,Matrix.smul_mul,Matrix.mul_smul,residue_equiv,
    show flipM 0 (flipM 0 p) = p from (flipM 0).left_inv p]

lemma residue_comm : residueS m * J = J * residueS m := by
  rw [← at_zero,residue_equiv]
  rfl

def averageCoeff (n : ℕ) (t : ℝ) : Mat ℂ :=
  let U := frameCoeff unitH (discRate r m) n
  symFrame J (U (ray t)) (U (-ray t))

lemma average_base (t) : averageCoeff r m 0 t = 1 := sym_one (perm_square _ _)

lemma average_twist (n) : J * averageCoeff r m n 1 = averageCoeff r m n 0 * J := by
  have h : ray 1 = -ray 0 := by simpa using ray_shift 0
  simp only [averageCoeff,h,neg_neg]
  exact sym_twist (perm_square _ _) _ _

theorem average_deriv (n t) : EntryDeriv (averageCoeff r m (n+1))
    (rate (residues m) (halfVelocity r) t * averageCoeff r m n t -
      averageCoeff r m n t * residueS m) t := by
  let U := frameCoeff unitH (discRate r m)
  have go (γ : ℝ → ℂ) (hz : γ t ∈ region) (d : HasDerivAt γ (γ t * unitH) t) :
      EntryDeriv (fun s => U (n+1) (γ s))
        (discRate r m (γ t) * U n (γ t) - U n (γ t) * residueS m) t := by
    rw [← disc_residue r m]
    exact frame_curve unitH unitH_ne (disc_hol r m) n hz d
  rw [← ray_rate]
  exact sym_deriv (rate_flip r m t) (residue_comm m) (go ray (ray_mem t) (ray_deriv t))
    (go (fun s => -ray s) (by dsimp only; rw [← ray_shift]; exact ray_mem _)
      (by dsimp only; rw [neg_mul]; exact (ray_deriv t).neg))

#print axioms rate_flip
#print axioms average_deriv
end
end Marin.Paths
