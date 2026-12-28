import Densities

/-! Pay for one clock tick by moving offsets to the right.
The first bin stays put. The last two merge and their combined mass
is controlled by the right tail, even on a very fine mesh. -/
namespace Traffic.V2.Offsets
noncomputable section
open Finset Real

variable {γ κ m ν : ℝ} {K i : ℕ}

def tickCost (γ κ ν : ℝ) := exp ((κ + 2*γ)*ν)

theorem tickCost_one (hγ : 0 < γ) (hκ : 0 < κ) (hν : 0 < ν) :
    1 ≤ tickCost γ κ ν := one_le_exp (by positivity)

theorem next_mass (hγ : 0 < γ) (hκ : 0 < κ) (hν : 0 < ν)
    (hi : 0 < i) (hi' : i+1 < 2*K) :
    mass γ κ m ν K i ≤ tickCost γ κ ν * mass γ κ m ν K (i+1) := by
  have hd := (f_add (x := point ν K i) (m := m) hγ hκ hν.le).1
  rw [← point_succ] at hd
  have hl := (mul_le_mul_of_nonneg_left hd (mul_pos hν (exp_pos (-γ * ν))).le).trans
    (mass_bounds hγ hκ hν (Nat.succ_pos i) hi').1
  refine le_trans (mass_bounds hγ hκ hν hi (by omega : i < 2*K)).2 ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl
    (zero_le_one.trans (tickCost_one hγ hκ hν)))
  have he : exp (κ * ν) = tickCost γ κ ν * exp (-γ * ν) * exp (-γ * ν) := by
    rw [tickCost, ← exp_add, ← exp_add]
    congr 1
    ring
  rw [he]
  exact le_of_eq (by ring)

theorem merge_mass (hγ : 0 < γ) (hκ : 0 < κ) (hν : 0 < ν) (hm : m ≤ 0)
    (hi : 0 < i) (he : i+1 = 2*K) :
    mass γ κ m ν K i + mass γ κ m ν K (2*K) ≤
      tickCost γ κ ν * mass γ κ m ν K (2*K) := by
  have hp : m ≤ point ν K i :=
    hm.trans (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (by omega))) hν.le)
  have ht : point ν K i + ν = K * ν := by rw [← point_succ, he, point_last]
  have htail : m ≤ K * ν := hm.trans (by positivity)
  have hc : exp (γ*ν) ≤ tickCost γ κ ν := by
    apply exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by linarith) hν.le
  have hx : exp (γ * (m - point ν K i)) = exp (γ*ν) * exp (γ * (m - K * ν)) := by
    rw [← exp_add, ← ht]
    congr 1
    ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc
    (mass_nonneg hγ hκ hν (mem_range.mpr (Nat.lt_succ_self (2*K)) : 2*K ∈ S K)))
  rw [mass_eq hi (by omega), ht, mass_last (by omega), cdf_right hp, cdf_right htail, hx]
  exact le_of_eq (by ring)

def tick (K i : ℕ) := if i = 0 then 0 else min (2*K) (i+1)

private theorem split_ends {N : ℕ} (f : ℕ → ℝ) :
    ∑ i ∈ range (N+2+1), f i =
      f 0 + (∑ j ∈ range N, f (j+1)) + f (N+1) + f (N+2) := by
  rw [sum_range_succ, sum_range_succ, sum_range_succ', add_comm _ (f 0)]

private theorem split_start {N : ℕ} (f : ℕ → ℝ) :
    ∑ i ∈ range (N+2+1), f i =
      f 0 + f 1 + (∑ j ∈ range N, f (j+2)) + f (N+2) := by
  rw [sum_range_succ, sum_range_succ', sum_range_succ']
  ring

theorem tick_sum (hγ : 0 < γ) (hκ : 0 < κ) (hν : 0 < ν) (hm : m ≤ 0)
    (hk : 0 < K) (F : ℕ → ℝ) (hn : ∀ i, 0 ≤ F i) :
    (∑ i ∈ S K, mass γ κ m ν K i * F (tick K i)) ≤
      tickCost γ κ ν * ∑ i ∈ S K, mass γ κ m ν K i * F i := by
  let N := 2*K-2
  have he : N+2 = 2*K := by unfold N; omega
  let a := mass γ κ m ν K
  let c := tickCost γ κ ν
  have h0 : a 0 * F (tick K 0) ≤ c * (a 0 * F 0 + a 1 * F 1) := by
    have ha (i : ℕ) (hi : i ≤ 1) : 0 ≤ a i :=
      mass_nonneg hγ hκ hν (mem_range.mpr (by omega : i < 2*K+1))
    rw [show tick K 0 = 0 from rfl]
    refine le_trans (le_add_of_nonneg_right (mul_nonneg (ha 1 le_rfl) (hn 1))) ?_
    exact le_mul_of_one_le_left (add_nonneg (mul_nonneg (ha 0 (by decide)) (hn 0))
      (mul_nonneg (ha 1 le_rfl) (hn 1))) (tickCost_one hγ hκ hν)
  have hmid : (∑ j ∈ range N, a (j+1) * F (tick K (j+1))) ≤
      c * ∑ j ∈ range N, a (j+2) * F (j+2) := by
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hj' := mem_range.mp hj
    rw [tick, ite_eq_right (Nat.succ_ne_zero j), min_eq_right (by omega), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (next_mass hγ hκ hν (Nat.succ_pos j) (by omega)) (hn _)
  have hend : a (N+1) * F (tick K (N+1)) + a (N+2) * F (tick K (N+2)) ≤
      c * (a (N+2) * F (N+2)) := by
    rw [show tick K (N+1) = N+2 by simp [tick, ← he],
        show tick K (N+2) = N+2 by simp [tick, ← he],
        ← add_mul, ← mul_assoc]
    rw [he]
    exact mul_le_mul_of_nonneg_right (merge_mass hγ hκ hν hm (Nat.succ_pos N) he) (hn _)
  rw [show S K = range (N+2+1) by rw [S,he], split_ends,
    split_start (fun i => mass γ κ m ν K i * F i), add_assoc _ _ (_ * F (tick K (N+2))),
    mul_add, mul_add _ (_ + _)]
  exact add_le_add (add_le_add h0 hmid) hend

end
end Traffic.V2.Offsets

#print axioms Traffic.V2.Offsets.next_mass
#print axioms Traffic.V2.Offsets.merge_mass
#print axioms Traffic.V2.Offsets.tick_sum
