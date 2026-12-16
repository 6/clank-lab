import FlowTest

/- Uniform in the height of the tree. -/
namespace Potts.FlowTest
open Describe
variable {d r k : Nat} {x a : V d} {xs bs : List (V d)}

private def bill (x : V d) (r : Nat) (bs : List (V d)) (a : V d) :=
  if dist a x ≤ d^2+r then (bs.filter fun b => dist a b ≤ d^2).length else 0

private theorem cover (xs bs : List (V d)) (x : V d) (r : Nat)
    (h : ∀ b ∈ bs, ∃ a ∈ xs, dist a b ≤ d^2) :
    (bs.filter fun b => dist b x ≤ r).length ≤ (xs.map (bill x r bs)).sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have hb := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    let inc (a : V d) := if dist a x ≤ d^2+r ∧ dist a b ≤ d^2 then 1 else 0
    have eq : bill x r (b::bs) = fun a => inc a + bill x r bs a := by
      funext a
      by_cases ha : dist a x ≤ d^2+r <;> by_cases hg : dist a b ≤ d^2 <;>
        simp [bill,inc,ha,hg] <;> omega
    rw [eq,SliceFinite.sum_add,List.filter_cons]
    split
    · rename_i hy
      obtain ⟨a,ha,hg⟩ := h b (by simp)
      have ht := geometry_dist_triangle a b x
      have hh : dist b x ≤ r := of_decide_eq_true hy
      have : 0 < (xs.map inc).sum := List.sum_pos_iff_exists_pos_nat.mpr
        ⟨_,List.mem_map_of_mem ha, by simp [inc,hg,show dist a x ≤ d^2+r by omega]⟩
      simp only [List.length_cons]
      omega
    · omega

private theorem bound (h : Leaves a k xs)
    (hc : ∀ y ∈ xs, (bs.filter fun b => dist y b ≤ d^2).length ≤ d^2)
    (x : V d) (r : Nat) :
    let n := (xs.map (bill x r bs)).sum
    n ≤ d^2*2^k ∧ n ≤ d^2+2*r ∧ (0 < n → dist a x ≤ R d k + r) := by
  induction h with
  | leaf a =>
    have := hc a (by simp)
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      Nat.pow_zero,Nat.mul_one,R,bill]
    split <;> omega
  | @fork a b k l u hab _ _ hl hu =>
    obtain ⟨hl₁,hl₂,hl₃⟩ := hl (fun y hy => hc y (List.mem_append_left _ hy))
    obtain ⟨hu₁,hu₂,hu₃⟩ := hu (fun y hy => hc y (List.mem_append_right _ hy))
    have hr : R d (k+1) = 8 * R d k := by unfold R; rw [Nat.pow_succ 8 k]; ac_rfl
    have hp : d^2*2^k ≤ R d k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    have hx := geometry_dist_triangle a x b
    rw [distSymm x b] at hx
    have hy := geometry_dist_triangle a b x
    simp only [List.map_append,List.sum_append,Nat.pow_succ 2 k,← Nat.mul_assoc]
    omega

theorem local_count (h : Leaves a k xs) (hp : Pack xs bs) (x : V d) (r : Nat) :
    (bs.filter fun b => dist b x ≤ r).length ≤ d^2+2*r :=
  Nat.le_trans (cover xs bs x r hp.2.1) (bound h hp.2.2 x r).2.1

theorem pack_size (h : Leaves a k xs) (hp : Pack xs bs) :
    bs.length ≤ d^2*2^k := by
  have he : (bs.filter fun b => dist b a ≤ R d k) = bs := by
    apply List.filter_eq_self.mpr
    intro b hb
    obtain ⟨y,hy,hb⟩ := hp.2.1 b hb
    have := leavesRadius h y hy
    have := geometry_dist_triangle a y b
    rw [decide_eq_true_eq,distSymm]
    omega
  have hm := cover xs bs a (R d k) hp.2.1
  rw [he] at hm
  exact Nat.le_trans hm (bound h hp.2.2 a _).1

#print axioms local_count
#print axioms pack_size
end Potts.FlowTest
