import MoveCompose
import MoveHistory

/- The edge determines the new axis. Its tail identifies at most one centre. -/
namespace Potts.FlowTest
open Cut Network SliceFinite
open scoped Classical
variable {d N Q s k : Nat}

noncomputable section
def bases (bs : List (V d)) (k : Nat) := bs.flatMap (fun b => hist b k)

def branches (b : V d) (k : Nat) := (hist b k).flatMap fun x =>
  (choices b x).map fun i => (x,i)

def moves (bs : List (V d)) (k : Nat) := bs.flatMap (fun b => branches b k)

variable {bs : List (V d)} {a : V d}

theorem bases_length (hd : 1000000000 ≤ d) (hk : k ≤ 6) (bs : List (V d)) :
    (bases bs k).length = routes d bs.length k := by
  have h (b : V d) := hist_length b hd hk
  rw [bases,flat_length (fun b _ => h b),routes]
  ac_rfl

private theorem one_centre (hs : bs.Pairwise (fun x y => 20 < dist x y)) (z : V d) :
    (bs.filter fun b => dist b z ≤ 7).length ≤ 1 := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨hb,ht⟩ := List.pairwise_cons.mp hs
    rw [List.filter_cons]
    split
    · rename_i h
      have hz := of_decide_eq_true h
      rw [List.filter_eq_nil_iff.mpr (by
        intro y hy hp
        have := hb y hy
        have := geometry_dist_triangle b z y
        have := of_decide_eq_true hp
        rw [Describe.distSymm y z] at this
        omega)]
      simp
    · exact ih ht

theorem moves_peak (hs : bs.Pairwise (fun x y => 20 < dist x y)) (hk : k < 6)
    (z : V d) (j : Fin d) :
    ((moves bs k).filter fun e => decide (e.1 = z ∧ e.2 = j)).length ≤ fact (k+1) := by
  refine Nat.le_trans (block_bound (q := fun b => dist b z ≤ 7) (P := fact (k+1)) ?_ ?_)
    (by simpa using Nat.mul_le_mul_right (fact (k+1)) (one_centre hs z))
  · intro b _
    unfold branches
    refine Nat.le_trans (block_bound (q := fun x => decide (x = z)) (P := 1) ?_ ?_) ?_
    · intro x _
      rw [List.filter_map,List.length_map]
      apply at_most_one (choices_nodup b x)
      simp only [Function.comp_apply,decide_eq_true_eq]
      grind
    · intro x _ e he hp
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
      exact decide_eq_true (of_decide_eq_true hp).1
    · rw [Nat.mul_one]
      exact hist_count b z (by omega)
  · intro b _ e he hp
    obtain ⟨x,hx,he⟩ := List.mem_flatMap.mp he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    have eq : x = z := (of_decide_eq_true hp).1
    have := hist_dist (by omega) hx
    subst z
    simp only [decide_eq_true_eq]
    omega

theorem sum_blocks {α β : Type} (xs : List α) (ys : α → List β) (p : β → Rat) :
    total (xs.flatMap ys) p = total xs (fun x => total (ys x) p) := by
  induction xs <;> simp_all [total]

theorem sum_constant {α : Type} (xs : List α) (v : Rat) :
    total xs (fun _ => v) = xs.length * v := by
  induction xs <;> simp_all [total,Rat.natCast_add,Rat.add_mul,Rat.add_comm]

theorem moves_balance (hd : 1000000000 ≤ d) (hk : k < 6) (p : V d → Rat) :
    paySites (unitMass d (k+1)) ((moves bs k).map Prod.fst) p =
      paySites (unitMass d k) (bases bs k) p := by
  have hm : unitMass d (k+1) * ↑(d-12 : Nat) = unitMass d k := by
    let r : Rat := ↑((d-12)^k : Nat)
    have hr : 0 < r := Rat.natCast_pos.mpr (Nat.pow_pos (by omega))
    have ht : unitMass d (k+1) * (r * ↑(d-12 : Nat)) = ↑(strength d) := by
      unfold r unitMass
      rw [← Rat.natCast_mul,← Nat.pow_succ]
      exact Rat.div_mul_cancel (by have := Rat.natCast_pos.mpr (Nat.pow_pos
        (show 0 < d-12 by omega) (n := k+1)); grind)
    have hu : unitMass d k * r = ↑(strength d) := Rat.div_mul_cancel (by grind : r ≠ 0)
    have := Rat.mul_inv_cancel r (by grind)
    grind
  unfold paySites moves bases
  rw [List.map_flatMap,sum_blocks,sum_blocks,linear,linear]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  rw [branches,List.map_flatMap,sum_blocks,linear,linear]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  simp only [List.map_map,Function.comp_def]
  rw [show total ((choices b x).map fun _ => x) p = total (choices b x) (fun _ => p x) by simp [total,Function.comp_def]]
  change unitMass d (k+1) * total (choices b x) (fun _ => p x) = _
  rw [sum_constant,choices_length hd hk hx,← Rat.mul_assoc,hm]


theorem start_step (hd : 1000000000 ≤ d) (hs : bs.Pairwise (fun x y => 20 < dist x y))
    (hn : ∀ b ∈ bs, dist a b + 7 ≤ N) (hk : k < 6) :
    Link N (energy d bs.length) (earlyFee k) (paySites (unitMass d k) (bases bs k))
      (paySites (unitMass d (k+1)) (bases bs (k+1))) := by
  have hy : (moves bs k).map (fun e => step e.1 e.2 1) = bases bs (k+1) := by
    simp only [moves,bases,branches,List.map_flatMap,List.map_map,Function.comp_def,hist]
  have hw (e : V d × Fin d) (he : e ∈ moves bs k) : dist a e.1 ≤ N := by
    obtain ⟨b,hb,he⟩ := List.mem_flatMap.mp he
    obtain ⟨x,hx,he⟩ := List.mem_flatMap.mp he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    change dist a x ≤ N
    have := hn b hb
    have := hist_dist (by omega) hx
    have := geometry_dist_triangle a b x
    omega
  have hc := fee_early (b := bs.length) (P := fact (k+1)) hd hk (by
    have hh : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by intro h; subst k; decide)
  have hl : (moves bs k).length = routes d bs.length (k+1) := by
    rw [← bases_length hd hk bs,← hy,List.length_map]
  rw [← hl] at hc
  have ht := unit_link (moves bs k) Prod.fst (fun e => step e.1 e.2 1) Prod.snd true
    (fun _ _ => Or.inr rfl) (moves_peak hs hk)
    (fun _ he _ hf => wrap_inj_near (hw _ he) (hw _ hf))
    (unit_nn hd (k+1)) (show 0 < earlyFee k by unfold earlyFee; split <;> decide +kernel) hc
  rw [hy,show paySites (unitMass d (k+1)) ((moves bs k).map Prod.fst) =
    paySites (unitMass d k) (bases bs k) from funext (moves_balance hd hk)] at ht
  exact ht

theorem start_six (hd : 1000000000 ≤ d) (hs : bs.Pairwise (fun x y => 20 < dist x y))
    (hn : ∀ b ∈ bs, dist a b + 7 ≤ N) :
    Link N (energy d bs.length) (85/100) (paySites (unitMass d 0) (bases bs 0))
      (paySites (unitMass d 6) (bases bs 6)) := by
  have h := fun {i : Nat} (hi : i < 6) => start_step hd hs hn hi
  exact (((((h (by decide : 0 < 6)).join (h (by decide : 1 < 6))).join
    (h (by decide : 2 < 6))).join (h (by decide : 3 < 6))).join
    (h (by decide : 4 < 6))).join (h (by decide : 5 < 6)) |>.mono (by decide +kernel)

#print axioms start_six
end
end Potts.FlowTest
