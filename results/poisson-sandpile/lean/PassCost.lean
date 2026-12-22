import PassSum

namespace Sandpile.Lattice
open Sandpile.Delay Sandpile.Boxes Sandpile.Hierarchy Classical
noncomputable section
variable {d : Nat}
open Sandpile.Charges Sandpile.Packing

namespace Account
variable {g : Scales d} (b : Account g)

def bills (x : Site d) (k : Nat) :=
  (through k).filter fun a => decide (0 < lap adj (b.f a) x)

theorem mem_bill {x : Site d} {a : Pass} {k : Nat} (h : a ∈ b.bills x k) :
    0 < a.1 ∧ 0 < lap adj (b.f a) x ∧ g.E a.1 (g.addr a.1 x) := by
  simp only [bills,List.mem_filter,mem_through,decide_eq_true_eq] at h
  refine ⟨h.1.1,h.2,?_⟩
  apply byContradiction; intro no
  have eq : lap adj (b.f a) x = 0 :=
    (PassData.lap_local (g := fun _ => 0)
      (fun y ne => b.off a h.1.1 x y ne no)).trans (PassData.lap_zero _)
  omega

theorem assigned (hd : 0 < d) (x : Site d) (k : Nat) :
    ∃ axis : Pass → Fin d, (∀ a ∈ b.bills x k, axis a ∈ axes d ∧
      x (axis a) % b.Q a = b.Q a / 2) ∧
      ∀ a ∈ b.bills x k, ∀ p, p ≤ a.1 → g.G.incident 0 p x (axis a) := by
  have h (a : Pass) : ∃ i, a ∈ b.bills x k →
      Endpoints.colour (b.Q a) (x i) ∧ ∀ p, p ≤ a.1 → g.G.incident 0 p x i := by
    by_cases e : a ∈ b.bills x k
    · have m := b.mem_bill e
      obtain ⟨i,ok⟩ := b.paid a m.1 x m.2.1
      exact ⟨i,fun _ => ok⟩
    · exact ⟨⟨0,hd⟩,fun t => (e t).elim⟩
  exact ⟨fun a => (h a).choose,fun a ha => ⟨by simp [axes],((h a).choose_spec ha).1⟩,
    fun a ha => ((h a).choose_spec ha).2⟩

theorem cap (hd : 0 < d) (x : Site d) (k : Nat) : (b.bills x k).length ≤ d := by
  obtain ⟨axis,h,_⟩ := b.assigned hd x k
  have bd := cost (axes d) x b.Q b.pos b.chain axis 0 (b.bills x k)
    ((nodup_through _).filter _) h (fun _ => True) (fun _ => False)
    (fun _ _ => .inl trivial)
  have eq : total (bit (fun _ : Bool => False)) [false,true] = 0 := by simp [total,bit]
  rw [eq,show total (bit (fun _ => True)) (axes d) = (d:Int) from weight_all] at bd
  omega

theorem costs (x : Site d) (k : Nat) :
    let L := through k
    let v := fun a => lap adj (b.f a) x
    total v L ≤ (b.bills x k).length ∧
    (∀ a ∈ L, v a ≤ -(10*(d:Int)) → total v L + 10*d ≤ (b.bills x k).length) := by
  let v := fun a => lap adj (b.f a) x
  unfold bills
  suffices ∀ l : List Pass, (∀ a ∈ l, v a ≤ 1) →
      let n := (l.filter (fun a => decide (0 < v a))).length
      total v l ≤ n ∧ (∀ a ∈ l, v a ≤ -(10*(d:Int)) → total v l + 10*d ≤ n) from
    this (through k) (fun a ha => b.bound a ((mem_through _ _).mp ha).1 x)
  intro l
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    intro sm
    have sa := sm a (List.mem_cons_self ..)
    obtain ⟨h,j⟩ := ih fun z hz => sm z (List.mem_cons_of_mem a hz)
    simp only [total,List.map_cons,List.sum_cons,List.filter_cons,List.mem_cons] at *
    by_cases e : 0 < v a
    · simp only [e,decide_true,ite_true,List.length_cons]
      refine ⟨by omega,?_⟩
      rintro z (rfl|mem) neg
      · omega
      · have := j _ mem neg; omega
    · simp only [e,decide_false,Bool.false_eq_true,ite_false]
      refine ⟨by omega,?_⟩
      rintro z (rfl|mem) neg
      · omega
      · have := j _ mem neg; omega

#print axioms cap
#print axioms costs
end Account
end
end Sandpile.Lattice
