/- Deleting any vertex, and the special case of restriction to the first vertices. -/
import Expand
namespace Spokes

def cutBlock (k : ℕ) (e : Edge) : Events :=
  if e.1 = k ∨ e.2 = k then [] else [(down k e.1,down k e.2)]

def cutSource (k : ℕ) (e : Edge) : Edge := (up k e.1,up k e.2)

theorem drop_blocks (k : ℕ) (s : Events) : dropVertex k s = s.flatMap (cutBlock k) := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    obtain ⟨i,j⟩ := e
    rw [drop_cons, ih, List.flatMap_cons, cutBlock]
    dsimp only
    split <;> rfl

theorem lift_mem (k i j : ℕ) : (i,j) ∈ cutBlock k (up k i,up k j) := by
  simp only [cutBlock, up, down]
  split_ifs <;> simp <;> omega

theorem Cyclic.drop {n k w} (cw : Cyclic (n+1) w) (hk : 1 ≤ k) (kn : k ≤ n+1) :
    Cyclic n (dropVertex k w) := by
  rw [drop_blocks]
  have h := expand_edges (m := n) cw (cutBlock k) (cutSource k)
    (by intro e _; unfold cutBlock; split <;> simp)
    (by
      rintro ⟨i,j⟩ v d mem
      change 1 ≤ i ∧ i < j ∧ j ≤ n+1 at v
      simp only [cutBlock] at mem
      split at mem
      · contradiction
      next a =>
        obtain rfl := List.mem_singleton.mp mem
        refine ⟨?_,?_⟩
        · simp only [Valid, down]; split_ifs <;> omega
        · exact Prod.ext (up_down (not_or.mp a).1) (up_down (not_or.mp a).2))
    (by
      rintro ⟨i,j⟩ v
      change 1 ≤ i ∧ i < j ∧ j ≤ n at v
      refine ⟨?_,lift_mem _ _ _⟩
      simp only [Valid, cutSource, up]; split_ifs <;> omega)
  refine ⟨h.1,h.2,?_⟩
  intro i j l lo ij jl hi
  exact cw.expand_tri h.1 (i := up k i) (by unfold up; split <;> omega)
    (up_mono _ ij) (up_mono _ jl) (by unfold up; split <;> omega)
    (lift_mem _ _ _) (lift_mem _ _ _) (lift_mem _ _ _)

theorem core_last {m w} (lab : Labels (m+1) w) : dropVertex (m+1) w = core m w := by
  induction w with
  | nil => rfl
  | cons e s ih =>
    obtain ⟨i,j⟩ := e
    have h : 1 ≤ i ∧ i < j ∧ j ≤ m+1 := lab (i,j) (by simp)
    rw [drop_cons, core_cons, ih lab.cons.2.2]
    unfold down
    split_ifs <;> first | rfl | omega

theorem Cyclic.core {m w} (cw : Cyclic (m+1) w) : Cyclic m (Spokes.core m w) := by
  rw [← core_last cw.labels]
  exact cw.drop (by omega) le_rfl

theorem core_twice {m n} (h : m ≤ n) (s : Events) : core m (core n s) = core m s := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    obtain ⟨i,j⟩ := e
    rw [core_cons n]
    split
    · rw [core_cons, core_cons m i j s, ih]
    · rw [core_cons m i j s, ite_eq_right (by omega : ¬ j ≤ m), ih]

theorem Cyclic.core2 {m w} (cw : Cyclic (m+2) w) : Cyclic m (Spokes.core m w) := by
  simpa only [core_twice (Nat.le_succ m)] using cw.core.core

theorem coset {m} (hm : 1 ≤ m) (pairs : Pairs m) (prev : Boundary (m-1)) : Boundary m :=
  coset_of_cuts (fun h => h.rot) (fun hi im h => h.drop hi (Nat.le.step im)) hm pairs prev

theorem comb {m} (hm : 1 ≤ m) (full : Full m) (boundary : Boundary m) : Full (m+1) :=
  comb_of_core (fun h => h.core) hm full boundary

#print axioms coset
#print axioms comb

end Spokes
