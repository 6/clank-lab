/- The converse already appears in the literature. For completeness, derive it
   directly by projecting the action onto each triple of strands. -/
import Triangle
namespace Spokes

theorem Listing.labels {n w} (h : Listing n w) : Labels n w := by
  rintro ⟨i,j⟩ mem
  exact (h.2 i j).mp mem

theorem Listing.drop {n w v q} (h : Listing (n+1) w) (ref : Cyclic (n+1) v)
    (lo : 1 ≤ q) (hi : q ≤ n+1) : Listing n (dropVertex q w) := by
  have p : (dropVertex q w).Perm (dropVertex q v) := by
    rw [drop_blocks,drop_blocks]
    exact (h.perm ref).flatMap_right _
  have c := ref.drop lo hi
  exact ⟨p.nodup_iff.mpr c.1,fun i j => p.mem_iff.trans (c.2.1 i j)⟩

theorem project_equal {w v} (h : ∀ i, go w (X i) = go v (X i)) (q i : ℕ) :
    go (dropVertex q w) (X i) = go (dropVertex q v) (X i) := by
  have inc : rename (up q) (X i) = del q (X (up q i)) := by
    rw [rename_X, del_X, ite_eq_right]
    unfold up
    split <;> omega
  apply FreeGroup.map_injective (up_mono q).injective
  rw [project_go q w inc, project_go q v inc, h]

theorem recover_triangle {n w q i j k} (h : Listing (n+1) w)
    (cy : Cyclic n (dropVertex q w)) (lo : 1 ≤ i) (ij : i < j) (jk : j < k)
    (hi : k ≤ n+1) (pos : 1 ≤ q) (bound : q ≤ n+1) (a : i ≠ q) (b : j ≠ q) (c : k ≠ q) :
    Cw w (i,j) (j,k) (i,k) := by
  have m := (h.2 i j).mpr ⟨lo,ij,by omega⟩
  have t := (h.2 j k).mpr ⟨by omega,jk,hi⟩
  have u := (h.2 i k).mpr ⟨lo,by omega,hi⟩
  have mt : w.idxOf (i,j) ≠ w.idxOf (j,k) := by rw [Ne, List.idxOf_inj m,Prod.mk.injEq]; omega
  have tu : w.idxOf (j,k) ≠ w.idxOf (i,k) := by rw [Ne, List.idxOf_inj t,Prod.mk.injEq]; omega
  have mu : w.idxOf (i,j) ≠ w.idxOf (i,k) := by rw [Ne, List.idxOf_inj m,Prod.mk.injEq]; omega
  by_contra bad
  have rev : Cw w (i,j) (i,k) (j,k) := by unfold Cw Around at *; omega
  have good := cy.tri (i := down q i) (j := down q j) (k := down q k)
    (by unfold down; split <;> omega) (by unfold down; split_ifs <;> omega)
    (by unfold down; split_ifs <;> omega) (by unfold down; split <;> omega)
  rw [drop_blocks] at cy good
  apply good.no_reverse
  exact expand_cw cy.1 m u t rev (by simp [cutBlock,a,b]) (by simp [cutBlock,a,c])
    (by simp [cutBlock,b,c])

theorem of_same_action {n w v} (h : Listing n w) (ref : Cyclic n v)
    (same : ∀ i, go w (X i) = go v (X i)) : Cyclic n w := by
  induction n generalizing w v with
  | zero => exact ⟨h.1,h.2,by intros; omega⟩
  | succ n ih =>
    refine ⟨h.1,h.2,?_⟩
    intro i j k lo ij jk hi
    by_cases small : n = 2
    · subst n
      have : i = 1 := by omega
      have : j = 2 := by omega
      have : k = 3 := by omega
      subst i j k
      exact three_orders h ((same 1).trans
        (full_first (by decide) ref (cyclic_full_twist 3 (by decide))))
    have pick : ∃ q, 1 ≤ q ∧ q ≤ n+1 ∧ i ≠ q ∧ j ≠ q ∧ k ≠ q := by
      by_cases x : i = 1
      · by_cases y : j = 2
        · by_cases z : k = 3
          · exact ⟨4,by omega⟩
          · exact ⟨3,by omega⟩
        · exact ⟨2,by omega⟩
      · exact ⟨1,by omega⟩
    obtain ⟨q,p,b,x,y,z⟩ := pick
    exact recover_triangle h (ih (h.drop ref p b) (ref.drop p b) (project_equal same q))
      lo ij jk hi p b x y z

theorem example_cyclic (n : ℕ) (hn : 1 ≤ n) : ∃ v, Cyclic n v := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨[],by simp,?_,by intros; omega⟩
    intro i j
    simp
    omega
  | succ n le ih =>
    obtain ⟨v,ref⟩ := ih
    exact ⟨_,ref.copy le⟩

theorem full_twist_iff (n : ℕ) (hn : 1 ≤ n) (w : Events) (h : Listing n w) :
    Cong (Artin n) (product w) (half n ++ half n) ↔ Cyclic n w := by
  refine ⟨?_,cyclic_full_twist n hn w⟩
  intro eq
  obtain ⟨v,ref⟩ := example_cyclic n hn
  have same := (art_swap n).respects (eq.trans (cyclic_full_twist n hn v ref).symm)
  apply of_same_action h ref
  intro i
  rw [← swap_product h.labels.ord, same, swap_product ref.labels.ord]

theorem increasing_full_twist_iff (n : ℕ) (hn : 1 ≤ n) (w : Events) (h : Listing n w) :
    Cong (Artin n) (w.flatMap dualSquare) (half n ++ half n) ↔ Cyclic n w := by
  refine ⟨?_,increasing_full_twist n hn w⟩
  intro eq
  apply (full_twist_iff n hn w h).mp
  have rev := ((product_reverse h.labels).trans eq).reverse
  rw [List.reverse_reverse,List.reverse_append] at rev
  exact rev.trans ((half_reverse n).join (half_reverse n))

#print axioms full_twist_iff
#print axioms increasing_full_twist_iff

end Spokes
