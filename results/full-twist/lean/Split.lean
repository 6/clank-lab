/- Splitting at one intervening spoke. When there are two hubs, delete one on one side. -/
import Segments
namespace Spokes

theorem noncore {m s} (h : core m s ≠ s) :
    ∃ l k b r, s = l ++ (k,b)::r ∧ m < b := by
  by_contra fail
  apply h
  apply List.filter_eq_self.mpr
  rintro ⟨k,b⟩ he
  apply decide_eq_true
  obtain ⟨l,r,e⟩ := List.append_of_mem he
  exact Nat.le_of_not_gt fun hb => fail ⟨l,k,b,r,e,hb⟩

theorem core_skip {m b} (h : m < b) (l r : Events) (k : ℕ) :
    core m (l ++ (k,b)::r) = core m l ++ core m r := by
  rw [core_append,core_cons,ite_eq_right (not_le_of_gt h)]

theorem split {m i j s} (fr : Frame m i j s) (h : core m s ≠ s) :
    ∃ k l r, 1 ≤ k ∧ k ≤ m ∧ i ≠ k ∧ j ≠ k ∧
      Frame m i k l ∧ Frame m k j r ∧ l.length < s.length ∧ r.length < s.length ∧
      core m s = core m l ++ core m r := by
  obtain ⟨x,k,b,y,rfl,hb⟩ := noncore h
  have len : (x ++ (k,b)::y).length = x.length + (y.length + 1) := by simp
  have jm := fr.2.2.2.1
  rcases fr.2.2.2.2.2 with ⟨r,cy⟩|⟨l,r,cy⟩
  · have z : 1 ≤ k ∧ k < b ∧ b ≤ m+1 := cy.labels (k,b) (by simp)
    have eq : b = m+1 := by omega
    subst b
    have left : Frame m i k x := one_frame (l := []) (r := y ++ (j,m+1)::r) (by simpa using cy)
    have right : Frame m k j y := one_frame (l := (i,m+1)::x) (r := r) (by simpa using cy)
    exact ⟨k,x,y,z.1,by omega,left.2.2.2.2.1,right.2.2.2.2.1.symm,left,right,
      by omega,by omega,core_skip hb x y k⟩
  · have z : 1 ≤ k ∧ k < b ∧ b ≤ m+2 := cy.labels (k,b) (by simp)
    have km : k ≤ m := by
      by_contra f
      have a : k = m+1 := by omega
      have d : b = m+2 := by omega
      subst k b
      simp only [List.cons_append,List.nil_append] at cy
      exact (List.nodup_cons.mp cy.1).1 (by simp)
    by_cases ba : b = m+1
    · subst b
      have left : Frame m i k (core (m+1) x) :=
        keep_left (l := (m+1,m+2)::l) (r := y ++ (j,m+2)::r) (by simpa using cy)
      have right : Frame m k j y :=
        two_frame (l := l ++ (i,m+1)::x) (r := r) (by simpa using cy)
      refine ⟨k,_,y,z.1,km,left.2.2.2.2.1,right.2.2.2.2.1.symm,left,right,
        ?_,by omega,?_⟩
      · have := core_short (m+1) x
        omega
      · rw [core_skip hb,core_twice (Nat.le_succ m)]
    · have d : b = m+2 := by omega
      subst b
      have left : Frame m i k x := two_frame (l := l) (r := y ++ (j,m+2)::r) (by simpa using cy)
      have right : Frame m k j (dropVertex (m+1) y) :=
        keep_right km jm (l := (m+1,m+2)::(l ++ (i,m+1)::x)) (r := r) (by simpa using cy)
      refine ⟨k,x,_,z.1,km,left.2.2.2.2.1,right.2.2.2.2.1.symm,left,right,
        by omega,?_,?_⟩
      · have := drop_short (m+1) y
        omega
      · have lab : Labels (m+2) y := cy.labels.sub fun e he => by simp [he]
        rw [core_skip hb,core_drop_hub lab]

#print axioms split

end Spokes
