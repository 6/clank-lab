/- The edge between the two extreme vertices lies inside the forward interval. -/
import Split
namespace Spokes

theorem sandwich {a b x y z : ℕ} (l : x < a) (mid : a < b) (r : b < y)
    (u : Around z y a) (v : Around z b x) : a < z ∧ z < b := by
  unfold Around at *
  omega

theorem end_edge {m s} (fr : Frame m 1 m s) : (1,m) ∈ s := by
  have hm : 1 < m := lt_of_le_of_ne fr.2.1 fr.2.2.2.2.1
  rcases fr.2.2.2.2.2 with ⟨r,c⟩|⟨l,r,c⟩
  · have cy : Cyclic (m+1) ((1,m+1)::(s ++ (m,m+1)::r)) := by simpa using c
    have tri := cy.tri le_rfl hm (by omega : m < m+1) le_rfl
    have u := cy.head_tri tri.cycle.cycle
    have v := precedes cy.1 [(1,m+1)] (s ++ (m,m+1)::r) rfl
      (a := (1,m+1)) (b := (m,m+1)) (by simp) (by simp)
    refine gap cy.1 [] s r rfl (b := (1,m)) ?_ u
    unfold Cw Around at tri
    omega
  · have cy : Cyclic (m+2) ((m+1,m+2)::(l ++ (1,m+1)::(s ++ (m,m+2)::r))) := by
      simpa using c
    have left := cy.hub_order le_rfl hm.le
    have right := cy.hub_order hm.le le_rfl
    have mid := precedes cy.1 ((m+1,m+2)::(l ++ (1,m+1)::s)) ((m,m+2)::r) (by simp)
      (a := (1,m+1)) (b := (m,m+2)) (by simp) (by simp)
    have hz := sandwich left mid right (cy.tri le_rfl hm (by omega : m < m+1) (by omega))
      (cy.tri le_rfl hm (by omega : m < m+2) le_rfl)
    exact gap cy.1 ((m+1,m+2)::l) s r rfl hz.1 hz.2

theorem internal {m i j s} (fr : Frame m i j s) (eq : core m s = s) :
    ∃ r, Cyclic m (s ++ r) := by
  obtain ⟨r,cy⟩ := (fr.sides eq).1
  have sub := cy.core
  rw [core_cons, ite_eq_right (by omega : ¬ m+1 ≤ m), core_append, eq] at sub
  exact ⟨_,sub⟩

end Spokes
