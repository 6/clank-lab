/- Keeping a chosen hub, and specializing a frame to an interval of internal events. -/
import Frames
namespace Spokes

theorem Labels.sub {n w s} (h : Labels n w) (sub : ∀ e ∈ s, e ∈ w) : Labels n s :=
  fun e he => h _ (sub e he)

theorem core_upper {m s} (eq : core m s = s) : ∀ e ∈ s, e.2 ≤ m := by
  intro e he
  exact of_decide_eq_true (List.filter_eq_self.mp eq e he)

theorem core_eq {m s} (h : Labels m s) : core m s = s :=
  List.filter_eq_self.mpr fun _ he => decide_eq_true (h _ he).2.2

theorem core_short (m : ℕ) (s : Events) : (core m s).length ≤ s.length :=
  List.length_filter_le _ _

theorem drop_short (m : ℕ) (s : Events) : (dropVertex m s).length ≤ s.length := by
  rw [dropVertex, List.length_map]
  exact List.length_filter_le _ _

theorem drop_spoke {m i} (hi : i ≤ m) (w : Events) :
    dropVertex (m+1) ((i,m+2)::w) = (i,m+1)::dropVertex (m+1) w := by
  rw [drop_cons, ite_eq_right (by omega : ¬(i = m+1 ∨ m+2 = m+1))]
  simp only [down, ite_eq_right (show ¬m+1 < i by omega), ite_eq_left (show m+1 < m+2 by omega)]
  rfl

theorem drop_unchanged {m s} (lab : Labels m s) : dropVertex (m+1) s = s := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    obtain ⟨a,b⟩ := e
    have h : 1 ≤ a ∧ a < b ∧ b ≤ m := lab (a,b) (by simp)
    rw [drop_cons,ite_eq_right (by omega : ¬ (a = m+1 ∨ b = m+1)),ih lab.cons.2.2]
    simp only [down,ite_eq_right (show ¬m+1 < a by omega),ite_eq_right (show ¬m+1 < b by omega)]

theorem core_drop_hub {m s} (lab : Labels (m+2) s) :
    core m (dropVertex (m+1) s) = core m s := by
  have eq := core_drop (by omega : 1 ≤ m+1) (le_rfl : m+1 ≤ m+1) s
  rw [Nat.add_sub_cancel, core_last (lab.core (m+1)), core_twice (Nat.le_succ m)] at eq
  exact eq

theorem keep_left {m i k l s r}
    (cy : Cyclic (m+2) (l ++ (i,m+1)::(s ++ (k,m+1)::r))) :
    Frame m i k (core (m+1) s) := by
  have sub := cy.core
  simp only [core_append,core_cons,ite_eq_left le_rfl] at sub
  exact one_frame sub

theorem keep_right {m i k l s r} (hi : i ≤ m) (hk : k ≤ m)
    (cy : Cyclic (m+2) (l ++ (i,m+2)::(s ++ (k,m+2)::r))) :
    Frame m i k (dropVertex (m+1) s) := by
  have sub := cy.drop (by omega : 1 ≤ m+1) (by omega)
  rw [drop_append,drop_spoke hi,drop_append,drop_spoke hk] at sub
  exact one_frame sub

theorem Frame.labels {m i j s} (fr : Frame m i j s) (eq : core m s = s) : Labels m s := by
  have ord := frame_ordered fr
  rw [eq] at ord
  intro e he
  refine ⟨?_,ord e he,core_upper eq e he⟩
  rcases fr.2.2.2.2.2 with ⟨r,cy⟩|⟨l,r,cy⟩ <;> exact (cy.labels e (by simp [he])).1

theorem Frame.sides {m i j s} (fr : Frame m i j s) (eq : core m s = s) :
    (∃ r, Cyclic (m+1) ((i,m+1)::(s ++ r))) ∧
    (∃ r, Cyclic (m+1) (s ++ (j,m+1)::r)) := by
  have lab := fr.labels eq
  have jm := fr.2.2.2.1
  rcases fr.2.2.2.2.2 with ⟨r,cy⟩|⟨l,r,cy⟩
  · have c : Cyclic (m+1) ([(i,m+1)] ++ (s ++ (j,m+1)::r)) := by simpa using cy
    exact ⟨⟨_,c⟩,⟨r ++ [(i,m+1)],by simpa using c.rot⟩⟩
  · have c : Cyclic (m+2) (([(m+1,m+2)] ++ l) ++ (i,m+1)::(s ++ (j,m+2)::r)) := by
      simpa using cy
    have a := c.start.core
    have cs : core (m+1) s = s := core_eq (m := m+1)
      (fun e he => ⟨(lab _ he).1,(lab _ he).2.1,Nat.le.step (lab _ he).2.2⟩)
    rw [List.append_assoc, List.cons_append, core_cons, ite_eq_left le_rfl,
        core_append,cs] at a
    have d : Cyclic (m+2) (([(m+1,m+2)] ++ l ++ [(i,m+1)]) ++ (s ++ (j,m+2)::r)) := by
      simpa using cy
    have b := d.rot.drop (by omega : 1 ≤ m+1) (by omega)
    rw [List.append_assoc,List.cons_append,drop_append,drop_unchanged lab,drop_spoke jm] at b
    exact ⟨⟨_,a⟩,⟨_,b⟩⟩

theorem plain {m i j s} (fr : Frame m i j s) (eq : core m s = s) : Starts m i s ∧ Ends m j s := by
  obtain ⟨⟨r,a⟩,⟨t,b⟩⟩ := fr.sides eq
  have no : ∀ k, (k,m+1) ∉ s := by
    intro k mem
    have h : m+1 ≤ m := core_upper eq _ mem
    omega
  exact ⟨⟨s,r,by simpa using a,no _,eq⟩,⟨s,t,by simpa using b,no _,eq⟩⟩

theorem lastFirst {m s} (fr : Frame m m 1 s) (eq : core m s = s) : Good m 1 s := by
  obtain ⟨r,cy⟩ := (fr.sides eq).1
  have lab := fr.labels eq
  have no : ∀ k, (k,m) ∉ s := by
    intro k mem
    have h : 1 ≤ k ∧ k < m ∧ m ≤ m := lab _ mem
    have tri := cy.head_tri (cy.tri h.1 h.2.1 (Nat.lt_succ_self _) le_rfl).cycle
    have kp := (cy.2.1 k (m+1)).mpr ⟨h.1,by omega,le_rfl⟩
    have never : (k,m+1) ∉ s := by
      intro q
      have z : m+1 ≤ m := core_upper eq _ q
      omega
    have other : (k,m+1) ∈ r := by simpa [h.2.1.ne,never] using kp
    have lt := precedes cy.1 ((m,m+1)::s) r (by simp)
      (List.mem_cons_of_mem _ mem) other
    exact lt_asymm lt tri
  have sub : Labels (m-1) s := by
    rintro ⟨a,b⟩ mem
    have h : 1 ≤ a ∧ a < b ∧ b ≤ m := lab _ mem
    have ne : b ≠ m := by intro e; subst b; exact no a mem
    exact ⟨h.1,h.2.1,by dsimp; omega⟩
  have hm := fr.2.2.2.1
  have hn := fr.2.2.2.2.1
  have support := (On.gen (p := InRange (m-1)) (i := 1) ⟨le_rfl,by omega⟩).back sub
  rw [good_iff, Z_H]
  symm
  apply support.fixed
  intro i hi
  have l : i < m := by unfold InRange at hi; omega
  simp [H_X,l.ne,not_lt_of_ge l.le]

#print axioms plain
#print axioms lastFirst

end Spokes
