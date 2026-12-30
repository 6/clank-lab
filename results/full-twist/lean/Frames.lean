/- Cut witnesses for pairs and erasure of an internal vertex. -/
import Turn
namespace Spokes

theorem one_frame {m i j l s r}
    (h : Cyclic (m+1) (l ++ (i,m+1)::(s ++ (j,m+1)::r))) : Frame m i j s := by
  have lo : 1 ≤ i ∧ i < m+1 ∧ m+1 ≤ m+1 := h.labels (i,m+1) (by simp)
  have hi : 1 ≤ j ∧ j < m+1 ∧ m+1 ≤ m+1 := h.labels (j,m+1) (by simp)
  exact ⟨lo.1,by omega,hi.1,by omega,fun e => h.no_repeat (by rw [e]),
    Or.inl ⟨r ++ l, by simpa using h.start⟩⟩

theorem two_frame {m i j l s r}
    (h : Cyclic (m+2) ((m+1,m+2)::(l ++ (i,m+1)::(s ++ (j,m+2)::r)))) :
    Frame m i j s := by
  have lo : 1 ≤ i ∧ i < m+1 ∧ m+1 ≤ m+2 := h.labels (i,m+1) (by simp)
  have hi : 1 ≤ j ∧ j < m+2 ∧ m+2 ≤ m+2 := h.labels (j,m+2) (by simp)
  have eq : j ≠ m+1 := by
    intro e
    subst j
    exact (List.nodup_cons.mp h.1).1 (by simp)
  have c : Cyclic (m+2) ([(m+1,m+2)] ++ l ++ [(i,m+1)] ++ s ++ [(j,m+2)] ++ r) := by
    simpa using h
  exact ⟨lo.1,by omega,hi.1,by omega,c.two_ne lo.1 (by omega),Or.inr ⟨l,r,c⟩⟩

theorem two_pred {m i j l s r} (hm : 1 ≤ m)
    (h : Cyclic (m+1) ((m,m+1)::(l ++ (i,m)::(s ++ (j,m+1)::r)))) :
    Frame (m-1) i j s := by
  cases m with
  | zero => omega
  | succ m => exact two_frame h

@[simp] theorem drop_nil (k : ℕ) : dropVertex k [] = [] := rfl

theorem erase {m i j s k} (fr : Frame m i j s) (hk : 1 ≤ k) (km : k ≤ m)
    (ki : i ≠ k) (kj : j ≠ k) : Smaller m k i j (core m s) := by
  cases m with
  | zero => omega
  | succ m =>
    refine ⟨dropVertex k s,?_,core_drop hk km _⟩
    have p : m+1+1 ≠ k := by omega
    have q : m+1+2 ≠ k := by omega
    have dp : down k (m+1+1) = m+1 := by unfold down; split <;> omega
    have dq : down k (m+1+2) = m+2 := by unfold down; split <;> omega
    rcases fr.2.2.2.2.2 with ⟨r,c⟩|⟨l,r,c⟩
    · have sub := c.drop hk (by omega)
      simp only [List.append_assoc, List.cons_append, List.nil_append, drop_cons, drop_append,
        ki,kj,p,or_self,↓reduceIte,dp] at sub
      exact one_frame (l := []) sub
    · have sub := c.drop hk (by omega)
      simp only [List.append_assoc, List.cons_append, List.nil_append, drop_cons, drop_append,
        ki,kj,p,q,or_self,↓reduceIte,dp,dq] at sub
      exact two_frame sub

theorem high_cuts {m j t r} (hm : 2 ≤ m) (hj : j < m)
    (cy : Cyclic (m+1) (t ++ [(j,m+1)] ++ r)) (absent : (m,m+1) ∉ t) : HighCuts m j t := by
  have mp := (cy.2.1 m (m+1)).mpr ⟨by omega,by omega,le_rfl⟩
  have mem : (m,m+1) ∈ r := by simpa [absent,hj.ne'] using mp
  obtain ⟨x,y,rfl⟩ := List.append_of_mem mem
  intro l k s eq
  subst t
  have lab : Labels (m+1) s := fun e he => cy.labels e (by simp [he])
  have km : 1 ≤ k ∧ k < m ∧ m ≤ m+1 := cy.labels (k,m) (by simp)
  have rot : Cyclic (m+1) ((m,m+1)::((y++l) ++ (k,m)::(s ++ (j,m+1)::x))) := by
    have c : Cyclic (m+1) ((l ++ [(k,m)] ++ s ++ [(j,m+1)] ++ x) ++ (m,m+1)::y) := by
      simpa using cy
    simpa using c.start
  refine ⟨s,?_,?_⟩
  · rw [down, down, ite_eq_right (by omega : ¬ m < k), ite_eq_right (by omega : ¬ m < j)]
    exact two_pred (by omega) rot
  · cases m with
    | zero => omega
    | succ m => rw [core_last (lab.core (m+1)), core_twice (Nat.le_succ m)]; rfl

theorem high {m j s} (hm : 2 ≤ m) (hj : 1 ≤ j) (hjm : j < m)
    (prev : Pairs (m-1)) (w : Ends m j s) : Avoid m (backward s j) := by
  obtain ⟨t,r,cy,no,rfl⟩ := w
  rw [away_iff, mk_backward]
  exact avoid_high hj hjm (fun e he => cy.labels e (by simp [he])) prev (high_cuts hm hjm cy no)

theorem low_cuts {m i t r} (hm : 2 ≤ m) (hi : 1 < i)
    (cy : Cyclic (m+1) ([(i,m+1)] ++ t ++ r)) (absent : (1,m+1) ∉ t) : LowCuts m i t := by
  have mp := (cy.2.1 1 (m+1)).mpr ⟨le_rfl,by omega,le_rfl⟩
  have mem : (1,m+1) ∈ r := by simpa [absent,hi.ne] using mp
  obtain ⟨x,y,rfl⟩ := List.append_of_mem mem
  intro l k s eq km
  subst t
  have lab : Labels (m+1) l := fun e he => cy.labels e (by simp [he])
  have h : 1 < k := cy.labels.ord (1,k) (by simp)
  have c : Cyclic (m+1) (([(i,m+1)] ++ (l ++ [(1,k)] ++ s) ++ x) ++ (1,m+1)::y) := by
    simpa using cy
  have rot : Cyclic (m+1) ((m,m+1)::(y.map (turn (m+1)) ++ (i-1,m)::
      (l.map (turn (m+1)) ++ (k-1,m+1)::((s++x).map (turn (m+1)))))) := by
    simpa [turn,hi.ne'] using c.start.turn
  refine ⟨l.map (turn (m+1)),?_,core_turn lab⟩
  rw [down, down, ite_eq_left hi, ite_eq_left h]
  exact two_pred (by omega) rot

theorem low {m i s} (hm : 2 ≤ m) (hi : 1 < i) (him : i ≤ m)
    (prev : Pairs (m-1)) (w : Starts m i s) : Avoid 1 (forward s i) := by
  obtain ⟨t,r,cy,no,rfl⟩ := w
  rw [away_iff, mk_forward]
  exact avoid_low hi him (fun e he => cy.labels e (by simp [he])) prev (low_cuts hm hi cy no)

#print axioms erase
#print axioms high
#print axioms low

end Spokes
