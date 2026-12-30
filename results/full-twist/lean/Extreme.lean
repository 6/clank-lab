/- Avoidance along arbitrary initial and terminal segments, given the cuts at hub edges. -/
import Support
namespace Spokes
noncomputable section

theorem core_cons (m i j : ℕ) (l : Events) :
    core m ((i,j)::l) = if j ≤ m then (i,j)::core m l else core m l := by
  simp [core, List.filter_cons]

theorem core_append (m : ℕ) (l r : Events) : core m (l ++ r) = core m l ++ core m r :=
  List.filter_append _ _

@[simp] theorem core_nil (m : ℕ) : core m [] = [] := rfl

def HighCuts (m j : ℕ) (t : Events) : Prop :=
  ∀ l k r, t = l ++ [(k,m)] ++ r → Smaller m m k j (core m r)
def LowCuts (m i : ℕ) (t : Events) : Prop :=
  ∀ l k r, t = l ++ [(1,k)] ++ r → k ≤ m → Smaller m 1 i k (core m l)

theorem avoid_high {m j t} (hj : 1 ≤ j) (hjm : j < m) (lab : Labels (m+1) t)
    (prev : Pairs (m-1)) (cuts : HighCuts m j t) :
    back (core m t) (X j) = del m (back (core m t) (X j)) := by
  induction t with
  | nil => simp [del_X, hjm.ne]
  | cons e s ih =>
    obtain ⟨a,b⟩ := e
    have ab : a < b := lab.ord (a,b) (by simp)
    have tt := lab.cons.2.2
    specialize ih tt (fun l k r eq => cuts ((a,b)::l) k r (by rw [eq]; rfl))
    rw [core_cons]
    split
    · rw [back_cons, del_B, ← ih]
      by_cases hb : b = m
      · subst b
        rw [ite_eq_left (Or.inr rfl)]
        obtain ⟨w, fr, eq⟩ := cuts [] a s rfl
        have small := prev _ _ _ fr
        rw [good_iff, eq] at small
        have hz := rename_Z (up_mono m) small
        rw [inc_X ab.ne, del_X, ite_eq_right ab.ne, project_back m _ (inc_X hjm.ne), ← ih] at hz
        exact fix_high ab ((On.gen ⟨hj,hjm.le⟩).back (tt.core m)) ih hz
      · rw [ite_eq_right (by omega : ¬(a = m ∨ b = m))]
    · exact ih

theorem avoid_low {m i t} (hi : 1 < i) (him : i ≤ m) (lab : Labels (m+1) t)
    (prev : Pairs (m-1)) (cuts : LowCuts m i t) :
    go (core m t) (X i) = del 1 (go (core m t) (X i)) := by
  induction t using List.reverseRecOn with
  | nil => simp [del_X, hi.ne']
  | append_singleton s e ih =>
    obtain ⟨a,b⟩ := e
    have h : 1 ≤ a ∧ a < b ∧ b ≤ m+1 := lab (a,b) (by simp)
    have tt : Labels (m+1) s := fun e he => lab e (List.mem_append_left _ he)
    specialize ih tt (fun l k r eq => cuts l k (r ++ [(a,b)]) (by simp [eq]))
    rw [core_append, core_cons, core_nil, go_append]
    split
    next hb =>
      rw [go_cons, go_nil, del_T, ← ih]
      by_cases ha : a = 1
      · subst a
        rw [ite_eq_left (Or.inl rfl)]
        obtain ⟨w, fr, eq⟩ := cuts s b [] (by simp) hb
        have small := prev _ _ _ fr
        rw [good_iff, ← Z_go (frame_ordered fr), eq] at small
        have hz := rename_Z (up_mono 1) small
        rw [project_go 1 _ (inc_X hi.ne'), ← ih, inc_X h.2.1.ne', del_X,
          ite_eq_right h.2.1.ne'] at hz
        exact fix_low h.2.1 ((On.gen ⟨hi.le,him⟩).go (tt.core m)) ih hz
      · rw [ite_eq_right (by omega : ¬(a = 1 ∨ b = 1))]
    · exact ih

end
end Spokes
