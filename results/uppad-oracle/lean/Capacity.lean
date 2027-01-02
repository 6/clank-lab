import Ordinary
namespace BlackBox
open Separation Function
open scoped Classical
noncomputable section
variable {k a : ℕ}

lemma fields_bound (xs : List Word) : xs.length ≤ (fields xs).length := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [fields,frame_len,List.length_cons]; omega

lemma emit_bound (p : DAG a) :
    p.gates.length ≤ (emitDAG p).length := by
  have h := fields_bound (p.gates.map gateBits)
  rw [List.length_map] at h
  simp only [emitDAG,fields,frame_len]
  omega

lemma issue_bound {w : Word} {p s : DAG a} (h : parseIssue w = some ⟨a,p,s⟩) :
    a ≤ w.length ∧ p.gates.length ≤ w.length ∧ s.gates.length ≤ w.length := by
  have e : issue p s = w := by
    unfold parseIssue at h
    generalize readFields w = res at h
    cases res with
    | none => contradiction
    | some xs =>
      cases xs with
      | nil => contradiction
      | cons n xs =>
        cases xs with
        | nil => contradiction
        | cons x xs =>
          cases xs with
          | nil => contradiction
          | cons y xs =>
            cases xs with
            | cons => contradiction
            | nil =>
              change (parseDAG n.length x >>= fun u => parseDAG n.length y >>= fun v =>
                if issue u v = w then some (⟨n.length,u,v⟩ : Request) else none) = _ at h
              generalize parseDAG n.length x = res at h
              cases res with
              | none => contradiction
              | some u =>
                generalize parseDAG n.length y = res at h
                cases res with
                | none => contradiction
                | some v =>
                  simp only [Option.bind_eq_bind,Option.bind_some] at h
                  split at h
                  · cases h; assumption
                  · contradiction
  rw [← e]
  have hp := emit_bound p
  have hs := emit_bound s
  simp only [issue,fields,frame_len,unary,List.length_replicate]
  omega

def Track.size (x : Track) := x.left.length + x.right.length
@[simp] lemma size_load (x : Word) : (Track.load x).size = x.length := by
  simp [Track.load,Track.size]

lemma size_move (x : Track) (c m : Word) : (x.move c m).size ≤ x.size+2 := by
  unfold Track.move
  split <;> simp [Track.size] <;> omega

lemma size_read (x : Track) : (readString x.right).length ≤ x.size := by
  suffices ∀ l, (readString l).length ≤ l.length from
    (this _).trans (Nat.le_add_left _ _)
  intro l
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a l ih =>
    cases a with
    | nil => exact Nat.zero_le _
    | cons b t =>
      cases t with
      | nil => exact Nat.succ_le_succ ih
      | cons => exact Nat.zero_le _

def Fits (s : Store) (M : ℕ) := ∀ i, (atTape s i).size ≤ M

lemma fits_up {s : Store} {M : ℕ} (h : Fits s M) : Fits s (M+2) :=
  fun i => (h i).trans (Nat.le_add_right _ _)

lemma fits_write {s : Store} {M : ℕ} (h : Fits s M) (j : ℕ)
    {x : Track} (hx : x.size ≤ M) : Fits (writeTape s j x) M := by
  induction j generalizing s with
  | zero =>
    intro i
    cases i with
    | zero => rw [read_write]; exact hx
    | succ i => cases s <;> exact h (i+1)
  | succ j ih =>
    intro i
    cases i with
    | zero => cases s <;> exact h 0
    | succ i =>
      have hh : Fits s.tail M := by intro l; cases s <;> exact h (l+1)
      exact ih hh i

lemma fits_init (i d c : Word) (M : ℕ) (hi : i.length ≤ M) (hd : d.length ≤ M)
    (hc : c.length ≤ M) : Fits (startState i d c).tail M := by
  intro j
  match j with
  | 0 => simpa [startState,atTape,track_back] using hi
  | 1 => simpa [startState,atTape,track_back] using hd
  | 2 => simpa [startState,atTape,track_back] using hc
  | n+3 =>
    change (Track.get []).size ≤ M
    exact Nat.zero_le _

def Safe (M : ℕ) : Instruction k → Prop
  | .stop _ => True
  | .localStep s => Fits s.tail (M+2)
  | .bit _ f => ∀ b, Fits (f b).tail (M+2)
  | .search p s f => p.gates.length ≤ M ∧ s.gates.length ≤ M ∧
      ∀ v, Fits (f v).tail (M+2)

lemma safe_dispatch (prog : List Word) (s : Store) {M : ℕ} (h : Fits s.tail M) :
    Safe M (dispatch k prog s) := by
  unfold dispatch
  dsimp only
  split
  · trivial
  · intro b
    apply fits_write (fits_up h)
    simp
  · split
    · trivial
    · rename_i j d _ _ a p t he
      have e := issue_bound he
      have r := (size_read _).trans (h j.length)
      refine ⟨e.2.1.trans r,e.2.2.trans r,?_⟩
      intro v
      apply fits_write (fits_up h)
      simp only [size_load,List.length_ofFn]
      exact (e.1.trans r).trans (Nat.le_add_right _ _)
  · exact fits_up h
  · split
    · apply fits_write (fits_up h)
      exact (size_move _ _ _).trans (Nat.add_le_add_right (h _) 2)
    · trivial
  · trivial

/-- A finite-control machine with an outer clock only. -/
def ordinary (prog : List Word) (O : Language) : ℕ → Store → Option (Wire k)
  | 0, _ => none
  | r+1,state => match dispatch k prog state with
    | .stop v => v
    | .localStep s => ordinary prog O r s
    | .bit x f => ordinary prog O r (f (O x))
    | .search P S f =>
      if h : promise (tableOf P S O) then ordinary prog O r (f h.2.2.choose) else none

theorem simulate (prog : List Word) (O : Language) (T r R M : ℕ) (s : Store) (v : Wire k)
    (hs : Fits s.tail M) (ht : M + 2*r ≤ T) (hr : r ≤ R)
    (hv : ordinary prog O r s = some v) :
    tmRun prog O T R s = some v := by
  induction r generalizing s R M with
  | zero => contradiction
  | succ r ih =>
    cases R with
    | zero => omega
    | succ R =>
      have h := safe_dispatch (k:=k) prog s hs
      rw [ordinary] at hv
      rw [tmRun]
      generalize dispatch k prog s = d at h hv ⊢
      have ht' : M + 2 + 2*r ≤ T := by omega
      have hr' : r ≤ R := by omega
      cases d with
      | stop => exact hv
      | localStep => exact ih _ _ _ h ht' hr' hv
      | bit x f => exact ih _ _ _ (h (O x)) ht' hr' hv
      | search p t f =>
        have cap : p.gates.length ≤ T ∧ t.gates.length ≤ T :=
          ⟨h.1.trans (by omega),h.2.1.trans (by omega)⟩
        simp only [cap] at hv ⊢
        split at hv
        · rename_i hp
          simp only [hp, ↓reduceDIte]
          exact ih _ _ _ (h.2.2 _) ht' hr' hv
        · contradiction

#print axioms simulate
end
end BlackBox
