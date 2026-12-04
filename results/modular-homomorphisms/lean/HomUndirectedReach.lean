import HomUndirectedSweep
namespace HomPhysicalSweep.Undirected
open Function

def graph (rs:List (Fin 2→Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u≠v ∧ ∃r∈rs,(r 0=u ∧ r 1=v) ∨ (r 1=u ∧ r 0=v)
  symm := by intro u v h; rcases h with ⟨hn,r,hr,h|h⟩ <;> exact ⟨Ne.symm hn,r,hr,by aesop⟩
  loopless := by intro u h; exact h.1 rfl

theorem advance_left (x:Fin n→Bool) (r:Fin 2→Fin n) :
    advance x r (r 0)= (x (r 0)||x (r 1)) := by
  by_cases h:r 0=r 1
  · simp [advance,HomPhysicalSweep.advance,Function.update,h]
  · cases h0:x (r 0) <;> cases h1:x (r 1) <;>
      simp [advance,HomPhysicalSweep.advance,Function.update,h,Ne.symm h,h0,h1]

theorem advance_right (x:Fin n→Bool) (r:Fin 2→Fin n) :
    advance x r (r 1)= (x (r 0)||x (r 1)) := by
  by_cases h:r 0=r 1
  · simp [advance,HomPhysicalSweep.advance,Function.update,h]
  · cases h0:x (r 0) <;> cases h1:x (r 1) <;>
      simp [advance,HomPhysicalSweep.advance,Function.update,h,Ne.symm h,h0,h1]

theorem advance_increases (x:Fin n→Bool) (r:Fin 2→Fin n) :
    MarksLe x (advance x r) := by
  intro v hv
  exact HomPhysicalSweep.advance_increases _ (swapRow r) v
    (HomPhysicalSweep.advance_increases x r v hv)

theorem sweep_increases (rs:List (Fin 2→Fin n)) (x:Fin n→Bool) :
    MarksLe x (sweep rs x) := by
  induction rs generalizing x with
  | nil => exact fun _ h=>h
  | cons r rs ih => exact fun v hv=>ih (advance x r) v (advance_increases x r v hv)

theorem sweep_edge (rs:List (Fin 2→Fin n)) (r:Fin 2→Fin n)
    (hr:r∈rs) (x:Fin n→Bool) :
    (x (r 0)=true→sweep rs x (r 1)=true) ∧
    (x (r 1)=true→sweep rs x (r 0)=true) := by
  induction rs generalizing x with
  | nil => simp at hr
  | cons t rs ih =>
    rcases List.mem_cons.mp hr with h|h
    · subst t
      constructor
      · intro hx
        exact sweep_increases rs (advance x r) (r 1) (by rw [advance_right]; simp [hx])
      · intro hx
        exact sweep_increases rs (advance x r) (r 0) (by rw [advance_left]; simp [hx])
    · exact ⟨fun hx=>(ih h (advance x t)).1 (advance_increases x t _ hx),
        fun hx=>(ih h (advance x t)).2 (advance_increases x t _ hx)⟩

theorem row_reachable (rs:List (Fin 2→Fin n)) (r:Fin 2→Fin n) (hr:r∈rs) :
    (graph rs).Reachable (r 0) (r 1) := by
  by_cases h:r 0=r 1
  · simpa only [h] using SimpleGraph.Reachable.refl (r 1)
  · exact (show (graph rs).Adj (r 0) (r 1) from ⟨h,r,hr,Or.inl ⟨rfl,rfl⟩⟩).reachable

theorem advance_sound (G:SimpleGraph (Fin n)) (a:Fin n)
    (x:Fin n→Bool) (r:Fin 2→Fin n) (he:G.Reachable (r 0) (r 1))
    (hx:∀v,x v=true→G.Reachable a v) :
    ∀v,advance x r v=true→G.Reachable a v := by
  intro v hv
  by_cases h0:v=r 0
  · subst v
    rw [advance_left,Bool.or_eq_true] at hv
    exact hv.elim (hx _) (fun h=>(hx _ h).trans he.symm)
  · by_cases h1:v=r 1
    · subst v
      rw [advance_right,Bool.or_eq_true] at hv
      exact hv.elim (fun h=>(hx _ h).trans he) (hx _)
    · exact hx v (by simpa [advance,HomPhysicalSweep.advance,Function.update,h0,h1] using hv)

theorem sweep_sound (G:SimpleGraph (Fin n)) (a:Fin n)
    (rs:List (Fin 2→Fin n)) (he:∀r∈rs,G.Reachable (r 0) (r 1))
    (x:Fin n→Bool) (hx:∀v,x v=true→G.Reachable a v) :
    ∀v,sweep rs x v=true→G.Reachable a v := by
  induction rs generalizing x with
  | nil => exact hx
  | cons r rs ih =>
    exact ih (fun t ht=>he t (by simp [ht])) (advance x r)
      (advance_sound G a x r (he r (by simp)) hx)

theorem passes_sound (G:SimpleGraph (Fin n)) (a:Fin n)
    (rs:List (Fin 2→Fin n)) (he:∀r∈rs,G.Reachable (r 0) (r 1))
    (k:ℕ) (x:Fin n→Bool) (hx:∀v,x v=true→G.Reachable a v) :
    ∀v,(sweep rs)^[k] x v=true→G.Reachable a v := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih =>
    simpa only [Function.iterate_succ_apply] using
      ih (sweep rs x) (sweep_sound G a rs he x hx)

theorem passes_increase (rs:List (Fin 2→Fin n)) (k:ℕ) (x:Fin n→Bool) :
    MarksLe x ((sweep rs)^[k] x) := by
  induction k generalizing x with
  | zero => exact fun _ h=>h
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact fun v hv=>ih (sweep rs x) v (sweep_increases rs x v hv)

theorem passes_walk (rs:List (Fin 2→Fin n))
    (k:ℕ) (x:Fin n→Bool) (u v:Fin n)
    (w:(graph rs).Walk u v) (hw:w.length≤k) (hx:x u=true) :
    (sweep rs)^[k] x v=true := by
  induction k generalizing x u v with
  | zero =>
    cases w with
    | nil => exact hx
    | cons h q => simp at hw
  | succ k ih =>
    cases w with
    | nil => exact passes_increase rs (k+1) x u hx
    | @cons u z v h q =>
      obtain ⟨_,r,hr,h|h⟩ := h
      · obtain ⟨rfl,rfl⟩ := h
        rw [Function.iterate_succ_apply]
        exact ih (sweep rs x) _ _ q (by simpa using hw) ((sweep_edge rs r hr x).1 hx)
      · obtain ⟨rfl,rfl⟩ := h
        rw [Function.iterate_succ_apply]
        exact ih (sweep rs x) _ _ q (by simpa using hw) ((sweep_edge rs r hr x).2 hx)

theorem sweep_reachability (rs:List (Fin 2→Fin n)) (a v:Fin n) :
    (sweep rs)^[n] (rootBits a) v=true ↔ (graph rs).Reachable a v := by
  constructor
  · apply passes_sound (graph rs) a rs (row_reachable rs) n (rootBits a)
    intro z hz
    have h:a=z := by simpa [rootBits] using hz
    subst z
    exact SimpleGraph.Reachable.refl a
  · intro hv
    obtain ⟨w,hw⟩ := hv.exists_isPath
    exact passes_walk rs n (rootBits a) a v w
      (Nat.le_of_lt (by simpa using hw.length_lt)) (by simp [rootBits])


def standardResult {h:ℕ} (g:HomRelCode.Pins HomTransfer.simpleGraphSignature h) :
    HomHardness.Word :=
  bits ((sweep (g.query.rows ()))^[g.query.vertices] (fun v=>decide (v.val=0)))

theorem standardResult_length {h:ℕ}
    (g:HomRelCode.Pins HomTransfer.simpleGraphSignature h) :
    (standardResult g).length=g.query.vertices := by simp [standardResult,bits]

theorem standardResult_reach {h:ℕ}
    (g:HomRelCode.Pins HomTransfer.simpleGraphSignature h)
    (hn:0<g.query.vertices) (v:Fin g.query.vertices) :
    (standardResult g)[v.val]?=some true ↔
      (graph (g.query.rows ())).Reachable ⟨0,hn⟩ v := by
  let a:Fin g.query.vertices:=⟨0,hn⟩
  have hr:(fun z:Fin g.query.vertices=>decide (z.val=0))=rootBits a := by
    funext z
    simp [rootBits,a,Fin.ext_iff,eq_comm]
  have hv := sweep_reachability (g.query.rows ()) a v
  simpa [standardResult,bits,hr] using hv

theorem standardMachine_returns_reach {h:ℕ}
    (g:HomRelCode.Pins HomTransfer.simpleGraphSignature h)
    (o:HomHardness.Word→Option ℕ) :
    standardMachine.execute o (200*(1+(g.encode [()]).length)^3)
      (g.encode [()])=some (standardResult g) :=
  standardMachine_cubic o g

end HomPhysicalSweep.Undirected
#print axioms HomPhysicalSweep.Undirected.sweep_reachability

#print axioms HomPhysicalSweep.Undirected.standardMachine_returns_reach
#print axioms HomPhysicalSweep.Undirected.standardResult_reach
