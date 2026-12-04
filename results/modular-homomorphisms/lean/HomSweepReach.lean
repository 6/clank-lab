import HomRepeatedSweep
import Mathlib.Combinatorics.SimpleGraph.Path
namespace HomPhysicalSweep
open HomHardness Function

def MarksLe (x y:Fin n→Bool) : Prop := ∀ v, x v=true → y v=true

theorem advance_increases (x:Fin n→Bool) (r:Fin 2→Fin n) :
    MarksLe x (advance x r) := by
  intro v hv
  by_cases h:v=r 1
  · subst v; simp [advance,hv]
  · simp [advance,Function.update,h,hv]

theorem sweep_increases (rs:List (Fin 2→Fin n)) (x:Fin n→Bool) :
    MarksLe x (sweep rs x) := by
  induction rs generalizing x with
  | nil => exact fun _ h=>h
  | cons r rs ih =>
    exact fun v hv=>(ih (advance x r)) v (advance_increases x r v hv)

theorem sweep_edge (rs:List (Fin 2→Fin n)) (r:Fin 2→Fin n)
    (hr:r∈rs) (x:Fin n→Bool) (hx:x (r 0)=true) :
    sweep rs x (r 1)=true := by
  induction rs generalizing x with
  | nil => simp at hr
  | cons t rs ih =>
    rcases List.mem_cons.mp hr with h|h
    · subst t
      exact sweep_increases rs (advance x r) (r 1) (by simp [advance,hx])
    · exact ih h (advance x t) (advance_increases x t (r 0) hx)

theorem sweep_sound (G:SimpleGraph (Fin n)) (a:Fin n)
    (rs:List (Fin 2→Fin n)) (he:∀r∈rs,G.Adj (r 0) (r 1))
    (x:Fin n→Bool) (hx:∀v,x v=true→G.Reachable a v) :
    ∀v,sweep rs x v=true→G.Reachable a v := by
  induction rs generalizing x with
  | nil => exact hx
  | cons r rs ih =>
    apply ih (fun t ht=>he t (by simp [ht]))
    intro v hv
    by_cases h:v=r 1
    · subst v
      simp only [advance,Function.update_self,Bool.or_eq_true] at hv
      rcases hv with h|h
      · exact hx _ h
      · exact (hx _ h).trans (he r (by simp)).reachable
    · exact hx v (by simpa [advance,Function.update,h] using hv)

theorem passes_sound (G:SimpleGraph (Fin n)) (a:Fin n)
    (rs:List (Fin 2→Fin n)) (he:∀r∈rs,G.Adj (r 0) (r 1))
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

theorem passes_walk (G:SimpleGraph (Fin n))
    (rs:List (Fin 2→Fin n))
    (hc:∀u v,G.Adj u v→∃r∈rs,r 0=u∧r 1=v)
    (k:ℕ) (x:Fin n→Bool) (u v:Fin n)
    (w:G.Walk u v) (hw:w.length≤k) (hx:x u=true) :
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
      obtain ⟨r,hr,hr0,hr1⟩ := hc u z h
      have hz : sweep rs x z=true := by
        rw [←hr1]
        exact sweep_edge rs r hr x (by simpa [hr0] using hx)
      rw [Function.iterate_succ_apply]
      exact ih (sweep rs x) z v q (by simpa using hw) hz

def rootBits (a:Fin n) : Fin n→Bool := fun v=>decide (a=v)

theorem repeatedScan_reachability (G:SimpleGraph (Fin n))
    (rs:List (Fin 2→Fin n))
    (he:∀r∈rs,G.Adj (r 0) (r 1))
    (hc:∀u v,G.Adj u v→∃r∈rs,r 0=u∧r 1=v)
    (a v:Fin n) :
    (sweep rs)^[n] (rootBits a) v=true ↔ G.Reachable a v := by
  constructor
  · apply passes_sound G a rs he n (rootBits a)
    intro z hz
    have h:a=z := by simpa [rootBits] using hz
    subst z
    exact SimpleGraph.Reachable.refl a
  · intro hv
    obtain ⟨w,hw⟩ := hv.exists_isPath
    exact passes_walk G rs hc n (rootBits a) a v w
      (Nat.le_of_lt (by simpa using hw.length_lt)) (by simp [rootBits])

end HomPhysicalSweep
#print axioms HomPhysicalSweep.repeatedScan_reachability
