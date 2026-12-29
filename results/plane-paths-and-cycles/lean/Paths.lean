import Chain
import Mathlib.Data.Finset.Sort

namespace TwoAnchors
open Letter
variable {V : Type} {R : Ranks V} {o b : V} {S X : Finset V}
  {n c p m : ℕ} {t : Table V} {w : ℕ → V}

/-- A plane path with m edges, indexed from 0 through m in the
    original vertex set, with crossings tested on the original table. -/
structure Path (S : Finset V) (t : Table V) (w : ℕ → V) (m : ℕ) : Prop where
  mem : ∀ i ≤ m, w i ∈ S
  distinct : ∀ i j, i < j → j ≤ m → w i ≠ w j
  safe : ∀ i j, i+2 ≤ j → j < m → ¬ Hit t (w i) (w (i+1)) (w j) (w (j+1))

structure Loop (S : Finset V) (t : Table V) (w : ℕ → V) (m : ℕ) : Prop extends Path S t w m where
  len : 2 ≤ m
  close : ∀ i < m, ¬ Hit t (w m) (w 0) (w i) (w (i+1))

def PathCap (S : Finset V) (t : Table V) (p : ℕ) :=
  ∀ (w : ℕ → V) m, Path S t w m → m+1 ≤ p

def CycleCap (S : Finset V) (t : Table V) (c : ℕ) :=
  ∀ (w : ℕ → V) m, Loop S t w m → m+1 ≤ c

theorem via (g : Chart R t) (h : Path S t w m) (hm : 0 < m)
    (ho : o ∈ S) (fresh : ∀ i ≤ m, o ≠ w i)
    (clearance : ∀ i < m, ¬ Hit t o (w 0) (w i) (w (i+1)) ∧
      ¬ Hit t o (w m) (w i) (w (i+1))) :
    ∃ v, Loop S t v (m+1) := by
  let v (i : ℕ) := if i ≤ m then w i else o
  have old {i} (hi : i ≤ m) : v i = w i := by simp [v,hi]
  have last : v (m+1) = o := by simp [v]
  refine ⟨v,⟨⟨?_,?_,?_⟩,by omega,?_⟩⟩
  · intro i hi
    by_cases h' : i ≤ m
    · rw [old h']; exact h.mem i h'
    · rw [show i = m+1 by omega,last]; exact ho
  · intro i j ij hj
    rw [old (show i ≤ m by omega)]
    by_cases h' : j ≤ m
    · rw [old h']; exact h.distinct _ _ ij h'
    · rw [show j = m+1 by omega,last]; exact (fresh i (by omega)).symm
  · intro i j ij hj
    rw [old (show i ≤ m by omega), old (show i+1 ≤ m by omega), old (show j ≤ m by omega)]
    by_cases h' : j < m
    · rw [old h']; exact h.safe i j ij h'
    · rw [show j = m by omega,last,g.switch,g.flip]
      exact (clearance i (by omega)).2
  · intro i hi
    rw [last,old (Nat.zero_le _),old (show i ≤ m by omega)]
    by_cases h' : i < m
    · rw [old h']; exact (clearance i h').1
    · rw [show i = m by omega,last]
      exact fun cr => cr.1.2.2.1 rfl

structure Enumeration (R : Ranks V) (n : ℕ) (o b : V) (X : Finset V) (w : ℕ → V) : Prop where
  mem : ∀ i < X.card, w i ∈ X
  inc : ∀ i j, i < j → j < X.card → up R n o b (w i) (w j)

theorem enumerate (num : Numbered R n) (o b : V) (X : Finset V) :
    ∃ w, Enumeration R n o b X w := by
  let _ := forward num o b
  let w (i : ℕ) := if hi : i < X.card then (X.orderEmbOfFin rfl) ⟨i,hi⟩ else o
  have eq (i : ℕ) (hi : i < X.card) : w i = (X.orderEmbOfFin rfl) ⟨i,hi⟩ := by simp [w,hi]
  refine ⟨w,?_,?_⟩
  · intro i hi
    rw [eq i hi]
    exact X.orderEmbOfFin_mem _ _
  · intro i j ij hj
    rw [eq i (ij.trans hj),eq j hj]
    exact (X.orderEmbOfFin rfl).strictMono ij

theorem Sheet.zeros (s : Sheet R t n o b X) (h : Mono R t n o b O X)
    (ho : o ∈ S) (sub : X ⊆ S) (hc : 1 ≤ c) (cap : CycleCap S t c) : X.card ≤ c := by
  by_contra! bad
  obtain ⟨w,e⟩ := enumerate s.num o b X
  let m := X.card-1
  have eq : X.card = m+1 := by unfold m; omega
  have mem (i) (hi : i ≤ m) := e.mem i (by omega)
  have lt (i j) (ij : i < j) (hj : j ≤ m) := e.inc i j ij (by omega)
  have path : Path S t w m := by
    refine ⟨fun i h' => sub (mem i h'),fun i j ij hj => ne_of_apply_ne _ (lt i j ij hj).ne,?_⟩
    intro i j ij hj
    exact s.gapSafe h (mem i (by omega)) (mem (i+1) (by omega)) (mem j (by omega))
      (mem (j+1) hj) (lt _ _ (by omega) (by omega)) (lt _ _ ij (by omega)) (lt _ _ (by omega) hj)
  have fresh (i) (hi : i ≤ m) := (s.pts _ (mem i hi)).1
  have close (i) (hi : i < m) :
      ¬ Hit t o (w 0) (w i) (w (i+1)) ∧ ¬ Hit t o (w m) (w i) (w (i+1)) := by
    have li := lt i (i+1) (by omega) hi
    constructor
    · by_cases z : i = 0
      · subst i; exact fun cr => cr.1.2.2.2.1 rfl
      have hm := s.zero h (mem 0 (by omega)) (mem i (by omega)) (mem (i+1) hi)
        (lt _ _ (by omega) (by omega)) li
      intro hit
      simp [OM,hit.2] at hm
    · by_cases z : i+1 = m
      · rw [z]; exact fun cr => cr.1.2.2.2.2.1 rfl
      have last := lt (i+1) m (by omega) le_rfl
      have hm := s.zero h (mem i (by omega)) (mem (i+1) hi) (mem m le_rfl) li last
      have u := (s.three (mem i (by omega)) (mem (i+1) hi) (mem m le_rfl) li last).1
      rw [s.g.zHit u.apart]
      intro hit
      simp [OM,hit] at hm
  obtain ⟨v,hv⟩ := via s.g path (by omega) ho fresh close
  have := cap v _ hv
  omega

#print axioms Sheet.zeros
end TwoAnchors
