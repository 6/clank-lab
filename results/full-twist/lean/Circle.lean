/- A cut of the edge circle changes neither completeness nor triangle orientation. -/
import Coset
namespace Spokes

abbrev Cw (w : Events) (a b c : Edge) :=
  Around (w.idxOf a) (w.idxOf b) (w.idxOf c)

theorem Around.cycle {a b c} (h : Around a b c) : Around b c a := by
  unfold Around at *
  omega

theorem Around.no_reverse {a b c} (h : Around a b c) (k : Around a c b) : False := by
  unfold Around at *
  omega

theorem Cyclic.tri {n w i j k} (h : Cyclic n w) (lo : 1 ≤ i) (ij : i < j)
    (jk : j < k) (hi : k ≤ n) : Cw w (i,j) (j,k) (i,k) := h.2.2 i j k lo ij jk hi

theorem before {l r : Events} {a b} (nd : (l ++ r).Nodup) (x : a ∈ l) (y : b ∈ r) :
    (l ++ r).idxOf a < (l ++ r).idxOf b := by
  have ne : b ∉ l := fun h => (List.nodup_append.mp nd).2.2 b h b y rfl
  rw [List.idxOf_append_of_mem x, List.idxOf_append_of_notMem ne]
  exact (List.idxOf_lt_length_iff.mpr x).trans_le (Nat.le_add_right _ _)

theorem nd_ne {l r : Events} {a b} (nd : (l ++ r).Nodup) (x : a ∈ l) (y : b ∈ r) :
    a ≠ b := (List.nodup_append.mp nd).2.2 a x b y

theorem idx_at {l r : Events} {a} (nd : (l ++ a::r).Nodup) :
    (l ++ a::r).idxOf a = l.length := by
  have n : a ∉ l := fun h => nd_ne nd h (List.mem_cons_self ..) rfl
  simp [List.idxOf_append_of_notMem n]

theorem idx_shift {l r : Events} {a} (nd : (l ++ r).Nodup) (h : a ∈ l ++ r) :
    (r ++ l).idxOf a =
      if (l ++ r).idxOf a < l.length then r.length + (l ++ r).idxOf a
      else (l ++ r).idxOf a - l.length := by
  rcases List.mem_append.mp h with x|y
  · have ne : a ∉ r := fun z => nd_ne nd x z rfl
    rw [List.idxOf_append_of_mem x, List.idxOf_append_of_notMem ne,
      ite_eq_left (List.idxOf_lt_length_iff.mpr x)]
  · have ne : a ∉ l := fun z => nd_ne nd z y rfl
    rw [List.idxOf_append_of_mem y, List.idxOf_append_of_notMem ne]
    split <;> omega

theorem Cyclic.rot {n l r} (h : Cyclic n (l ++ r)) : Cyclic n (r ++ l) := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨x,y,d⟩ := List.nodup_append.mp h.1
    exact List.nodup_append.mpr ⟨y,x,fun a ha b hb => (d b hb a ha).symm⟩
  · intro i j
    rw [List.mem_append, or_comm, ← List.mem_append, h.2.1]
  · intro i j k lo ij jk hi
    have x := (h.2.1 i j).mpr ⟨lo,ij,by omega⟩
    have y := (h.2.1 j k).mpr ⟨by omega,jk,hi⟩
    have z := (h.2.1 i k).mpr ⟨lo,by omega,hi⟩
    have t := h.tri lo ij jk hi
    have xx := List.idxOf_lt_length_iff.mpr x
    have yy := List.idxOf_lt_length_iff.mpr y
    have zz := List.idxOf_lt_length_iff.mpr z
    rw [List.length_append] at xx yy zz
    rw [idx_shift h.1 x, idx_shift h.1 y, idx_shift h.1 z]
    unfold Cw Around at t
    unfold Around
    split_ifs <;> omega

theorem Cyclic.start {n l r a} (h : Cyclic n (l ++ a::r)) : Cyclic n (a::(r ++ l)) := by
  simpa only [List.cons_append] using h.rot

theorem Cyclic.head_tri {n w a b c} (_ : Cyclic n (a::w)) (t : Cw (a::w) a b c) :
    (a::w).idxOf b < (a::w).idxOf c := by
  unfold Cw Around at t
  rw [List.idxOf_cons_self] at t
  omega


theorem precedes {w : Events} {a b} (nd : w.Nodup) (l r : Events)
    (eq : w = l ++ r) (x : a ∈ l) (y : b ∈ r) : w.idxOf a < w.idxOf b := by
  subst w
  exact before nd x y

theorem gap {w : Events} {a b c} (nd : w.Nodup) (l s r : Events)
    (eq : w = l ++ a::(s ++ c::r)) (ab : w.idxOf a < w.idxOf b) (bc : w.idxOf b < w.idxOf c) :
    b ∈ s := by
  subst w
  have x := idx_at nd
  have y : (l ++ a::(s ++ c::r)).idxOf c = l.length + 1 + s.length := by
    rw [show l ++ a::(s ++ c::r) = (l ++ [a] ++ s) ++ c::r by simp] at nd ⊢
    rw [idx_at nd]
    simp; omega
  rw [x] at ab
  rw [y] at bc
  by_contra no
  rw [show l ++ a::(s ++ c::r) = (l ++ [a] ++ s) ++ c::r by simp] at ab bc
  by_cases inside : b ∈ l ++ [a] ++ s
  · have h := (List.mem_append.mp inside).resolve_right no
    rw [List.idxOf_append_of_mem inside, List.idxOf_append_of_mem h] at ab
    have len := List.idxOf_lt_length_iff.mpr h
    simp only [List.length_append,List.length_singleton] at len
    omega
  · rw [List.idxOf_append_of_notMem inside] at bc
    simp only [List.length_append,List.length_singleton] at bc
    omega

theorem Cyclic.hub_order {m w i} (h : Cyclic (m+2) ((m+1,m+2)::w)) (hi : 1 ≤ i) (im : i ≤ m) :
    ((m+1,m+2)::w).idxOf (i,m+2) < ((m+1,m+2)::w).idxOf (i,m+1) :=
  h.head_tri (h.tri hi (by omega : i < m+1) (Nat.lt_succ_self _) le_rfl).cycle

theorem Cyclic.no_repeat {n l s r a b} (h : Cyclic n (l ++ a::(s ++ b::r))) : a ≠ b :=
  (List.nodup_cons.mp (List.nodup_append.mp h.1).2.1).1 ∘
    fun eq => List.mem_append_right s (eq ▸ List.mem_cons_self ..)

theorem Cyclic.two_ne {m l i j s r}
    (h : Cyclic (m+2) ([(m+1,m+2)] ++ l ++ [(i,m+1)] ++ s ++ [(j,m+2)] ++ r))
    (hi : 1 ≤ i) (im : i ≤ m) : i ≠ j := by
  intro eq
  subst j
  have b := h.hub_order hi im
  have lt := precedes h.1 ([(m+1,m+2)] ++ l ++ [(i,m+1)] ++ s) ([(i,m+2)] ++ r)
    (by simp) (a := (i,m+1)) (b := (i,m+2)) (by simp) (by simp)
  exact (lt_asymm lt b)

end Spokes
