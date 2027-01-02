import Advice

/-! Localize the exchange bound to a rare success event before truncating.
This converts the hidden-cut tail into a tail on observable successes. -/
namespace BlackBox
open Separation Separation.Batch Finset
open scoped Classical
noncomputable section

variable {m n q : ℕ} (R : Test m n q)

def count (y : Family m n) : ℚ := ∑ i, ind (R.good i y)

def restrictTo (E : Family m n → Prop) : Test m n q where
  good i y := E y ∧ R.good i y
  label := R.label
  mark := R.mark
  cost := R.cost
  force z y h i hi := R.force z y h i hi.2

theorem observable (hn : 0 < n) (L : ℕ) :
    mass (fun x => 2*((L:ℚ)+1) ≤ count R (full x)) ≤
      (m:ℚ) * ((Fintype.card (Space m n) : ℚ) * ((q:ℚ)/n)^L) := by
  let E := fun y => 2*((L:ℚ)+1) ≤ count R y
  let T := restrictTo R E
  let A := fun x => E (full x)
  let F := fun x => L ≤ (misses T x).card
  have low : 2*((L:ℚ)+1) * mass A ≤ ∑ x, ∑ i, ind (T.good i (full x)) := by
    unfold mass
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    by_cases e : E (full x)
    · simpa [T,restrictTo,A,e,ind,count] using (show 2*((L:ℚ)+1) ≤ count R (full x) from e)
    · simp [T,restrictTo,A,e,ind]
  have high : (∑ x, ((misses T x).card:ℚ)) ≤ (L:ℚ)*mass A + (m:ℚ)*mass F := by
    unfold mass
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    by_cases h : F x
    · have hh : ((misses T x).card:ℚ) ≤ m := by
        exact_mod_cast (show (misses T x).card ≤ m by simpa using card_le_univ (misses T x))
      rw [show ind (F x) = 1 by simp [ind,h],mul_one]
      exact hh.trans (le_add_of_nonneg_left (mul_nonneg (by positivity) (ind_nn _)))
    by_cases a : A x
    · have hh : (misses T x).card ≤ L := le_of_not_ge h
      simpa [ind,h,a] using (show ((misses T x).card:ℚ) ≤ L by exact_mod_cast hh)
    · have e : ¬ E (full x) := a
      simp [misses,failed,T,restrictTo,e,ind,h,a]
  have bound : mass A ≤ (m:ℚ)*mass F := by
    have hh := low.trans ((total_misses T hn).trans (mul_le_mul_of_nonneg_left high (by norm_num)))
    linarith
  refine bound.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have ht := tail T hn L ∅ (fun _ => True) (by intro; intros; rfl)
  simpa [F,mass,ind] using ht

theorem menu {D : Type} [Fintype D] (T : D → Test m n q) (hn : 0 < n) (L : ℕ) :
    mass (fun x => ∃ d, 2*((L:ℚ)+1) ≤ count (T d) (full x)) ≤
      (Fintype.card D:ℚ) * ((m:ℚ) * ((Fintype.card (Space m n):ℚ) * ((q:ℚ)/n)^L)) := by
  let E := fun x d => 2*((L:ℚ)+1) ≤ count (T d) (full x)
  refine (mass_mono (p:=fun x => ∃ d, E x d) (r:=fun x => ∃ d ∈ univ, E x d)
    (by simp)).trans ((mass_ex_le univ E).trans ?_)
  simpa using sum_le_sum (s:=univ) fun d _ => observable (T d) hn L

#print axioms observable
#print axioms menu
end
end BlackBox
