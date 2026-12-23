import EPattern.Core

/-! Matching the switch and copying rows for an arbitrary value of the switch variable. -/

namespace Switch
open List

theorem runs (c k : Fin 2) (h : c ≠ k) (w : W) (n : Nat) :
    c :: replicate n k <:+: c :: (w ++ replicate n k) := by
  obtain ⟨u,rfl⟩ : ∃ u : W, w = u.reverse := ⟨w.reverse, by simp⟩
  induction u generalizing n with
  | nil => simp
  | cons a w ih =>
    rw [reverse_cons]
    by_cases ha : a = c
    · subst a
      simpa using (suffix_append (c :: w.reverse) (c :: replicate n k)).isInfix
    · have hk : a = k := by omega
      subst a
      have step := ih (n+1)
      rw [replicate_succ] at step
      have front : c :: replicate n k <+: c :: k :: replicate n k := by
        rw [← replicate_succ, replicate_succ']
        exact prefix_append _ _
      simpa using front.isInfix.trans step

theorem turn (c k : Fin 2) (h : c ≠ k) (w : W) :
    [c,k] <:+: c :: (w ++ [k]) := runs c k h w 1

def fits (x z a b t r s : W) :=
  ([0] ++ r ++ four t ++ [1] <:+: [0] ++ a ++ z ++ four x ++ [1]) ∧
  ([0] ++ four t ++ s ++ [1] <:+: [0] ++ four x ++ z ++ b ++ [1]) ∧
  (r ++ s <:+: a ++ z ++ b)

theorem constant {x : W} {c k : Fin 2} (h : c ≠ k) (absent : c ∉ x) :
    four x = replicate (four x).length k := by
  apply eq_replicate_iff.mpr
  refine ⟨rfl,fun a ha => ?_⟩
  have hn : a ≠ c := by
    rintro rfl
    simp [four, absent] at ha
  omega

/-- `x` may be erased in the switch, whatever its value. -/
theorem mixed_forward {x : W} (z a b : W) : fits x z a b [] [] [] := by
  refine ⟨?_, ?_, by simp⟩
  · simpa [four] using turn 0 1 (by decide) (a ++ z ++ four x)
  · simpa [four] using turn 0 1 (by decide) (four x ++ z ++ b)

theorem trigger_forward (x z a b : W) :
    fits x z a b x [] (z ++ b) ∨ fits x z a b x (a ++ z) [] ∨
    (0 ∈ x ∧ 1 ∈ x ∧ fits x z a b [] [] []) := by
  by_cases h : 0 ∈ x
  · by_cases e : 1 ∈ x
    · right; right
      refine ⟨h,e,?_,?_,by simp⟩
      · simpa [four] using turn 0 1 (by decide) (a ++ z ++ four x)
      · simpa [four] using turn 0 1 (by decide) (four x ++ z ++ b)
    · right; left
      refine ⟨by simp,?_,by simpa using (prefix_append (a ++ z) b).isInfix⟩
      have p := (runs 1 0 (by decide) (z ++ b).reverse ((four x).length + 1)).reverse
      simp only [reverse_cons, reverse_append, reverse_replicate, reverse_reverse] at p
      rw [replicate_succ, ← constant (by decide : (1 : Fin 2) ≠ 0) e] at p
      simpa using p
  · left
    refine ⟨?_,by simp,by simpa using (suffix_append a (z ++ b)).isInfix⟩
    have p := runs 0 1 (by decide) (a ++ z) ((four x).length + 1)
    rw [replicate_succ', ← constant (by decide : (0 : Fin 2) ≠ 1) h] at p
    simpa using p

theorem group_forward (x d a b c e f : W) (p : 0 ∈ x) (q : 1 ∈ x) :
    ∃ u v w y : W,
      (d ++ u ++ [1] <+: d ++ x ++ a) ∧
      (d ++ v ++ [0] <+: d ++ x ++ b) ∧
      ([1] ++ w ++ d <:+ c ++ x ++ d) ∧
      ([0] ++ y ++ d <:+ e ++ x ++ d) ∧
      (u ++ [1] <+: x ++ f) := by
  obtain ⟨u,w,eq⟩ := append_of_mem q
  obtain ⟨v,y,ez⟩ := append_of_mem p
  refine ⟨u,v,w,y,?_,?_,?_,?_,?_⟩
  · exact ⟨w ++ a,by simp [eq]⟩
  · exact ⟨y ++ b,by simp [ez]⟩
  · exact ⟨c ++ u,by simp [eq]⟩
  · exact ⟨e ++ v,by simp [ez]⟩
  · exact ⟨w ++ f,by simp [eq]⟩

end Switch
