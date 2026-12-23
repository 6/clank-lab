import EPattern.Core

/-! Both orders of the selecting letters force a single test. -/

namespace Switch

open List
abbrev Choices := List (W × W)
def H (l : Choices) := l.flatMap Prod.fst
def J (l : Choices) := l.flatMap Prod.snd
def seq (l : Choices) := l.flatMap (fun (a,b) => a ++ b)
def empty (l : Choices) := ∀ p ∈ l, p = ([], [])

theorem erased {l : Choices} (h : H l = []) (j : J l = []) : empty l := by
  induction l with
  | nil => simp [empty]
  | cons p l ih =>
    simp only [H,J,flatMap_cons,append_eq_nil_iff] at h j
    have hp : p = ([], []) := Prod.ext h.1 j.1
    simpa [empty, hp] using ih h.2 j.2

theorem ordered (l : Choices) (a : H l = []) : seq l = J l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [H,flatMap_cons,append_eq_nil_iff] at a
    simp only [seq, flatMap_cons, a.1, nil_append]
    exact congrArg (p.2 ++ ·) (ih a.2)

theorem orderedR (l : Choices) (a : J l = []) : seq l = H l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [J,flatMap_cons,append_eq_nil_iff] at a
    simp only [seq, flatMap_cons, a.1, append_nil]
    exact congrArg (p.1 ++ ·) (ih a.2)

theorem revJ (l : Choices) (a : J l = [0]) : J l.reverse = [0] := by
  induction l with
  | nil => simp [J] at a
  | cons p l ih =>
    change p.2 ++ J l = [0] at a
    rw [reverse_cons, J, flatMap_append]
    change J l.reverse ++ (p.2 ++ []) = _
    cases he : p.2 with
    | nil =>
      rw [he,nil_append] at a
      simp [ih a]
    | cons c u =>
      rw [he] at a
      simp only [cons_append,cons.injEq,append_eq_nil_iff] at a
      have eq : J l.reverse = [] := by simpa [J] using a.2.2
      rw [eq,a.1,a.2.1]
      rfl

theorem same_test {l : Choices}
    (h : H l = [1]) (j : J l = [0])
    (s : seq l <:+: ([1,0] : W))
    (t : seq l.reverse <:+: ([1,0] : W)) :
    ∃ a b, l = a ++ ([1],[0]) :: b ∧ empty a ∧ empty b := by
  induction l with
  | nil => simp [H] at h
  | cons p l ih =>
    have hp : p.1 ++ H l = [1] := h
    have jp : p.2 ++ J l = [0] := j
    have split {a b : W} {c} (e : a ++ b = [c]) :
        (a = [] ∧ b = [c]) ∨ (a = [c] ∧ b = []) := by
      cases a <;> simp_all only [nil_append, cons_append, cons.injEq, append_eq_nil_iff]
      all_goals simp_all
    rcases split hp with ⟨ha,hb⟩|⟨ha,hb⟩ <;>
      rcases split jp with ⟨ja,jb⟩|⟨ja,jb⟩
    · simp [seq,ha,ja] at s t
      obtain ⟨a,b,e,i,k⟩ := ih hb jb s t
      exact ⟨p :: a, b, by simp [e], by simpa [empty,show p = ([],[]) from Prod.ext ha ja] using i, k⟩
    · have he : seq l = [1] := by
        exact (orderedR l jb).trans hb
      change p.1 ++ p.2 ++ seq l <:+: _ at s
      rw [ha,ja,he] at s
      exact absurd s (by decide)
    · have he : seq l.reverse = [0] := by
        have hr : H l.reverse = [] := by simpa [H] using hb
        rw [ordered _ hr]
        exact revJ l jb
      rw [reverse_cons, seq, flatMap_append] at t
      change seq l.reverse ++ (p.1 ++ p.2 ++ []) <:+: _ at t
      rw [he, ha, ja] at t
      exact absurd t (by decide)
    · exact ⟨[],l, by simp [show p = ([1],[0]) from Prod.ext ha ja],by simp [empty],erased hb jb⟩

end Switch
