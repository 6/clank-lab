import Std

/-! The word lemmas behind the switch, the selection of one test and the copying of the data. -/

namespace Switch
open List
abbrev W := List (Fin 2)
def four (u : W) := u ++ u ++ u ++ u

theorem short {w : W} (h : w.length ≤ 2) :
    w = [] ∨ w = [0] ∨ w = [1] ∨ w = [0,0] ∨ w = [0,1] ∨ w = [1,0] ∨ w = [1,1] := by
  match w with
  | [] => simp
  | [a] =>
    have : a = 0 ∨ a = 1 := by omega
    rcases this with rfl|rfl <;> simp
  | [a,b] =>
    have ha : a = 0 ∨ a = 1 := by omega
    have hb : b = 0 ∨ b = 1 := by omega
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp
  | a::b::c::t => simp at h

def left : W := [0,0,1] ++ four [1,0] ++ [1]
def right : W := [0] ++ four [1,0] ++ [0,1,1]

theorem trigger {a b x : W}
    (l : [0] ++ a ++ four x ++ [1] <:+: left)
    (r : [0] ++ four x ++ b ++ [1] <:+: right)
    (ab : a ++ b <:+: ([0,1] : W)) : x = [] := by
  have hx := l.length_le
  simp [left, four] at hx
  have hab := ab.length_le
  simp at hab
  have h1 : four x <:+: left := (infix_append _ _ _).trans l
  have h2 : [0] ++ four x <:+: right := by
    apply IsInfix.trans _ r
    exact ((prefix_append _ b).trans (prefix_append _ [1])).isInfix
  rcases short (w := x) (by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rfl
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)
  · exact absurd h2 (by decide)
  · have aa : a = [1] ∨ a = [0,1] := by
      rcases short (w := a) (by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        revert l <;> decide
    have bb : b = [0] ∨ b = [0,1] := by
      rcases short (w := b) (by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        revert r <;> decide
    rcases aa with rfl|rfl <;> rcases bb with rfl|rfl <;> exact absurd ab (by decide)
  · exact absurd h1 (by decide)

theorem bits {h j r t : W} (p : h ++ r ++ r ++ [0] <+: ([1,0,0] : W))
    (s : [1] ++ t ++ t ++ j <:+ ([1,1,0] : W))
    (f : h ++ j <:+: ([1,0] : W)) : h = [1] ∧ j = [0] := by
  have hp := p.length_le
  have hs := s.length_le
  have hf := f.length_le
  simp at hp hs hf
  have nh : h ≠ [] := by
    rintro rfl
    rcases short (w := r) (by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact absurd p (by decide)
  have nj : j ≠ [] := by
    rintro rfl
    rcases short (w := t) (by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact absurd s (by decide)
  have n := mt length_eq_zero_iff.mp nh
  have m := mt length_eq_zero_iff.mp nj
  have he : h ++ j = ([1] : W) ++ [0] := by
    obtain ⟨u,v,eq⟩ := f
    have hv := congrArg List.length eq
    simp at hv
    have hu : u = [] := length_eq_zero_iff.mp (by omega)
    have hw : v = [] := length_eq_zero_iff.mp (by omega)
    simpa [hu, hw] using eq
  exact ⟨append_inj_left he (by simp; omega), append_inj_right he (by simp; omega)⟩

theorem fork {w d : W} (a : w <+: d ++ [0]) (b : w <+: d ++ [1]) :
    w <+: d := by
  rcases prefix_or_prefix_of_prefix a (prefix_append d [0]) with h|⟨u,rfl⟩
  · exact h
  rw [prefix_append_right_inj] at a b
  match u with
  | [] => simp
  | i :: is =>
    obtain ⟨v,h⟩ := a
    obtain ⟨v',h'⟩ := b
    simp at h h'
    omega

theorem forkR {w d : W} (a : w <:+ [0] ++ d) (b : w <:+ [1] ++ d) :
    w <:+ d := by
  have h : w.reverse <+: d.reverse :=
    fork (by simpa using a.reverse) (by simpa using b.reverse)
  simpa using h.reverse

theorem within {w d u : W} (a : w <+: d ++ u) (h : w.length ≤ d.length) :
    w <+: d := by
  rcases prefix_or_prefix_of_prefix a (prefix_append d u) with g|g
  · exact g
  rw [g.eq_of_length_le h]; exact List.prefix_rfl

theorem withinR {w d u : W} (a : w <:+ u ++ d) (h : w.length ≤ d.length) :
    w <:+ d := by
  have ha := a.reverse
  rw [reverse_append] at ha
  have hh := within ha (by simpa)
  simpa using hh.reverse

def clean (d : W) :=
  (∃ r, d = 0::r) ∧ (∃ p, d = p ++ [1,1]) ∧
  ∀ v, v <+: d → v <:+ d → v = [] ∨ v = d

theorem guard_ne {d : W} (hc : clean d) :
    ¬ ([1] ++ four d ++ [0] <:+: [1,1,0] ++ four d ++ [0]) := by
  rintro ⟨s,t,e⟩
  have h := congrArg List.length e
  simp at h
  obtain ⟨p,rfl⟩ := hc.2.1
  have hf : ∃ v : W, four (p ++ [1,1]) = v ++ [1,1] := by
    unfold four
    simp only [← append_assoc]
    exact ⟨_,rfl⟩
  obtain ⟨v,hv⟩ := hf
  rw [hv] at e
  rcases short (w:=t) (by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    have er := congrArg List.reverse e <;> simp at er

theorem data_guard {d v : W} (hc : clean d)
    (p : v <+: d ++ [1,0]) (q : v <:+ [1,0] ++ d)
    (g : [1] ++ four v ++ [0] <:+: [1,1,0] ++ four d ++ [0]) :
    v = [] := by
  have h := g.length_le
  simp [four] at h
  rcases hc.2.2 v (within p (by omega)) (withinR q (by omega)) with hh|rfl
  · exact hh
  · exact absurd g (guard_ne hc)

theorem copied {d s u : W} (hc : clean d)
    (p : s <+: d ++ [1,0]) (q : s <:+ [1,0] ++ d)
    (f : s ++ u ++ [1] <+: d ++ [1,0,1])
    (b : u ++ [1] <+: ([1,0,1] : W)) : s = d := by
  have h := p.length_le
  simp at h
  obtain h0|h1|h2 : s.length ≤ d.length ∨ s.length = d.length + 1 ∨
      s.length = d.length + 2 := by omega
  · rcases hc.2.2 s (within p h0) (withinR q h0) with rfl|e
    · obtain ⟨t,rfl⟩ := hc.1
      have l := b.length_le
      simp at l
      rcases short (w:=u) (by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [IsPrefix] at b f
    · exact e
  · have e : s = d ++ [1] := by
      apply IsPrefix.eq_of_length (within (u:=[0]) (by simpa using p) (by simp [h1]))
      simp [h1]
    have e' : s = [0] ++ d := by
      apply IsSuffix.eq_of_length (withinR (u:=[1]) (by simpa using q) (by simp [h1]))
      simp [h1]
    have bad := congrArg (List.count (1 : Fin 2)) (e.symm.trans e')
    simp at bad
  · have e := (p.eq_of_length (by simp [h2])).symm.trans (q.eq_of_length (by simp [h2]))
    obtain ⟨t,rfl⟩ := hc.1
    simp at e

theorem group {d v s u a w y : W} (hc : clean d)
    (g : [1] ++ four v ++ [0] <:+: [1,1,0] ++ four d ++ [0])
    (f : v ++ s ++ u ++ [1] <+: d ++ [1,0,1])
    (b0 : v ++ s ++ a ++ [0] <+: d ++ [1,0,0])
    (s1 : [1] ++ w ++ s ++ v <:+ [1,1,0] ++ d)
    (s0 : [0] ++ y ++ s ++ v <:+ [0,1,0] ++ d)
    (b : u ++ [1] <+: ([1,0,1] : W)) : v = [] ∧ s = d := by
  have p : v ++ s <+: d ++ [1,0] := by
    apply fork
    · rw [append_assoc]
      exact ((prefix_append _ a).trans (prefix_append _ [0])).trans b0
    · rw [append_assoc]
      exact ((prefix_append _ u).trans (prefix_append _ [1])).trans f
  have q : s ++ v <:+ [1,0] ++ d := by
    apply forkR
    · apply IsSuffix.trans (suffix_append ([0] ++ y) _)
      simpa using s0
    · apply IsSuffix.trans (suffix_append ([1] ++ w) _)
      simpa using s1
  have e := data_guard hc ((prefix_append v s).trans p) ((suffix_append s v).trans q) g
  subst v
  simp only [nil_append, append_nil] at f p q
  exact ⟨rfl, copied hc p q f b⟩

theorem commute (u : W) (h : u ++ [1] = [1] ++ u) :
    ∀ c ∈ u, c = (1 : Fin 2) := by
  induction u with
  | nil => simp
  | cons a u ih =>
    simp at h
    obtain ⟨rfl,eq⟩ := h
    intro c hc
    rcases mem_cons.mp hc with e|e
    · exact e
    · exact ih eq c e

end Switch
