import RoundBase
open Lean.Grind Std TriangleRectangle TriangleLadder
namespace TriangleRound.Law
set_option linter.unusedSectionVars false
variable {Ω X R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R]
variable {L : Law Ω X R} {A B C D : X} {i j k : Color}

theorem miss (a : ¬ L.Full A) : ∃ i, L.p A i = 0 := by
  apply Classical.byContradiction
  intro h
  apply a
  intro i
  have := L.nonneg A i
  grind

theorem existsThird (h : i ≠ j) : ∃ k, Three i j k := by
  revert i j
  unfold Three
  decide +kernel

theorem Full.lt (a : L.Full A) (i : Color) : L.p A i < 1 := by
  have := L.total A std
  have := a 0
  have := a 1
  have := a 2
  have := std.cases i
  grind


theorem Rect.misses (r : L.Rect A B C D) (a : L.Full A) (b : L.Full B)
    (c : ¬ L.Full C) (d : ¬ L.Full D) :
    ∃ i j k, Three i j k ∧ L.p C i = 0 ∧ L.p D j = 0 := by
  obtain ⟨i,ci⟩ := miss c
  obtain ⟨j,dj⟩ := miss d
  have h : i ≠ j := by
    intro e
    subst j
    have hsum := r.sum a i
    have := b.lt i
    grind
  obtain ⟨k,t⟩ := existsThird h
  exact ⟨i,j,k,t,ci,dj⟩

/- Pointwise identities for any ordering of the colours. -/
set_option maxHeartbeats 1600000 in
theorem identities : ∀ i j k, Three i j k → ∀ a b c d : Color,
    occurs a b c d = 1 → occurs b a c d = 1 → c ≠ i → d ≠ j →
    pair a c k j + pair a b k i = hit a k ∧
    pair c d k k + pair a b i k + pair a b j k = pair a c i k + pair a d j k ∧
    (a ≠ b → a = j ∨ b = j → c = j) := by
  unfold Three
  decide +kernel

theorem Rect.support (r : L.Rect A B C D) (a : L.Full A) (b : L.Full B)
    (ci : L.p C i = 0) (dj : L.p D j = 0) :
    L.AE (fun w => L.Repeats A B C D w ∧ L.Repeats B A C D w ∧
      L.lab C w ≠ i ∧ L.lab D w ≠ j) :=
  (r.repeatAE a).and ((r.swap.repeatAE b).and ((missing ci).and (missing dj)))


/-- In the order of the two omissions
and then the remaining colour. -/
theorem Rect.twoFull (r : L.Rect A B C D) (a : L.Full A) (b : L.Full B)
    (t : Three i j k) (ci : L.p C i = 0) (dj : L.p D j = 0) :
    (5 * L.p A i = 2 ∧ 5 * L.p A j = 2 ∧ 5 * L.p A k = 1) ∧
    (5 * L.p C j = 3 ∧ 5 * L.p C k = 2 ∧ 5 * L.p D i = 3 ∧ 5 * L.p D k = 2) := by
  have e := r.support a b ci dj
  have f := e.eq 2 (fun w => pair (L.lab A w) (L.lab C w) k j +
    pair (L.lab A w) (L.lab B w) k i) (fun w => hit (L.lab A w) k)
    (by round_count) (by round_count)
    (by intro w; unfold pair; grind) (by intro w; unfold hit; grind) (by
      intro w h
      exact (identities i j k t _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2).1)
  have g := e.eq 3 (fun w => pair (L.lab C w) (L.lab D w) k k +
    pair (L.lab A w) (L.lab B w) i k + pair (L.lab A w) (L.lab B w) j k)
    (fun w => pair (L.lab A w) (L.lab C w) i k + pair (L.lab A w) (L.lab D w) j k)
    (by round_count) (by round_count)
    (by intro w; unfold pair; grind) (by intro w; unfold pair; grind) (by
      intro w h
      exact (identities i j k t _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2).2.1)
  simp (disch := round_count) only [L.add,L.independent r.ac,L.independent r.ab,r.same a b] at f
  change _ = L.p A k at f
  simp (disch := round_count) only [L.add,L.independent r.cd,L.independent r.ab,
      L.independent r.ac,L.independent r.ad,r.same a b] at g
  have si := r.sum a i
  have sj := r.sum a j
  rw [r.same a b] at si sj
  have := L.total C t
  have := L.total D t
  have cj : L.p C j = 1 - L.p A j := by grind
  have ck : L.p C k = L.p A j := by grind
  have dk : L.p D k = L.p A i := by grind
  rw [ck,dk] at g
  rw [cj] at f
  have u := TriangleRectangle.twoFull _ _ _ (a i) (a k) (L.total A t) (by grind) g
  grind

/-- A specified high colour can be tracked in either rectangle. -/
theorem Rect.track (r : L.Rect A B C D) (a : L.Full A) (b : L.Full B)
    (t : Three i j k) (ci : L.p C i = 0) (dj : L.p D j = 0) :
    L.AE (fun w => L.lab A w ≠ L.lab B w →
      L.lab A w = j ∨ L.lab B w = j → L.lab C w = j) := by
  apply (r.support a b ci dj).imp
  intro w h
  exact (identities i j k t _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2).2.2

theorem Rect.nonuniform (r : L.Rect A B C D) (a : L.Full A) (b : L.Full B)
    (u : ¬ L.Uniform A) : ¬ L.Full C ∧ ¬ L.Full D :=
  ⟨fun c => u (r.threeFull a b c),fun d => u (r.last.threeFull a b d)⟩

theorem Rect.chooseHigh (r : L.Rect A B C D) (a : L.Full A) (b : L.Full B)
    (u : ¬ L.Uniform A) {x : Color} (hx : 5 * L.p A x = 2) :
    ∃ Z, (Z = C ∨ Z = D) ∧ 5 * L.p Z x = 3 ∧
      L.AE (fun w => L.lab A w ≠ L.lab B w →
        L.lab A w = x ∨ L.lab B w = x → L.lab Z w = x) := by
  obtain ⟨c,d⟩ := r.nonuniform a b u
  obtain ⟨i,j,k,t,ci,dj⟩ := r.misses a b c d
  have z := r.twoFull a b t ci dj
  rcases t.cases x with h|h|h
  · subst x
    have s : Three j i k := by unfold Three at *; grind
    exact ⟨D,.inr rfl,z.2.2.2.1,r.last.track a b s dj ci⟩
  · subst x
    exact ⟨C,.inl rfl,z.2.1,r.track a b t ci dj⟩
  · grind

theorem incompatible {Y Z : X} (ab : A ≠ B) (yz : Y ≠ Z)
    (ha : 5 * L.p A i = 2) (hb : 5 * L.p B i = 2)
    (hy : 5 * L.p Y i = 3) (hz : 5 * L.p Z i = 3)
    (ey : L.AE (fun w => L.lab A w ≠ L.lab B w →
        L.lab A w = i ∨ L.lab B w = i → L.lab Y w = i))
    (ez : L.AE (fun w => L.lab A w ≠ L.lab B w →
        L.lab A w = i ∨ L.lab B w = i → L.lab Z w = i)) : False := by
  have h := (ey.and ez).le 2 (fun w => hit (L.lab A w) i + hit (L.lab B w) i)
    (fun w => pair (L.lab A w) (L.lab B w) i i + pair (L.lab A w) (L.lab B w) i i +
      pair (L.lab Y w) (L.lab Z w) i i)
    (by round_count) (by round_count)
    (by intro w; unfold hit; grind) (by intro w hw; unfold hit pair; grind)
  simp (disch := round_count) only [L.add,L.independent ab,L.independent yz] at h
  change L.p A i + L.p B i ≤ _ at h
  have h1 : (5 * L.p A i) * (5 * L.p B i) = 2 * 2 := by rw [ha,hb]
  have h2 : (5 * L.p Y i) * (5 * L.p Z i) = 3 * 3 := by rw [hy,hz]
  grind


theorem Rect.edgeUniform {Y Z : X} (r : L.Rect A B C D) (s : L.Rect A B Y Z)
    (disj : C ≠ Y ∧ C ≠ Z ∧ D ≠ Y ∧ D ≠ Z) (a : L.Full A) (b : L.Full B) :
    L.Uniform A := by
  apply Classical.byContradiction
  intro u
  obtain ⟨c,d⟩ := r.nonuniform a b u
  obtain ⟨i,j,k,t,ci,dj⟩ := r.misses a b c d
  have hi := (r.twoFull a b t ci dj).1.1
  obtain ⟨P,hP,hp,ep⟩ := r.chooseHigh a b u hi
  obtain ⟨Q,hQ,hq,eq⟩ := s.chooseHigh a b u hi
  exact incompatible r.ab (show P ≠ Q by grind) hi (by rw [r.same a b]; exact hi) hp hq ep eq


theorem Rect.propagate (r : L.Rect A B C D) (a : L.Full A) (b : L.Full B)
    (u : L.Uniform A) : L.Uniform C ∧ L.Uniform D := by
  have e : L.Full C ∨ L.Full D := by
    apply Classical.byContradiction
    intro g
    obtain ⟨i,j,k,t,ci,dj⟩ := r.misses a b (by grind) (by grind)
    have := (r.twoFull a b t ci dj).1.1
    have := u i
    grind
  have eq := r.same a b
  have h : ∀ i, 3 * L.p C i = 1 ∧ 3 * L.p D i = 1 := by
    intro i
    have := u i
    have hsum := r.sum a i
    rcases e with c|d
    · rw [eq,r.mid.same a c] at hsum
      rw [r.mid.same a c]
      grind
    · rw [eq,r.last.mid.same a d] at hsum
      rw [r.last.mid.same a d]
      grind
  exact ⟨fun i => (h i).1,fun i => (h i).2⟩

#print axioms Rect.twoFull
#print axioms Rect.edgeUniform
#print axioms Rect.propagate
end TriangleRound.Law
