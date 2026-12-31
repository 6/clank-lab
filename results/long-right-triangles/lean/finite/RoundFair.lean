import RoundTwo
open Lean.Grind Std TriangleRectangle TriangleLadder
namespace TriangleRound.Law
set_option linter.unusedSectionVars false
variable {Ω X R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R]
variable {L : Law Ω X R} {A B C D : X} {i j k : Color}


theorem otherHalf (b : ¬ L.Full B) (bi : 2 * L.p B i = 1) :
    ∃ j, i ≠ j ∧ 2 * L.p B j = 1 := by
  obtain ⟨k,bk⟩ := miss b
  have ik : i ≠ k := by intro h; subst k; grind
  obtain ⟨j,t⟩ := existsThird ik
  have := L.total B t
  exact ⟨j,t.2.1,by grind⟩

def Small (A : X) := ∀ i, 2 * L.p A i < 1

theorem Small.full (a : L.Small A) : L.Full A := by
  intro i
  have := a 0
  have := a 1
  have := a 2
  have := L.total A std
  have := std.cases i
  grind

theorem Rect.zeroAt (r : L.Rect A B C D) (a : L.Full A)
    (bi : 2 * L.p B i = 1) (ci : 2 * L.p C i = 1) : L.p D i = 0 := by
  have := r.sum a i
  grind


theorem Rect.samePalette (r : L.Rect A B C D) (a : L.Small A) (ij : i ≠ j)
    (bi : 2 * L.p B i = 1) (ci : 2 * L.p C i = 1)
    (bj : 2 * L.p B j = 1) (cj : 2 * L.p C j = 1) : False := by
  obtain ⟨k,t⟩ := existsThird ij
  have e := (r.repeatAE a.full).and ((missing (r.zeroAt a.full bi ci)).and
    (missing (r.zeroAt a.full bj cj)))
  have h := e.le 2 (fun w => pair (L.lab B w) (L.lab C w) i i +
    pair (L.lab B w) (L.lab C w) j j) (fun w => hit (L.lab A w) k)
    (by round_count) (by round_count)
    (by intro w; unfold pair; grind) (by
      intro w he
      have := t.cases (L.lab D w)
      unfold Repeats occurs at he
      unfold pair hit
      grind)
  simp (disch := round_count) only [L.add,L.independent r.bc] at h
  change _ ≤ L.p A k at h
  have hi : (2 * L.p B i) * (2 * L.p C i) = 1 * 1 := by rw [bi,ci]
  have hj : (2 * L.p B j) * (2 * L.p C j) = 1 * 1 := by rw [bj,cj]
  have := a k
  grind

/- Use bits [B=i], [C=k],
[D=k]. The indicator of all equal bits is 1 - (x+y+z) + xy+yz+xz.
When it is one, A must be i. -/
set_option maxHeartbeats 1600000 in
theorem forced : ∀ i j k, Three i j k → ∀ a b c d : Color,
    occurs a b c d = 1 → b ≠ k → c ≠ j → d ≠ i →
    1 + pair b c i k + pair c d k k + pair b d i k ≤
      hit b i + hit c k + hit d k + hit a i := by
  unfold Three
  decide +kernel

theorem halfProduct {u v : R} (hu : 2*u = 1) (hv : 2*v = 1) : 4*(u*v) = 1 := by
  have : (2*u)*(2*v) = 1*1 := by rw [hu,hv]
  grind


theorem Rect.quarter (r : L.Rect A B C D) (a : L.Full A) (t : Three i j k)
    (bi : 2 * L.p B i = 1) (ck : 2 * L.p C k = 1) (dk : 2 * L.p D k = 1)
    (bk : L.p B k = 0) (cj : L.p C j = 0) (di : L.p D i = 0) :
    1 ≤ 4 * L.p A i := by
  have e := (r.repeatAE a).and ((missing bk).and ((missing cj).and (missing di)))
  have h := e.le 4
    (fun w => 1 + pair (L.lab B w) (L.lab C w) i k + pair (L.lab C w) (L.lab D w) k k +
      pair (L.lab B w) (L.lab D w) i k)
    (fun w => hit (L.lab B w) i + hit (L.lab C w) k + hit (L.lab D w) k + hit (L.lab A w) i)
    (by round_count) (by round_count)
    (by intro w; unfold pair; grind)
    (fun w hw => forced i j k t _ _ _ _ hw.1 hw.2.1 hw.2.2.1 hw.2.2.2)
  simp (disch := round_count) only [L.add,L.independent r.bc,L.independent r.bd,L.independent r.cd,L.unit] at h
  change _ ≤ L.p B i + L.p C k + L.p D k + L.p A i at h
  have := halfProduct bi ck
  have := halfProduct ck dk
  have := halfProduct bi dk
  grind


theorem Rect.allQuarters (r : L.Rect A B C D) (a : L.Full A) (t : Three i j k)
    (bi : 2 * L.p B i = 1) (ci : 2 * L.p C i = 1)
    (bj : 2 * L.p B j = 1) (ck : 2 * L.p C k = 1) :
    ∀ x, 1 ≤ 4 * L.p A x := by
  have di := r.zeroAt a bi ci
  have bk : L.p B k = 0 := by have := L.total B t; grind
  have cj : L.p C j = 0 := by have := L.total C t; grind
  have dk : 2 * L.p D k = 1 := by have := r.sum a k; grind
  have dj : 2 * L.p D j = 1 := by have := r.sum a j; grind
  intro x
  rcases t.cases x with h|h|h
  · subst x; exact r.quarter a t bi ck dk bk cj di
  · subst x
    have s : Three j i k := by unfold Three at *; grind
    exact r.last.quarter a s bj dk ck bk di cj
  · subst x
    have s : Three k i j := by unfold Three at *; grind
    exact r.mid.last.quarter a s ck dj bj cj di bk

#print axioms Rect.samePalette
#print axioms Rect.allQuarters
end TriangleRound.Law
