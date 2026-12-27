import Filler
import Encoding

/-!
# From sticks with edge rules to a polyomino and a filler

`Grd.stick_iff`: the `2 x 2m` stick tiles under the rules E0, E1, E2 and the marks (`Rules`, `Marks`) exactly when the polyomino
`(Grd.ofStick m ok sh).big.P` and the filler tile the plane.  The rules are first written as a relation `Grd.Good` between touching
unit edges; each forbidden contact then gets its own spots, where both edges have a bump.  Core Lean only.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Prof

namespace Grd

/-! ### The edge rules as a relation between touching unit edges -/

/-- Unit edge `p` of the back against unit edge `p'` of a front (positions clockwise), hands `e` (`true`: opposite). -/
def LL (m : Int) (sh : Int → Prop) (p p' : Int) (e : Bool) : Prop :=
  (e = true ∧ p = p') ∨ (e = false ∧ (p + p' + 1 = 2*m ∨ ((p + p') % 2 = 0 ∧ sh (p + p' + 1 - 2*m))))

/-- Unit edge `p` of an end (`e2` or e1) against unit edge `p'` of a long side (`back` or front).  The end starts at the
square `q` counted from e1; it may stand half off the side. -/
def EL (m : Int) (ok : Bool → Bool → Bool → Int → Prop) (e2 : Bool) (p : Int) (back : Bool) (p' : Int) (e : Bool) : Prop :=
  ∀ q, q = (if back then p' - (if e then p else 1 - p) else 2*m - 2 - (p' - (if e then p else 1 - p))) →
    0 ≤ q → q ≤ 2*m - 2 →
    (q % 2 = 0 → back = true ∧ e2 = !e) ∧ (q % 2 = 1 → ok back e2 (!e) ((q - 1)/2))

/-- The unit edge `p'` of the side `s'` may lie on the unit edge `p` of the side `s`. -/
def Good (m : Int) (ok : Bool → Bool → Bool → Int → Prop) (sh : Int → Prop) : Side → Int → Side → Int → Bool → Prop
  | .t, p, .b, p', e => LL m sh p p' e
  | .b, p, .t, p', e => LL m sh p' p e
  | .b, p, .b, p', e => e = false ∧ p + p' + 1 = 2*m
  | .t, _, .t, _, _ => False
  | .r, p, .t, p', e => EL m ok true p true p' e
  | .r, p, .b, p', e => EL m ok true p false p' e
  | .l, p, .t, p', e => EL m ok false p true p' e
  | .l, p, .b, p', e => EL m ok false p false p' e
  | .t, p', .r, p, e => EL m ok true p true p' e
  | .b, p', .r, p, e => EL m ok true p false p' e
  | .t, p', .l, p, e => EL m ok false p true p' e
  | .b, p', .l, p, e => EL m ok false p false p' e
  | .r, _, .r, _, _ | .r, _, .l, _, _ | .l, _, .r, _, _ | .l, _, .l, _, _ => False

variable {m : Int} {ok : Bool → Bool → Bool → Int → Prop} {sh : Int → Prop}

theorem Good.symm {s p s' p' e} (h : Good m ok sh s p s' p' e) : Good m ok sh s' p' s p e := by
  cases s <;> cases s' <;> simp only [Good] at h ⊢ <;> first | exact h | exact ⟨h.1, by omega⟩

/-- No unit edge lies on its own mirror image. -/
theorem not_self (s p) : ¬ Good m ok sh s p s p true := by
  cases s <;> simp [Good]

/-- The unit rectangle of a stick. -/
def stk (m : Int) : Prof := ⟨2*m, 2, fun _ _ => False, fun _ _ => False⟩

/-- The stick placed by `c` (`c` maps the plane to the coordinates of the stick: e1 left, e2 right, back on top). -/
def stickOf (m : Int) (c : Iso) : Stick where
  x := if c.sw then (if c.ey then -c.ty else c.ty - 1) else (if c.ex then -c.tx else c.tx - 2*m + 1)
  y := if c.sw then (if c.ex then -c.tx else c.tx - 2*m + 1) else (if c.ey then -c.ty else c.ty - 1)
  up := c.sw
  b := c.ey != c.sw
  h := (c.ey != c.sw) == c.ex

theorem mem_stick (c : Iso) (a b : Int) : Mem m (stickOf m c) a b ↔ (stk m).body (c.X a b) (c.Y a b) := by
  obtain ⟨u, v, w, x, y⟩ := c
  cases u <;> cases v <;> cases w <;> simp [Mem, stickOf, stk, body, Iso.X, Iso.Y, sgn] <;> omega

theorem stick_inj {c c' : Iso} (h : stickOf m c = stickOf m c') : c = c' := by
  obtain ⟨u, v, w, x, y⟩ := c; obtain ⟨u', v', w', x', y'⟩ := c'
  cases u <;> cases v <;> cases w <;> cases u' <;> cases v' <;> cases w' <;> simp [stickOf] at h ⊢ <;> omega

theorem stick_surj (s : Stick) : ∃ c, stickOf m c = s := by
  obtain ⟨x, y, u, b, h⟩ := s
  cases u <;> cases b <;> cases h
  · exact ⟨⟨false, true, false, -x, y + 1⟩, by simp [stickOf]⟩
  · exact ⟨⟨false, false, false, x + 2*m - 1, y + 1⟩, by simp [stickOf]; omega⟩
  · exact ⟨⟨false, false, true, x + 2*m - 1, -y⟩, by simp [stickOf]; omega⟩
  · exact ⟨⟨false, true, true, -x, -y⟩, by simp [stickOf]⟩
  · exact ⟨⟨true, true, true, -y, -x⟩, by simp [stickOf]⟩
  · exact ⟨⟨true, false, true, y + 2*m - 1, -x⟩, by simp [stickOf]; omega⟩
  · exact ⟨⟨true, false, false, y + 2*m - 1, x + 1⟩, by simp [stickOf]; omega⟩
  · exact ⟨⟨true, true, false, -y, x + 1⟩, by simp [stickOf]⟩

/-- Two placed rectangles touch along unit edges. -/
def Tch (m : Int) (c c' : Iso) (s : Side) (p : Int) (s' : Side) (p' : Int) (e : Bool) : Prop :=
  0 ≤ p ∧ p < (stk m).len s ∧ 0 ≤ p' ∧ p' < (stk m).len s' ∧
  c'.comp (c.inv.comp ((stk m).loc s p)) = ((stk m).loc s' p').comp (Iso.fl e)

/-- The side of `c` that faces right, left, up, down in the plane. -/
def sR (c : Iso) : Side := if c.sw then (if c.ey then .t else .b) else (if c.ex then .r else .l)
def sL (c : Iso) : Side := if c.sw then (if c.ey then .b else .t) else (if c.ex then .l else .r)
def sU (c : Iso) : Side := if c.sw then (if c.ex then .r else .l) else (if c.ey then .t else .b)
def sD (c : Iso) : Side := if c.sw then (if c.ex then .l else .r) else (if c.ey then .b else .t)
/-- Position of a cell of the stick along a side. -/
def ps (m : Int) (s : Side) (c : Iso) (a b : Int) : Int := (stk m).U s (c.X a b) (c.Y a b)
/-- Opposite hands. -/
def op (c c' : Iso) : Bool := (stickOf 0 c).h != (stickOf 0 c').h

theorem touchR (c c' : Iso) (a b : Int) (h : Mem m (stickOf m c) a b) (n : ¬ Mem m (stickOf m c) (a+1) b)
    (h' : Mem m (stickOf m c') (a+1) b) (n' : ¬ Mem m (stickOf m c') a b) :
    Tch m c c' (sR c) (ps m (sR c) c a b) (sL c') (ps m (sL c') c' (a+1) b) (op c c') := by
  rw [mem_stick] at h n h' n'
  obtain ⟨u, v, w, x, y⟩ := c; obtain ⟨u', v', w', x', y'⟩ := c'
  cases u <;> cases v <;> cases w <;> cases u' <;> cases v' <;> cases w' <;>
    simp [Tch, sR, sL, ps, op, stickOf, stk, Prof.len, Prof.loc, Prof.U, body, Iso.X, Iso.Y, Iso.comp, Iso.inv, Iso.fl, sgn] at * <;> omega

theorem touchU (c c' : Iso) (a b : Int) (h : Mem m (stickOf m c) a b) (n : ¬ Mem m (stickOf m c) a (b+1))
    (h' : Mem m (stickOf m c') a (b+1)) (n' : ¬ Mem m (stickOf m c') a b) :
    Tch m c c' (sU c) (ps m (sU c) c a b) (sD c') (ps m (sD c') c' a (b+1)) (op c c') := by
  rw [mem_stick] at h n h' n'
  obtain ⟨u, v, w, x, y⟩ := c; obtain ⟨u', v', w', x', y'⟩ := c'
  cases u <;> cases v <;> cases w <;> cases u' <;> cases v' <;> cases w' <;>
    simp [Tch, sU, sD, ps, op, stickOf, stk, Prof.len, Prof.loc, Prof.U, body, Iso.X, Iso.Y, Iso.comp, Iso.inv, Iso.fl, sgn] at * <;> omega

end Grd

open Prof

namespace Grd
variable {m : Int} {ok : Bool → Bool → Bool → Int → Prop} {sh : Int → Prop} {T : Stick → Prop}

theorem ok_of {a b c : Bool} {q q' : Int} (h : ok a b c q) (e : q = q') : ok a b c q' := e ▸ h
theorem sh_of {q q' : Int} (h : sh q) (e : q = q') : sh q' := e ▸ h

/-- All contacts are good. -/
def All (m : Int) (ok : Bool → Bool → Bool → Int → Prop) (sh : Int → Prop) (T : Stick → Prop) : Prop :=
  ∀ c c' s p s' p' e, T (stickOf m c) → T (stickOf m c') → Tch m c c' s p s' p' e → Good m ok sh s p s' p' e

theorem goodR (A : All m ok sh T) {c c'} (h1 : T (stickOf m c)) (h2 : T (stickOf m c')) (a b : Int)
    (h : Mem m (stickOf m c) a b ∧ ¬ Mem m (stickOf m c) (a+1) b ∧ Mem m (stickOf m c') (a+1) b ∧ ¬ Mem m (stickOf m c') a b) :
    Good m ok sh (sR c) (ps m (sR c) c a b) (sL c') (ps m (sL c') c' (a+1) b) (op c c') :=
  A _ _ _ _ _ _ _ h1 h2 (touchR c c' a b h.1 h.2.1 h.2.2.1 h.2.2.2)
theorem goodU (A : All m ok sh T) {c c'} (h1 : T (stickOf m c)) (h2 : T (stickOf m c')) (a b : Int)
    (h : Mem m (stickOf m c) a b ∧ ¬ Mem m (stickOf m c) a (b+1) ∧ Mem m (stickOf m c') a (b+1) ∧ ¬ Mem m (stickOf m c') a b) :
    Good m ok sh (sU c) (ps m (sU c) c a b) (sD c') (ps m (sD c') c' a (b+1)) (op c c') :=
  A _ _ _ _ _ _ _ h1 h2 (touchU c c' a b h.1 h.2.1 h.2.2.1 h.2.2.2)

/-- Unfold a good contact of two sticks in all positions. -/
macro "open2" c:ident c':ident g:ident : tactic => `(tactic| (
  obtain ⟨u, v, w, x, y⟩ := $c; obtain ⟨u', v', w', x', y'⟩ := $c'
  simp only [stickOf] at *
  subst_vars
  cases v <;> cases w <;> cases v' <;> cases w' <;>
  simp [sR, sL, sU, sD, ps, op, stickOf, stk, Prof.U, Iso.X, Iso.Y, sgn, Good, LL, EL] at * ))

macro "mm" : tactic => `(tactic| (simp only [Mem, *]; simp; omega))

theorem rules_of (hm : 1 ≤ m) (A : All m ok sh T) : Rules m T := by
  constructor
  · intro s t hs ht us ut e h1 h2
    obtain ⟨c, rfl⟩ := stick_surj (m := m) s; obtain ⟨c', rfl⟩ := stick_surj (m := m) t
    have g := goodR A hs ht ((stickOf m c).x + 2*m - 1)
      (if (stickOf m c').y ≤ (stickOf m c).y then (stickOf m c).y else (stickOf m c').y) (by split <;> mm)
    open2 c c' g
  · intro s t hs ht us ut e h1 h2
    obtain ⟨c, rfl⟩ := stick_surj (m := m) s; obtain ⟨c', rfl⟩ := stick_surj (m := m) t
    have g := goodU A hs ht (if (stickOf m c').x ≤ (stickOf m c).x then (stickOf m c).x else (stickOf m c').x)
      ((stickOf m c).y + 2*m - 1) (by split <;> mm)
    open2 c c' g
  · intro s t hs ht us ut e h1 h2
    obtain ⟨c, rfl⟩ := stick_surj (m := m) s; obtain ⟨c', rfl⟩ := stick_surj (m := m) t
    have g := goodU A hs ht (if (stickOf m c').x ≤ (stickOf m c).x then (stickOf m c).x else (stickOf m c').x)
      ((stickOf m c).y + 1) (by split <;> mm)
    open2 c c' g <;> split at g <;> omega
  · intro s t hs ht us ut e h1 h2
    obtain ⟨c, rfl⟩ := stick_surj (m := m) s; obtain ⟨c', rfl⟩ := stick_surj (m := m) t
    have g := goodR A hs ht ((stickOf m c).x + 1)
      (if (stickOf m c').y ≤ (stickOf m c).y then (stickOf m c).y else (stickOf m c').y) (by split <;> mm)
    open2 c c' g <;> split at g <;> omega
  · intro s t hs ht us ut e h1 h2 h3
    obtain ⟨c, rfl⟩ := stick_surj (m := m) s; obtain ⟨c', rfl⟩ := stick_surj (m := m) t
    have g := goodR A hs ht ((stickOf m c).x + 2*m - 1) (stickOf m c).y (by mm)
    open2 c c' g <;> omega
  · intro s t hs ht us ut e h1 h2 h3
    obtain ⟨c, rfl⟩ := stick_surj (m := m) s; obtain ⟨c', rfl⟩ := stick_surj (m := m) t
    have g := goodR A ht hs ((stickOf m c').x + 1) (stickOf m c).y (by mm)
    open2 c c' g <;> omega
  · intro s t hs ht us ut e h1 h2 h3
    obtain ⟨c, rfl⟩ := stick_surj (m := m) s; obtain ⟨c', rfl⟩ := stick_surj (m := m) t
    have g := goodU A hs ht (stickOf m c).x ((stickOf m c).y + 2*m - 1) (by mm)
    open2 c c' g <;> omega
  · intro s t hs ht us ut e h1 h2 h3
    obtain ⟨c, rfl⟩ := stick_surj (m := m) s; obtain ⟨c', rfl⟩ := stick_surj (m := m) t
    have g := goodU A ht hs (stickOf m c).x ((stickOf m c').y + 1) (by mm)
    open2 c c' g <;> omega
end Grd

open Prof
namespace Grd
variable {m : Int} {ok : Bool → Bool → Bool → Int → Prop} {sh : Int → Prop} {T : Stick → Prop}

theorem marks_of (hm : 1 ≤ m) (A : All m ok sh T) : Marks m ok sh T := by
  constructor
  · intro s t hs ht us ut e h1 h2 b1 b2
    obtain ⟨c, rfl⟩ := stick_surj (m := m) s; obtain ⟨c', rfl⟩ := stick_surj (m := m) t
    have g := goodU A hs ht (if (stickOf m c').x ≤ (stickOf m c).x then (stickOf m c).x else (stickOf m c').x)
      ((stickOf m c).y + 1) (by split <;> mm)
    open2 c c' g
  · intro s t hs ht us ut e h1 h2 b1 b2
    obtain ⟨c, rfl⟩ := stick_surj (m := m) s; obtain ⟨c', rfl⟩ := stick_surj (m := m) t
    have g := goodR A hs ht ((stickOf m c).x + 1)
      (if (stickOf m c').y ≤ (stickOf m c).y then (stickOf m c).y else (stickOf m c').y) (by split <;> mm)
    open2 c c' g
  · intro s t hs ht us ut e h1 h2 o hh
    obtain ⟨c, rfl⟩ := stick_surj (m := m) s; obtain ⟨c', rfl⟩ := stick_surj (m := m) t
    have g := goodU A hs ht (if (stickOf m c').x ≤ (stickOf m c).x then (stickOf m c).x else (stickOf m c').x)
      ((stickOf m c).y + 1) (by split <;> mm)
    open2 c c' g <;> split at g <;> first
      | omega
      | (rcases g with g | g
         · omega
         · exact sh_of g.2 (by omega))
  · intro s t hs ht us ut e h1 h2 o hh
    obtain ⟨c, rfl⟩ := stick_surj (m := m) s; obtain ⟨c', rfl⟩ := stick_surj (m := m) t
    have g := goodR A hs ht ((stickOf m c).x + 1)
      (if (stickOf m c').y ≤ (stickOf m c).y then (stickOf m c).y else (stickOf m c').y) (by split <;> mm)
    open2 c c' g <;> split at g <;> first
      | omega
      | (rcases g with g | g
         · omega
         · exact sh_of g.2 (by omega))
  · intro s t hs ht us ut e h1 h2 h3
    obtain ⟨c, rfl⟩ := stick_surj (m := m) s; obtain ⟨c', rfl⟩ := stick_surj (m := m) t
    have g := goodR A hs ht ((stickOf m c).x + 2*m - 1) (stickOf m c).y (by mm)
    unfold pos
    open2 c c' g <;> first
      | exact ok_of ((g (by omega) (by omega)).2 (by omega)) (by omega)
      | exact ok_of (g (by omega) (by omega) (by omega)) (by omega)
  · intro s t hs ht us ut e h1 h2 h3
    obtain ⟨c, rfl⟩ := stick_surj (m := m) s; obtain ⟨c', rfl⟩ := stick_surj (m := m) t
    have g := goodR A ht hs ((stickOf m c').x + 1) (stickOf m c).y (by mm)
    unfold pos
    open2 c c' g <;> first
      | exact ok_of ((g (by omega) (by omega)).2 (by omega)) (by omega)
      | exact ok_of (g (by omega) (by omega) (by omega)) (by omega)
  · intro s t hs ht us ut e h1 h2 h3
    obtain ⟨c, rfl⟩ := stick_surj (m := m) s; obtain ⟨c', rfl⟩ := stick_surj (m := m) t
    have g := goodU A hs ht (stickOf m c).x ((stickOf m c).y + 2*m - 1) (by mm)
    unfold pos
    open2 c c' g <;> first
      | exact ok_of ((g (by omega) (by omega)).2 (by omega)) (by omega)
      | exact ok_of (g (by omega) (by omega) (by omega)) (by omega)
  · intro s t hs ht us ut e h1 h2 h3
    obtain ⟨c, rfl⟩ := stick_surj (m := m) s; obtain ⟨c', rfl⟩ := stick_surj (m := m) t
    have g := goodU A ht hs (stickOf m c).x ((stickOf m c').y + 1) (by mm)
    unfold pos
    open2 c c' g <;> first
      | exact ok_of ((g (by omega) (by omega)).2 (by omega)) (by omega)
      | exact ok_of (g (by omega) (by omega) (by omega)) (by omega)
end Grd

open Prof
namespace Grd
variable {m : Int} {ok : Bool → Bool → Bool → Int → Prop} {sh : Int → Prop} {T : Stick → Prop}

theorem dirs (c : Iso) {s p a b a' b'} (h : ((stk m).loc s p).X 0 (-1) = c.X a b ∧ ((stk m).loc s p).Y 0 (-1) = c.Y a b)
    (h' : ((stk m).loc s p).X 0 0 = c.X a' b' ∧ ((stk m).loc s p).Y 0 0 = c.Y a' b') :
    (a' = a + 1 ∧ b' = b ∧ s = sR c ∧ p = ps m (sR c) c a b) ∨ (a' = a - 1 ∧ b' = b ∧ s = sL c ∧ p = ps m (sL c) c a b) ∨
    (a' = a ∧ b' = b + 1 ∧ s = sU c ∧ p = ps m (sU c) c a b) ∨ (a' = a ∧ b' = b - 1 ∧ s = sD c ∧ p = ps m (sD c) c a b) := by
  obtain ⟨u, v, w, x, y⟩ := c
  cases s <;> cases u <;> cases v <;> cases w <;>
    simp [sR, sL, sU, sD, ps, stk, Prof.loc, Prof.U, Iso.X, Iso.Y, sgn] at * <;> omega

/-- `c'` lies to the right of `c` at the cell `(a, b)`; above it. -/
def Rt (m : Int) (c c' : Iso) (a b : Int) : Prop :=
  Mem m (stickOf m c) a b ∧ ¬ Mem m (stickOf m c) (a+1) b ∧ Mem m (stickOf m c') (a+1) b ∧ ¬ Mem m (stickOf m c') a b
def Up (m : Int) (c c' : Iso) (a b : Int) : Prop :=
  Mem m (stickOf m c) a b ∧ ¬ Mem m (stickOf m c) a (b+1) ∧ Mem m (stickOf m c') a (b+1) ∧ ¬ Mem m (stickOf m c') a b

theorem op_symm (c c' : Iso) : op c c' = op c' c := by
  unfold op; cases (stickOf 0 c).h <;> cases (stickOf 0 c').h <;> rfl

theorem Tch.symm {c c' s p s' p' e} (h : Tch m c c' s p s' p' e) : Tch m c' c s' p' s p e := by
  obtain ⟨p0, p1, p0', p1', H⟩ := h
  refine ⟨p0', p1', p0, p1, ?_⟩
  have h1 : (stk m).loc s' p' = c'.comp ((c.inv.comp ((stk m).loc s p)).comp (Iso.fl e)) := by
    rw [← Iso.assoc, H, Iso.assoc, fl_fl, Iso.comp_one]
  rw [h1, ← Iso.assoc c'.inv, Iso.inv_comp, Iso.one_comp, Iso.assoc, ← Iso.assoc c, Iso.comp_inv, Iso.one_comp]

theorem all_of_dir (hm : 1 ≤ m)
    (HR : ∀ c c' a b, T (stickOf m c) → T (stickOf m c') → Rt m c c' a b →
      Good m ok sh (sR c) (ps m (sR c) c a b) (sL c') (ps m (sL c') c' (a+1) b) (op c c'))
    (HU : ∀ c c' a b, T (stickOf m c) → T (stickOf m c') → Up m c c' a b →
      Good m ok sh (sU c) (ps m (sU c) c a b) (sD c') (ps m (sD c') c' a (b+1)) (op c c')) : All m ok sh T := by
  intro c c' s p s' p' e h h' ⟨p0, p1, p0', p1', H⟩
  have i := inside p0 p1 (show 1 ≤ (stk m).W by simp [stk]; omega) (show 1 ≤ (stk m).H by simp [stk])
  have i' := inside p0' p1' (show 1 ≤ (stk m).W by simp [stk]; omega) (show 1 ≤ (stk m).H by simp [stk])
  have o := outside (Q := stk m) (s := s) (p := p); have o' := outside (Q := stk m) (s := s') (p := p')
  have co : ∀ x y, c.X ((c.inv.comp ((stk m).loc s p)).X x y) ((c.inv.comp ((stk m).loc s p)).Y x y) = ((stk m).loc s p).X x y ∧
      c.Y ((c.inv.comp ((stk m).loc s p)).X x y) ((c.inv.comp ((stk m).loc s p)).Y x y) = ((stk m).loc s p).Y x y := by
    intro x y; rw [Iso.comp_X, Iso.comp_Y]; exact c.inv_right _ _
  generalize hf : c.inv.comp ((stk m).loc s p) = f at *
  have f0 : (Iso.fl e).X 0 0 = 0 ∧ (Iso.fl e).Y 0 0 = -1 ∧ (Iso.fl e).X 0 (-1) = 0 ∧ (Iso.fl e).Y 0 (-1) = 0 := by
    cases e <;> decide
  have co' : ∀ x y, c'.X (f.X x y) (f.Y x y) = ((stk m).loc s' p').X ((Iso.fl e).X x y) ((Iso.fl e).Y x y) ∧
      c'.Y (f.X x y) (f.Y x y) = ((stk m).loc s' p').Y ((Iso.fl e).X x y) ((Iso.fl e).Y x y) := by
    intro x y; rw [← Iso.comp_X, ← Iso.comp_Y, H, Iso.comp_X, Iso.comp_Y]; exact ⟨rfl, rfl⟩
  have a1 := co 0 (-1); have a2 := co 0 0
  have b1 := co' 0 0; have b2 := co' 0 (-1)
  rw [f0.1, f0.2.1] at b1; rw [f0.2.2.1, f0.2.2.2] at b2
  have d := dirs c (s := s) (p := p) ⟨a1.1.symm, a1.2.symm⟩ ⟨a2.1.symm, a2.2.symm⟩
  have d' := dirs c' (s := s') (p := p') ⟨b1.1.symm, b1.2.symm⟩ ⟨b2.1.symm, b2.2.symm⟩
  rw [← a1.1, ← a1.2, ← mem_stick] at i
  rw [← a2.1, ← a2.2, ← mem_stick] at o
  rw [← b1.1, ← b1.2, ← mem_stick] at i'
  rw [← b2.1, ← b2.2, ← mem_stick] at o'
  have uq : ∀ {e'}, c'.comp f = ((stk m).loc s' p').comp (Iso.fl e') → e = e' :=
    fun h => (Grd.side_inj (H.symm.trans h)).2.2
  generalize f.X 0 (-1) = a at *; generalize f.Y 0 (-1) = b at *
  generalize f.X 0 0 = a' at *; generalize f.Y 0 0 = b' at *
  rcases d with ⟨rfl, rfl, rfl, rfl⟩ | ⟨ea, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, eb, rfl, rfl⟩
  · rcases d' with ⟨_, _, _, _⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> first | (exfalso; omega) | skip
    have t := touchR c c' a b' i o i' o'
    obtain ⟨_, _, _, _, t⟩ := t
    rw [hf] at t
    rw [uq t]; exact HR c c' a b' h h' ⟨i, o, i', o'⟩
  · obtain rfl : a = a' + 1 := by omega
    rcases d' with ⟨_, _, rfl, rfl⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> first | (exfalso; omega) | skip
    have t := touchR c' c a' b' i' o' i o
    have := HR c' c a' b' h' h ⟨i', o', i, o⟩
    rw [op_symm] at t
    have t := (Tch.symm t).2.2.2.2
    rw [hf] at t
    rw [uq t, op_symm c c', op_symm c' c, op_symm c c']; exact this.symm
  · rcases d' with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, rfl, rfl⟩ <;> first | (exfalso; omega) | skip
    have t := touchU c c' a' b i o i' o'
    obtain ⟨_, _, _, _, t⟩ := t
    rw [hf] at t
    rw [uq t]; exact HU c c' a' b h h' ⟨i, o, i', o'⟩
  · obtain rfl : b = b' + 1 := by omega
    rcases d' with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, _, _, _⟩ <;> first | (exfalso; omega) | skip
    have t := touchU c' c a' b' i' o' i o
    have := HU c' c a' b' h' h ⟨i', o', i, o⟩
    rw [op_symm] at t
    have t := (Tch.symm t).2.2.2.2
    rw [hf] at t
    rw [uq t, op_symm c c', op_symm c' c, op_symm c c']; exact this.symm

theorem gR_FU (R : Rules m T) (K : Marks m ok sh T) {c c' : Iso} {a b : Int} (h : T (stickOf m c)) (h' : T (stickOf m c'))
    (r : Rt m c c' a b) (u1 : c.sw = false) (u2 : c'.sw = true) :
    Good m ok sh (sR c) (ps m (sR c) c a b) (sL c') (ps m (sL c') c' (a+1) b) (op c c') := by
  obtain ⟨h1, h2, h3, h4⟩ := r
  have x5 := R.e2r _ _ h h'; have x6 := K.r _ _ h h'
  by_cases W : (stickOf m c').y ≤ (stickOf m c).y ∧ (stickOf m c).y + 2 ≤ (stickOf m c').y + 2*m
  · obtain ⟨w1, w2⟩ := W
    unfold pos at x6
    obtain ⟨u, v, w, x, y⟩ := c; obtain ⟨u', v', w', x', y'⟩ := c'
    simp only at u1 u2; subst u1 u2
    simp only [stickOf, Mem, if_true, if_false, Bool.false_eq_true] at *
    have y5 := x5 trivial trivial (by omega) w1 w2; have y6 := x6 trivial trivial (by omega) w1 w2
    clear x5 x6 h h' R K
    cases v <;> cases w <;> cases v' <;> cases w' <;>
      simp [sR, sL, ps, op, stickOf, stk, Prof.U, Iso.X, Iso.Y, sgn, Good, EL] at * <;>
      (intro q0 q1; first
        | exact ⟨fun o => by omega, fun o => ok_of (y6 (by omega)) (by omega)⟩
        | exact fun o => ok_of (y6 (by omega)) (by omega))
  · clear x5 x6 h h' R K
    obtain ⟨u, v, w, x, y⟩ := c; obtain ⟨u', v', w', x', y'⟩ := c'
    simp only at u1 u2; subst u1 u2
    simp only [stickOf, Mem, if_true, if_false, Bool.false_eq_true] at *
    cases v <;> cases w <;> cases v' <;> cases w' <;>
      simp [sR, sL, ps, op, stickOf, stk, Prof.U, Iso.X, Iso.Y, sgn, Good, EL] at * <;>
      (intro q0 q1; exfalso; omega)

theorem gR_UF (R : Rules m T) (K : Marks m ok sh T) {c c' : Iso} {a b : Int} (h : T (stickOf m c)) (h' : T (stickOf m c'))
    (r : Rt m c c' a b) (u1 : c.sw = true) (u2 : c'.sw = false) :
    Good m ok sh (sR c) (ps m (sR c) c a b) (sL c') (ps m (sL c') c' (a+1) b) (op c c') := by
  obtain ⟨h1, h2, h3, h4⟩ := r
  have x5 := R.e2l _ _ h' h; have x6 := K.l _ _ h' h
  by_cases W : (stickOf m c).y ≤ (stickOf m c').y ∧ (stickOf m c').y + 2 ≤ (stickOf m c).y + 2*m
  · obtain ⟨w1, w2⟩ := W
    unfold pos at x6
    obtain ⟨u, v, w, x, y⟩ := c; obtain ⟨u', v', w', x', y'⟩ := c'
    simp only at u1 u2; subst u1 u2
    simp only [stickOf, Mem, if_true, if_false, Bool.false_eq_true] at *
    have y5 := x5 trivial trivial (by omega) w1 w2; have y6 := x6 trivial trivial (by omega) w1 w2
    clear x5 x6 h h' R K
    cases v <;> cases w <;> cases v' <;> cases w' <;>
      simp [sR, sL, ps, op, stickOf, stk, Prof.U, Iso.X, Iso.Y, sgn, Good, EL] at * <;>
      (intro q0 q1; first
        | exact ⟨fun o => by omega, fun o => ok_of (y6 (by omega)) (by omega)⟩
        | exact fun o => ok_of (y6 (by omega)) (by omega))
  · clear x5 x6 h h' R K
    obtain ⟨u, v, w, x, y⟩ := c; obtain ⟨u', v', w', x', y'⟩ := c'
    simp only at u1 u2; subst u1 u2
    simp only [stickOf, Mem, if_true, if_false, Bool.false_eq_true] at *
    cases v <;> cases w <;> cases v' <;> cases w' <;>
      simp [sR, sL, ps, op, stickOf, stk, Prof.U, Iso.X, Iso.Y, sgn, Good, EL] at * <;>
      (intro q0 q1; exfalso; omega)

theorem gR_UU (R : Rules m T) (K : Marks m ok sh T) {c c' : Iso} {a b : Int} (h : T (stickOf m c)) (h' : T (stickOf m c'))
    (r : Rt m c c' a b) (u1 : c.sw = true) (u2 : c'.sw = true) :
    Good m ok sh (sR c) (ps m (sR c) c a b) (sL c') (ps m (sL c') c' (a+1) b) (op c c') := by
  obtain ⟨h1, h2, h3, h4⟩ := r
  have x2 := R.e1u _ _ h h'; have x3 := K.uf _ _ h h'; have x4 := K.su _ _ h h'
  obtain ⟨u, v, w, x, y⟩ := c; obtain ⟨u', v', w', x', y'⟩ := c'
  simp only at u1 u2; subst u1 u2
  simp only [stickOf, Mem, if_true, if_false, Bool.false_eq_true] at *
  have y2 := x2 trivial trivial (by omega) (by omega) (by omega)
  have y3 := x3 trivial trivial (by omega) (by omega) (by omega)
  have y4 := x4 trivial trivial (by omega) (by omega) (by omega)
  clear x2 x3 x4 h h' R K
  cases v <;> cases w <;> cases v' <;> cases w' <;>
    simp [sR, sL, ps, op, stickOf, stk, Prof.U, Iso.X, Iso.Y, sgn, Good, LL] at * <;>
    first
    | omega
    | (rcases y2 with y2 | y2
       · exact Or.inl (by omega)
       · exact Or.inr ⟨by omega, sh_of (y4 (by omega)) (by omega)⟩)

theorem gU_UF (R : Rules m T) (K : Marks m ok sh T) {c c' : Iso} {a b : Int} (h : T (stickOf m c)) (h' : T (stickOf m c'))
    (r : Up m c c' a b) (u1 : c.sw = true) (u2 : c'.sw = false) :
    Good m ok sh (sU c) (ps m (sU c) c a b) (sD c') (ps m (sD c') c' a (b+1)) (op c c') := by
  obtain ⟨h1, h2, h3, h4⟩ := r
  have x5 := R.e2t _ _ h h'; have x6 := K.t _ _ h h'
  by_cases W : (stickOf m c').x ≤ (stickOf m c).x ∧ (stickOf m c).x + 2 ≤ (stickOf m c').x + 2*m
  · obtain ⟨w1, w2⟩ := W
    unfold pos at x6
    obtain ⟨u, v, w, x, y⟩ := c; obtain ⟨u', v', w', x', y'⟩ := c'
    simp only at u1 u2; subst u1 u2
    simp only [stickOf, Mem, if_true, if_false, Bool.false_eq_true] at *
    have y5 := x5 trivial trivial (by omega) w1 w2; have y6 := x6 trivial trivial (by omega) w1 w2
    clear x5 x6 h h' R K
    cases v <;> cases w <;> cases v' <;> cases w' <;>
      simp [sU, sD, ps, op, stickOf, stk, Prof.U, Iso.X, Iso.Y, sgn, Good, EL] at * <;>
      (intro q0 q1; first
        | exact ⟨fun o => by omega, fun o => ok_of (y6 (by omega)) (by omega)⟩
        | exact fun o => ok_of (y6 (by omega)) (by omega))
  · clear x5 x6 h h' R K
    obtain ⟨u, v, w, x, y⟩ := c; obtain ⟨u', v', w', x', y'⟩ := c'
    simp only at u1 u2; subst u1 u2
    simp only [stickOf, Mem, if_true, if_false, Bool.false_eq_true] at *
    cases v <;> cases w <;> cases v' <;> cases w' <;>
      simp [sU, sD, ps, op, stickOf, stk, Prof.U, Iso.X, Iso.Y, sgn, Good, EL] at * <;>
      (intro q0 q1; exfalso; omega)

theorem gU_FU (R : Rules m T) (K : Marks m ok sh T) {c c' : Iso} {a b : Int} (h : T (stickOf m c)) (h' : T (stickOf m c'))
    (r : Up m c c' a b) (u1 : c.sw = false) (u2 : c'.sw = true) :
    Good m ok sh (sU c) (ps m (sU c) c a b) (sD c') (ps m (sD c') c' a (b+1)) (op c c') := by
  obtain ⟨h1, h2, h3, h4⟩ := r
  have x5 := R.e2b _ _ h' h; have x6 := K.b _ _ h' h
  by_cases W : (stickOf m c).x ≤ (stickOf m c').x ∧ (stickOf m c').x + 2 ≤ (stickOf m c).x + 2*m
  · obtain ⟨w1, w2⟩ := W
    unfold pos at x6
    obtain ⟨u, v, w, x, y⟩ := c; obtain ⟨u', v', w', x', y'⟩ := c'
    simp only at u1 u2; subst u1 u2
    simp only [stickOf, Mem, if_true, if_false, Bool.false_eq_true] at *
    have y5 := x5 trivial trivial (by omega) w1 w2; have y6 := x6 trivial trivial (by omega) w1 w2
    clear x5 x6 h h' R K
    cases v <;> cases w <;> cases v' <;> cases w' <;>
      simp [sU, sD, ps, op, stickOf, stk, Prof.U, Iso.X, Iso.Y, sgn, Good, EL] at * <;>
      (intro q0 q1; first
        | exact ⟨fun o => by omega, fun o => ok_of (y6 (by omega)) (by omega)⟩
        | exact fun o => ok_of (y6 (by omega)) (by omega))
  · clear x5 x6 h h' R K
    obtain ⟨u, v, w, x, y⟩ := c; obtain ⟨u', v', w', x', y'⟩ := c'
    simp only at u1 u2; subst u1 u2
    simp only [stickOf, Mem, if_true, if_false, Bool.false_eq_true] at *
    cases v <;> cases w <;> cases v' <;> cases w' <;>
      simp [sU, sD, ps, op, stickOf, stk, Prof.U, Iso.X, Iso.Y, sgn, Good, EL] at * <;>
      (intro q0 q1; exfalso; omega)

theorem gU_FF (R : Rules m T) (K : Marks m ok sh T) {c c' : Iso} {a b : Int} (h : T (stickOf m c)) (h' : T (stickOf m c'))
    (r : Up m c c' a b) (u1 : c.sw = false) (u2 : c'.sw = false) :
    Good m ok sh (sU c) (ps m (sU c) c a b) (sD c') (ps m (sD c') c' a (b+1)) (op c c') := by
  obtain ⟨h1, h2, h3, h4⟩ := r
  have x2 := R.e1f _ _ h h'; have x3 := K.ff _ _ h h'; have x4 := K.sf _ _ h h'
  obtain ⟨u, v, w, x, y⟩ := c; obtain ⟨u', v', w', x', y'⟩ := c'
  simp only at u1 u2; subst u1 u2
  simp only [stickOf, Mem, if_true, if_false, Bool.false_eq_true] at *
  have y2 := x2 trivial trivial (by omega) (by omega) (by omega)
  have y3 := x3 trivial trivial (by omega) (by omega) (by omega)
  have y4 := x4 trivial trivial (by omega) (by omega) (by omega)
  clear x2 x3 x4 h h' R K
  cases v <;> cases w <;> cases v' <;> cases w' <;>
    simp [sU, sD, ps, op, stickOf, stk, Prof.U, Iso.X, Iso.Y, sgn, Good, LL] at * <;>
    first
    | omega
    | (rcases y2 with y2 | y2
       · exact Or.inl (by omega)
       · exact Or.inr ⟨by omega, sh_of (y4 (by omega)) (by omega)⟩)

theorem all_of (hm : 1 ≤ m) (R : Rules m T) (K : Marks m ok sh T) : All m ok sh T := by
  refine all_of_dir hm ?_ ?_
  · intro c c' a b h h' r
    cases u1 : c.sw <;> cases u2 : c'.sw
    · exfalso
      obtain ⟨h1, h2, h3, h4⟩ := r
      have x := R.e0f _ _ h h' u1 u2
      simp only [stickOf, Mem, u1, u2, if_true, if_false, Bool.false_eq_true] at *
      exact x (by omega) (by omega) (by omega)
    · exact gR_FU R K h h' r u1 u2
    · exact gR_UF R K h h' r u1 u2
    · exact gR_UU R K h h' r u1 u2
  · intro c c' a b h h' r
    cases u1 : c.sw <;> cases u2 : c'.sw
    · exact gU_FF R K h h' r u1 u2
    · exact gU_FU R K h h' r u1 u2
    · exact gU_UF R K h h' r u1 u2
    · exfalso
      obtain ⟨h1, h2, h3, h4⟩ := r
      have x := R.e0u _ _ h h' u1 u2
      simp only [stickOf, Mem, u1, u2, if_true, if_false, Bool.false_eq_true] at *
      exact x (by omega) (by omega) (by omega)
end Grd

open Prof
namespace Grd

/-! ### Forbidden contacts become pairs of bumps -/

/-- The number of a pair of unit edges; `M` bounds the positions. -/
def sn : Side → Int | .t => 0 | .r => 1 | .b => 2 | .l => 3
def code (M : Int) (s : Side) (p : Int) (s' : Side) (p' : Int) (e : Bool) : Int :=
  2 * ((4*M) * (M * sn s + p) + (M * sn s' + p')) + (if e then 1 else 0)
/-- The number of codes. -/
def codes (M : Int) : Int := 2 * ((4*M) * (4*M))

theorem divlem {E p r p' r' : Int} (h : 0 ≤ r ∧ r < E) (h' : 0 ≤ r' ∧ r' < E) (e : E * p + r = E * p' + r') : p = p' ∧ r = r' := by
  rcases mul_cases E p p' (by omega) with c | c | c
  · subst c; exact ⟨rfl, by omega⟩
  · omega
  · omega

theorem idx_bd {M : Int} (s : Side) {p : Int} (h : 0 ≤ p ∧ p < M) : 0 ≤ M * sn s + p ∧ M * sn s + p < 4*M := by
  cases s <;> simp only [sn] <;> omega
theorem sn_inj {s s' : Side} (h : sn s = sn s') : s = s' := by cases s <;> cases s' <;> simp [sn] at h ⊢

theorem code_bd {M : Int} {s p s' p' e} (h : 0 ≤ p ∧ p < M) (h' : 0 ≤ p' ∧ p' < M) :
    0 ≤ code M s p s' p' e ∧ code M s p s' p' e < codes M := by
  have a := idx_bd s h; have a' := idx_bd s' h'
  have b := Int.mul_nonneg (show 0 ≤ 4*M by omega) a.1
  have c := Int.mul_le_mul_of_nonneg_left (show M * sn s + p + 1 ≤ 4*M by omega) (show 0 ≤ 4*M by omega)
  rw [Int.mul_add] at c
  unfold code codes; split <;> omega

theorem code_inj {M : Int} {s : Side} {p : Int} {s' : Side} {p' : Int} {e : Bool} {v : Side} {q : Int} {v' : Side} {q' : Int} {f : Bool} (h : 0 ≤ p ∧ p < M) (h' : 0 ≤ p' ∧ p' < M)
    (k : 0 ≤ q ∧ q < M) (k' : 0 ≤ q' ∧ q' < M) (H : code M s p s' p' e = code M v q v' q' f) :
    s = v ∧ p = q ∧ s' = v' ∧ p' = q' ∧ e = f := by
  unfold code at H
  have a := idx_bd s h; have a' := idx_bd s' h'; have b := idx_bd v k; have b' := idx_bd v' k'
  have ef : e = f := by cases e <;> cases f <;> simp at H ⊢ <;> omega
  subst ef
  obtain ⟨x, y⟩ := divlem (E := 4*M) (p := M * sn s + p) (p' := M * sn v + q) a' b' (by omega)
  obtain ⟨x1, x2⟩ := divlem h k x
  obtain ⟨y1, y2⟩ := divlem h' k' y
  exact ⟨sn_inj x1, x2, sn_inj y1, y2, rfl⟩

/-- The bumps for a set `B` of forbidden contacts: the contact with the number `k` gives one bump on each of its two edges. -/
def bumps (M : Int) (len : Side → Int) (B : Side → Int → Side → Int → Bool → Prop) (s : Side) (p k : Int) : Prop :=
  ∃ s1 p1 s2 p2 e, (0 ≤ p1 ∧ p1 < len s1) ∧ (0 ≤ p2 ∧ p2 < len s2) ∧ B s1 p1 s2 p2 e ∧
    ((k = code M s1 p1 s2 p2 e ∧ ((s = s1 ∧ p = p1) ∨ (e = true ∧ s = s2 ∧ p = p2))) ∨
     (k = 2 * codes M - 1 - code M s1 p1 s2 p2 e ∧ e = false ∧ s = s2 ∧ p = p2))

/-- **Two bumps meet exactly for forbidden contacts.** -/
theorem bumps_iff {M : Int} {len : Side → Int} (hl : ∀ s, len s ≤ M) {B : Side → Int → Side → Int → Bool → Prop}
    (sy : ∀ {s p s' p' e}, B s p s' p' e → B s' p' s p e) (sf : ∀ s p, B s p s p true)
    {s p s' p' e} (h : 0 ≤ p ∧ p < len s) (h' : 0 ≤ p' ∧ p' < len s') :
    (∃ k, 0 ≤ k ∧ k < 2 * codes M ∧ bumps M len B s p k ∧ bumps M len B s' p' (if e then k else 2 * codes M - 1 - k)) ↔
      B s p s' p' e := by
  have wd : ∀ {s p}, 0 ≤ p ∧ p < len s → 0 ≤ p ∧ p < M := fun {s p} h => ⟨h.1, by have := hl s; omega⟩
  constructor
  · rintro ⟨k, k0, k1, ⟨s1, p1, s2, p2, e1, a1, a2, b, c⟩, ⟨t1, q1, t2, q2, f1, d1, d2, g, c'⟩⟩
    have i1 := code_bd (s := s1) (s' := s2) (e := e1) (wd a1) (wd a2)
    have i2 := code_bd (s := t1) (s' := t2) (e := f1) (wd d1) (wd d2)
    have Q := @code_inj M s1 p1 s2 p2 e1 t1 q1 t2 q2 f1 (wd a1) (wd a2) (wd d1) (wd d2)
    have hk : (e = true ∧ (if e then k else 2 * codes M - 1 - k) = k) ∨
        (e = false ∧ (if e then k else 2 * codes M - 1 - k) + k + 1 = 2 * codes M) := by
      cases e
      · right; refine ⟨rfl, ?_⟩; rw [if_neg (by decide)]; omega
      · left; exact ⟨rfl, if_pos rfl⟩
    generalize (if e then k else 2 * codes M - 1 - k) = k' at *
    rcases hk with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
    rotate_left
    · rcases c with ⟨c, c2⟩ | ⟨c, rfl, rfl, rfl⟩ <;> rcases c' with ⟨c', c2'⟩ | ⟨c', rfl, rfl, rfl⟩
      · omega
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Q (by omega)
        rcases c2 with ⟨rfl, rfl⟩ | ⟨h, _⟩
        · exact b
        · exact absurd h (by decide)
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Q (by omega)
        rcases c2' with ⟨rfl, rfl⟩ | ⟨h, _⟩
        · exact sy b
        · exact absurd h (by decide)
      · omega
    · rcases c with ⟨c, c2⟩ | ⟨c, rfl, rfl, rfl⟩ <;> rcases c' with ⟨c', c2'⟩ | ⟨c', rfl, rfl, rfl⟩
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Q (by omega)
        rcases c2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rcases c2' with ⟨rfl, rfl⟩ | ⟨h, rfl, rfl⟩
        · exact sf _ _
        · subst h; exact b
        · exact sy b
        · exact sf _ _
      · omega
      · omega
      · obtain ⟨-, -, rfl, rfl, -⟩ := Q (by omega)
        exact sf _ _
  · intro b
    have i := code_bd (s := s) (s' := s') (e := e) (wd h) (wd h')
    refine ⟨code M s p s' p' e, i.1, by omega, ⟨s, p, s', p', e, h, h', b, Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩, s, p, s', p', e, h, h', b, ?_⟩
    cases e
    · exact Or.inr ⟨rfl, rfl, rfl, rfl⟩
    · exact Or.inl ⟨rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩

variable {ok : Bool → Bool → Bool → Int → Prop} {sh : Int → Prop}

/-- The grid data of a marked stick. -/
def ofStick (m : Int) (ok : Bool → Bool → Bool → Int → Prop) (sh : Int → Prop) : Grd where
  w := 2*m
  h := 2
  N := 2 * codes (2*m + 2)
  bm := bumps (2*m + 2) (stk m).len fun s p s' p' e => ¬ Good m ok sh s p s' p' e

theorem ofStick_ok {m : Int} (hm : 1 ≤ m) : (ofStick m ok sh).Ok where
  hw := by show 1 ≤ 2*m; omega
  hh := by show (1 : Int) ≤ 2; omega
  hN := by
    show 2 ≤ 2 * codes (2*m+2)
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ 4*(2*m+2) by omega) (show 0 ≤ 4*(2*m+2) by omega)
    unfold codes; omega

/-- **A marked stick tiles exactly when its polyomino and the filler tile.** -/
theorem stick_iff {m : Int} (hm : 1 ≤ m) :
    (∃ T, Tiling m T ∧ Rules m T ∧ Marks m ok sh T) ↔ TilePlane (ofStick m ok sh).big.P full := by
  rw [tile_iff (ofStick_ok hm)]
  have len_le : ∀ s, (stk m).len s ≤ 2*m + 2 := by intro s; cases s <;> simp only [stk, Prof.len] <;> omega
  have BI := fun {s p s' p' e} => bumps_iff (M := 2*m+2) (len := (stk m).len) len_le
    (B := fun s p s' p' e => ¬ Good m ok sh s p s' p' e) (fun h k => h k.symm) (fun s p => not_self s p)
    (s := s) (p := p) (s' := s') (p' := p') (e := e)
  constructor
  · rintro ⟨T, H, R, K⟩
    have A := all_of hm R K
    refine ⟨fun c => T (stickOf m c), ?_, ?_, ?_⟩
    · intro a b
      obtain ⟨s, ⟨h, k⟩, -⟩ := H a b
      obtain ⟨c, rfl⟩ := stick_surj (m := m) s
      exact ⟨c, h, (mem_stick c a b).1 k⟩
    · intro a b c c' h k h' k'
      obtain ⟨s, -, u⟩ := H a b
      exact stick_inj ((u _ h ((mem_stick c a b).2 k)).trans (u _ h' ((mem_stick c' a b).2 k')).symm)
    · intro c c' s p s' p' e h h' p0 p1 p0' p1' eq k k0 k1 ⟨b1, b2⟩
      exact (BI ⟨p0, p1⟩ ⟨p0', p1'⟩).1 ⟨k, k0, k1, b1, b2⟩ (A c c' s p s' p' e h h' ⟨p0, p1, p0', p1', eq⟩)
  · rintro ⟨S, U⟩
    refine ⟨fun s => ∃ c, S c ∧ stickOf m c = s, ?_, ?_⟩
    · intro a b
      obtain ⟨c, h, k⟩ := U.cov a b
      refine ⟨stickOf m c, ⟨⟨c, h, rfl⟩, (mem_stick c a b).2 k⟩, ?_⟩
      rintro _ ⟨c', h', rfl⟩ k'
      rw [U.uniq h' ((mem_stick c' a b).1 k') h k]
    · have A : All m ok sh fun s => ∃ c, S c ∧ stickOf m c = s := by
        rintro c c' s p s' p' e ⟨d, h, hd⟩ ⟨d', h', hd'⟩ ⟨p0, p1, p0', p1', eq⟩
        obtain rfl := stick_inj hd; obtain rfl := stick_inj hd'
        refine Classical.byContradiction fun n => ?_
        obtain ⟨k, k0, k1, b1, b2⟩ := (BI ⟨p0, p1⟩ ⟨p0', p1'⟩).2 n
        exact U.ok h h' p0 p1 p0' p1' eq k k0 k1 ⟨b1, b2⟩
      exact ⟨rules_of hm A, marks_of hm A⟩
end Grd
