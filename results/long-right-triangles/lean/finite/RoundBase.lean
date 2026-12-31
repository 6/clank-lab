import Rectangle
import Ladder

/-!
A normalized positive expectation on natural counts suffices. Exceptional
events are covered by a nonnegative count with expectation zero. -/
open Lean.Grind Std TriangleRectangle TriangleLadder
namespace TriangleRound
set_option linter.unusedSectionVars false

variable {Ω X R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R]

/-- Only bounded counts formed from finitely many sites are tested. -/
inductive Count (lab : X → Ω → Color) : (Ω → Nat) → Prop where
  | const (n : Nat) : Count lab (fun _ => n)
  | oneSite (A : X) (i : Color) : Count lab (fun w => hit (lab A w) i)
  | twoSites (A B : X) (i j : Color) : Count lab (fun w => pair (lab A w) (lab B w) i j)
  | agree (A B : X) : Count lab (fun w => hit (lab A w) (lab B w))
  | plus {f g} : Count lab f → Count lab g → Count lab (fun w => f w + g w)
  | sub {f g} : Count lab f → Count lab g → Count lab (fun w => f w - g w)
  | scale (n : Nat) {f} : Count lab f → Count lab (fun w => n * f w)

scoped macro "round_count" : tactic => `(tactic|
  repeat' first | assumption | apply Count.const | apply Count.oneSite | apply Count.twoSites
                | apply Count.agree | apply Count.plus | apply Count.scale | apply Count.sub)

/-- Only distinct sites are independent.
Values of E outside Count are arbitrary and unused. -/
structure Law (Ω X R : Type) [CommRing R] [LE R] where
  lab : X → Ω → Color
  E : (Ω → Nat) → R
  add : ∀ f g, Count lab f → Count lab g → E (fun w => f w + g w) = E f + E g
  mono : ∀ f g, Count lab f → Count lab g → (∀ w, f w ≤ g w) → E f ≤ E g
  unit : E (fun _ => 1) = 1
  indep : ∀ {A B}, A ≠ B → ∀ i j,
    E (fun w => pair (lab A w) (lab B w) i j) =
      E (fun w => hit (lab A w) i) * E (fun w => hit (lab B w) j)

namespace Law
variable (L : Law Ω X R) {A B C D : X} {i j k : Color}

def p (A : X) (i : Color) := L.E (fun w => hit (L.lab A w) i)
def Full (A : X) := ∀ i, 0 < L.p A i
def Uniform (A : X) := ∀ i, 3 * L.p A i = 1

theorem independent (ab : A ≠ B) (i j : Color) :
    L.E (fun w => pair (L.lab A w) (L.lab B w) i j) = L.p A i * L.p B j :=
  L.indep ab i j

theorem zero : L.E (fun _ => 0) = 0 := by
  have h := L.add (fun _ => 0) (fun _ => 0) (.const 0) (.const 0)
  simp only [Nat.zero_add] at h
  grind

theorem scaleZero (n : Nat) (f : Ω → Nat) (cf : Count L.lab f) (h : L.E f = 0) :
    L.E (fun w => n * f w) = 0 := by
  induction n with
  | zero => simp only [Nat.zero_mul, L.zero]
  | succ n ih =>
    simp only [Nat.succ_mul, L.add _ _ (.scale n cf) cf, ih, h]
    grind

theorem nonneg (A : X) (i : Color) : 0 ≤ L.p A i := by
  rw [← L.zero]
  exact L.mono _ _ (.const 0) (.oneSite A i) (fun w => Nat.zero_le _)

def AE (Q : Ω → Prop) : Prop :=
  ∃ e : Ω → Nat, Count L.lab e ∧ L.E e = 0 ∧ ∀ w, e w = 0 → Q w

variable {L} {Q S : Ω → Prop}

theorem AE.and (h : L.AE Q) (g : L.AE S) : L.AE (fun w => Q w ∧ S w) := by
  obtain ⟨f,cf,hf,u⟩ := h
  obtain ⟨g,cg,hg,v⟩ := g
  refine ⟨fun w => f w + g w, .plus cf cg, by rw [L.add _ _ cf cg, hf, hg]; grind, ?_⟩
  intro w he
  change f w + g w = 0 at he
  exact ⟨u w (by omega), v w (by omega)⟩

theorem AE.imp (h : L.AE Q) (u : ∀ w, Q w → S w) : L.AE S := by
  obtain ⟨e,ce,he,v⟩ := h
  exact ⟨e,ce,he,fun w hw => u w (v w hw)⟩

theorem AE.le (h : L.AE Q) (n : Nat) (f g : Ω → Nat)
    (cf : Count L.lab f) (cg : Count L.lab g)
    (b : ∀ w, f w ≤ n) (u : ∀ w, Q w → f w ≤ g w) : L.E f ≤ L.E g := by
  obtain ⟨e,ce,he,v⟩ := h
  have a := L.mono f (fun w => g w + n * e w) cf (.plus cg (.scale n ce)) (by
    intro w
    by_cases z : e w = 0
    · exact Nat.le_trans (u w (v w z)) (Nat.le_add_right ..)
    · have := Nat.mul_le_mul_left n (show 1 ≤ e w by omega)
      have := b w
      omega)
  rw [L.add _ _ cg (.scale n ce), L.scaleZero n e ce he] at a
  grind

theorem AE.eq (h : L.AE Q) (n : Nat) (f g : Ω → Nat)
    (cf : Count L.lab f) (cg : Count L.lab g)
    (b : ∀ w, f w ≤ n) (c : ∀ w, g w ≤ n) (u : ∀ w, Q w → f w = g w) :
    L.E f = L.E g := by
  have := h.le n f g cf cg b (fun w hw => Nat.le_of_eq (u w hw))
  have := h.le n g f cg cf c (fun w hw => Nat.le_of_eq (u w hw).symm)
  grind

theorem tight (f g : Ω → Nat) (cf : Count L.lab f) (cg : Count L.lab g)
    (le : ∀ w, f w ≤ g w) (h : L.E f = L.E g) :
    L.AE (fun w => f w = g w) := by
  refine ⟨fun w => g w - f w, .sub cg cf, ?_, fun w he => by change g w - f w = 0 at he; have := le w; omega⟩
  have t := L.add (fun w => g w - f w) f (.sub cg cf) cf
  simp only [Nat.sub_add_cancel (le _)] at t
  grind

theorem missing (h : L.p A i = 0) : L.AE (fun w => L.lab A w ≠ i) := by
  refine ⟨fun w => hit (L.lab A w) i, .oneSite A i, h, ?_⟩
  intro w he hi
  simp [hit, hi] at he

def Three (i j k : Color) := i ≠ j ∧ i ≠ k ∧ j ≠ k

theorem Three.cases : ∀ {i j k}, Three i j k → ∀ x : Color, x = i ∨ x = j ∨ x = k := by
  unfold Three
  decide +kernel

variable (L)
theorem total (A : X) (t : Three i j k) : L.p A i + L.p A j + L.p A k = 1 := by
  unfold p
  rw [← L.add _ _ (.oneSite A i) (.oneSite A j),
      ← L.add _ _ (.plus (.oneSite A i) (.oneSite A j)) (.oneSite A k), ← L.unit]
  congr 1
  funext w
  have := t.cases (L.lab A w)
  unfold Three at t
  unfold hit
  grind

theorem agree (ab : A ≠ B) :
    L.E (fun w => hit (L.lab A w) (L.lab B w)) =
    L.p A 0 * L.p B 0 + L.p A 1 * L.p B 1 + L.p A 2 * L.p B 2 := by
  have h : ∀ a b : Color, hit a b = pair a b 0 0 + pair a b 1 1 + pair a b 2 2 := by
    decide +kernel
  simp (disch := round_count) only [h, L.add, L.independent ab]

/-- The four triples, in any order. -/
def Safe (A B C : X) :=
  (∀ w, L.lab A w = L.lab B w → L.lab A w ≠ L.lab C w) ∧
  (∀ i, 2 * L.p A i = 1 → 2 * L.p B i = 1 → 2 * L.p C i ≠ 1)

structure Rect (A B C D : X) : Prop where
  ab : A ≠ B
  ac : A ≠ C
  ad : A ≠ D
  bc : B ≠ C
  bd : B ≠ D
  cd : C ≠ D
  abc : L.Safe A B C
  abd : L.Safe A B D
  acd : L.Safe A C D
  bcd : L.Safe B C D

variable {L}
theorem Safe.swap (h : L.Safe A B C) : L.Safe B A C := by unfold Safe at *; grind
theorem Safe.rev (h : L.Safe A B C) : L.Safe A C B := by unfold Safe at *; grind
theorem Rect.swap (r : L.Rect A B C D) : L.Rect B A C D :=
  ⟨Ne.symm r.ab,r.bc,r.bd,r.ac,r.ad,r.cd,r.abc.swap,r.abd.swap,r.bcd,r.acd⟩
theorem Rect.mid (r : L.Rect A B C D) : L.Rect A C B D :=
  ⟨r.ac,r.ab,r.ad,Ne.symm r.bc,r.cd,r.bd,r.abc.rev,r.acd,r.abd,r.bcd.swap⟩
theorem Rect.last (r : L.Rect A B C D) : L.Rect A B D C :=
  ⟨r.ab,r.ad,r.ac,r.bd,r.bc,Ne.symm r.cd,r.abd,r.abc,r.acd.rev,r.bcd.rev⟩
theorem Rect.flip (r : L.Rect A B C D) : L.Rect C D A B :=
  r.mid.swap.last.mid

theorem Rect.atMost (r : L.Rect A B C D) (i : Color) (w : Ω) :
    pair (L.lab A w) (L.lab B w) i i + pair (L.lab A w) (L.lab C w) i i +
      pair (L.lab A w) (L.lab D w) i i ≤ hit (L.lab A w) i := by
  have := r.abc.1 w
  have := r.abd.1 w
  have := r.acd.1 w
  unfold pair hit
  grind

/-- With just one positive entry needed. -/
theorem Rect.bound (r : L.Rect A B C D) (h : 0 < L.p A i) :
    L.p B i + L.p C i + L.p D i ≤ 1 := by
  have m := L.mono _ _ (by round_count) (by round_count) (r.atMost i)
  simp (disch := round_count) only [L.add, L.independent r.ab, L.independent r.ac, L.independent r.ad] at m
  change _ ≤ L.p A i at m
  by_cases b : 0 < L.p B i + L.p C i + L.p D i - 1
  · have := OrderedRing.mul_pos h b
    grind
  grind

theorem std : Three 0 1 2 := by unfold Three; decide


theorem Rect.sum (r : L.Rect A B C D) (a : L.Full A) (i : Color) :
    L.p B i + L.p C i + L.p D i = 1 := by
  have := r.bound (a 0)
  have := r.bound (a 1)
  have := r.bound (a 2)
  have := L.total B std
  have := L.total C std
  have := L.total D std
  have := std.cases i
  grind

def Repeats (A B C D : X) (w : Ω) :=
  occurs (L.lab A w) (L.lab B w) (L.lab C w) (L.lab D w) = 1

theorem Rect.tight (r : L.Rect A B C D) (a : L.Full A) (i : Color) :
    L.AE (fun w => L.lab A w = i → L.Repeats A B C D w) := by
  have h := Law.tight (L := L) _ _ (by round_count) (by round_count) (r.atMost i) (by
    simp (disch := round_count) only [L.add, L.independent r.ab, L.independent r.ac, L.independent r.ad]
    change _ = L.p A i
    have := r.sum a i
    grind)
  apply h.imp
  intro w he hi
  unfold Repeats occurs
  simp only [pair,hit,hi,true_and,ite_true] at he ⊢
  simpa only [eq_comm] using he


theorem Rect.repeatAE (r : L.Rect A B C D) (a : L.Full A) :
    L.AE (L.Repeats A B C D) := by
  apply ((r.tight a 0).and ((r.tight a 1).and (r.tight a 2))).imp
  intro w h
  have := std.cases (L.lab A w)
  grind


theorem Rect.same (r : L.Rect A B C D) (a : L.Full A) (b : L.Full B) :
    L.p B = L.p A := by
  funext i
  have := r.sum a i
  have := r.swap.sum b i
  grind


theorem Rect.threeFull (r : L.Rect A B C D) (a : L.Full A) (b : L.Full B) (c : L.Full C) :
    L.Uniform A := by
  have e := (r.repeatAE a).and ((r.swap.repeatAE b).and (r.mid.swap.repeatAE c))
  have h := e.eq 3 (fun w => hit (L.lab A w) (L.lab B w) +
    hit (L.lab B w) (L.lab C w) + hit (L.lab C w) (L.lab A w)) (fun _ => 1)
    (by round_count) (by round_count)
    (by intro w; unfold hit; grind) (by intro w; decide) (by
      intro w t
      exact (three _ _ _ _ t.1 t.2.1 t.2.2).2.2)
  simp (disch := round_count) only [L.add,L.agree r.ab,L.agree r.bc,L.agree (Ne.symm r.ac),
    r.same a b, r.mid.same a c, L.unit] at h
  have u := uniform _ _ _ (L.total A std) (by grind)
  intro i
  have := std.cases i
  grind

#print axioms Rect.sum
#print axioms Rect.repeatAE
#print axioms Rect.threeFull
end Law
end TriangleRound
