import Std

/-! Hamilton circuits as spanning 2-regular graphs without bridges, and sign words. -/
namespace Alternating
set_option autoImplicit false
abbrev Rel (V : Type) := V → V → Prop
variable {V : Type}

def Pair (a b x y : V) := (x = a ∧ y = b) ∨ (x = b ∧ y = a)
def Cut (R : Rel V) (a b : V) : Rel V := fun x y => R x y ∧ ¬ Pair a b x y
def Pure (R : Rel V) (p : V → Prop) := ∀ ⦃x y⦄, R x y → p x = p y
def Flat (S p : V → Prop) := ∀ ⦃x y⦄, S x → S y → p x = p y
def Conn (S : V → Prop) (R : Rel V) := ∀ p, Pure R p → Flat S p
def Safe (R : Rel V) := ∀ a b p, R a b → Pure (Cut R a b) p → p a = p b

structure Factor (S : V → Prop) (R : Rel V) : Prop where
  sym : ∀ ⦃x y⦄, R x y → R y x
  mem : ∀ ⦃x y⦄, R x y → S x
  ne : ∀ ⦃x y⦄, R x y → x ≠ y
  two : ∀ ⦃x⦄, S x → ∃ y z, y ≠ z ∧ ∀ w, R x w ↔ w = y ∨ w = z
  safe : Safe R

structure Tour (S : V → Prop) (R : Rel V) : Prop extends Factor S R where
  conn : Conn S R

def Ham (S : V → Prop) (E : Rel V) := ∃ R, Tour S R ∧ ∀ ⦃x y⦄, R x y → E x y

/-- Number of marked sites among the first `m`. -/
def count {n : Nat} (u : Fin n → Bool) : Nat → Nat
  | 0 => 0
  | j+1 => count u j + if h : j < n then (u ⟨j,h⟩).toNat else 0

variable {n : Nat}
/-- Marked sites. -/
abbrev Marks (n : Nat) := Fin n → Bool
abbrev Sign (n : Nat) := Fin n → Bool
def Changes (x : Sign n) := count (fun i : Fin n =>
  if h : i.val+1 < n then x i ^^ x ⟨i.val+1,h⟩ else false) (n-1)
def Tope (k : Nat) (x : Sign n) := Changes x ≤ k
def Adj (x y : Sign n) := ∃ j : Fin n, ∀ i, y i = if i = j then !x i else x i


variable {W : Type} {S : V → Prop} {T : W → Prop} {R : Rel V} {E : Rel W}

theorem transfer (f : V → W) (g : W → V)
    (fo : ∀ x, S x → T (f x)) (go : ∀ y, T y → S (g y))
    (gf : ∀ x, S x → g (f x) = x) (fg : ∀ y, T y → f (g y) = y)
    (adj : ∀ x y, S x → S y → R x y → E (f x) (f y))
    (ham : Ham S R) : Ham T E := by
  obtain ⟨A,tour,fit⟩ := ham
  let B : Rel W := fun x y => T x ∧ T y ∧ A (g x) (g y)
  have back : ∀ ⦃x y⦄, A x y → B (f x) (f y) := by
    intro x y a
    have i := tour.mem a
    have j := tour.mem (tour.sym a)
    exact ⟨fo x i,fo y j,by rw [gf x i,gf y j]; exact a⟩
  refine ⟨B,⟨⟨fun {_ _} e => ⟨e.2.1,e.1,tour.sym e.2.2⟩,fun {_ _} e => e.1,
    fun {_ _} e d => tour.ne e.2.2 (congrArg g d),?_,?_⟩,?_⟩,?_⟩
  · intro x sx
    obtain ⟨u,v,ne,d⟩ := tour.two (go x sx)
    have u' := tour.mem (tour.sym ((d u).mpr (.inl rfl)))
    have v' := tour.mem (tour.sym ((d v).mpr (.inr rfl)))
    refine ⟨f u,f v,fun e => ne ((gf u u').symm.trans ((congrArg g e).trans (gf v v'))),?_⟩
    intro w
    constructor
    · intro e
      rw [← fg w e.2.1]
      rcases (d (g w)).mp e.2.2 with a|a
      · exact .inl (congrArg f a)
      exact .inr (congrArg f a)
    rintro (rfl|rfl)
    · exact ⟨sx,fo u u',by rw [gf u u']; exact (d u).mpr (.inl rfl)⟩
    exact ⟨sx,fo v v',by rw [gf v v']; exact (d v).mpr (.inr rfl)⟩
  · intro x y p e h
    have q : Pure (Cut A (g x) (g y)) (fun v => p (f v)) := by
      intro i j r
      have a := gf i (tour.mem r.1)
      have b := gf j (tour.mem (tour.sym r.1))
      have c := r.2
      exact h ⟨back r.1,by unfold Pair at *; grind⟩
    simpa only [fg x e.1,fg y e.2.1] using tour.safe _ _ _ e.2.2 q
  · intro p h x y sx sy
    have q : Pure A (fun v => p (f v)) := fun {_ _} r => h (back r)
    simpa only [fg x sx,fg y sy] using tour.conn _ q (go x sx) (go y sy)
  intro x y e
  simpa only [fg x e.1,fg y e.2.1] using
    adj _ _ (go x e.1) (go y e.2.1) (fit e.2.2)

end Alternating
