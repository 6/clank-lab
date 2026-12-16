import Presentation

/-!
# The Corran–Picantin quotient for the four signed generators

The relators below use the word indices and sign
convention of `Presentation`. Atoms, coatoms and the distinguished delta
are then defined by their words.
-/

namespace Marin

/-- The generating word equations, including cancellation in both sign orders. -/
inductive Relator : Word → Word → Prop where
  | cancel (i : Fin 4) (b : Bool) : Relator [(i,b),(i,!b)] []
  | braid (i : Fin 4) (h : i ≠ 0) :
      Relator [(0,true),(i,true),(0,true)] [(i,true),(0,true),(i,true)]
  | eqVU : Relator [(2,true),(1,true)] [(3,true),(2,true)]
  | eqTV : Relator [(2,true),(1,true)] [(1,true),(3,true)]

/-- The equivalence closure of the relators, closed under word concatenation. -/
inductive WordCongr : Word → Word → Prop where
  | rel {u v} : Relator u v → WordCongr u v
  | refl (w) : WordCongr w w
  | symm {u v} : WordCongr u v → WordCongr v u
  | trans {u v w} : WordCongr u v → WordCongr v w → WordCongr u w
  | append {u v s t} : WordCongr u v → WordCongr s t → WordCongr (u ++ s) (v ++ t)

/-- Every concatenation congruence containing the relators contains `WordCongr`. -/
theorem WordCongr.least (r : Word → Word → Prop) (equiv : Equivalence r)
    (rel : ∀ {u v}, Relator u v → r u v)
    (append : ∀ {u v s t}, r u v → r s t → r (u ++ s) (v ++ t))
    {u v : Word} (h : WordCongr u v) : r u v := by
  induction h with
  | rel h => exact rel h
  | refl w => exact equiv.refl w
  | symm _ ih => exact equiv.symm ih
  | trans _ _ ih₁ ih₂ => exact equiv.trans ih₁ ih₂
  | append _ _ ih₁ ih₂ => exact append ih₁ ih₂

/-- The setoid determined by the generated concatenation congruence. -/
def braidSetoid : Setoid Word where
  r := WordCongr
  iseqv := ⟨WordCongr.refl, WordCongr.symm, WordCongr.trans⟩

/-- The group presented by the Corran–Picantin relations on signed words. -/
def Braid := Quotient braidSetoid

namespace Braid

/-- The class of a signed word. -/
def ofWord (w : Word) : Braid := Quotient.mk braidSetoid w

theorem ofWord_eq_iff {u v : Word} : ofWord u = ofWord v ↔ WordCongr u v :=
  ⟨Quotient.exact, @Quotient.sound Word braidSetoid u v⟩

theorem ofWord_rel {u v : Word} (h : Relator u v) : ofWord u = ofWord v :=
  ofWord_eq_iff.mpr (.rel h)

/-- The identity is the class of the empty word. -/
def one : Braid := ofWord []

/-- Multiplication concatenates representatives. -/
def mul (x y : Braid) : Braid :=
  Quotient.liftOn₂ x y (fun u v => ofWord (u ++ v))
    (fun _ _ _ _ h₁ h₂ => ofWord_eq_iff.mpr (.append h₁ h₂))

theorem ofWord_append (u v : Word) : ofWord (u ++ v) = mul (ofWord u) (ofWord v) :=
  rfl

theorem one_mul (x : Braid) : mul one x = x :=
  Quotient.inductionOn x (fun _ => rfl)

theorem mul_one (x : Braid) : mul x one = x :=
  Quotient.inductionOn x (fun w => congrArg ofWord (List.append_nil w))

theorem mul_assoc (x y z : Braid) : mul (mul x y) z = mul x (mul y z) :=
  Quotient.inductionOn x fun u =>
    Quotient.inductionOn y fun v =>
      Quotient.inductionOn z fun w => congrArg ofWord (List.append_assoc u v w)

private theorem inverseWord_cons (a : Letter) (w : Word) :
    inverseWord (a :: w) = inverseWord w ++ [(a.1, !a.2)] := by
  simp [inverseWord, List.reverse_cons, List.map_append]

private theorem word_mul_inverse (w : Word) :
    mul (ofWord w) (ofWord (inverseWord w)) = one := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [inverseWord_cons]
    change mul (mul (ofWord [a]) (ofWord w))
      (mul (ofWord (inverseWord w)) (ofWord [(a.1, !a.2)])) = one
    rw [mul_assoc, ← mul_assoc (ofWord w), ih, one_mul]
    exact ofWord_rel (.cancel a.1 a.2)

private theorem inverse_mul_word (w : Word) :
    mul (ofWord (inverseWord w)) (ofWord w) = one := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [inverseWord_cons]
    have cancel : mul (ofWord [(a.1, !a.2)]) (ofWord [a]) = one := by
      change ofWord [(a.1, !a.2), a] = ofWord []
      rcases a with ⟨i, b⟩
      cases b
      · exact ofWord_rel (.cancel i true)
      · exact ofWord_rel (.cancel i false)
    change mul (mul (ofWord (inverseWord w)) (ofWord [(a.1, !a.2)]))
      (mul (ofWord [a]) (ofWord w)) = one
    rw [mul_assoc, ← mul_assoc (ofWord [(a.1, !a.2)]), cancel, one_mul, ih]

private theorem inverse_unique {x left right : Braid}
    (hl : mul left x = one) (hr : mul x right = one) : left = right :=
  calc
    left = mul left one := (mul_one left).symm
    _ = mul left (mul x right) := congrArg (mul left) hr.symm
    _ = mul (mul left x) right := (mul_assoc left x right).symm
    _ = mul one right := congrArg (fun y => mul y right) hl
    _ = right := one_mul right

/-- Inversion reverses representatives and flips all signs. Uniqueness of
two-sided inverses makes this independent of the representative. -/
def inv : Braid → Braid :=
  Quotient.lift (fun w => ofWord (inverseWord w)) fun u v h =>
    inverse_unique (inverse_mul_word u) (by
      rw [ofWord_eq_iff.mpr h]
      exact word_mul_inverse v)

theorem inv_ofWord (w : Word) : inv (ofWord w) = ofWord (inverseWord w) :=
  rfl

theorem inv_mul (x : Braid) : mul (inv x) x = one :=
  Quotient.inductionOn x inverse_mul_word

theorem mul_inv (x : Braid) : mul x (inv x) = one :=
  Quotient.inductionOn x word_mul_inverse

/-- Natural powers multiply one more copy of the base on the right. -/
def natPow (x : Braid) : Nat → Braid
  | 0 => one
  | n+1 => mul (natPow x n) x

/-- Negative exponents use natural powers of the inverse. -/
def intPow (x : Braid) : Int → Braid
  | .ofNat n => natPow x n
  | .negSucc n => natPow (inv x) (n+1)

theorem intPow_one (x : Braid) : intPow x 1 = x :=
  one_mul x

private theorem intPow_neg_one (x : Braid) : intPow x (-1) = inv x :=
  one_mul (inv x)

private theorem intPow_succ (x : Braid) (i : Int) :
    intPow x (i+1) = mul (intPow x i) x := by
  cases i with
  | ofNat n =>
    rw [show Int.ofNat n + 1 = Int.ofNat (n+1) by rfl]
    rfl
  | negSucc n =>
    cases n with
    | zero =>
      change one = mul (mul one (inv x)) x
      rw [one_mul, inv_mul]
    | succ n =>
      rw [show Int.negSucc (n+1) + 1 = Int.negSucc n by omega]
      change natPow (inv x) (n+1) = mul (mul (natPow (inv x) (n+1)) (inv x)) x
      rw [mul_assoc, inv_mul, mul_one]

private theorem intPow_pred (x : Braid) (i : Int) :
    intPow x (i-1) = mul (intPow x i) (inv x) := by
  have step := intPow_succ x (i-1)
  rw [show i-1+1 = i by omega] at step
  rw [step, mul_assoc, mul_inv, mul_one]

/-- Addition of arbitrary integer exponents gives multiplication of powers. -/
theorem intPow_add (x : Braid) (i j : Int) :
    intPow x (i+j) = mul (intPow x i) (intPow x j) := by
  cases j with
  | ofNat n =>
    induction n with
    | zero =>
      change intPow x (i+0) = mul (intPow x i) one
      rw [Int.add_zero, mul_one]
    | succ n ih =>
      rw [show Int.ofNat (n+1) = Int.ofNat n + 1 by rfl]
      rw [← Int.add_assoc, intPow_succ, ih, mul_assoc, intPow_succ]
  | negSucc n =>
    induction n with
    | zero =>
      change intPow x (i + (-1)) = mul (intPow x i) (intPow x (-1))
      rw [show i + (-1) = i-1 by omega, intPow_pred, intPow_neg_one]
    | succ n ih =>
      rw [show Int.negSucc (n+1) = Int.negSucc n - 1 by omega]
      rw [show i + (Int.negSucc n - 1) = i + Int.negSucc n - 1 by omega]
      rw [intPow_pred, ih, mul_assoc, intPow_pred]

section Lift

variable {M : Type u}

/-- A multiplicative word map satisfying the relators descends to the quotient.
This applies to a word product of letter matrices using matrix multiplication. -/
def lift (f : Word → M) (op : M → M → M)
    (mapAppend : ∀ u v, f (u ++ v) = op (f u) (f v))
    (respects : ∀ {u v}, Relator u v → f u = f v) : Braid → M :=
  Quotient.lift f fun _ _ h =>
    WordCongr.least (fun u v => f u = f v)
      ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
      (fun h => respects h)
      (fun {u v s t} huv hst => by
        change f u = f v at huv
        change f s = f t at hst
        change f (u ++ s) = f (v ++ t)
        rw [mapAppend u s, mapAppend v t, huv, hst])
      h

variable (f : Word → M) (op : M → M → M)
variable (mapAppend : ∀ u v, f (u ++ v) = op (f u) (f v))
variable (respects : ∀ {u v}, Relator u v → f u = f v)

theorem lift_ofWord (w : Word) : lift f op mapAppend respects (ofWord w) = f w :=
  rfl

theorem lift_mul (x y : Braid) :
    lift f op mapAppend respects (mul x y) =
      op (lift f op mapAppend respects x) (lift f op mapAppend respects y) :=
  Quotient.inductionOn x fun u => Quotient.inductionOn y fun v => mapAppend u v

/-- The descended map is determined by the values on the identity and letters,
together with multiplicativity. -/
theorem lift_unique (g : Braid → M) (gOne : g one = f [])
    (gMul : ∀ x y, g (mul x y) = op (g x) (g y))
    (gLetter : ∀ a : Letter, g (ofWord [a]) = f [a]) :
    g = lift f op mapAppend respects := by
  funext x
  refine Quotient.inductionOn x ?_
  intro w
  change g (ofWord w) = f w
  induction w with
  | nil => exact gOne
  | cons a w ih =>
    change g (ofWord ([a] ++ w)) = f ([a] ++ w)
    rw [ofWord_append, gMul, gLetter, ih, mapAppend]

end Lift

private theorem eval_append {G : Type} (m : Model G) (u v : Word) :
    m.eval (u ++ v) = m.mul (m.eval u) (m.eval v) := by
  induction u with
  | nil => exact (m.one_mul _).symm
  | cons a u ih =>
    change m.mul (m.letter a) (m.eval (u ++ v)) =
      m.mul (m.mul (m.letter a) (m.eval u)) (m.eval v)
    rw [ih, m.assoc]

private theorem eval_relator {G : Type} {m : Model G} (h : Presented m)
    {u v : Word} (r : Relator u v) : m.eval u = m.eval v := by
  cases r with
  | cancel i b =>
    change m.mul (m.letter (i,b)) (m.mul (m.letter (i,!b)) m.one) = m.one
    rw [m.mul_one, h.inv]
  | braid i hi => exact h.braid i hi
  | eqVU => exact h.eqVU
  | eqTV => exact h.eqTV

/-- Evaluation in any presented model descends to the concrete braid group. -/
def liftPresented {G : Type} {m : Model G} (h : Presented m) : Braid → G :=
  lift m.eval m.mul (eval_append m) (fun r => eval_relator h r)

theorem liftPresented_ofWord {G : Type} {m : Model G} (h : Presented m) (w : Word) :
    liftPresented h (ofWord w) = m.eval w :=
  rfl

theorem liftPresented_one {G : Type} {m : Model G} (h : Presented m) :
    liftPresented h one = m.one :=
  rfl

theorem liftPresented_mul {G : Type} {m : Model G} (h : Presented m) (x y : Braid) :
    liftPresented h (mul x y) = m.mul (liftPresented h x) (liftPresented h y) :=
  lift_mul _ _ _ _ x y

end Braid

/-- The presented model uses the specified factor words and integer powers of delta. -/
def braid : Model Braid where
  one := Braid.one
  mul := Braid.mul
  one_mul := Braid.one_mul
  mul_one := Braid.mul_one
  assoc := Braid.mul_assoc
  letter a := Braid.ofWord [a]
  simple x := Braid.ofWord (if x.1 then deltaWord ++ inverseWord (atm x.2) else atm x.2)
  delta := Braid.intPow (Braid.ofWord deltaWord)
  power_zero := rfl
  power_add := Braid.intPow_add (Braid.ofWord deltaWord)

theorem braid_one : braid.one = Braid.ofWord [] :=
  rfl

/-- Evaluating any signed word in the concrete model returns its quotient class. -/
theorem braid_eval (w : Word) : braid.eval w = Braid.ofWord w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change Braid.mul (Braid.ofWord [a]) (braid.eval w) = Braid.ofWord (a :: w)
    rw [ih]
    rfl

/-- The quotient model satisfies the parent presentation, including its definitions. -/
theorem braid_presented : Presented braid where
  inv i b := Braid.ofWord_rel (.cancel i b)
  braid i hi := by
    simp only [braid_eval]
    exact Braid.ofWord_rel (.braid i hi)
  eqVU := by
    simp only [braid_eval]
    exact Braid.ofWord_rel .eqVU
  eqTV := by
    simp only [braid_eval]
    exact Braid.ofWord_rel .eqTV
  atom a := (braid_eval (atm a)).symm
  coatom a := (braid_eval (deltaWord ++ inverseWord (atm a))).symm
  delta := (Braid.intPow_one _).trans (braid_eval deltaWord).symm

end Marin
