import FreeProduct
import Weighted
import Mathlib.Data.Fintype.Basic

/-! The counterexample to the weight-reducing version of the conjecture is Carvalho's
group `C₄ *_{C₂} S₃` itself. Diekert, Duncan and Miasnikov (Conjecture 3.7) record the
conjecture that these are equivalent for a finitely generated group: (1) it is plain,
(2) it has a finite confluent length-reducing presentation, (3) it has a finite confluent
weight-reducing presentation. Their alphabets are closed under inverses. Here each generator has a separate
inverse letter, and `not_weightImpliesPlain` proves that (3) does not imply (1).
Nothing here concerns (2). -/

namespace Amalgam
open Monoid Challenge

/-! ### The statements -/

/-- The rules present `G` on generators `(a, true)` and their formal inverses `(a, false)`. -/
def PresentsWithInverses {σ : Type} (R : Rules (σ × Bool)) (G : Type) [Group G] : Prop :=
  ∃ e : PresentedMonoid (fun u v => (u, v) ∈ R) ≃* G,
    ∀ a, e (PresentedMonoid.of _ (a, false)) = (e (PresentedMonoid.of _ (a, true)))⁻¹

/-- Assertion (3): a finite confluent weight-reducing presentation, on finitely many
generators, each with a separate inverse letter. -/
def HasWeightPresentation (G : Type) [Group G] : Prop :=
  ∃ (σ : Type) (_ : Finite σ) (R : Rules (σ × Bool)),
    WeightReducing R ∧ Confluent R ∧ PresentsWithInverses R G

/-- The implication from (3) to (1). -/
def WeightImpliesPlain : Prop :=
  ∀ (G : Type) [Group G], HasWeightPresentation G → IsPlain G

/-- Carvalho's group, the amalgam `C₄ *_{C₂} S₃`. -/
abbrev Carvalho : Type := PushoutI shared

/-- The three generators. -/
inductive Gen where
  | r | s | t
deriving DecidableEq

instance : Fintype Gen := ⟨{.r, .s, .t}, fun a => by cases a <;> decide⟩

/-- The six letters are the generators `r`, `s`, `t` and their formal inverses `R`, `S`, `T`. -/
abbrev Letter := Gen × Bool
@[match_pattern] abbrev r : Letter := (.r, true)
@[match_pattern] abbrev R : Letter := (.r, false)
@[match_pattern] abbrev s : Letter := (.s, true)
@[match_pattern] abbrev S : Letter := (.s, false)
@[match_pattern] abbrev t : Letter := (.t, true)
@[match_pattern] abbrev T : Letter := (.t, false)

/-- The thirteen rules, with `s = r²` and `R = r³`. -/
def table : List (List Letter × List Letter) :=
  [([r, r], [s]), ([r, s], [R]), ([r, R], []),
   ([s, r], [R]), ([s, s], []), ([s, R], [r]),
   ([R, r], []), ([R, s], [r]), ([R, R], [s]),
   ([t, t], []), ([t, s, t], [s, t, s]), ([S], [s]), ([T], [t])]

/-- The same rules, as words of the free monoid. -/
def rules : Rules Letter := table

/-- The weights: `r`, `R` and `s` have weight one, `S` and `t` two, and `T` three. -/
def weight : Letter → ℕ
  | r | R | s => 1
  | S | t => 2
  | T => 3

/-- Every rule lowers the weight, the rules are confluent, and they present Carvalho's
group with `R`, `S`, `T` inverse to `r`, `s`, `t`. The group is not plain. -/
def Answer : Prop :=
  (∀ a, 0 < weight a) ∧
  (∀ u v, (u, v) ∈ rules → (v.toList.map weight).sum < (u.toList.map weight).sum) ∧
  Confluent rules ∧ PresentsWithInverses rules Carvalho ∧ ¬ IsPlain Carvalho

/-! ### Confluence -/

abbrev W := List Letter

def sys : System Letter where
  rules := table
  weight := weight
  lowers := by decide

theorem checked : sys.check = true := by decide +kernel

abbrev Rel (u v : FreeMonoid Letter) : Prop := (u, v) ∈ rules
abbrev M := PresentedMonoid Rel
def mk : FreeMonoid Letter →* M := PresentedMonoid.mk Rel

theorem mk_reduce {u v : W} (h : sys.joins u v = true) : mk u = mk v := System.mk_eq (S := sys) h

/-! ### The isomorphism -/

def cyclicWord (c : ZMod 4) : W := match c with
  | 0 => []
  | 1 => [r]
  | 2 => [s]
  | 3 => [R]

def cyclicMap : Multiplicative (ZMod 4) →* M where
  toFun c := mk (cyclicWord c.toAdd)
  map_one' := rfl
  map_mul' c d := by
    have h : ∀ c d : ZMod 4,
        sys.joins (cyclicWord (c + d)) (cyclicWord c ++ cyclicWord d) = true := by
      decide +kernel
    exact (mk_reduce (h c.toAdd d.toAdd)).trans (map_mul mk _ _)

def symmetricWord (g : Equiv.Perm (Fin 3)) : W :=
  if g = 1 then [] else if g = Equiv.swap 0 1 then [s] else if g = Equiv.swap 1 2 then [t]
  else if g = Equiv.swap 0 1 * Equiv.swap 1 2 then [s, t]
  else if g = Equiv.swap 1 2 * Equiv.swap 0 1 then [t, s] else [s, t, s]

def symmetricMap : Equiv.Perm (Fin 3) →* M where
  toFun g := mk (symmetricWord g)
  map_one' := rfl
  map_mul' g h := by
    have k : ∀ g h : Equiv.Perm (Fin 3),
        sys.joins (symmetricWord (g * h)) (symmetricWord g ++ symmetricWord h) = true := by
      decide +kernel
    exact (mk_reduce (k g h)).trans (map_mul mk _ _)

def factorMap : ∀ b, Factor b →* M
  | false => cyclicMap
  | true => symmetricMap

def fromGroup : Carvalho →* M :=
  PushoutI.lift factorMap (cyclicMap.comp toCyclic) (by
    have h : ∀ c : Multiplicative (ZMod 2),
        symmetricWord (toSymmetric c) = cyclicWord (toCyclic c).toAdd := by decide
    intro b
    cases b
    · rfl
    · exact MonoidHom.ext fun c => congrArg mk (h c))

def cyc (c : ZMod 4) : Carvalho := PushoutI.of (φ := shared) false (Multiplicative.ofAdd c)
def sym (g : Equiv.Perm (Fin 3)) : Carvalho := PushoutI.of (φ := shared) true g

theorem cyc_mul (c d : ZMod 4) : cyc c * cyc d = cyc (c + d) :=
  (map_mul (PushoutI.of (φ := shared) false) _ _).symm
theorem cyc_zero : cyc 0 = 1 := map_one (PushoutI.of (φ := shared) false)
theorem sym_mul (g h : Equiv.Perm (Fin 3)) : sym g * sym h = sym (g * h) :=
  (map_mul (PushoutI.of (φ := shared) true) _ _).symm
theorem sym_one : sym 1 = 1 := map_one (PushoutI.of (φ := shared) true)

theorem cyc_two : cyc 2 = sym (Equiv.swap 0 1) := by
  have h₁ : toCyclic (Multiplicative.ofAdd 1) = Multiplicative.ofAdd 2 := by decide
  have h₂ : toSymmetric (Multiplicative.ofAdd 1) = Equiv.swap 0 1 := by decide
  have h : PushoutI.of (φ := shared) false (toCyclic (Multiplicative.ofAdd 1)) =
      PushoutI.of (φ := shared) true (toSymmetric (Multiplicative.ofAdd 1)) :=
    (PushoutI.of_apply_eq_base shared false _).trans
      (PushoutI.of_apply_eq_base shared true _).symm
  rw [h₁, h₂] at h
  exact h

def letterMap : Letter → Carvalho
  | r => cyc 1
  | s => cyc 2
  | R => cyc 3
  | S => cyc 2
  | t | T => sym (Equiv.swap 1 2)

theorem respects : ∀ u v, Rel u v → FreeMonoid.lift letterMap u = FreeMonoid.lift letterMap v := by
  have key : ∀ a ∈ table, (a.1.map letterMap).prod = (a.2.map letterMap).prod := by
    intro a ha
    simp only [table, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    iterate 9
      · refine Eq.trans (b := _ * (_ * 1)) rfl ?_
        first
        | exact (mul_assoc _ _ _).symm.trans ((mul_one _).trans ((cyc_mul _ _).trans cyc_zero))
        | exact (mul_assoc _ _ _).symm.trans (congrArg (· * 1) (cyc_mul _ _))
    · refine Eq.trans (b := _ * (_ * 1)) rfl ?_
      refine (mul_assoc _ _ _).symm.trans ((mul_one _).trans ((sym_mul _ _).trans ?_))
      exact (congrArg sym (by decide)).trans sym_one
    · change sym _ * (cyc 2 * (sym _ * 1)) = cyc 2 * (sym _ * (cyc 2 * 1))
      rw [cyc_two, mul_one, mul_one, sym_mul, sym_mul, sym_mul, sym_mul]
      exact congrArg sym (by decide)
    · rfl
    · rfl
  intro u v h
  exact (FreeMonoid.lift_apply letterMap u).trans
    ((key (u, v) h).trans (FreeMonoid.lift_apply letterMap v).symm)

def toGroup : M →* Carvalho := PresentedMonoid.lift letterMap respects

theorem toGroup_mk (u : W) : toGroup (mk u) = (u.map letterMap).prod := FreeMonoid.lift_apply _ _

theorem to_from : toGroup.comp fromGroup = .id _ := by
  refine PushoutI.hom_ext_nonempty fun b => MonoidHom.ext fun g => ?_
  cases b
  · change toGroup (mk (cyclicWord g)) = cyc g
    rw [toGroup_mk]
    have h : ∀ c : ZMod 4, ((cyclicWord c).map letterMap).prod = cyc c := by
      intro c
      fin_cases c
      · exact cyc_zero.symm
      · exact mul_one _
      · exact mul_one _
      · exact mul_one _
    exact h g
  · change toGroup (mk (symmetricWord g)) = sym g
    rw [toGroup_mk]
    have h : ∀ g : Equiv.Perm (Fin 3), g = 1 ∨ g = Equiv.swap 0 1 ∨ g = Equiv.swap 1 2 ∨
        g = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ g = Equiv.swap 1 2 * Equiv.swap 0 1 ∨
        g = Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 := by decide
    have hs : letterMap s = sym (Equiv.swap 0 1) := cyc_two
    rcases h g with rfl | rfl | rfl | rfl | rfl | rfl
    · exact sym_one.symm
    · exact (mul_one _).trans hs
    · exact mul_one _
    · change letterMap s * (letterMap t * 1) = _
      rw [mul_one, hs]; exact sym_mul _ _
    · change letterMap t * (letterMap s * 1) = _
      rw [mul_one, hs]; exact sym_mul _ _
    · change letterMap s * (letterMap t * (letterMap s * 1)) = _
      rw [mul_one, hs, ← mul_assoc]
      exact (congrArg (· * _) (sym_mul _ _)).trans (sym_mul _ _)

theorem from_to : fromGroup.comp toGroup = .id _ := by
  refine PresentedMonoid.ext _ fun a => ?_
  change fromGroup (letterMap a) = mk [a]
  match a with
  | r | R | s | t => rfl
  | S => exact mk_reduce (u := [s]) (v := [S]) (by decide +kernel)
  | T => exact mk_reduce (u := [t]) (v := [T]) (by decide +kernel)

def equiv : M ≃* Carvalho := toGroup.toMulEquiv fromGroup from_to to_from

/-! ### The group is not plain -/

/-- Alternating words in `r` and `t`, and the one-letter words `r`, `s` and `t`. -/
def Alternating (w : W) : Prop :=
  (∀ a ∈ w, a.2 = true) ∧
    List.IsChain (fun a b => (a = r ∧ b = t) ∨ (a = t ∧ b = r)) w

instance (w : W) : Decidable (Alternating w) := by unfold Alternating; infer_instance

theorem irreducible {w v : W} (hw : Alternating w) : ¬ sys.Step w v := by
  intro h
  cases h with
  | atRule p q a ha =>
    have k : ∀ a ∈ sys.rules, ¬ Alternating a.1 := by decide
    have i : a.1 <:+: p ++ (a.1 ++ q) := ⟨p, q, List.append_assoc _ _ _⟩
    exact k a ha ⟨fun c hc => hw.1 c (i.subset hc), hw.2.infix i⟩

theorem fixed {w v : W} (hw : Alternating w) (h : sys.Red w v) : v = w := by
  cases h with
  | refl => rfl
  | cons h _ => exact absurd h (irreducible hw)

def pow : ℕ → W
  | 0 => []
  | n + 1 => r :: t :: pow n

theorem pow_alternating (n) : Alternating (pow n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    cases n with
    | zero => decide
    | succ n =>
      refine ⟨?_, .cons_cons (.inl ⟨rfl, rfl⟩) (.cons_cons (.inr ⟨rfl, rfl⟩) ih.2)⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · rfl
      rcases List.mem_cons.mp ha with rfl | ha
      · rfl
      exact ih.1 a ha

theorem mk_ne {u v : W} (hu : Alternating u) (hv : Alternating v) (h : u ≠ v) : mk u ≠ mk v := by
  intro e
  obtain ⟨z, a, b⟩ := System.join_of_mk (S := sys) checked e
  exact h ((fixed hu a).symm.trans (fixed hv b))

theorem infinite_order : ¬ IsOfFinOrder (mk [r, t]) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, h⟩
  have e (n : ℕ) : mk [r, t] ^ n = mk (pow n) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', ih]; exact (map_mul mk _ _).symm
  rw [e] at h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact mk_ne (pow_alternating (k + 1)) (v := []) (by decide) (by simp [pow]) h

theorem not_plain : ¬ IsPlain Carvalho := by
  rintro ⟨m, n, H, _, hH, ⟨e⟩⟩
  let f : M ≃* Coprod (CoprodI H) (FreeGroup (Fin n)) := equiv.trans e
  have red {u v : W} (h : sys.joins u v = true) : f (mk u) = f (mk v) := congrArg f (mk_reduce h)
  have mul (u v : W) : f (mk u) * f (mk v) = f (mk (u ++ v)) :=
    (map_mul f _ _).symm.trans (congrArg f (map_mul mk _ _).symm)
  have one : f (mk []) = 1 := map_one f
  have h := FreeProduct.finite_order (r := f (mk [r])) (s := f (mk [s])) (t := f (mk [t]))
    (fun h => mk_ne (u := [s]) (v := []) (by decide) (by decide) (by decide)
      (f.injective (h.trans one.symm)))
    (by rw [mul, ← one]; exact red (by decide +kernel))
    (by rw [mul, mul]; exact red (by decide +kernel))
    (by rw [mul, ← one]; exact red (by decide +kernel))
    (by rw [mul, mul, mul, mul]; exact red (by decide +kernel))
  rw [mul] at h
  exact infinite_order ((f.injective.isOfFinOrder_iff (f := f.toMonoidHom)).mp h)

/-! ### The results -/

theorem inverses : ∀ a : Gen, mk [(a, false)] * mk [(a, true)] = 1 := by
  have h : ∀ a : Gen, sys.joins [(a, false), (a, true)] [] = true := by decide +kernel
  exact fun a => (map_mul mk _ _).symm.trans (mk_reduce (h a))

theorem presents : PresentsWithInverses rules Carvalho :=
  ⟨equiv, fun a => eq_inv_of_mul_eq_one_left
    ((map_mul equiv _ _).symm.trans ((congrArg equiv (inverses a)).trans (map_one equiv)))⟩

theorem answer : Answer :=
  ⟨by decide, fun u v h => sys.lowers (u, v) h, System.challenge_confluent checked,
    presents, not_plain⟩

theorem not_weightImpliesPlain : ¬ WeightImpliesPlain := fun h =>
  not_plain (h Carvalho ⟨Gen, inferInstance, rules, ⟨weight, answer.1, answer.2.1⟩,
    answer.2.2.1, answer.2.2.2.1⟩)

/-- info: 'Amalgam.answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms answer

/-- info: 'Amalgam.not_weightImpliesPlain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_weightImpliesPlain

end Amalgam
