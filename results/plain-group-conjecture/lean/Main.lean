import Challenge
import FreeProduct
import Rewriting
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Relation

/-! The rewriting system presents the group, and the group is not plain.
`answer`, `not_conjecture` and `not_weightConjecture` prove the statements in `Challenge.lean`.
`no_inverse_letter` at the end says that no letter is an inverse of `x` or of `y`. -/

namespace Counterexample
open Monoid Challenge Letter

/-! ### From words to the presented monoid -/

abbrev Rel (u v : FreeMonoid Letter) : Prop := (u, v) ∈ (rules : List (W × W))
abbrev M := PresentedMonoid Rel
def mk : FreeMonoid Letter →* M := PresentedMonoid.mk Rel

theorem Red.mk_eq {u v : W} (h : Red u v) : mk u = mk v := by
  induction h with
  | refl => rfl
  | cons h _ ih =>
    refine Eq.trans ?_ ih
    cases h with
    | atRule p q a ha =>
      have e : mk a.1 = mk a.2 := PresentedMonoid.mk_eq_mk_of_rel ha
      calc mk (p ++ (a.1 ++ q)) = mk p * (mk a.1 * mk q) :=
            (map_mul mk _ _).trans (congrArg _ (map_mul mk _ _))
        _ = mk p * (mk a.2 * mk q) := by rw [e]
        _ = mk (p ++ (a.2 ++ q)) :=
            ((map_mul mk _ _).trans (congrArg _ (map_mul mk _ _))).symm

theorem Join.mk_eq {u v : W} (h : Join u v) : mk u = mk v := by
  obtain ⟨_, a, b⟩ := h
  exact a.mk_eq.trans b.mk_eq.symm

theorem conv_of_mk {u v : W} (h : mk u = mk v) : Conv u v := by
  have h' : ConGen.Rel Rel u v := PresentedMonoid.mk_eq_mk_iff.mp h
  clear h
  induction h' with
  | of u v h => exact .step (by simpa using Step.atRule [] [] (u, v) h)
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik
  | @mul a b c d _ _ ih ik =>
    have h₁ := ih.ctx [] c
    have h₂ := ik.ctx b []
    simp only [List.nil_append, List.append_nil] at h₁ h₂
    exact h₁.trans h₂

/-- Words that reduce to the same word give equal elements. -/
theorem mk_reduce {u v : W} (h : joins u v = true) : mk u = mk v := (joins_ok h).mk_eq

/-! ### The map from the group -/

def cyclicWord (c : ZMod 4) : W := match c with
  | 0 => []
  | 1 => [r]
  | 2 => [s]
  | 3 => [R]

def cyclicMap : Multiplicative (ZMod 4) →* M where
  toFun c := mk (cyclicWord c.toAdd)
  map_one' := rfl
  map_mul' c d := by
    have h : ∀ c d : ZMod 4, joins (cyclicWord (c + d)) (cyclicWord c ++ cyclicWord d) = true := by
      decide +kernel
    exact (mk_reduce (h c.toAdd d.toAdd)).trans (map_mul mk _ _)

/-- `s` is the transposition `(0 1)` and `xy` is `(1 2)`. -/
def symmetricWord (g : Equiv.Perm (Fin 3)) : W :=
  if g = 1 then [] else if g = Equiv.swap 0 1 then [s] else if g = Equiv.swap 1 2 then [x, y]
  else if g = Equiv.swap 0 1 * Equiv.swap 1 2 then [s, x, y]
  else if g = Equiv.swap 1 2 * Equiv.swap 0 1 then [x, y, s] else [s, x, y, s]

def symmetricMap : Equiv.Perm (Fin 3) →* M where
  toFun g := mk (symmetricWord g)
  map_one' := rfl
  map_mul' g h := by
    have k : ∀ g h : Equiv.Perm (Fin 3),
        joins (symmetricWord (g * h)) (symmetricWord g ++ symmetricWord h) = true := by
      decide +kernel
    exact (mk_reduce (k g h)).trans (map_mul mk _ _)

def xUnit : Mˣ where
  val := mk [x]
  inv := mk [y, x, y]
  val_inv := (map_mul mk _ _).symm.trans (mk_reduce (u := [x, y, x, y]) (v := []) (by decide +kernel))
  inv_val := (map_mul mk _ _).symm.trans (mk_reduce (u := [y, x, y, x]) (v := []) (by decide +kernel))

def factorMap : ∀ b, Factor b →* M
  | false => cyclicMap
  | true => symmetricMap

def amalgamMap : PushoutI shared →* M :=
  PushoutI.lift factorMap (cyclicMap.comp toCyclic) (by
    have h : ∀ c : Multiplicative (ZMod 2),
        symmetricWord (toSymmetric c) = cyclicWord (toCyclic c).toAdd := by decide
    intro b
    cases b
    · rfl
    · exact MonoidHom.ext fun c => congrArg mk (h c))

def fromGroup : Example →* M :=
  Coprod.lift amalgamMap ((Units.coeHom M).comp (zpowersHom Mˣ xUnit))

/-! ### The map to the group -/

def cyc (c : ZMod 4) : Example :=
  Coprod.inl (PushoutI.of (φ := shared) false (Multiplicative.ofAdd c))
def sym (g : Equiv.Perm (Fin 3)) : Example := Coprod.inl (PushoutI.of (φ := shared) true g)
def z : Example := Coprod.inr (Multiplicative.ofAdd 1)

theorem cyc_mul (c d : ZMod 4) : cyc c * cyc d = cyc (c + d) := by
  unfold cyc
  rw [← map_mul]
  exact congrArg _ (map_mul (PushoutI.of (φ := shared) false) _ _).symm

theorem cyc_zero : cyc 0 = 1 :=
  (congrArg _ (map_one (PushoutI.of (φ := shared) false))).trans (map_one _)

theorem sym_mul (g h : Equiv.Perm (Fin 3)) : sym g * sym h = sym (g * h) := by
  unfold sym
  rw [← map_mul]
  exact congrArg _ (map_mul (PushoutI.of (φ := shared) true) _ _).symm

theorem sym_one : sym 1 = 1 :=
  (congrArg _ (map_one (PushoutI.of (φ := shared) true))).trans (map_one _)

/-- The amalgamation. -/
theorem cyc_two : cyc 2 = sym (Equiv.swap 0 1) := by
  have h₁ : toCyclic (Multiplicative.ofAdd 1) = Multiplicative.ofAdd 2 := by decide
  have h₂ : toSymmetric (Multiplicative.ofAdd 1) = Equiv.swap 0 1 := by decide
  have h : PushoutI.of (φ := shared) false (toCyclic (Multiplicative.ofAdd 1)) =
      PushoutI.of (φ := shared) true (toSymmetric (Multiplicative.ofAdd 1)) :=
    (PushoutI.of_apply_eq_base shared false _).trans
      (PushoutI.of_apply_eq_base shared true _).symm
  rw [h₁, h₂] at h
  exact congrArg Coprod.inl h

theorem z_cancel (g : Example) : z * (z⁻¹ * g) = g := mul_inv_cancel_left z g
theorem z_cancel' (g : Example) : z⁻¹ * (z * g) = g := inv_mul_cancel_left z g
theorem z_inv_mul : z⁻¹ * z = 1 := inv_mul_cancel z

def letterMap : Letter → Example
  | r => cyc 1
  | s => cyc 2
  | R => cyc 3
  | x => z
  | y => z⁻¹ * sym (Equiv.swap 1 2)

theorem xy_map : letterMap x * letterMap y = sym (Equiv.swap 1 2) := z_cancel _

theorem respects : ∀ u v, Rel u v → FreeMonoid.lift letterMap u = FreeMonoid.lift letterMap v := by
  have t2 : sym (Equiv.swap 1 2) * sym (Equiv.swap 1 2) = 1 := by
    rw [sym_mul, ← sym_one]; congr 1; decide
  have braid : sym (Equiv.swap 1 2) * cyc 2 * sym (Equiv.swap 1 2) =
      cyc 2 * sym (Equiv.swap 1 2) * cyc 2 := by
    rw [cyc_two, sym_mul, sym_mul, sym_mul, sym_mul]; congr 1; decide
  have c₁ : (1 + 1 : ZMod 4) = 2 := by decide
  have c₂ : (1 + 2 : ZMod 4) = 3 := by decide
  have c₃ : (1 + 3 : ZMod 4) = 0 := by decide
  have c₄ : (2 + 1 : ZMod 4) = 3 := by decide
  have c₅ : (2 + 2 : ZMod 4) = 0 := by decide
  have c₆ : (2 + 3 : ZMod 4) = 1 := by decide
  have c₇ : (3 + 1 : ZMod 4) = 0 := by decide
  have c₈ : (3 + 2 : ZMod 4) = 1 := by decide
  have c₉ : (3 + 3 : ZMod 4) = 2 := by decide
  have key : ∀ a ∈ rules, (a.1.map letterMap).prod = (a.2.map letterMap).prod := ?_
  · intro u v h
    exact (FreeMonoid.lift_apply letterMap u).trans
      ((key (u, v) h).trans (FreeMonoid.lift_apply letterMap v).symm)
  intro a ha
  simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  iterate 9
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, letterMap,
        cyc_mul, c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, cyc_zero]
  · calc _ = (letterMap x * letterMap y) * (letterMap x * letterMap y) := by simp [mul_assoc]
      _ = _ := by rw [xy_map, t2]; rfl
  · calc _ = z⁻¹ * (sym (Equiv.swap 1 2) * sym (Equiv.swap 1 2)) * z := by
          simp [letterMap, mul_assoc, z_cancel]
      _ = _ := by rw [t2, mul_one, z_inv_mul]; rfl
  · calc _ = (letterMap x * letterMap y) * cyc 2 * (letterMap x * letterMap y) := by
          simp [letterMap, mul_assoc]
      _ = cyc 2 * (letterMap x * letterMap y) * cyc 2 := by rw [xy_map, braid]
      _ = _ := by simp [letterMap, mul_assoc]

def toGroup : M →* Example := PresentedMonoid.lift letterMap respects

theorem toGroup_mk (u : W) : toGroup (mk u) = (u.map letterMap).prod := FreeMonoid.lift_apply _ _

/-! ### The two maps are inverse -/

theorem to_from : toGroup.comp fromGroup = .id _ := by
  refine Coprod.hom_ext (PushoutI.hom_ext_nonempty fun b => MonoidHom.ext fun g => ?_)
    (MonoidHom.ext_mint ?_)
  · cases b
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
      have t := xy_map
      rcases h g with rfl | rfl | rfl | rfl | rfl | rfl
      · exact sym_one.symm
      · exact (mul_one _).trans hs
      · change letterMap x * (letterMap y * 1) = _
        rw [mul_one, t]
      · change letterMap s * (letterMap x * (letterMap y * 1)) = _
        rw [mul_one, t, hs, sym_mul]
      · change letterMap x * (letterMap y * (letterMap s * 1)) = _
        rw [mul_one, ← mul_assoc, t, hs, sym_mul]
      · change letterMap s * (letterMap x * (letterMap y * (letterMap s * 1))) = _
        rw [mul_one, ← mul_assoc (letterMap x), t, hs, sym_mul, sym_mul, mul_assoc]
  · change toGroup ((xUnit ^ (1 : ℤ) : Mˣ) : M) = z
    rw [zpow_one]
    exact (toGroup_mk [x]).trans (mul_one _)

theorem from_cyc (c : ZMod 4) : fromGroup (cyc c) = mk (cyclicWord c) := rfl
theorem from_sym (g : Equiv.Perm (Fin 3)) : fromGroup (sym g) = mk (symmetricWord g) := rfl
theorem from_z : fromGroup z = mk [x] := by
  change ((xUnit ^ (1 : ℤ) : Mˣ) : M) = _
  rw [zpow_one]; rfl

theorem from_to : fromGroup.comp toGroup = .id _ := by
  refine PresentedMonoid.ext _ fun a => ?_
  change fromGroup (letterMap a) = mk [a]
  cases a
  · rfl
  · rfl
  · rfl
  · exact from_z
  · have h : fromGroup z * fromGroup z⁻¹ = 1 :=
      (map_mul fromGroup _ _).symm.trans ((congrArg _ (mul_inv_cancel z)).trans (map_one _))
    have h' : fromGroup z⁻¹ = mk [y, x, y] := by
      rw [from_z] at h
      calc fromGroup z⁻¹ = (mk [y, x, y] * mk [x]) * fromGroup z⁻¹ := by
            rw [show mk [y, x, y] * mk [x] = 1 from xUnit.inv_val, one_mul]
        _ = _ := by rw [mul_assoc, h, mul_one]
    change fromGroup (z⁻¹ * sym (Equiv.swap 1 2)) = _
    rw [map_mul, h', from_sym]
    exact (map_mul mk _ _).symm.trans (mk_reduce (u := [y, x, y, x, y]) (v := [y]) (by decide +kernel))

def equiv : M ≃* Example := toGroup.toMulEquiv fromGroup from_to to_from

/-! ### The group is not plain -/

theorem mk_rxy (n : ℕ) : mk [r, x, y] ^ n = mk (powWord [r, x, y] n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', ih]; exact (map_mul mk _ _).symm

theorem infinite_order : ¬ IsOfFinOrder (mk [r, x, y]) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, h⟩
  rw [mk_rxy] at h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact nonid (normalPow (k + 1)) (by simp [powWord]) (conv_of_mk h)

theorem not_plain : ¬ IsPlain Example := by
  rintro ⟨m, n, H, _, hH, ⟨e⟩⟩
  let f : M ≃* Coprod (CoprodI H) (FreeGroup (Fin n)) := equiv.trans e
  have red {u v : W} (h : joins u v = true) : f (mk u) = f (mk v) := congrArg f (mk_reduce h)
  have mul (u v : W) : f (mk u) * f (mk v) = f (mk (u ++ v)) :=
    (map_mul f _ _).symm.trans (congrArg f (map_mul mk _ _).symm)
  have one : f (mk []) = 1 := map_one f
  have h := FreeProduct.finite_order (r := f (mk [r])) (s := f (mk [s])) (t := f (mk [x, y]))
    (fun h => nonid (u := [s]) rfl (by decide) (conv_of_mk (f.injective (h.trans one.symm))))
    (by rw [mul, ← one]; exact red (by decide +kernel))
    (by rw [mul, mul]; exact red (by decide +kernel))
    (by rw [mul, ← one]; exact red (by decide +kernel))
    (by rw [mul, mul, mul, mul]; exact red (by decide +kernel))
  rw [mul] at h
  exact infinite_order ((f.injective.isOfFinOrder_iff (f := f.toMonoidHom)).mp h)

/-! ### The statements in `Challenge.lean` -/

theorem reflTransGen_red {u v : FreeMonoid Letter}
    (h : Relation.ReflTransGen (Challenge.Step (rules : Rules Letter)) u v) :
    Red (u : W) (v : W) := by
  induction h with
  | refl => exact .refl _
  | tail _ h ih =>
    obtain ⟨p, q, l, r, hr, rfl, rfl⟩ := h
    refine ih.trans (.cons ?_ (.refl _))
    have e (w : FreeMonoid Letter) : p * w * q = p * (w * q) := mul_assoc p w q
    rw [e, e]
    exact Step.atRule p q (l, r) hr

theorem red_reflTransGen {u v : W} (h : Red u v) :
    Relation.ReflTransGen (Challenge.Step (rules : Rules Letter)) u v := by
  induction h with
  | refl => exact .refl
  | cons h _ ih =>
    cases h with
    | atRule p q a ha =>
      exact .head ⟨p, q, a.1, a.2, ha, (List.append_assoc p a.1 q).symm,
        (List.append_assoc p a.2 q).symm⟩ ih

theorem system : LengthReducing Challenge.rules ∧ Confluent Challenge.rules ∧
    Presents Challenge.rules Example := by
  refine ⟨fun l r h => short (l, r) h, fun u v w h k => ?_, ⟨equiv⟩⟩
  obtain ⟨z, a, b⟩ := confluent u (reflTransGen_red h) (reflTransGen_red k)
  exact ⟨z, red_reflTransGen a, red_reflTransGen b⟩

instance : Fintype Letter := ⟨{r, s, R, x, y}, fun a => by cases a <;> decide⟩

theorem answer : Answer := by
  refine ⟨fun b => ?_, system.1, system.2.1, system.2.2, not_plain⟩
  cases b
  · exact (by decide : Function.Injective toCyclic)
  · exact (by decide : Function.Injective toSymmetric)

theorem not_conjecture : ¬ Conjecture := by
  intro h
  exact not_plain ((h Example).mp ⟨Letter, inferInstance, Challenge.rules, system⟩)

theorem not_weightConjecture : ¬ WeightConjecture := by
  intro h
  refine not_plain ((h Example).mp
    ⟨Letter, inferInstance, Challenge.rules, ⟨fun _ => 1, fun _ => one_pos, ?_⟩, system.2⟩)
  intro l r hr
  have e (w : FreeMonoid Letter) : (w.toList.map fun _ => 1).sum = w.length := by
    simp [FreeMonoid.length]
  rw [e, e]
  exact system.1 l r hr

/-! ### No letter is an inverse of `x` or of `y` -/

/-- The twelve rules with the letters `r`, `s`, `R`, `x`, `y` numbered `0`, `1`, `2`, `3`, `4`. -/
def numbered : Rules (Fin 5) :=
  [([0, 0], [1]), ([0, 1], [2]), ([0, 2], []),
   ([1, 0], [2]), ([1, 1], []), ([1, 2], [0]),
   ([2, 0], []), ([2, 1], [0]), ([2, 2], [1]),
   ([3, 4, 3, 4], []), ([4, 3, 4, 3], []), ([3, 4, 1, 3, 4], [1, 3, 4, 1])]

/-- The number of a letter. -/
def number : Letter → Fin 5
  | r => 0 | s => 1 | R => 2 | x => 3 | y => 4

/-- `numbered` is the list `rules` of `Challenge.lean`, renumbered. -/
theorem numbered_eq : numbered =
    Challenge.rules.map fun p => (FreeMonoid.map number p.1, FreeMonoid.map number p.2) := rfl

/-- In the monoid that the twelve rules present, no letter is an inverse of `x` (number `3`)
or of `y` (number `4`), on either side. -/
theorem no_inverse_letter (a : Fin 5) :
    let letter := PresentedMonoid.of fun u v : FreeMonoid (Fin 5) => (u, v) ∈ numbered
    letter 3 * letter a ≠ 1 ∧ letter a * letter 3 ≠ 1 ∧
      letter 4 * letter a ≠ 1 ∧ letter a * letter 4 ≠ 1 := by
  let name : Fin 5 → Letter := ![r, s, R, x, y]
  let f : PresentedMonoid (fun u v : FreeMonoid (Fin 5) => (u, v) ∈ numbered) →* M :=
    PresentedMonoid.lift (fun a => mk [name a]) (by
      intro u v h
      have e (w : List (Fin 5)) :
          FreeMonoid.lift (fun a => mk [name a]) (FreeMonoid.ofList w) = mk (w.map name) := by
        induction w with
        | nil => rfl
        | cons a w ih =>
          rw [FreeMonoid.ofList_cons, map_mul, ih, FreeMonoid.lift_eval_of]
          exact (map_mul mk (FreeMonoid.ofList [name a]) (FreeMonoid.ofList (w.map name))).symm
      have c : ∀ p ∈ (numbered : List (List (Fin 5) × List (Fin 5))),
          joins (p.1.map name) (p.2.map name) = true := by decide +kernel
      exact (e u).trans ((mk_reduce (c (u, v) h)).trans (e v).symm))
  have key (a b : Fin 5) (h : steps [name a, name b] = []) :
      PresentedMonoid.of (fun u v : FreeMonoid (Fin 5) => (u, v) ∈ numbered) a *
        PresentedMonoid.of _ b ≠ 1 := by
    intro e
    have e' : mk [name a, name b] = mk [] := by
      have := congrArg f e
      rw [map_mul, map_one] at this
      exact (map_mul mk (FreeMonoid.ofList [name a]) (FreeMonoid.ofList [name b])).trans this
    exact nonid h (by simp) (conv_of_mk e')
  refine ⟨key _ _ ?_, key _ _ ?_, key _ _ ?_, key _ _ ?_⟩ <;> revert a <;> decide

/-- info: 'Counterexample.answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms answer

/-- info: 'Counterexample.not_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_conjecture

/-- info: 'Counterexample.not_weightConjecture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_weightConjecture

/-- info: 'Counterexample.no_inverse_letter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms no_inverse_letter

end Counterexample
