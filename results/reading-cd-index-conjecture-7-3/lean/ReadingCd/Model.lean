import ReadingCd.Statements

/-!
# Normal forms in the universal Coxeter group, and Bruhat order as subword order

Everything here is for the universal Coxeter system on `n` generators (`ReadingCd.cs n`).

* A word is *reduced* (`red`) when no two adjacent letters are equal. Left multiplication by a
  generator acts on reduced words (`act`): cancel an equal first letter, otherwise prepend. The
  generators act by involutions, so the universal property gives a homomorphism `φ` from the group
  to the permutations of reduced words, and `nf w` is the image of the empty word under `φ w`.
* `wordProd_nf`, `nf_wordProd_of_red`, `length_eq`: every element is the product of its normal
  form, a reduced word is the normal form of its product, and the Coxeter length is the length of
  the normal form.
* `nf_sublist_of_bruhat`: if `x ≤ y` in Bruhat order, then `nf x` is a subword of `nf y`. The
  step is `nf_sublist_of_reflection`: for a reflection `t`, one of `nf x`, `nf (x t)` is obtained
  from the other by inserting a block `R s R⁻¹` (`Ins`), an invariant preserved by left
  multiplication by a generator (`Ins.act`).
-/

namespace ReadingCd

open CoxeterSystem
open scoped List

variable {n : ℕ}

/-! ### Words -/

/-- Left multiplication by the generator `a` on words: cancel an equal first letter, otherwise
prepend `a`. -/
def act (a : Fin n) : List (Fin n) → List (Fin n)
  | [] => [a]
  | b :: l => if a = b then l else a :: b :: l

/-- A word is reduced when no two adjacent letters are equal. -/
def red : List (Fin n) → Bool
  | [] => true
  | [_] => true
  | a :: b :: l => a != b && red (b :: l)

theorem red_cons_cons {a b : Fin n} {l : List (Fin n)} :
    red (a :: b :: l) = true ↔ a ≠ b ∧ red (b :: l) = true := by
  simp [red]

theorem red_tail {a : Fin n} {l : List (Fin n)} (h : red (a :: l) = true) : red l = true := by
  cases l with
  | nil => rfl
  | cons b l => exact (red_cons_cons.1 h).2

theorem red_head_ne {a b : Fin n} {l : List (Fin n)} (h : red (a :: b :: l) = true) : a ≠ b :=
  (red_cons_cons.1 h).1

theorem red_append_right :
    ∀ {l₁ l₂ : List (Fin n)}, red (l₁ ++ l₂) = true → red l₂ = true
  | [], _, h => h
  | _ :: l₁, _, h => red_append_right (l₁ := l₁) (red_tail h)

theorem red_act {a : Fin n} {X : List (Fin n)} (h : red X = true) : red (act a X) = true := by
  cases X with
  | nil => rfl
  | cons b l =>
    by_cases hab : a = b
    · rw [show act a (b :: l) = l by simp [act, hab]]
      exact red_tail h
    · rw [show act a (b :: l) = a :: b :: l by simp [act, hab]]
      exact red_cons_cons.2 ⟨hab, h⟩

/-- On a word that stays reduced after prepending `a`, `act a` prepends `a`. -/
theorem act_of_red_cons {a : Fin n} {l : List (Fin n)} (h : red (a :: l) = true) :
    act a l = a :: l := by
  cases l with
  | nil => rfl
  | cons b l => simp [act, red_head_ne h]

theorem act_act {a : Fin n} {X : List (Fin n)} (h : red X = true) : act a (act a X) = X := by
  cases X with
  | nil => simp [act]
  | cons b l =>
    by_cases hab : a = b
    · subst hab
      rw [show act a (a :: l) = l by simp [act]]
      exact act_of_red_cons h
    · simp [act, hab]

theorem length_act_le (a : Fin n) (X : List (Fin n)) : (act a X).length ≤ X.length + 1 := by
  cases X with
  | nil => simp [act]
  | cons b l =>
    by_cases hab : a = b
    · rw [show act a (b :: l) = l by simp [act, hab], List.length_cons]
      omega
    · rw [show act a (b :: l) = a :: b :: l by simp [act, hab]]
      simp

theorem length_foldr_act_le (ω : List (Fin n)) : (ω.foldr act []).length ≤ ω.length := by
  induction ω with
  | nil => simp
  | cons a ω ih =>
    have := length_act_le a (ω.foldr act [])
    simp only [List.foldr_cons, List.length_cons]
    omega

theorem foldr_act_of_red {ω : List (Fin n)} (h : red ω = true) : ω.foldr act [] = ω := by
  induction ω with
  | nil => rfl
  | cons a ω ih =>
    rw [List.foldr_cons, ih (red_tail h)]
    exact act_of_red_cons h

/-! ### The action on reduced words and the normal form -/

/-- Reduced words. -/
abbrev RW (n : ℕ) : Type := {l : List (Fin n) // red l = true}

/-- A generator acting on reduced words. -/
def actRW (a : Fin n) (X : RW n) : RW n := ⟨act a X.1, red_act X.2⟩

theorem actRW_actRW (a : Fin n) (X : RW n) : actRW a (actRW a X) = X :=
  Subtype.ext (act_act X.2)

/-- A generator as a permutation of the reduced words. -/
def actPerm (a : Fin n) : Equiv.Perm (RW n) := ⟨actRW a, actRW a, actRW_actRW a, actRW_actRW a⟩

theorem liftable : (M n).IsLiftable (actPerm (n := n)) := by
  intro i i'
  by_cases h : i = i'
  · subst h
    rw [(M n).diagonal, pow_one]
    exact Equiv.ext fun X => actRW_actRW i X
  · have h0 : (M n) i i' = 0 := by simp [M, h]
    rw [h0, pow_zero]

/-- The homomorphism from the universal Coxeter group to the permutations of reduced words. -/
noncomputable def φ : W n →* Equiv.Perm (RW n) := (cs n).lift ⟨actPerm, liftable⟩

/-- The normal form of a group element: the image of the empty word. -/
noncomputable def nf (w : W n) : List (Fin n) := (φ w ⟨[], rfl⟩).1

theorem red_nf (w : W n) : red (nf w) = true := (φ w ⟨[], rfl⟩).2

theorem nf_one : nf (1 : W n) = [] := by
  unfold nf
  rw [map_one]
  rfl

theorem nf_simple_mul (a : Fin n) (w : W n) : nf ((cs n).simple a * w) = act a (nf w) := by
  unfold nf
  rw [map_mul, Equiv.Perm.mul_apply, φ, lift_apply_simple]
  rfl

theorem nf_wordProd (ω : List (Fin n)) : nf ((cs n).wordProd ω) = ω.foldr act [] := by
  induction ω with
  | nil => rw [wordProd_nil]; exact nf_one
  | cons a ω ih => rw [wordProd_cons, nf_simple_mul, ih]; rfl

theorem wordProd_act (a : Fin n) (X : List (Fin n)) :
    (cs n).wordProd (act a X) = (cs n).simple a * (cs n).wordProd X := by
  cases X with
  | nil => simp [act]
  | cons b l =>
    by_cases hab : a = b
    · subst hab
      rw [show act a (a :: l) = l by simp [act], wordProd_cons, simple_mul_simple_cancel_left]
    · rw [show act a (b :: l) = a :: b :: l by simp [act, hab], wordProd_cons]

/-- Every element is the product of its normal form. -/
theorem wordProd_nf (w : W n) : (cs n).wordProd (nf w) = w := by
  refine (cs n).simple_induction_left (p := fun w => (cs n).wordProd (nf w) = w) w ?_ ?_
  · rw [nf_one, wordProd_nil]
  · intro w i ih
    rw [nf_simple_mul, wordProd_act, ih]

/-- A reduced word is the normal form of its product. -/
theorem nf_wordProd_of_red {ω : List (Fin n)} (h : red ω = true) :
    nf ((cs n).wordProd ω) = ω := by
  rw [nf_wordProd, foldr_act_of_red h]

/-- The Coxeter length is the length of the normal form. -/
theorem length_eq (w : W n) : (cs n).length w = (nf w).length := by
  apply le_antisymm
  · have h := (cs n).length_wordProd_le (nf w)
    rwa [wordProd_nf] at h
  · obtain ⟨ω, hω, rfl⟩ := (cs n).exists_isReduced w
    rw [hω.eq, nf_wordProd]
    exact length_foldr_act_le ω

theorem length_wordProd_of_red {ω : List (Fin n)} (h : red ω = true) :
    (cs n).length ((cs n).wordProd ω) = ω.length := by
  rw [length_eq, nf_wordProd_of_red h]

/-! ### Reflections and subwords -/

/-- `Y` is `X` with a block `R s R⁻¹` inserted. -/
def Ins (X Y : List (Fin n)) : Prop :=
  ∃ (C R D : List (Fin n)) (s : Fin n), X = C ++ D ∧ Y = C ++ (R ++ s :: R.reverse) ++ D

theorem Ins.sublist {X Y : List (Fin n)} (h : Ins X Y) : X <+ Y := by
  obtain ⟨C, R, D, s, rfl, rfl⟩ := h
  rw [List.append_assoc]
  exact (List.Sublist.refl C).append (List.sublist_append_right _ D)

theorem Ins.length_lt {X Y : List (Fin n)} (h : Ins X Y) : X.length < Y.length := by
  obtain ⟨C, R, D, s, rfl, rfl⟩ := h
  simp only [List.length_append, List.length_cons, List.length_reverse]
  omega

/-- Left multiplication by a generator preserves "one word is the other with a block `R s R⁻¹`
inserted", possibly exchanging the two words. Only the longer word needs to be reduced. -/
theorem Ins.act {X Y : List (Fin n)} (a : Fin n) (hY : red Y = true) (h : Ins X Y) :
    Ins (act a X) (act a Y) ∨ Ins (act a Y) (act a X) := by
  obtain ⟨C, R, D, s, rfl, rfl⟩ := h
  cases C with
  | cons c C =>
    left
    by_cases hac : a = c
    · exact ⟨C, R, D, s, by simp [ReadingCd.act, hac], by simp [ReadingCd.act, hac]⟩
    · exact ⟨a :: c :: C, R, D, s, by simp [ReadingCd.act, hac], by simp [ReadingCd.act, hac]⟩
  | nil =>
    cases R with
    | nil =>
      -- `Y = s :: D`
      have hY' : red (s :: D) = true := by simpa using hY
      by_cases has : a = s
      · subst has
        right
        exact ⟨[], [], D, a, by simp [ReadingCd.act], by simpa using act_of_red_cons hY'⟩
      · left
        cases D with
        | nil => exact ⟨[a], [], [], s, by simp [ReadingCd.act], by simp [ReadingCd.act, has]⟩
        | cons d D =>
          by_cases had : a = d
          · subst had
            exact ⟨[], [a], D, s, by simp [ReadingCd.act], by simp [ReadingCd.act, has]⟩
          · exact ⟨[a], [], d :: D, s, by simp [ReadingCd.act, had],
              by simp [ReadingCd.act, has]⟩
    | cons q R =>
      -- `Y = q :: R ++ s :: (R.reverse ++ [q]) ++ D`, so `D` does not start with `q`
      have hqD : ReadingCd.act q D = q :: D := by
        apply act_of_red_cons
        apply red_append_right (l₁ := q :: R ++ s :: R.reverse)
        simpa using hY
      left
      by_cases haq : a = q
      · subst haq
        exact ⟨[], R, a :: D, s, by simpa using hqD, by simp [ReadingCd.act]⟩
      · cases D with
        | nil =>
          exact ⟨[a], q :: R, [], s, by simp [ReadingCd.act], by simp [ReadingCd.act, haq]⟩
        | cons d D =>
          by_cases had : a = d
          · subst had
            exact ⟨[], a :: q :: R, D, s, by simp [ReadingCd.act],
              by simp [ReadingCd.act, haq]⟩
          · exact ⟨[a], q :: R, d :: D, s, by simp [ReadingCd.act, had],
              by simp [ReadingCd.act, haq]⟩

theorem ins_act_symm {X Y : List (Fin n)} (a : Fin n) (hX : red X = true) (hY : red Y = true)
    (h : Ins X Y ∨ Ins Y X) : Ins (act a X) (act a Y) ∨ Ins (act a Y) (act a X) := by
  rcases h with h | h
  · exact h.act a hY
  · exact (h.act a hX).symm

theorem ins_act_base (i : Fin n) (D : List (Fin n)) : Ins D (act i D) ∨ Ins (act i D) D := by
  cases D with
  | nil => exact Or.inl ⟨[], [], [], i, by simp, by simp [act]⟩
  | cons d D =>
    by_cases h : i = d
    · subst h
      exact Or.inr ⟨[], [], D, i, by simp [act], by simp⟩
    · exact Or.inl ⟨[], [], d :: D, i, by simp, by simp [act, h]⟩

/-- For all `p`, `g` and every generator `sᵢ`, one of the normal forms of `p g` and `p sᵢ g` is
the other with a block `R s R⁻¹` inserted. -/
theorem ins_nf (g : W n) (i : Fin n) (p : W n) :
    Ins (nf (p * g)) (nf (p * ((cs n).simple i * g))) ∨
      Ins (nf (p * ((cs n).simple i * g))) (nf (p * g)) := by
  refine (cs n).simple_induction_left
    (p := fun p => Ins (nf (p * g)) (nf (p * ((cs n).simple i * g))) ∨
      Ins (nf (p * ((cs n).simple i * g))) (nf (p * g))) p ?_ ?_
  · rw [one_mul, one_mul, nf_simple_mul]
    exact ins_act_base i (nf g)
  · intro p a ih
    rw [mul_assoc, mul_assoc, nf_simple_mul, nf_simple_mul]
    exact ins_act_symm a (red_nf _) (red_nf _) ih

/-- If `t` is a reflection and `ℓ(x) < ℓ(x t)`, then the normal form of `x` is a subword of the
normal form of `x t`. -/
theorem nf_sublist_of_reflection {x t : W n} (ht : (cs n).IsReflection t)
    (hlt : (cs n).length x < (cs n).length (x * t)) : nf x <+ nf (x * t) := by
  obtain ⟨w, i, rfl⟩ := ht
  have h := ins_nf w⁻¹ i (x * w)
  have e1 : x * w * w⁻¹ = x := by group
  have e2 : x * w * ((cs n).simple i * w⁻¹) = x * (w * (cs n).simple i * w⁻¹) := by group
  rw [e1, e2] at h
  rcases h with h | h
  · exact h.sublist
  · have hl := h.length_lt
    rw [length_eq, length_eq] at hlt
    omega

/-- Bruhat order implies the subword order on normal forms. -/
theorem nf_sublist_of_bruhat {x y : W n} (h : Bruhat n x y) : nf x <+ nf y := by
  have h' : Relation.ReflTransGen (BruhatStep n) x y := h
  induction h' with
  | refl => exact List.Sublist.refl _
  | tail _ hstep ih =>
    obtain ⟨t, ht, rfl, hlt⟩ := hstep
    exact (ih (by assumption)).trans (nf_sublist_of_reflection ht hlt)

end ReadingCd
