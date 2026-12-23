import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.GroupTheory.OrderOfElement

/-! An involution in a free product determines the factor of its neighbors.

If `s` is a nontrivial involution, `r` commutes with `s`, and `t` is an
involution with `t s t = s t s`, then `r` and `t` lie in one conjugate of a
free factor. The proof compares reduced words. -/

namespace FreeProduct
open Monoid Monoid.CoprodI

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]

theorem NeWord.prod_ne_one {i j} (w : NeWord G i j) : w.prod ≠ 1 := by
  classical
  intro h
  have e : w.toWord = Word.empty :=
    (Word.equiv (M := G)).symm.injective (h.trans Word.prod_empty.symm)
  exact w.toList_ne_nil (congrArg Word.toList e)

/-- Split the last letter off a reduced word when it belongs to factor `i`. -/
theorem strip (i : ι) {k l} (w : NeWord G k l) :
    (k = i ∧ ∃ b : G i, w.prod = of b) ∨
    ∃ m, m ≠ i ∧ ∃ (u : NeWord G k m) (b : G i), w.prod = u.prod * of b ∧
      u.toList.length ≤ w.toList.length ∧
      (l = i → u.toList.length < w.toList.length) := by
  induction w with
  | @singleton k x hx =>
    by_cases h : k = i
    · subst h
      exact .inl ⟨rfl, x, by simp⟩
    · exact .inr ⟨k, h, .singleton x hx, 1, by simp, le_rfl, fun e => absurd e h⟩
  | @append k j k' l w₁ hne w₂ _ ih =>
    rcases ih with ⟨rfl, b, hb⟩ | ⟨m, hm, u, b, hb, hle, hlt⟩
    · have := List.length_pos_of_ne_nil w₂.toList_ne_nil
      refine .inr ⟨j, hne, w₁, b, by simp [hb], ?_, fun _ => ?_⟩ <;>
        simp only [NeWord.toList, List.length_append] <;> omega
    · refine .inr ⟨m, hm, .append w₁ hne u, b, by simp [hb, mul_assoc], ?_, fun e => ?_⟩
      · simp only [NeWord.toList, List.length_append]; omega
      · have := hlt e
        simp only [NeWord.toList, List.length_append]; omega

theorem length_inv {k l} (w : NeWord G k l) : w.inv.toList.length = w.toList.length := by
  induction w with
  | singleton => rfl
  | append _ _ _ h₁ h₂ => simp [NeWord.inv, h₁, h₂, add_comm]

theorem word_cases (g : CoprodI G) : g = 1 ∨ ∃ k l, ∃ w : NeWord G k l, w.prod = g := by
  classical
  by_cases h : Word.equiv g = Word.empty
  · left
    have := congrArg Word.prod h
    simpa [Word.equiv, Word.prod_smul] using this
  · right
    obtain ⟨k, l, w, hw⟩ := NeWord.of_word _ h
    refine ⟨k, l, w, ?_⟩
    rw [NeWord.prod, hw]
    exact (Word.equiv (M := G)).symm_apply_apply g

/-- An element outside factor `i` is `a w b`, with `a, b` in factor `i` and `w`
a reduced word that starts and ends outside it. -/
theorem split_word (i : ι) {k l} (v : NeWord G k l) :
    (∃ a : G i, v.prod = of a) ∨
    ∃ p q, p ≠ i ∧ q ≠ i ∧ ∃ (w : NeWord G p q) (a b : G i),
      v.prod = of a * w.prod * of b ∧ (k = i → w.toList.length < v.toList.length) := by
  rcases strip i v with ⟨-, h⟩ | ⟨m, hm, u, b, hb, hle, -⟩
  · exact .inl h
  · rcases strip i u.inv with ⟨h, -⟩ | ⟨p, hp, w, a, ha, -, hlt⟩
    · exact absurd h hm
    · refine .inr ⟨p, m, hp, hm, w.inv, a⁻¹, b, ?_, fun e => ?_⟩
      · rw [hb]
        have := congrArg (·⁻¹) ha
        simp only [NeWord.inv_prod, inv_inv, mul_inv_rev] at this
        simp [this]
      · have := hlt e
        rw [length_inv] at this ⊢
        omega

theorem split (i : ι) (g : CoprodI G) :
    (∃ a : G i, g = of a) ∨
    ∃ p q, p ≠ i ∧ q ≠ i ∧ ∃ (w : NeWord G p q) (a b : G i),
      g = of a * w.prod * of b := by
  rcases word_cases g with rfl | ⟨k, l, v, rfl⟩
  · exact .inl ⟨1, by simp⟩
  · rcases split_word i v with h | ⟨p, q, hp, hq, w, a, b, h, -⟩
    · exact .inl h
    · exact .inr ⟨p, q, hp, hq, w, a, b, h⟩

/-- An involution is conjugate into a factor. -/
theorem involution (n : ℕ) : ∀ {k l} (v : NeWord G k l), v.toList.length ≤ n →
    v.prod * v.prod = 1 → ∃ (i : ι) (c : G i) (g : CoprodI G),
      v.prod = g * of c * g⁻¹ := by
  induction n with
  | zero =>
    intro k l v h _
    exact absurd (List.length_eq_zero_iff.mp (Nat.le_zero.mp h)) v.toList_ne_nil
  | succ n ih =>
    intro k l v hn hv
    rcases split_word k v with ⟨a, h⟩ | ⟨p, q, hp, hq, w, a, b, h, hlt⟩
    · exact ⟨k, a, 1, by simp [h]⟩
    · by_cases hab : b * a = 1
      · have hb : b = a⁻¹ := eq_inv_of_mul_eq_one_left hab
        subst hb
        have hw : w.prod * w.prod = 1 := by
          have e : w.prod * w.prod = (of a)⁻¹ * (v.prod * v.prod) * of a := by
            rw [h, map_inv]; group
          rw [e, hv]; group
        obtain ⟨i, c, g, hg⟩ := ih w (by have := hlt rfl; omega) hw
        exact ⟨i, c, of a * g, by rw [h, hg, map_inv]; group⟩
      · exfalso
        let z := NeWord.append w hq (.singleton (b * a) hab)
        refine NeWord.prod_ne_one (z.append hp.symm z) ?_
        have e : (z.append hp.symm z).prod = (of a)⁻¹ * (v.prod * v.prod) * of a := by
          simp only [z, NeWord.append_prod, NeWord.prod_singleton, map_mul, h]; group
        rw [e, hv]; group

/-- The centralizer of a nontrivial element of a factor lies in that factor. -/
theorem commute_mem {i : ι} {c : G i} (hc : c ≠ 1) {g : CoprodI G}
    (h : g * of c = of c * g) : ∃ a : G i, g = of a := by
  rcases split i g with h' | ⟨p, q, hp, hq, w, a, b, rfl⟩
  · exact h'
  · exfalso
    have h₁ : b * c * b⁻¹ ≠ 1 := by simpa using hc
    have h₂ : a⁻¹ * c⁻¹ * a ≠ 1 := by
      intro e
      have := congrArg (fun x => a * x * a⁻¹) e
      simp [mul_assoc] at this
      exact hc this
    refine NeWord.prod_ne_one (((w.append hq (.singleton _ h₁)).append hq.symm w.inv).append hp
      (.singleton _ h₂)) ?_
    simp only [NeWord.append_prod, NeWord.prod_singleton, NeWord.inv_prod, map_mul, map_inv]
    calc _ = (of a)⁻¹ * ((of a * w.prod * of b) * of c) * (of a * w.prod * of b)⁻¹ *
          (of c)⁻¹ * of a := by group
      _ = 1 := by rw [h]; group

/-- An involution braided with a nontrivial element of a factor lies in that factor. -/
theorem braid_mem {i : ι} {c : G i} (hc : c ≠ 1) {t : CoprodI G} (ht : t * t = 1)
    (h : t * of c * t = of c * t * of c) : ∃ a : G i, t = of a := by
  rcases split i t with h' | ⟨p, q, hp, hq, w, a, b, rfl⟩
  · exact h'
  · exfalso
    by_cases hab : b * a = 1
    · have hb : b = a⁻¹ := eq_inv_of_mul_eq_one_left hab
      subst hb
      have h₁ : a⁻¹ * c * a ≠ 1 := by
        intro e
        have := congrArg (fun x => a * x * a⁻¹) e
        simp [mul_assoc] at this
        exact hc this
      have h₂ : (a⁻¹ * c * a)⁻¹ ≠ 1 := inv_ne_one.mpr h₁
      let u := (w.append hq (.singleton _ h₁)).append hp.symm w
      let v := ((NeWord.singleton _ h₂).append hq.symm w.inv).append hp (.singleton _ h₂)
      refine NeWord.prod_ne_one (u.append hq v) ?_
      simp only [u, v, NeWord.append_prod, NeWord.prod_singleton, NeWord.inv_prod, map_mul,
        map_inv]
      rw [map_inv] at h
      calc _ = (of a)⁻¹ * ((of a * w.prod * (of a)⁻¹) * of c * (of a * w.prod * (of a)⁻¹)) *
            (of c * (of a * w.prod * (of a)⁻¹) * of c)⁻¹ * of a := by group
        _ = 1 := by rw [h]; group
    · let z := NeWord.append w hq (.singleton (b * a) hab)
      refine NeWord.prod_ne_one (z.append hp.symm z) ?_
      have e : (z.append hp.symm z).prod = (of a)⁻¹ *
          ((of a * w.prod * of b) * (of a * w.prod * of b)) * of a := by
        simp only [z, NeWord.append_prod, NeWord.prod_singleton, map_mul]; group
      rw [e, ht]; group

theorem same_factor {r s t : CoprodI G} (hs : s ≠ 1) (s2 : s * s = 1) (rs : r * s = s * r)
    (t2 : t * t = 1) (st : t * s * t = s * t * s) :
    ∃ (i : ι) (c a : G i) (g : CoprodI G), c ≠ 1 ∧ c * c = 1 ∧ r * t = g * of a * g⁻¹ := by
  obtain ⟨i, c, g, h⟩ : ∃ (i : ι) (c : G i) (g : CoprodI G), s = g * of c * g⁻¹ := by
    rcases word_cases s with h | ⟨k, l, v, rfl⟩
    · exact absurd h hs
    · exact involution _ v le_rfl s2
  have hc : c ≠ 1 := by rintro rfl; exact hs (by simp [h])
  have c2 : c * c = 1 := by
    apply of_injective (M := G) i
    rw [map_mul, map_one]
    calc of c * of c = g⁻¹ * (s * s) * g := by rw [h]; group
      _ = 1 := by rw [s2]; group
  have hc' : of c = g⁻¹ * s * g := by rw [h]; group
  obtain ⟨a, ha⟩ := commute_mem hc (g := g⁻¹ * r * g) (by
    rw [hc']
    calc _ = g⁻¹ * (r * s) * g := by group
      _ = _ := by rw [rs]; group)
  obtain ⟨b, hb⟩ := braid_mem hc (t := g⁻¹ * t * g)
    (by calc _ = g⁻¹ * (t * t) * g := by group
          _ = 1 := by rw [t2]; group) (by
    rw [hc']
    calc _ = g⁻¹ * (t * s * t) * g := by group
      _ = _ := by rw [st]; group)
  refine ⟨i, c, a * b, g, hc, c2, ?_⟩
  rw [map_mul, ← ha, ← hb]; group

/-- The factors of a plain group, with the free group as one more factor. -/
def Factors {m : ℕ} (H : Fin m → Type) (n : ℕ) : Option (Fin m) → Type
  | none => FreeGroup (Fin n)
  | some i => H i

instance {m n : ℕ} (H : Fin m → Type) [∀ i, Group (H i)] : ∀ o, Group (Factors H n o)
  | none => inferInstanceAs (Group (FreeGroup (Fin n)))
  | some i => inferInstanceAs (Group (H i))

section
variable {m n : ℕ} {H : Fin m → Type} [∀ i, Group (H i)]

def toFactors : Coprod (CoprodI H) (FreeGroup (Fin n)) →* CoprodI (Factors H n) :=
  Coprod.lift (CoprodI.lift fun i => (of (M := Factors H n) (i := some i)))
    (of (M := Factors H n) (i := none))

def fromFactors : CoprodI (Factors H n) →* Coprod (CoprodI H) (FreeGroup (Fin n)) :=
  CoprodI.lift fun
    | none => (Coprod.inr : FreeGroup (Fin n) →* _)
    | some i => Coprod.inl.comp (of (M := H) (i := i))

theorem fromFactors_toFactors :
    (fromFactors (H := H) (n := n)).comp toFactors = .id _ := by
  refine Coprod.hom_ext (CoprodI.ext_hom _ _ fun i => ?_) ?_
  · refine MonoidHom.ext fun x => ?_
    simp only [toFactors, MonoidHom.comp_apply]
    exact CoprodI.lift_of _ _
  · refine MonoidHom.ext fun x => ?_
    simp only [toFactors, MonoidHom.comp_apply]
    exact CoprodI.lift_of _ _

theorem toFactors_injective : Function.Injective (toFactors (H := H) (n := n)) :=
  Function.LeftInverse.injective (DFunLike.congr_fun fromFactors_toFactors)

/-- In a free product of finite groups and a free group, the product `r t` above
has finite order. -/
theorem finite_order [∀ i, Finite (H i)]
    {r s t : Coprod (CoprodI H) (FreeGroup (Fin n))} (hs : s ≠ 1) (s2 : s * s = 1)
    (rs : r * s = s * r) (t2 : t * t = 1) (st : t * s * t = s * t * s) :
    IsOfFinOrder (r * t) := by
  have inj := toFactors_injective (H := H) (n := n)
  let f := toFactors (H := H) (n := n)
  obtain ⟨o, c, a, g, hc, c2, h⟩ := same_factor (r := f r) (s := f s) (t := f t)
    (fun e => hs (inj (e.trans (map_one _).symm))) (by rw [← map_mul, s2, map_one])
    (by rw [← map_mul, rs, map_mul]) (by rw [← map_mul, t2, map_one])
    (by simp only [← map_mul, st])
  rw [← inj.isOfFinOrder_iff (f := f), map_mul, h]
  match o, c, a, hc, c2 with
  | none, c, _, hc, c2 =>
    have : (c : FreeGroup (Fin n)) ^ 2 = 1 ^ 2 := by rw [one_pow, pow_two]; exact c2
    exact absurd (pow_left_injective (M := FreeGroup (Fin n)) two_ne_zero this) hc
  | some i, _, a, _, _ =>
    have : Finite (Factors H n (some i)) := inferInstanceAs (Finite (H i))
    obtain ⟨k, hk, e⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite a)
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, by rw [conj_pow, ← map_pow, e]; simp⟩
end

end FreeProduct
