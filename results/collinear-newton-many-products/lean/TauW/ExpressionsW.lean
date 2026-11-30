import TauW.RolleW

/-! Products in a prescribed finite set of directions and sums of bounded length. -/

namespace TauNewton.W

open AddMonoidAlgebra

variable {R : Type*} [CommRing R]

/-- All support exponents have the same weight under the normal `d`. -/
def Level (d : Point) (f : Poly R) : Prop :=
  ∃ n : ℤ, ∀ p ∈ f.coeff.support, wt d p = n

def Monomial (f : Poly R) : Prop := ∃ p c, f = single p c

def Atom (D : Finset Point) (f : Poly R) : Prop :=
  Monomial f ∨ ∃ d ∈ D, Level d f

inductive Product (D : Finset Point) : Poly R → Prop
  | one : Product D 1
  | cons {f g} : Atom D f → Product D g → Product D (f * g)

def SumOf (D : Finset Point) (a : ℕ) (f : Poly R) : Prop :=
  ∃ l : List (Poly R), l.length ≤ a ∧ (∀ g ∈ l, Product D g) ∧ l.sum = f

theorem Product.atom {D : Finset Point} {f : Poly R} (h : Atom D f) : Product D f := by
  simpa only [mul_one] using Product.cons h Product.one

theorem Product.mul {D : Finset Point} {f g : Poly R}
    (hf : Product D f) (hg : Product D g) : Product D (f * g) := by
  induction hf with
  | one => simpa only [one_mul] using hg
  | cons ha _ ih => simpa only [mul_assoc] using Product.cons ha ih

theorem Product.neg {D : Finset Point} {f : Poly R} (hf : Product D f) :
    Product D (-f) := by
  have h : Atom D (-1 : Poly R) := by
    refine Or.inl ⟨0, -1, ?_⟩
    simp [one_def]
  simpa only [neg_mul, one_mul] using Product.cons h hf

theorem Product.prod {ι : Type*} {D : Finset Point} (s : Finset ι) (f : ι → Poly R)
    (h : ∀ i ∈ s, Atom D (f i)) : Product D (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Product.one : Product D (1 : Poly R))
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact Product.cons (h i (Finset.mem_insert_self i s))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem Atom.shift [IsDomain R] {D : Finset Point} {f : Poly R}
    (hf : Atom D f) (Q : Powers R) (d : Point) : Atom D (shift Q d f) := by
  classical
  rcases hf with ⟨p, c, rfl⟩ | ⟨u, hu, n, hn⟩
  · refine Or.inl ⟨p, c * Q.atInt (wt d p), ?_⟩
    ext x
    rw [coeff_shift]
    by_cases hx : x = p
    · subst x
      simp
    · simp [Ne.symm hx]
  · exact Or.inr ⟨u, hu, n, by simpa only [support_shift] using hn⟩

theorem Product.shift [IsDomain R] {D : Finset Point} {f : Poly R}
    (hf : Product D f) (Q : Powers R) (d : Point) : Product D (shift Q d f) := by
  induction hf with
  | one => simpa only [map_one] using (Product.one : Product D (1 : Poly R))
  | cons ha _ ih => rw [map_mul]; exact Product.cons (ha.shift Q d) ih

theorem SumOf.mono {D : Finset Point} {a b : ℕ} {f : Poly R}
    (hf : SumOf D a f) (h : a ≤ b) : SumOf D b f := by
  obtain ⟨l, hl, hp, rfl⟩ := hf
  exact ⟨l, hl.trans h, hp, rfl⟩

theorem Product.sumOf {D : Finset Point} {f : Poly R} (hf : Product D f) :
    SumOf D 1 f :=
  ⟨[f], rfl.le, by simpa using hf, by simp⟩

theorem SumOf.add {D : Finset Point} {a b : ℕ} {f g : Poly R}
    (hf : SumOf D a f) (hg : SumOf D b g) : SumOf D (a + b) (f + g) := by
  obtain ⟨l, hl, hp, rfl⟩ := hf
  obtain ⟨l', hl', hp', rfl⟩ := hg
  refine ⟨l ++ l', ?_, ?_, List.sum_append⟩
  · simpa only [List.length_append] using Nat.add_le_add hl hl'
  · intro p hp''
    rcases List.mem_append.mp hp'' with hm | hm
    · exact hp p hm
    · exact hp' p hm

private theorem SumOf.map {D : Finset Point} {a : ℕ} {f : Poly R}
    (hf : SumOf D a f) (F : Poly R →+ Poly R)
    (hF : ∀ g, Product D g → Product D (F g)) : SumOf D a (F f) := by
  obtain ⟨l, hl, hp, rfl⟩ := hf
  refine ⟨l.map F, by simpa using hl, ?_, ?_⟩
  · intro g hg
    obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hg
    exact hF p (hp p hp')
  · induction l with
    | nil => simp
    | cons p l ih =>
      have h := ih (by simpa using (show l.length ≤ a by simp at hl; omega))
        (fun g hg => hp g (List.mem_cons_of_mem _ hg))
      simp only [List.map_cons, List.sum_cons, map_add, h]

theorem SumOf.mul {D : Finset Point} {a b : ℕ} {f g : Poly R}
    (hf : SumOf D a f) (hg : SumOf D b g) : SumOf D (a * b) (f * g) := by
  obtain ⟨l, hl, hp, rfl⟩ := hf
  suffices h : ∀ l : List (Poly R), (∀ p ∈ l, Product D p) →
      SumOf D (l.length * b) (l.sum * g) from
    (h l hp).mono (Nat.mul_le_mul_right b hl)
  intro l' h'
  induction l' with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | cons p l' ih =>
    have hp' := h' p (List.mem_cons_self ..)
    have hm := hg.map (AddMonoidHom.mulLeft p) (fun _ h => hp'.mul h)
    have hr := ih (fun q hq => h' q (List.mem_cons_of_mem _ hq))
    change SumOf D b (p * g) at hm
    simpa only [List.length_cons, List.sum_cons, Nat.add_mul, Nat.one_mul,
      add_mul, add_comm b] using hm.add hr

theorem SumOf.shift [IsDomain R] {D : Finset Point} {a : ℕ} {f : Poly R}
    (hf : SumOf D a f) (Q : Powers R) (d : Point) :
    SumOf D a (W.shift Q d f) :=
  hf.map (W.shift Q d).toAddMonoidHom fun _ hg => hg.shift Q d

theorem SumOf.bracket [IsDomain R] {D : Finset Point} {a : ℕ} {P g : Poly R}
    (hP : SumOf D a P) (hg : SumOf D a g) (Q : Powers R) (d : Point) :
    SumOf D (2 * a * a) (W.bracket Q d P g) := by
  have hsub := (hg.mul (hP.shift Q d)).map
    ((-AddMonoidHom.id (Poly R))) fun _ hh => hh.neg
  simpa [bracket_apply, sub_eq_add_neg, two_mul, add_mul] using
    (hP.mul (hg.shift Q d)).add hsub

/-- Separate the atoms normal to `d` into a fixed coefficient for the shift. -/
theorem Product.split {D : Finset Point} {d : Point} {f : Poly R}
    (hf : Product D f) (Q : Powers R) :
    ∃ b g : Poly R, W.shift Q d b = b ∧ Product (D.erase d) g ∧ f = b * g := by
  classical
  induction hf with
  | one => exact ⟨1, 1, map_one _, Product.one, (one_mul 1).symm⟩
  | @cons f g ha _ ih =>
    obtain ⟨b, g', hb, hg', rfl⟩ := ih
    suffices h : ∃ c p : Poly R, W.shift Q d c = c ∧ Atom (D.erase d) p ∧ f = c * p by
      obtain ⟨c, p, hc, hp, rfl⟩ := h
      refine ⟨c * b, p * g', by rw [map_mul, hc, hb], Product.cons hp hg', ?_⟩
      ring
    rcases ha with hm | ⟨u, hu, n, hn⟩
    · exact ⟨1, f, map_one _, Or.inl hm, (one_mul f).symm⟩
    by_cases he : u = d
    · subst u
      by_cases hzero : f = 0
      · exact ⟨1, f, map_one _, Or.inl ⟨0, 0, by simp [hzero]⟩, (one_mul f).symm⟩
      obtain ⟨p, hp⟩ : f.coeff.support.Nonempty :=
        Finsupp.support_nonempty_iff.mpr (fun hf => hzero (coeff_eq_zero.mp hf))
      let c : Poly R := single (-p) 1 * f
      refine ⟨c, single p 1, shift_fixed Q d c ?_, Or.inl ⟨p, 1, rfl⟩, ?_⟩
      · intro x hx
        have hx' : p + x ∈ f.coeff.support := by
          apply Finsupp.mem_support_iff.mpr
          simpa [c, coeff_single_mul_apply] using Finsupp.mem_support_iff.mp hx
        have heq := hn (p + x) hx'
        rw [wt_add_point, hn p hp] at heq
        omega
      · change f = (single (-p) 1 * f) * single p 1
        rw [mul_comm (single (-p) 1) f, mul_assoc, single_mul_single,
          neg_add_cancel, one_mul, ← one_def, mul_one]
    · exact ⟨1, f, map_one _, Or.inr ⟨u, Finset.mem_erase.mpr ⟨he, hu⟩, n, hn⟩,
        (one_mul f).symm⟩

end TauNewton.W
