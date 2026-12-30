import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Algebraic part of the parity argument.
The chord and doubling identities enter as hypotheses.
The reflection argument from Parity.lean is given here for arbitrary universes. -/

namespace Chord

variable {G U K : Type*} [AddCommGroup G] [CommGroup U] [Field K] [CharP K 2]

/-- Squaring is injective in characteristic two. -/
private theorem sqInj {a b : K} (h : a ^ 2 = b ^ 2) : a = b := by
  apply sub_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [CharTwo.sub_eq_add, CharTwo.add_sq, h, CharTwo.add_self_eq_zero]

omit [CharP K 2] in
/-- The two cross products determine both doubled endpoints. -/
private theorem unique {x y a b : K} (ne : a ≠ b)
    (p : x * b = a * y) (q : (1 + x) * (1 + b) = (1 + a) * (1 + y)) :
    x = a ∧ y = b := by
  have r : x + b = a + y := by linear_combination q - p
  have e : x = a := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination a * r - p
  rw [e] at r
  exact ⟨e, (add_left_cancel r).symm⟩

private def reflPt (a x : U) := a * a * x⁻¹

/-- The six reflections compose to the identity. -/
private theorem six (a b c x : U) :
    reflPt c (reflPt b (reflPt a (reflPt c (reflPt b (reflPt a x))))) = x := by
  have twice (v w : U) : reflPt v (reflPt v w) = w := by
    simp [reflPt, mul_assoc, mul_comm, mul_left_comm]
  have flip (w : U) :
      reflPt c (reflPt b (reflPt a w)) = reflPt a (reflPt b (reflPt c w)) := by
    simp only [reflPt, mul_inv_rev, inv_inv]
    ac_rfl
  rw [flip, twice, twice, twice]

private def Doubles (z : U → K) (u : U → U) : Prop :=
  ∀ t r, z t ≠ z (t * r) →
    z (t / u r) = z t ^ 2 ∧ z (t * r * u r) = z (t * r) ^ 2

/-- A value not fixed by two squarings forces the reflected value. -/
private theorem reflect (z : U → K) (u : U → U) (dbl : Doubles z u)
    {a x : U} (exc : (z a ^ 2) ^ 2 ≠ z a) (diff : z x ≠ z a) :
    z (reflPt a x) = z a := by
  let r := a / x
  have xr : x * r = a := by simp [r]
  have ar : a * r = reflPt a x := by simp only [r, div_eq_mul_inv, reflPt, mul_assoc]
  have h := dbl x r (by rw [xr]; exact diff)
  rw [xr] at h
  by_contra bad
  have j := dbl a r (by rw [ar]; exact Ne.symm bad)
  have k : z (a * u r) ≠ z (a * u r * r) := by
    rw [mul_right_comm a (u r) r, h.2, j.2, ar]
    exact fun e => bad (sqInj e).symm
  have l := (dbl _ _ k).1
  rw [mul_div_cancel_right, h.2] at l
  exact exc l.symm

/-- Three distinct successive exceptional values are impossible. -/
private theorem fourth (z : U → K) (u : U → U) (dbl : Doubles z u)
    (a x : U) (diff : z a ≠ z x) : (z a ^ 2) ^ 2 = z a := by
  by_contra ea
  have step (v w : U) (ne : z v ≠ z w) : ∃ t, z t = z v ^ 2 :=
    ⟨_, (dbl v (w / v) (by rw [mul_comm, div_mul_cancel]; exact ne)).1⟩
  obtain ⟨b, hb⟩ := step a x diff
  have ba : z b ≠ z a := by
    intro e
    exact ea (by rw [← hb, e, ← hb, e])
  obtain ⟨c, hc⟩ := step b a ba
  have cb : z c ≠ z b := by
    intro e
    exact ba (sqInj (hc.symm.trans (e.trans hb)))
  have ac : z a ≠ z c := by rw [hc, hb]; exact Ne.symm ea
  have eb : (z b ^ 2) ^ 2 ≠ z b := by rw [hb]; exact fun e => ea (sqInj e)
  have ec : (z c ^ 2) ^ 2 ≠ z c := by rw [hc]; exact fun e => eb (sqInj e)
  have h1 := reflect z u dbl ea ba
  have h2 := reflect z u dbl eb (ba.symm ∘ h1.symm.trans : z (reflPt a b) ≠ z b)
  have h3 := reflect z u dbl ec (cb.symm ∘ h2.symm.trans)
  have h4 := reflect z u dbl ea (ac.symm ∘ h3.symm.trans)
  have h5 := reflect z u dbl eb (ba.symm ∘ h4.symm.trans)
  have h6 := reflect z u dbl ec (cb.symm ∘ h5.symm.trans)
  rw [six] at h6
  exact cb h6.symm

section Characters

variable (p : U → G) (χ : G → K)

omit [CommGroup U] [CharP K 2] in
/-- Apply two-chord generation to a character. -/
private theorem generated
    (gen : ∀ d : G, ∃ t s v u : U, d = p t - p s + (p v - p u))
    (add : ∀ x y, χ (x + y) = χ x * χ y)
    (h : ∀ t, χ (p t) = 1) (d : G) : χ d = 1 := by
  have chord (t s : U) : χ (p t - p s) = 1 := by
    have eq := add (p t - p s) (p s)
    rwa [sub_add_cancel, h, h, mul_one, eq_comm] at eq
  obtain ⟨t, s, v, u, rfl⟩ := gen d
  rw [add, chord, chord, one_mul]

omit [CharP K 2] in
/-- Applying a character to a doubled chord, with any fixed scale. -/
private theorem ratio (add : ∀ x y, χ (x + y) = χ x * χ y)
    (a : K) (s t c d : G) (h : d - c = (2 : ℕ) • (t - s)) :
    a * χ c * (a * χ t) ^ 2 = (a * χ s) ^ 2 * (a * χ d) := by
  have eq : c + (t + t) = s + s + d := by
    rw [two_nsmul, ← add_sub_add_comm, sub_eq_sub_iff_add_eq_add] at h
    simpa only [add_comm] using h.symm
  have he := congrArg χ eq
  simp only [add] at he
  linear_combination a ^ 3 * he

/-- The two ratios force cube one for nonconstant z. -/
private theorem cube (z : U → K) (u : U → U) (ne : ∀ t, z t ≠ 0)
    (nonconst : ∃ a b, z a ≠ z b)
    (rat : ∀ s r, z (s / u r) * z (s * r) ^ 2 = z s ^ 2 * z (s * r * u r))
    (rat' : ∀ s r, (1 + z (s / u r)) * (1 + z (s * r)) ^ 2 =
      (1 + z s) ^ 2 * (1 + z (s * r * u r))) (t : U) :
    z t ^ 3 = 1 := by
  have dbl : Doubles z u := by
    intro s r h
    have q := rat' s r
    rw [CharTwo.add_sq, CharTwo.add_sq, one_pow] at q
    exact unique (fun e => h (sqInj e)) (rat s r) q
  obtain ⟨a, b, ab⟩ := nonconst
  have ht : ∃ x, z t ≠ z x := by
    by_cases e : z t = z a
    · exact ⟨b, e ▸ ab⟩
    exact ⟨a, e⟩
  obtain ⟨x, hx⟩ := ht
  apply mul_right_cancel₀ (ne t)
  rw [one_mul, ← pow_succ, show (3 + 1 : ℕ) = 2 * 2 by rfl, pow_mul]
  exact fourth z u dbl t x hx

end Characters

/-- A character satisfying the
determinant equations for triples (1,i,t) is trivial. -/
theorem character (Z : G ≃+ G) (p : U → G) (hp : p 1 = 0)
    (gen : ∀ d : G, ∃ t s v u : U, d = p t - p s + (p v - p u))
    (surj : Function.Surjective (fun d : G => Z d - d))
    (div3 : ∀ d : G, ∃ e : G, (3 : ℕ) • e = d)
    (dbl : ∀ r : U, ∃ u : U, ∀ s : U,
      p (s * r * u) - p (s / u) = (2 : ℕ) • (p (s * r) - p s))
    (χ : G → K) (one : χ 0 = 1) (add : ∀ x y, χ (x + y) = χ x * χ y)
    (line : ∀ i t, (χ (p i) - 1) * (χ (Z (p t)) - 1) =
      (χ (Z (p i)) - 1) * (χ (p t) - 1)) (d : G) : χ d = 1 := by
  have nz (x : G) : χ x ≠ 0 := by
    intro h
    have e := add x (-x)
    rw [add_neg_cancel, one, h, zero_mul] at e
    exact one_ne_zero e
  by_contra bad
  have diag : ∃ i, χ (p i) ≠ χ (Z (p i)) := by
    by_contra h
    apply bad
    obtain ⟨e, rfl⟩ := surj d
    refine generated p (fun x => χ (Z x - x)) gen ?_ ?_ e
    · intro x y
      rw [map_add, add_sub_add_comm, add]
    · intro t
      apply mul_right_cancel₀ (nz (p t))
      rw [← add, sub_add_cancel, one_mul]
      exact (Classical.byContradiction (fun ne => h ⟨t, ne⟩)).symm
  obtain ⟨i, hi⟩ := diag
  let A := χ (Z (p i)) - 1
  let B := χ (p i) - 1
  have C : B - A ≠ 0 := by simpa [A, B, sub_eq_zero] using hi
  have rel (t : U) : B * (χ (Z (p t)) - 1) = A * (χ (p t) - 1) := line i t
  have an : A ≠ 0 := by
    intro h
    have bn : B ≠ 0 := by simpa [h] using C
    apply bad
    obtain ⟨e, rfl⟩ := Z.surjective d
    refine generated p (fun x => χ (Z x)) gen (fun x y => by rw [map_add, add]) ?_ e
    intro t
    have r := rel t
    rw [h, zero_mul] at r
    exact sub_eq_zero.mp ((mul_eq_zero.mp r).resolve_left bn)
  let a := A / (B - A)
  let b := B / (B - A)
  let z := fun t => a * χ (p t)
  have na : a ≠ 0 := div_ne_zero an C
  have y (t : U) : 1 + z t = b * χ (Z (p t)) := by
    dsimp only [z, a, b]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← mul_div_cancel_right₀ 1 C,
      ← add_div]
    congr 1
    linear_combination -rel t
  have nc : ∃ v w, z v ≠ z w := by
    by_contra h
    apply bad
    refine generated p χ gen add ?_ d
    intro t
    have e : z t = z 1 := Classical.byContradiction (fun ne => h ⟨t, 1, ne⟩)
    dsimp only [z] at e
    rw [hp, one] at e
    exact mul_left_cancel₀ na e
  choose u hu using dbl
  have cubed : ∀ t, z t ^ 3 = 1 := by
    refine cube z u (fun t => mul_ne_zero na (nz _)) nc ?_ ?_
    · intro s r
      exact ratio χ add a _ _ _ _ (hu r s)
    · intro s r
      rw [y, y, y, y]
      have hz := congrArg Z (hu r s)
      rw [map_sub, map_nsmul, map_sub] at hz
      exact ratio χ add b _ _ _ _ hz
  apply bad
  obtain ⟨e, rfl⟩ := div3 d
  rw [show (3 : ℕ) • e = e + e + e by rw [three_nsmul, add_assoc], add, add, ← sq, ← pow_succ]
  refine generated p (fun x => χ x ^ 3) gen (fun x y => by rw [add, mul_pow]) ?_ e
  intro t
  have eq := (cubed t).trans (cubed 1).symm
  dsimp only [z] at eq
  rw [hp, one, mul_pow, mul_pow] at eq
  simpa using mul_left_cancel₀ (pow_ne_zero 3 na) eq

#print axioms character

noncomputable section

private abbrev R (G : Type*) [AddCommGroup G] := AddMonoidAlgebra (ZMod 2) G
private abbrev V (G : Type*) := G → ZMod 2

/-- A basis element of the group algebra. -/
private def T (d : G) : R G := AddMonoidAlgebra.of (ZMod 2) G (Multiplicative.ofAdd d)

private theorem Tzero : T (0 : G) = 1 := map_one (AddMonoidAlgebra.of (ZMod 2) G)

private theorem Tadd (d e : G) : T (d + e) = T d * T e :=
  map_mul (AddMonoidAlgebra.of (ZMod 2) G) (Multiplicative.ofAdd d) (Multiplicative.ofAdd e)

/-- The action by translations extended linearly. -/
private def shift : Multiplicative G →* Module.End (ZMod 2) (V G) where
  toFun d := {
    toFun := fun f x => f (x + d.toAdd)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  map_one' := by
    ext f x
    change f (x + 0) = f x
    rw [add_zero]
  map_mul' d e := by
    ext f x
    change f (x + (d.toAdd + e.toAdd)) = f (x + d.toAdd + e.toAdd)
    rw [add_assoc]

private def act : R G →ₐ[ZMod 2] Module.End (ZMod 2) (V G) :=
  AddMonoidAlgebra.lift _ _ _ shift

private theorem actT (d : G) (f : V G) (x : G) : act (T d) f x = f (x + d) := by
  rw [T, act, AddMonoidAlgebra.lift_of]
  rfl

/-- The common annihilator of the first components of all solutions
of (2). It suffices to work with this ideal in place of the
smaller ideal generated by all determinants. -/
private def ann (Z : G ≃+ G) (p : U → G) : Ideal (R G) where
  carrier := {a | ∀ f g k : V G, (∀ t, f + act (T (p t)) g + act (T (Z (p t))) k = 0) →
    act a f = 0}
  zero_mem' := by
    intro f g k h
    rw [map_zero]; rfl
  add_mem' := by
    intro a b ha hb f g k h
    rw [map_add, LinearMap.add_apply, ha f g k h, hb f g k h, add_zero]
  smul_mem' := by
    intro a b hb f g k h
    change act (a * b) f = 0
    rw [map_mul, Module.End.mul_apply, hb f g k h, map_zero]

/-- Elimination in a pair of differences of rows. -/
private theorem kill (X Y S W : R G) (g k : V G)
    (h : act X g + act Y k = 0) (j : act S g + act W k = 0) :
    act (X * W - Y * S) g = 0 := by
  have eq : act W (act X g + act Y k) = act Y (act S g + act W k) := by
    rw [h, j, map_zero, map_zero]
  rw [map_add, map_add, ← Module.End.mul_apply, ← Module.End.mul_apply (act W),
    ← Module.End.mul_apply (act Y), ← Module.End.mul_apply (act Y),
    ← map_mul, ← map_mul, ← map_mul, ← map_mul, mul_comm W Y, mul_comm W X] at eq
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  exact add_right_cancel eq

omit [CommGroup U] in
/-- The three rows at 1, i and t give a common annihilator. -/
private theorem determinant [One U] (Z : G ≃+ G) (p : U → G) (hp : p 1 = 0) (i t : U) :
    (T (p i) - 1) * (T (Z (p t)) - 1) - (T (Z (p i)) - 1) * (T (p t) - 1) ∈
      ann Z p := by
  intro f g k eq
  have base := eq 1
  rw [hp, map_zero, Tzero, map_one, Module.End.one_apply, Module.End.one_apply] at base
  let X := fun s => T (p s) - 1
  let Y := fun s => T (Z (p s)) - 1
  have h (s : U) : act (X s) g + act (Y s) k = 0 := by
    dsimp only [X, Y]
    rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, map_one,
      Module.End.one_apply, Module.End.one_apply, ← add_sub_add_comm, sub_eq_zero]
    apply add_left_cancel (a := f)
    rw [← add_assoc, ← add_assoc, eq, base]
  have hg := kill _ _ _ _ g k (h i) (h t)
  have hk := kill _ _ _ _ k g ((add_comm _ _).trans (h t)) ((add_comm _ _).trans (h i))
  rw [mul_comm (Y t), mul_comm (X t)] at hk
  change act (X i * Y t - Y i * X t) f = 0
  rw [add_assoc, add_eq_zero_iff_eq_neg] at base
  rw [base, map_neg, map_add, hg, hk, add_zero, neg_zero]

omit [CharP K 2] in
/-- Any field receiving the group algebra has characteristic two. -/
private theorem binary {S : Type*} [CommRing S] [Nontrivial S]
    (φ : ZMod 2 →+* S) : CharP S 2 := by
  apply (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
  rw [← map_natCast φ, CharP.cast_eq_zero (ZMod 2) 2, map_zero]

/-- Frobenius powers on translation differences. -/
private theorem frob (d : G) (n : ℕ) : (T d - 1) ^ (2 ^ n : ℕ) =
    T ((2 ^ n : ℕ) • d) - 1 := by
  let : CharP (R G) 2 := binary (algebraMap (ZMod 2) (R G))
  induction n with
  | zero => rw [pow_zero, pow_one, one_smul]
  | succ n ih =>
    rw [pow_succ, pow_mul, ih, Nat.mul_comm, mul_smul, two_nsmul, Tadd,
      CharTwo.sub_eq_add, CharTwo.add_sq, one_pow, sq, CharTwo.sub_eq_add]

/-- Use the fraction field of each prime quotient
to put the translation difference in the radical of the common annihilator. -/
private theorem radical (Z : G ≃+ G) (p : U → G) (hp : p 1 = 0)
    (gen : ∀ d : G, ∃ t s v u : U, d = p t - p s + (p v - p u))
    (surj : Function.Surjective (fun d : G => Z d - d))
    (div3 : ∀ d : G, ∃ e : G, (3 : ℕ) • e = d)
    (dbl : ∀ r : U, ∃ u : U, ∀ s : U,
      p (s * r * u) - p (s / u) = (2 : ℕ) • (p (s * r) - p s))
    (d : G) : T d - 1 ∈ (ann Z p).radical := by
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  intro P hP
  obtain ⟨le, prime⟩ := hP
  let L := FractionRing (R G ⧸ P)
  let ι := algebraMap (R G ⧸ P) L
  let φ := ι.comp (Ideal.Quotient.mk P)
  let : CharP L 2 := binary (φ.comp (algebraMap (ZMod 2) (R G)))
  have ker (x : R G) : φ x = 0 ↔ x ∈ P := by
    change ι (Ideal.Quotient.mk P x) = 0 ↔ _
    rw [← map_zero ι, (IsFractionRing.injective (R G ⧸ P) L).eq_iff,
      Ideal.Quotient.eq_zero_iff_mem]
  rw [← ker, map_sub, map_one, sub_eq_zero]
  refine character Z p hp gen surj div3 dbl (fun x => φ (T x))
    (by rw [Tzero, map_one]) (fun x y => by rw [Tadd, map_mul]) ?_ d
  intro i t
  have eq := (ker _).mpr (le (determinant Z p hp i t))
  simp only [map_sub, map_mul, map_one, sub_eq_zero] at eq
  exact eq

/-- For each d a single exponent works for every solution of
(2), at every base point. -/
theorem period (Z : G ≃+ G) (p : U → G) (hp : p 1 = 0)
    (gen : ∀ d : G, ∃ t s v u : U, d = p t - p s + (p v - p u))
    (surj : Function.Surjective (fun d : G => Z d - d))
    (div3 : ∀ d : G, ∃ e : G, (3 : ℕ) • e = d)
    (dbl : ∀ r : U, ∃ u : U, ∀ s : U,
      p (s * r * u) - p (s / u) = (2 : ℕ) • (p (s * r) - p s))
    (d : G) : ∃ n : ℕ, ∀ f g k : G → ZMod 2,
      (∀ (x : G) (t : U), f x + g (x + p t) + k (x + Z (p t)) = 0) →
      ∀ x, f (x + (2 ^ n : ℕ) • d) = f x := by
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp (radical Z p hp gen surj div3 dbl d)
  have h := (ann Z p).pow_mem_of_pow_mem hn (Nat.lt_two_pow_self.le)
  rw [frob] at h
  refine ⟨n, ?_⟩
  intro f g k eq x
  have hf := h f g k (by
    intro t
    funext y
    simp only [Pi.add_apply, actT, Pi.zero_apply]
    exact eq y t)
  rw [map_sub, LinearMap.sub_apply, map_one, Module.End.one_apply, sub_eq_zero] at hf
  rw [← actT _ f x, hf]

#print axioms period

/--
The geometric hypotheses and separating solutions of (2) are incompatible. -/
theorem contradiction {G U : Type*} [AddCommGroup G] [CommGroup U]
    (Z : G ≃+ G) (p : U → G) (hp : p 1 = 0)
    (gen : ∀ d : G, ∃ t s v u : U, d = p t - p s + (p v - p u))
    (surj : Function.Surjective (fun d : G => Z d - d))
    (div3 : ∀ d : G, ∃ e : G, (3 : ℕ) • e = d)
    (inf : ∃ d : G, ∀ n : ℕ, (2 ^ n : ℕ) • d ≠ 0)
    (dbl : ∀ r : U, ∃ u : U, ∀ s : U,
      p (s * r * u) - p (s / u) = (2 : ℕ) • (p (s * r) - p s))
    (sep : ∀ d : G, d ≠ 0 → ∃ f g k : G → ZMod 2,
      (∀ (x : G) (t : U), f x + g (x + p t) + k (x + Z (p t)) = 0) ∧ f 0 ≠ f d) :
    False := by
  obtain ⟨d, hd⟩ := inf
  obtain ⟨n, hn⟩ := period Z p hp gen surj div3 dbl d
  obtain ⟨f, g, k, eq, ne⟩ := sep _ (hd n)
  exact ne (by simpa only [zero_add] using (hn f g k eq 0).symm)

#print axioms contradiction

end
end Chord
