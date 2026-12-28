import Mathlib

/-!
Integral chains on a set with a group action, as modules over the integral group ring. If the action
is free they are free modules, with the orbits as a basis.
-/

open Finsupp Module

namespace CdTwo

/-- The integral group ring. -/
abbrev ZG (K : Type) [Group K] := MonoidAlgebra ℤ K

/-- The augmentation of the group ring. -/
noncomputable def aug (K : Type) [Group K] : ZG K →+* ℤ := (MonoidAlgebra.lift ℤ ℤ K 1).toRingHom

@[simp] lemma aug_single {K : Type} [Group K] (k : K) (a : ℤ) :
    aug K (MonoidAlgebra.single k a) = a := by
  show MonoidAlgebra.lift ℤ ℤ K 1 _ = a
  rw [MonoidAlgebra.lift_single]; simp

/-- The integers with trivial action. -/
def Triv (K : Type) [Group K] : Type := ℤ

instance (K : Type) [Group K] : AddCommGroup (Triv K) := inferInstanceAs (AddCommGroup ℤ)
noncomputable instance (K : Type) [Group K] : Module (ZG K) (Triv K) :=
  Module.compHom ℤ (aug K)

lemma triv_smul {K : Type} [Group K] (r : ZG K) (z : Triv K) : r • z = (show Triv K from (aug K r * (show ℤ from z) : ℤ)) := rfl

section chains

variable (K S : Type) [Group K] [MulAction K S]

/-- Integral chains on a set with an action of `K`. -/
def Chn (K S : Type) [Group K] [MulAction K S] : Type := S →₀ ℤ

noncomputable instance : AddCommGroup (Chn K S) := inferInstanceAs (AddCommGroup (S →₀ ℤ))

/-- The action on chains. -/
noncomputable def rep : K →* Module.End ℤ (S →₀ ℤ) where
  toFun k := Finsupp.lmapDomain ℤ ℤ (k • ·)
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_smul]

noncomputable instance : Module (ZG K) (Chn K S) :=
  Module.compHom (S →₀ ℤ) (MonoidAlgebra.lift ℤ (Module.End ℤ (S →₀ ℤ)) K (rep K S)).toRingHom

variable {K S}

/-- A cell, as a chain. -/
noncomputable def cell (K : Type) [Group K] [MulAction K S] (s : S) (a : ℤ) : Chn K S :=
  Finsupp.single s a

lemma smul_def' (k : K) (a : ℤ) (x : Chn K S) :
    MonoidAlgebra.single k a • x = a • (Finsupp.mapDomain (k • ·) (x : S →₀ ℤ) : S →₀ ℤ) := by
  show MonoidAlgebra.lift ℤ (Module.End ℤ (S →₀ ℤ)) K (rep K S) (MonoidAlgebra.single k a) x = _
  rw [MonoidAlgebra.lift_single]; rfl

lemma smul_cell (k : K) (a b : ℤ) (s : S) :
    MonoidAlgebra.single k a • cell K s b = cell K (k • s) (a * b) := by
  rw [smul_def']; unfold cell; rw [Finsupp.mapDomain_single, Finsupp.smul_single]; rfl

lemma chn_ind {p : Chn K S → Prop} (x : Chn K S) (h0 : p 0) (ha : ∀ x y, p x → p y → p (x + y))
    (hs : ∀ s a, p (cell K s a)) : p x :=
  Finsupp.induction_linear (motive := p) x h0 ha hs

lemma ring_ind {p : ZG K → Prop} (r : ZG K) (h0 : p 0) (ha : ∀ x y, p x → p y → p (x + y))
    (hs : ∀ k a, p (MonoidAlgebra.single k a)) : p r := by
  induction r using MonoidAlgebra.induction with
  | zero => exact h0
  | single_add a b f _ _ ih => exact ha _ _ (hs _ _) ih

/-- Additive maps that respect the action on cells are linear over the group ring. -/
noncomputable def mkLin {V : Type} [AddCommGroup V] [Module (ZG K) V] (f : (S →₀ ℤ) →+ V)
    (hf : ∀ (k : K) s, f (Finsupp.single (k • s) 1) =
      (MonoidAlgebra.single k 1 : ZG K) • f (Finsupp.single s 1)) : Chn K S →ₗ[ZG K] V where
  toFun x := f x
  map_add' x y := f.map_add x y
  map_smul' := by
    have h1 : ∀ s a, f (Finsupp.single s a) = a • f (Finsupp.single s 1) := fun s a => by
      rw [← map_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one]
    have h2 : ∀ (k : K) (a : ℤ), (MonoidAlgebra.single k a : ZG K) = a • MonoidAlgebra.single k 1 := by
      intro k a; rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    intro r x
    show f (r • x) = r • f x
    induction r using ring_ind with
    | h0 => rw [zero_smul, zero_smul]; exact f.map_zero
    | ha r r' h h' => rw [add_smul, add_smul, ← h, ← h']; exact f.map_add _ _
    | hs k a =>
      induction x using chn_ind with
      | h0 => rw [smul_zero]; show f 0 = _ • f 0; rw [f.map_zero, smul_zero]
      | ha x y h h' =>
        rw [smul_add]
        show f (_ + _) = _ • f (x + y)
        refine (f.map_add _ _).trans ?_
        rw [h, h', ← smul_add]; exact congrArg _ (f.map_add _ _).symm
      | hs s b =>
        rw [smul_cell]
        show f (Finsupp.single _ _) = _ • f (Finsupp.single _ _)
        rw [h1, hf, h1 s b, h2 k a, smul_comm _ b, mul_comm, mul_smul, smul_assoc]

lemma mkLin_apply {V : Type} [AddCommGroup V] [Module (ZG K) V] (f : (S →₀ ℤ) →+ V) (hf) (x) :
    mkLin (K := K) f hf x = f x := rfl

variable (K S) in
/-- The set of orbits. -/
abbrev Orb := Quotient (MulAction.orbitRel K S)

variable (K) in
/-- The orbit of a point. -/
def orb (s : S) : Orb K S := Quotient.mk _ s

lemma orb_smul (k : K) (s : S) : orb K (k • s) = orb K s :=
  Quotient.sound (MulAction.orbitRel_apply.mpr ⟨k, rfl⟩)

lemma orb_eq {s s' : S} : orb K s = orb K s' ↔ ∃ k : K, k • s' = s := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨k, hk⟩ := MulAction.orbitRel_apply.mp (Quotient.exact h)
    exact ⟨k, hk⟩
  · rintro ⟨k, rfl⟩; exact orb_smul k s'

lemma exists_pos (s : S) : ∃ k : K, k • (orb K s).out = s :=
  orb_eq.mp (Quotient.out_eq (orb K s)).symm

variable (K) in
/-- The position of a point in its orbit. -/
noncomputable def pos (s : S) : K := (exists_pos (K := K) s).choose

lemma pos_smul_out (s : S) : pos K s • (orb K s).out = s := (exists_pos (K := K) s).choose_spec

section free

variable (hS : ∀ (k : K) (s : S), k • s = s → k = 1)
include hS

lemma pos_smul (k : K) (s : S) : pos K (k • s) = k * pos K s := by
  have h1 := pos_smul_out (K := K) (k • s)
  rw [orb_smul] at h1
  have h2 : (k * pos K s) • (orb K s).out = k • s := by rw [mul_smul, pos_smul_out]
  have := hS ((k * pos K s)⁻¹ * pos K (k • s)) (orb K s).out (by
    rw [mul_smul, h1, ← h2, inv_smul_smul])
  exact (inv_mul_eq_one.mp this).symm

/-- Chains on a free `K`-set form a free module, with a basis indexed by the orbits. -/
noncomputable def cbasis : Basis (Orb K S) (ZG K) (Chn K S) := by
  classical
  let Φ : (Orb K S →₀ ZG K) →ₗ[ZG K] Chn K S :=
    Finsupp.linearCombination (ZG K) fun o => cell K o.out 1
  let Ψ : (S →₀ ℤ) →+ (Orb K S →₀ ZG K) :=
    Finsupp.liftAddHom fun s => (Finsupp.singleAddHom (orb K s)).comp
      (MonoidAlgebra.singleAddHom (pos K s))
  have hΨ : ∀ s a, Ψ (Finsupp.single s a) = Finsupp.single (orb K s) (MonoidAlgebra.single (pos K s) a) :=
    fun s a => by simp [Ψ]
  have hΦ : ∀ o r, Φ (Finsupp.single o r) = r • cell K o.out 1 := fun o r => by simp [Φ]
  have h1 : ∀ x, Ψ (Φ x) = x := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact Ψ.map_zero
    | add x y hx hy =>
      rw [map_add]; exact (Ψ.map_add _ _).trans (by rw [hx, hy])
    | single o r =>
      rw [hΦ]
      induction r using ring_ind with
      | h0 => rw [zero_smul, Finsupp.single_zero]; exact Ψ.map_zero
      | ha r r' h h' =>
        rw [add_smul, Finsupp.single_add]; exact (Ψ.map_add _ _).trans (by rw [h, h'])
      | hs k a =>
        rw [smul_cell, mul_one]
        refine (hΨ _ _).trans ?_
        have e : orb K o.out = o := Quotient.out_eq o
        have e2 : pos K o.out = 1 := hS _ o.out (by
          have := pos_smul_out (K := K) o.out; rwa [e] at this)
        rw [orb_smul, e, pos_smul hS, e2, mul_one]
  have h2 : Function.Surjective Φ := by
    intro x
    induction x using chn_ind with
    | h0 => exact ⟨0, map_zero _⟩
    | ha x y hx hy =>
      obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, map_add _ _ _⟩
    | hs s a =>
      refine ⟨Finsupp.single (orb K s) (MonoidAlgebra.single (pos K s) a), ?_⟩
      rw [hΦ, smul_cell, pos_smul_out, mul_one]
  exact Basis.ofRepr (LinearEquiv.ofBijective Φ
    ⟨fun x y h => by rw [← h1 x, h, h1], h2⟩).symm

/-- Orbits of a subgroup: a coset and an orbit of the group. -/
lemma orb_prod (L : Subgroup K) :
    Nonempty (Orb L S ≃ Quotient (QuotientGroup.rightRel L) × Orb K S) := by
  let f : S → Quotient (QuotientGroup.rightRel L) × Orb K S :=
    fun s => (Quotient.mk _ (pos K s), orb K s)
  have hf : ∀ s s', f s = f s' ↔ orb L s = orb L s' := by
    intro s s'
    rw [orb_eq]
    constructor
    · intro h
      have h1 := Quotient.exact (congrArg Prod.fst h)
      have h2 : orb K s = orb K s' := congrArg Prod.snd h
      have h1 : pos K s' * (pos K s)⁻¹ ∈ L := QuotientGroup.rightRel_apply.mp h1
      refine ⟨⟨_, L.inv_mem h1⟩, ?_⟩
      show (pos K s' * (pos K s)⁻¹)⁻¹ • s' = s
      have a := pos_smul_out (K := K) s'
      have b := pos_smul_out (K := K) s
      rw [← h2] at a
      calc (pos K s' * (pos K s)⁻¹)⁻¹ • s' =
          (pos K s' * (pos K s)⁻¹)⁻¹ • pos K s' • (orb K s).out := by rw [a]
        _ = pos K s • (orb K s).out := by rw [smul_smul]; congr 1; group
        _ = s := b
    · rintro ⟨l, rfl⟩
      refine Prod.ext ?_ (orb_smul (l : K) s')
      refine Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)
      show pos K s' * (pos K ((l : K) • s'))⁻¹ ∈ L
      rw [pos_smul hS, mul_inv_rev, mul_inv_cancel_left]; exact L.inv_mem l.2
  exact ⟨Equiv.ofBijective (Quotient.lift f fun s s' h => (hf s s').mpr (Quotient.sound h)) (by
      constructor
      · rintro ⟨s⟩ ⟨s'⟩ h; exact (hf s s').mp h
      · rintro ⟨⟨k⟩, o⟩
        refine ⟨orb L (k • o.out), ?_⟩
        show (_, _) = _
        have e : orb K o.out = o := Quotient.out_eq o
        have e2 : pos K o.out = 1 := hS _ o.out (by
          have := pos_smul_out (K := K) o.out; rwa [e] at this)
        rw [pos_smul hS, e2, mul_one, orb_smul, e]; rfl)⟩

/-- A subgroup has, in each orbit, as many orbits as its index. -/
lemma card_orb (L : Subgroup K) : Nat.card (Orb L S) = L.index * Nat.card (Orb K S) := by
  obtain ⟨e⟩ := orb_prod hS L
  rw [Nat.card_congr e, Nat.card_prod, Subgroup.index,
    Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel L)]

lemma finite_orb (L : Subgroup K) [L.FiniteIndex] [Finite (Orb K S)] : Finite (Orb L S) := by
  obtain ⟨e⟩ := orb_prod hS L
  have : Finite (Quotient (QuotientGroup.rightRel L)) :=
    Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel L).symm
  exact Finite.of_equiv _ e.symm

end free
end chains
end CdTwo
