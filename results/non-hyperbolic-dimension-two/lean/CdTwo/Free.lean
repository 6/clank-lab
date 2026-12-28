import CdTwo.Pres

/-!
Free products of closed surface groups and free groups: when finitely generated, they have a finite
presentation with at most as many relators as generators.
-/

open Monoid

namespace CdTwo

/-! ### Surface groups -/

/-- The fundamental group of the closed orientable surface of genus `g`. -/
abbrev OSurf (g : ℕ) : Type := PresentedGroup
  ({(List.ofFn fun i : Fin g => FreeGroup.of (i, false) * FreeGroup.of (i, true) *
    (FreeGroup.of (i, false))⁻¹ * (FreeGroup.of (i, true))⁻¹).prod} :
    Set (FreeGroup (Fin g × Bool)))

/-- The fundamental group of the closed nonorientable surface of genus `k + 1`. -/
abbrev NSurf (k : ℕ) : Type := PresentedGroup
  ({(List.ofFn fun i : Fin (k + 1) => FreeGroup.of i ^ 2).prod} : Set (FreeGroup (Fin (k + 1))))

/-- Fundamental groups of closed surfaces. -/
def IsSurf (A : Type) [Group A] : Prop :=
  (∃ g, Nonempty (A ≃* OSurf g)) ∨ ∃ k, Nonempty (A ≃* NSurf k)

/-- Free groups, of any rank. -/
def IsFree (A : Type) [Group A] : Prop := ∃ ι : Type, Nonempty (A ≃* FreeGroup ι)

/-! ### Presentations -/

lemma lift_hom {K L α : Type} [Group K] [Group L] (f : K →* L) (x : α → K) (w : FreeGroup α) :
    FreeGroup.lift (fun i => f (x i)) w = f (FreeGroup.lift x w) := by
  have : FreeGroup.lift (fun i => f (x i)) = f.comp (FreeGroup.lift x) := by ext; simp
  rw [this]; rfl

lemma lift_map' {K α γ : Type} [Group K] (g : α → γ) (y : γ → K) (w : FreeGroup α) :
    FreeGroup.lift y (FreeGroup.map g w) = FreeGroup.lift (fun i => y (g i)) w := by
  have : (FreeGroup.lift y).comp (FreeGroup.map g) = FreeGroup.lift (fun i => y (g i)) := by
    ext; simp
  rw [← this]; rfl

namespace Pres

/-- Presentations pass to isomorphic groups. -/
def congr {K L α β : Type} [Group K] [Group L] (P : Pres K α β) (e : K ≃* L) : Pres L α β where
  x i := e (P.x i)
  r := P.r
  rel j := by
    have := lift_hom e.toMonoidHom P.x (P.r j)
    rw [P.rel, map_one] at this; exact this
  gen := by
    have : Set.range (fun i => e (P.x i)) = e.toMonoidHom '' Set.range P.x := by
      rw [← Set.range_comp]; rfl
    rw [this, ← MonoidHom.map_closure, P.gen, ← MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top.mpr e.surjective
  uni y h := by
    obtain ⟨f, hf⟩ := P.uni y h
    exact ⟨f.comp e.symm.toMonoidHom, fun i => by simp [hf]⟩

/-- The trivial group. -/
def triv (A : Type) [Group A] [Subsingleton A] : Pres A Empty Empty where
  x := Empty.elim
  r := Empty.elim
  rel := nofun
  gen := eq_top_iff.mpr fun a _ => by rw [Subsingleton.elim a 1]; exact one_mem _
  uni _ _ := ⟨1, nofun⟩

/-- Free groups. -/
def free (ι : Type) : Pres (FreeGroup ι) ι Empty where
  x := FreeGroup.of
  r := Empty.elim
  rel := nofun
  gen := FreeGroup.closure_range_of ι
  uni y _ := ⟨FreeGroup.lift y, fun _ => FreeGroup.lift_apply_of⟩

/-- Groups with one relator, which may be left out if it is trivial. -/
def one {α : Type} (r : FreeGroup α) (β : Type) (h : IsEmpty β → r = 1) :
    Pres (PresentedGroup ({r} : Set (FreeGroup α))) α β where
  x := PresentedGroup.of
  r _ := r
  rel _ := by
    have : FreeGroup.lift (PresentedGroup.of (rels := {r})) = PresentedGroup.mk {r} := by
      ext; simp [PresentedGroup.of]
    rw [this]; exact PresentedGroup.one_of_mem rfl
  gen := PresentedGroup.closure_range_of _
  uni y hy := by
    refine ⟨PresentedGroup.toGroup (f := y) ?_, fun i => PresentedGroup.toGroup.of _⟩
    intro r' hr'
    obtain rfl : r' = r := hr'
    rcases isEmpty_or_nonempty β with hβ | ⟨⟨j⟩⟩
    · rw [h hβ, map_one]
    · exact hy j

/-- Free products. -/
def coprod {I : Type} {A : I → Type} [∀ i, Group (A i)] {α β : I → Type}
    (P : ∀ i, Pres (A i) (α i) (β i)) : Pres (CoprodI A) (Σ i, α i) (Σ i, β i) where
  x p := CoprodI.of ((P p.1).x p.2)
  r p := FreeGroup.map (Sigma.mk p.1) ((P p.1).r p.2)
  rel p := by
    rw [lift_map']
    show FreeGroup.lift (fun i => (CoprodI.of : A p.1 →* CoprodI A) ((P p.1).x i)) _ = 1
    rw [lift_hom, (P p.1).rel, map_one]
  gen := by
    refine (Subgroup.eq_top_iff' _).mpr fun m => ?_
    induction m using CoprodI.induction_on with
    | one => exact one_mem _
    | of i a =>
      have ha : a ∈ Subgroup.closure (Set.range (P i).x) := by rw [(P i).gen]; trivial
      induction ha using Subgroup.closure_induction with
      | mem a ha => obtain ⟨j, rfl⟩ := ha; exact Subgroup.subset_closure ⟨⟨i, j⟩, rfl⟩
      | one => rw [map_one]; exact one_mem _
      | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
      | inv a _ ha => rw [map_inv]; exact inv_mem ha
    | mul a b ha hb => exact mul_mem ha hb
  uni y hy := by
    have ex : ∀ i, ∃ f : A i →* _, ∀ j, f ((P i).x j) = y ⟨i, j⟩ := fun i =>
      (P i).uni (fun j => y ⟨i, j⟩) fun j => by
        have := hy ⟨i, j⟩; rwa [lift_map'] at this
    choose f hf using ex
    exact ⟨CoprodI.lift f, fun p => by rw [CoprodI.lift_of, hf]⟩

end Pres

/-! ### Finiteness -/

lemma free_finite (ι : Type) [h : Group.FG (FreeGroup ι)] : Finite ι := by
  classical
  let f : FreeGroup ι →* Multiplicative (ι →₀ ℤ) :=
    FreeGroup.lift fun i => Multiplicative.ofAdd (Finsupp.single i 1)
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective x
    induction x using Finsupp.induction_linear with
    | zero => exact ⟨1, map_one _⟩
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
      exact ⟨a * b, by rw [map_mul, ha, hb]; rfl⟩
    | single i a =>
      refine ⟨FreeGroup.of i ^ a, ?_⟩
      rw [map_zpow]; simp only [f, FreeGroup.lift_apply_of]
      rw [← ofAdd_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one]
  have h1 : Group.FG (Multiplicative (ι →₀ ℤ)) := Group.fg_of_surjective hf
  have h2 : AddGroup.FG (ι →₀ ℤ) := AddGroup.fg_iff_mul_fg.mpr h1
  have h3 : Module.Finite ℤ (ι →₀ ℤ) := Module.Finite.iff_addGroup_fg.mpr h2
  exact Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℤ) (ι := ι))

section coprod

variable {I : Type} {A : I → Type} [∀ i, Group (A i)]

open Classical in
/-- Projection to one free factor. -/
noncomputable def prj (i : I) : CoprodI A →* A i :=
  CoprodI.lift (Pi.mulSingle (M := fun j => A j →* A i) i (MonoidHom.id _))

lemma prj_same (i : I) (a : A i) : prj i (CoprodI.of a) = a := by
  classical
  unfold prj; rw [CoprodI.lift_of, Pi.mulSingle_eq_same]; rfl

lemma prj_ne {i j : I} (h : j ≠ i) (a : A j) : prj i (CoprodI.of a) = 1 := by
  classical
  unfold prj; rw [CoprodI.lift_of, Pi.mulSingle_eq_of_ne h]; rfl

/-- A finitely generated free product has finitely many nontrivial factors. -/
lemma factors_finite [h : Group.FG (CoprodI A)] : {i | Nontrivial (A i)}.Finite := by
  classical
  obtain ⟨S, hS⟩ := Group.fg_def.mp h
  have sup : ∀ m : CoprodI A, ∃ J : Finset I, ∀ i ∉ J, prj i m = 1 := by
    intro m
    induction m using CoprodI.induction_on with
    | one => exact ⟨∅, fun i _ => map_one _⟩
    | of i a =>
      exact ⟨{i}, fun j hj => prj_ne (fun e => hj (by simp [e])) a⟩
    | mul a b ha hb =>
      obtain ⟨J, hJ⟩ := ha; obtain ⟨J', hJ'⟩ := hb
      refine ⟨J ∪ J', fun i hi => ?_⟩
      rw [Finset.notMem_union] at hi
      rw [map_mul, hJ i hi.1, hJ' i hi.2, one_mul]
  choose J hJ using sup
  refine (S.biUnion J).finite_toSet.subset fun i hi => ?_
  by_contra hn
  have hk : ∀ m, prj i m = (1 : A i) := by
    intro m
    have hm : m ∈ Subgroup.closure (S : Set (CoprodI A)) := by rw [hS]; trivial
    induction hm using Subgroup.closure_induction with
    | mem m hm =>
      refine hJ m i fun h => hn ?_
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨m, hm, h⟩)
    | one => exact map_one _
    | mul a b _ _ ha hb => rw [map_mul, ha, hb, one_mul]
    | inv a _ ha => rw [map_inv, ha, inv_one]
  obtain ⟨a, ha⟩ := @exists_ne _ hi 1
  exact ha (by rw [← prj_same i a, hk])

/-- **Few relators.** A finitely generated free product of closed surface groups and free groups has
a finite presentation with at most as many relators as generators. -/
theorem exists_pres {K : Type} [Group K] [Group.FG K] (e : K ≃* CoprodI A)
    (hA : ∀ i, IsSurf (A i) ∨ IsFree (A i)) :
    ∃ α β : Type, Finite α ∧ Nonempty (β ↪ α) ∧ Nonempty (Pres K α β) := by
  classical
  have hfg : Group.FG (CoprodI A) := Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
  have hfgA : ∀ i, Group.FG (A i) := fun i =>
    Group.fg_of_surjective (f := prj i) fun a => ⟨_, prj_same i a⟩
  have ex : ∀ i, ∃ α β : Type, Finite α ∧ Nonempty (β ↪ α) ∧ Nonempty (Pres (A i) α β) ∧
      (Subsingleton (A i) → IsEmpty α) := by
    intro i
    by_cases hs : Subsingleton (A i)
    · exact ⟨Empty, Empty, inferInstance, ⟨.refl _⟩, ⟨.triv _⟩, fun _ => inferInstance⟩
    rcases hA i with (⟨g, ⟨f⟩⟩ | ⟨k, ⟨f⟩⟩) | ⟨ι, ⟨f⟩⟩
    · refine ⟨Fin g × Bool, {_u : Unit // g ≠ 0}, inferInstance, ⟨⟨fun u =>
        (⟨0, Nat.pos_of_ne_zero u.2⟩, false), fun _ _ _ => Subsingleton.elim _ _⟩⟩,
        ⟨(Pres.one _ _ fun h => ?_).congr f.symm⟩, fun h => absurd h hs⟩
      have : g = 0 := by by_contra hg; exact h.false ⟨(), hg⟩
      subst this; simp
    · exact ⟨Fin (k + 1), Unit, inferInstance, ⟨⟨fun _ => 0, fun _ _ _ => rfl⟩⟩,
        ⟨(Pres.one _ _ fun h => (h.false ()).elim).congr f.symm⟩, fun h => absurd h hs⟩
    · have : Group.FG (FreeGroup ι) := 
        have := hfgA i
        Group.fg_of_surjective (f := f.toMonoidHom) f.surjective
      exact ⟨ι, Empty, free_finite ι, ⟨⟨Empty.elim, nofun⟩⟩, ⟨(Pres.free ι).congr f.symm⟩,
        fun h => absurd h hs⟩
  choose α β h1 h2 h3 h4 using ex
  have := factors_finite (A := A)
  have hfin : Finite {i | Nontrivial (A i)} := this
  refine ⟨Σ i, α i, Σ i, β i, ?_, ⟨⟨Sigma.map id fun i => (h2 i).some,
    Function.injective_id.sigma_map fun i => (h2 i).some.injective⟩⟩,
    ⟨(Pres.coprod fun i => (h3 i).some).congr e.symm⟩⟩
  have hn : ∀ p : Σ i, α i, Nontrivial (A p.1) := fun p =>
    not_subsingleton_iff_nontrivial.mp fun h => (h4 _ h).false p.2
  refine Finite.of_injective (β := Σ i : {i | Nontrivial (A i)}, α i) (fun p => ⟨⟨p.1, hn p⟩, p.2⟩) ?_
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  obtain ⟨rfl⟩ : i = j := congrArg (fun q => (q.1 : I)) h
  simpa using h

end coprod
end CdTwo
