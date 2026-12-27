import LewisFitting.Basic

/- Induction with a separating scalar action.
The normal subgroup may be smaller than the kernel of the coset action. -/
namespace Lewis
noncomputable section
variable {X V : Type} [Group X] [AddCommGroup V] [Module ℂ V]

theorem nonzeroRep {σ : Representation ℂ X V} (h : σ.IsIrreducible) : Nontrivial V := by
  have : IsSimpleOrder (Subrepresentation σ) := h
  by_contra! sub
  apply (bot_ne_top : (⊥ : Subrepresentation σ) ≠ ⊤)
  apply Subrepresentation.ext
  change (⊥ : Submodule ℂ V) = ⊤
  exact eq_top_iff.mpr (fun x _ => Subsingleton.elim x 0)

theorem irreducible {σ : Representation ℂ X V} [Nontrivial V]
    (h : ∀ A : Subrepresentation σ, A.toSubmodule ≠ ⊥ → A.toSubmodule = ⊤) :
    σ.IsIrreducible := by
  have : Nontrivial (Subrepresentation σ) := ⟨⊥,⊤,fun e =>
    (bot_ne_top : (⊥ : Submodule ℂ V) ≠ ⊤) (congrArg Subrepresentation.toSubmodule e)⟩
  exact ⟨fun A => or_iff_not_imp_left.mpr fun ne => Subrepresentation.ext (h A
    (fun e => ne (Subrepresentation.ext e)))⟩

theorem coordinates {σ : Representation ℂ X V} (h : σ.IsIrreducible)
    [FiniteDimensional ℂ V] {k : ℕ} (d : Module.finrank ℂ V = k) : degree X k := by
  let W := Fin k → ℂ
  have : IsSimpleOrder (Subrepresentation σ) := h
  let e : V ≃ₗ[ℂ] W := LinearEquiv.ofFinrankEq V W (by simp [W,d])
  have : Nontrivial V := nonzeroRep h
  have : Nontrivial W := e.injective.nontrivial
  let τ : Representation ℂ X W := (LinearEquiv.conjAlgEquiv ℂ e).toMonoidHom.comp σ
  refine ⟨τ,irreducible ?_⟩
  intro A ne
  let B : Subrepresentation σ := ⟨A.toSubmodule.comap e.toLinearMap,by
    intro g v hv
    have z := A.apply_mem_toSubmodule g (v := e v) hv
    change e (σ g (e.symm (e v))) ∈ _ at z
    rw [e.symm_apply_apply] at z
    exact z⟩
  rcases IsSimpleOrder.eq_bot_or_eq_top B with b|b
  · apply (ne (eq_bot_iff.mpr ?_)).elim
    intro x hx
    have y : e.symm x ∈ B.toSubmodule := by
      change e (e.symm x) ∈ A.toSubmodule
      rwa [e.apply_symm_apply]
    rw [b] at y
    exact (map_eq_zero_iff _ e.symm.injective).mp y
  apply eq_top_iff.mpr
  intro x _
  have y : e.symm x ∈ B.toSubmodule := by rw [b]; trivial
  change e (e.symm x) ∈ A.toSubmodule at y
  rwa [e.apply_symm_apply] at y

namespace Induce
variable {T : Subgroup X} (σ : Representation ℂ T V)

def rep (i : X ⧸ T) : X := i.out

theorem mkRep (i : X ⧸ T) : (↑(rep i) : X ⧸ T) = i := i.out_eq

def step (g : X) (i : X ⧸ T) : T :=
  ⟨(rep i)⁻¹ * (g * rep (g⁻¹ • i)),QuotientGroup.eq.mp (by
    change (↑(rep i) : X ⧸ T) = g • (↑(rep (g⁻¹ • i)) : X ⧸ T)
    rw [mkRep,mkRep,smul_inv_smul])⟩

def induced : Representation ℂ X ((X ⧸ T) → V) where
  toFun g := {
    toFun f i := σ (step g i) (f (g⁻¹ • i))
    map_add' := fun _ _ => funext fun _ => map_add _ _ _
    map_smul' := fun _ _ => funext fun _ => map_smul _ _ _
  }
  map_one' := by
    apply LinearMap.ext
    intro f
    funext i
    change σ (step 1 i) (f ((1 : X)⁻¹ • i)) = f i
    rw [show step 1 i = 1 from Subtype.ext (by simp [step]),map_one,inv_one,one_smul]; rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    funext i
    have eq : step (g*h) i = step g i * step h (g⁻¹ • i) := by
      apply Subtype.ext
      simp [step,mul_inv_rev,mul_smul,mul_assoc]
    change σ (step (g*h) i) (f ((g*h)⁻¹ • i)) =
      σ (step g i) (σ (step h (g⁻¹ • i)) (f (h⁻¹ • g⁻¹ • i)))
    rw [eq,map_mul,mul_inv_rev,mul_smul]; rfl

theorem transfer (i j : X ⧸ T) (t : T) (f : (X ⧸ T) → V) :
    induced σ (rep i * t.val * (rep j)⁻¹) f i = σ t (f j) := by
  let g := rep i * t.val * (rep j)⁻¹
  have eq : g⁻¹ • i = j := by
    rw [← mkRep i]
    change (↑(g⁻¹ * rep i) : X ⧸ T) = j
    rw [show g⁻¹ * rep i = rep j * t.val⁻¹ by simp [g,mul_assoc],
      QuotientGroup.mk_mul_of_mem _ (T.inv_mem t.property),mkRep]
  have u : step g i = t := by
    apply Subtype.ext
    change (rep i)⁻¹ * (g * rep (g⁻¹ • i)) = _
    rw [eq]; simp [g,mul_assoc]
  change σ (step g i) (f (g⁻¹ • i)) = _
  rw [eq,u]

theorem project (h : σ.IsIrreducible) (B : Subrepresentation (induced σ))
    (ne : B.toSubmodule ≠ ⊥) (i : X ⧸ T) (v : V) :
    ∃ f ∈ B.toSubmodule, f i = v := by
  have : IsSimpleOrder (Subrepresentation σ) := h
  let C : Subrepresentation σ := ⟨B.toSubmodule.map (LinearMap.proj i),by
    rintro t _ ⟨f,hf,rfl⟩
    exact ⟨_,B.apply_mem_toSubmodule _ hf,transfer σ i i t f⟩⟩
  rcases IsSimpleOrder.eq_bot_or_eq_top C with z|z
  · apply (ne (eq_bot_iff.mpr ?_)).elim
    intro f hf
    change f = 0
    funext j
    have m : σ 1 (f j) ∈ C.toSubmodule := ⟨_,B.apply_mem_toSubmodule _ hf,transfer σ i j 1 f⟩
    rw [z,map_one] at m
    exact m
  exact (show v ∈ C.toSubmodule by rw [z]; trivial)

def Separates : Prop :=
  ∀ i j : X ⧸ T, i ≠ j → ∃ g : X, ∃ a b : ℂ, a ≠ b ∧
    ∀ f : (X ⧸ T) → V, induced σ g f i = a • f i ∧ induced σ g f j = b • f j ∧
      ∀ k, f k = 0 → induced σ g f k = 0

theorem isolate (h : σ.IsIrreducible) (B : Subrepresentation (induced σ))
    (ne : B.toSubmodule ≠ ⊥) (sep : Separates σ) (i : X ⧸ T) (v : V)
    (S : Finset (X ⧸ T)) (hi : i ∉ S) :
    ∃ f ∈ B.toSubmodule, f i = v ∧ ∀ j ∈ S, f j = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨f,hf,e⟩ := project σ h B ne i v
    exact ⟨f,hf,e,by simp⟩
  | @insert j S hj ih =>
    rw [Finset.mem_insert,not_or] at hi
    obtain ⟨f,hf,e,hS⟩ := ih hi.2
    obtain ⟨g,a,b,ab,p⟩ := sep i j hi.1
    refine ⟨_,B.toSubmodule.smul_mem (a-b)⁻¹
      (B.toSubmodule.sub_mem (B.apply_mem_toSubmodule g hf) (B.toSubmodule.smul_mem b hf)),?_,?_⟩
    · simp only [Pi.smul_apply,Pi.sub_apply,(p f).1,← sub_smul,inv_smul_smul₀
        (sub_ne_zero.mpr ab),e]
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|m
    · simp [(p f).2.1]
    simp [(p f).2.2 k (hS k m),hS k m]

theorem simple [Finite X] (h : σ.IsIrreducible) (sep : Separates σ) :
    (induced σ).IsIrreducible := by
  classical
  have : Nontrivial V := nonzeroRep h
  let : Fintype (X ⧸ T) := Fintype.ofFinite _
  apply irreducible
  intro B ne
  apply eq_top_iff.mpr
  intro u _
  have matchOn (S : Finset (X ⧸ T)) : ∃ f ∈ B.toSubmodule, ∀ i ∈ S, f i = u i := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0,B.toSubmodule.zero_mem,by simp⟩
    | @insert i S hi ih =>
      obtain ⟨f,hf,z⟩ := ih
      obtain ⟨r,hr,e,w⟩ := isolate σ h B ne sep i (u i - f i) S hi
      refine ⟨_,B.toSubmodule.add_mem hr hf,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|m
      · simp [e]
      simp [w j m,z j m]
  obtain ⟨f,hf,e⟩ := matchOn Finset.univ
  rwa [← show f = u from funext fun i => e i (Finset.mem_univ i)]

variable {N : Subgroup X} [n : N.Normal] (le : N ≤ T) (χ : N →* ℂˣ)

include le in
theorem scalar (res : ∀ a : N, ∀ v, σ (Subgroup.inclusion le a) v = (χ a : ℂ) • v)
    (a : N) (i : X ⧸ T) (f : (X ⧸ T) → V) :
    induced σ a.val f i = (χ (MulAut.conjNormal (rep i)⁻¹ a) : ℂ) • f i := by
  have eq : a.val⁻¹ • i = i := by
    rw [← mkRep i]
    change (↑(a.val⁻¹ * rep i) : X ⧸ T) = ↑(rep i)
    symm
    apply QuotientGroup.eq.mpr
    apply le
    simpa [mul_assoc] using n.conj_mem _ (N.inv_mem a.property) (rep i)⁻¹
  change σ (step a.val i) (f (a.val⁻¹ • i)) = _
  have k : step a.val i = Subgroup.inclusion le (MulAut.conjNormal (rep i)⁻¹ a) := by
    apply Subtype.ext
    change (rep i)⁻¹ * (a.val * rep (a.val⁻¹ • i)) = (rep i)⁻¹ * a.val * ((rep i)⁻¹)⁻¹
    rw [eq,inv_inv,mul_assoc]
  rw [eq,k,res]

include le in
theorem inducedDegree [Finite X] [FiniteDimensional ℂ V] {k : ℕ}
    (h : σ.IsIrreducible) (dim : Module.finrank ℂ V = k)
    (res : ∀ a : N, ∀ v, σ (Subgroup.inclusion le a) v = (χ a : ℂ) • v)
    (inertia : ∀ g : X, (∀ a, χ (MulAut.conjNormal g a) = χ a) → g ∈ T) :
    degree X (T.index*k) := by
  let : Fintype (X ⧸ T) := Fintype.ofFinite _
  apply coordinates (σ := induced σ)
  · apply simple σ h
    intro i j ne
    have diff : ∃ a : N, χ (MulAut.conjNormal (rep i)⁻¹ a) ≠ χ (MulAut.conjNormal (rep j)⁻¹ a) := by
      by_contra! all
      apply ne
      rw [← mkRep i,← mkRep j]
      apply QuotientGroup.eq.mpr
      apply inertia
      intro a
      rw [map_mul,MulAut.mul_apply,all]
      simp
    obtain ⟨a,ha⟩ := diff
    refine ⟨a.val,_,_,mt Units.ext ha,fun f => ⟨scalar σ le χ res a i f,
      scalar σ le χ res a j f,fun l hl => ?_⟩⟩
    rw [scalar σ le χ res,hl,smul_zero]
  rw [Module.finrank_pi_fintype]
  simp [dim,Subgroup.index,Nat.card_eq_fintype_card]

end Induce
end
end Lewis
