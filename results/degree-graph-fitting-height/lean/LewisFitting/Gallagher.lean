import LewisFitting.Coprime

/- Tensor with an inflated irreducible.
On restriction, each simple constituent gives a whole copy of V. -/
namespace Lewis.Gallagher
open Representation Module TensorProduct
noncomputable section
variable {P T C V : Type} [Group P] [Group T] [Group C] [AddCommGroup V]
  [Module ℂ V] {k : ℕ}

abbrev W (k : ℕ) := Fin k → ℂ
abbrev M (V : Type) [AddCommGroup V] [Module ℂ V] (k : ℕ) := V ⊗[ℂ] W k

def π (i : Fin k) : M V k →ₗ[ℂ] V :=
  (TensorProduct.rid ℂ V).toLinearMap.comp (TensorProduct.map LinearMap.id (LinearMap.proj i))

theorem proj (v : V) (w : W k) (i : Fin k) : π i (v ⊗ₜ[ℂ] w) = w i • v := by
  simp [π]

theorem detect {x y : M V k} (eq : ∀ i, π i x = π i y) : x = y := by
  have expand (z : M V k) : ∑ i, π i z ⊗ₜ[ℂ] (Pi.single i 1 : W k) = z := by
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add,add_tmul,Finset.sum_add_distrib,ha,hb]
    | tmul v w =>
      simp only [proj,smul_tmul,← tmul_sum]
      congr 1
      funext j
      simp [Finset.sum_apply,Pi.single_apply]
  exact (expand x).symm.trans (by simp_rw [eq]; exact expand y)

variable [FiniteDimensional ℂ V] (σ : Representation ℂ P V) [σ.IsIrreducible]
def copies (σ : Representation ℂ P V) (k : ℕ) :=
  σ.tprod (Representation.trivial ℂ P (W k))

omit [FiniteDimensional ℂ V] [σ.IsIrreducible] in
theorem copyMap (i : Fin k) (p : P) (v : M V k) :
    π i (copies σ k p v) = σ p (π i v) := by
  induction v using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul v w =>
    rw [copies,tprod_apply,map_tmul,proj,proj,map_smul]
    rfl

theorem simpleCopy {Z : Type} [AddCommGroup Z] [Module ℂ Z]
    (τ : Representation ℂ P Z) (ir : τ.IsIrreducible) (ι : Z →ₗ[ℂ] M V k)
    (inj : Function.Injective ι) (hι : ∀ p v, ι (τ p v) = copies σ k p (ι v))
    (A : Subrepresentation (copies σ k)) (mem : ∀ z, ι z ∈ A.toSubmodule) :
    ∃ w : W k, w ≠ 0 ∧ ∀ v : V, v ⊗ₜ[ℂ] w ∈ A.toSubmodule := by
  classical
  let f (i : Fin k) : IntertwiningMap τ σ :=
    ⟨(π i).comp ι,fun p => LinearMap.ext fun v => by
      change π i (ι (τ p v)) = _
      rw [hι]; exact copyMap σ i p (ι v)⟩
  have : Nontrivial Z := nonzeroRep ir
  obtain ⟨v,hv⟩ := exists_ne (0 : Z)
  have some : ∃ i, f i ≠ 0 := by
    by_contra! all
    apply hv
    apply inj
    apply detect
    intro i
    change f i v = f i 0
    rw [all]; rfl
  obtain ⟨j,hj⟩ := some
  have bz := Representation.IsIrreducible.bijective_or_eq_zero (f j)
  have bij := bz.resolve_right hj
  let e := LinearEquiv.ofBijective (f j).toLinearMap bij
  have intw (i : Fin k) (p : P) :
      ((f i).toLinearMap.comp e.symm.toLinearMap) * σ p =
        σ p * ((f i).toLinearMap.comp e.symm.toLinearMap) := by
    apply LinearMap.ext
    intro x
    obtain ⟨x,rfl⟩ := e.surjective x
    have c : σ p (e x) = e (τ p x) :=
      ((f j).isIntertwining _ _ p x).symm
    simp only [End.mul_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,c,e.symm_apply_apply]
    exact (f i).isIntertwining _ _ p x
  choose w hw using fun i => schurScalar σ _ (intw i)
  have tensor (x : V) : ι (e.symm x) = x ⊗ₜ[ℂ] w := by
    apply detect
    intro i
    rw [proj]
    exact congrArg (fun a : End ℂ V => a x) (hw i)
  refine ⟨w,?_,fun x => by rw [← tensor]; exact mem _⟩
  intro eq
  have z := tensor (e v)
  rw [e.symm_apply_apply,eq,tmul_zero] at z
  exact hv (inj (z.trans (map_zero ι).symm))

theorem copy (A : Subrepresentation (copies σ k)) (ne : A.toSubmodule ≠ ⊥) :
    ∃ w : W k, w ≠ 0 ∧ ∀ v : V, v ⊗ₜ[ℂ] w ∈ A.toSubmodule := by
  classical
  have : Nontrivial A.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr ne
  obtain ⟨U,ir⟩ := constituent A.toRepresentation
  let ι := A.toSubmodule.subtype.comp U.toSubmodule.subtype
  exact simpleCopy σ (Z := U.toSubmodule) U.toRepresentation ir ι
    (A.toSubmodule.subtype_injective.comp U.toSubmodule.subtype_injective)
    (fun _ _ => rfl) A (fun z => z.val.property)

variable (i : P →* T) (q : T →* C) (τ : Representation ℂ T V)
  (μ : Representation ℂ C (W k))

theorem gallagher (sur : Function.Surjective q) (van : ∀ p, q (i p) = 1)
    (res : ∀ p, τ (i p) = σ p) (ir : μ.IsIrreducible) :
    (τ.tprod (μ.comp q)).IsIrreducible := by
  have : Nontrivial V := nonzeroRep (inferInstance : σ.IsIrreducible)
  have : Nontrivial (W k) := nonzeroRep ir
  have : Nontrivial (M V k) := (finrank_pos_iff (R := ℂ)).mp (by
    rw [finrank_tensorProduct]; exact Nat.mul_pos (finrank_pos) (finrank_pos))
  apply irreducible
  intro A ne
  have rest (p : P) : (τ.tprod (μ.comp q)) (i p) = copies σ k p := by
    rw [copies,tprod_apply,tprod_apply,MonoidHom.comp_apply,van,map_one,res]; rfl
  let A' : Subrepresentation (copies σ k) :=
    ⟨A.toSubmodule,fun p v hv => by rw [← rest]; exact A.apply_mem_toSubmodule _ hv⟩
  obtain ⟨w,nz,all⟩ := copy σ A' ne
  let B : Subrepresentation μ := {
    toSubmodule := {
      carrier := {x | ∀ v : V, v ⊗ₜ[ℂ] x ∈ A.toSubmodule}
      zero_mem' := by intro v; simp
      add_mem' := fun hx hy v => by rw [tmul_add]; exact A.toSubmodule.add_mem (hx v) (hy v)
      smul_mem' := fun a _ hx v => by rw [tmul_smul]; exact A.toSubmodule.smul_mem a (hx v)
    }
    apply_mem_toSubmodule := by
      intro c x hx v
      obtain ⟨t,rfl⟩ := sur c
      have h := A.apply_mem_toSubmodule t (hx (τ t⁻¹ v))
      rw [tprod_apply,map_tmul,← End.mul_apply,← map_mul,mul_inv_cancel,map_one] at h
      exact h
  }
  have : IsSimpleOrder (Subrepresentation μ) := ir
  rcases IsSimpleOrder.eq_bot_or_eq_top B with b|b
  · have m : w ∈ B.toSubmodule := all
    rw [b] at m
    exact (nz m).elim
  apply eq_top_iff.mpr
  intro z _
  induction z using TensorProduct.inductionOn with
  | tmul v x => exact (show x ∈ B.toSubmodule by rw [b]; trivial) v
  | add _ _ ha hb => exact A.toSubmodule.add_mem (ha trivial) (hb trivial)

omit [FiniteDimensional ℂ V] in
theorem scalar (t : T) (van : q t = 1) (a : ℂ) (eq : τ t = a • 1)
    (z : M V k) : τ.tprod (μ.comp q) t z = a • z := by
  induction z using TensorProduct.inductionOn with
  | tmul v x =>
    rw [tprod_apply,map_tmul,eq,MonoidHom.comp_apply,van,map_one,smul_tmul']
    rfl
  | add _ _ ha hb => rw [map_add,smul_add,ha,hb]

end
end Lewis.Gallagher
