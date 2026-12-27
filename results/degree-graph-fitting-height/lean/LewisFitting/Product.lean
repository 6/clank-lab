import LewisFitting.Theorem

/- Irreducible degrees of a direct product, and the prime graph of G × T. -/
namespace Lewis
open Representation Module TensorProduct
noncomputable section

theorem irreducibleOfEquiv {X V W : Type} [Group X] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ X V} (h : σ.IsIrreducible)
    (τ : Representation ℂ X W) (e : V ≃ₗ[ℂ] W) (eq : ∀ g v, τ g (e v) = e (σ g v)) :
    τ.IsIrreducible := by
  have : IsSimpleOrder (Subrepresentation σ) := h
  have : Nontrivial V := nonzeroRep h
  have : Nontrivial W := e.injective.nontrivial
  refine irreducible ?_
  intro A ne
  let B : Subrepresentation σ := ⟨A.toSubmodule.comap e.toLinearMap,by
    intro g v hv
    have z := A.apply_mem_toSubmodule g (v := e v) hv
    rw [eq] at z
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

variable {G T : Type} [Group G] [Group T]

section eval
variable {A V E : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

/-- Evaluation A ⊗ E → V is bijective when E is an irreducible T-space of
G-maps from A into the irreducible G × T-space V. -/
theorem evaluation [Finite T] (σ : Representation ℂ G A) (hσ : σ.IsIrreducible)
    (ρ : Representation ℂ (G × T) V) (hρ : ρ.IsIrreducible)
    (μ₀ : Representation ℂ T E) (hE : μ₀.IsIrreducible) (val : E →ₗ[ℂ] (A →ₗ[ℂ] V))
    (inj : Function.Injective val)
    (eqG : ∀ u g v, val u (σ g v) = ρ (g,1) (val u v))
    (eqT : ∀ t u v, val (μ₀ t u) v = ρ (1,t) (val u v)) :
    finrank ℂ V = finrank ℂ A * finrank ℂ E ∧ finrank ℂ E ∣ Nat.card T := by
  have := hσ
  have := hρ
  have := hE
  let k := finrank ℂ E
  let e : E ≃ₗ[ℂ] (Fin k → ℂ) := LinearEquiv.ofFinrankEq _ _ (by simp [k])
  let μ : Representation ℂ T (Fin k → ℂ) :=
    (LinearEquiv.conjAlgEquiv ℂ e).toMonoidHom.comp μ₀
  have μe (t : T) (u : E) : μ t (e u) = e (μ₀ t u) := by
    change e (μ₀ t (e.symm (e u))) = _
    rw [e.symm_apply_apply]
  have hμ : μ.IsIrreducible := irreducibleOfEquiv hE μ e μe
  let σ' : Representation ℂ (G × T) A := σ.comp (MonoidHom.fst G T)
  have big := Gallagher.gallagher σ (MonoidHom.inl G T) (MonoidHom.snd G T)
    σ' μ (fun t => ⟨(1,t),rfl⟩) (fun _ => rfl) (fun _ => rfl) hμ
  let ev : (A ⊗[ℂ] (Fin k → ℂ)) →ₗ[ℂ] V :=
    TensorProduct.lift (val.comp e.symm.toLinearMap).flip
  have evt (a : A) (u : E) : ev (a ⊗ₜ e u) = val u a := by simp [ev]
  let F : IntertwiningMap (σ'.tprod (μ.comp (MonoidHom.snd G T))) ρ :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _ ev (by
      rintro ⟨g,t⟩ z
      induction z using TensorProduct.inductionOn with
      | add a b ha hb => simp only [map_add,ha,hb]
      | tmul a w =>
        obtain ⟨u,rfl⟩ := e.surjective w
        rw [tprod_apply,map_tmul]
        change ev (σ g a ⊗ₜ μ t (e u)) = _
        rw [μe,evt,evt,eqT,eqG,← End.mul_apply,← map_mul]
        simp)
  have nz : F ≠ 0 := by
    intro z
    have : Nontrivial E := nonzeroRep hE
    obtain ⟨u,hu⟩ := exists_ne (0 : E)
    apply hu
    apply inj
    rw [map_zero]
    apply LinearMap.ext
    intro a
    have y : F (a ⊗ₜ e u) = 0 := by rw [z]; rfl
    exact (evt a u).symm.trans y
  have bij := (IsIrreducible.bijective_or_eq_zero F).resolve_right nz
  have dim := (LinearEquiv.ofBijective F.toLinearMap bij).finrank_eq
  rw [finrank_tensorProduct,finrank_fin_fun] at dim
  refine ⟨dim.symm,?_⟩
  let := Fintype.ofFinite T
  have dv := Ito.dvd μ₀ (P := ⊥) (by
    intro x hx y hy
    rw [Subgroup.mem_bot.mp hx,Subgroup.mem_bot.mp hy])
  simpa using dv

theorem someEvaluation [Finite T] [Nontrivial E] (σ : Representation ℂ G A)
    (hσ : σ.IsIrreducible) (ρ : Representation ℂ (G × T) V) (hρ : ρ.IsIrreducible)
    (μ₀ : Representation ℂ T E) (val : E →ₗ[ℂ] (A →ₗ[ℂ] V))
    (inj : Function.Injective val)
    (eqG : ∀ u g v, val u (σ g v) = ρ (g,1) (val u v))
    (eqT : ∀ t u v, val (μ₀ t u) v = ρ (1,t) (val u v)) :
    ∃ b, finrank ℂ V = finrank ℂ A * b ∧ b ∣ Nat.card T := by
  obtain ⟨U,hU⟩ := constituent μ₀
  exact ⟨_,evaluation σ hσ ρ hρ U.toRepresentation hU (val.comp U.toSubmodule.subtype)
    (inj.comp U.toSubmodule.subtype_injective) (fun u => eqG u.val) (fun t u => eqT t u.val)⟩
end eval

/-- Every irreducible degree of G × T is a degree of G times a divisor of |T|. -/
theorem productDegree [Finite T] {d : ℕ} (h : degree (G × T) d) :
    ∃ a b, degree G a ∧ b ∣ Nat.card T ∧ d = a * b := by
  obtain ⟨ρ,hρ⟩ := h
  have : Nontrivial (Fin d → ℂ) := nonzeroRep hρ
  let ρG : Representation ℂ G (Fin d → ℂ) := ρ.comp (MonoidHom.inl G T)
  obtain ⟨A,hA⟩ := constituent ρG
  let σ := A.toRepresentation
  have : Nontrivial A.toSubmodule := nonzeroRep hA
  have comm (g : G) (t : T) : ρ (g,1) * ρ (1,t) = ρ (1,t) * ρ (g,1) := by
    rw [← map_mul,← map_mul]; simp
  let M : Submodule ℂ (A.toSubmodule →ₗ[ℂ] (Fin d → ℂ)) := {
    carrier := {f | ∀ g v, f (σ g v) = ρ (g,1) (f v)}
    zero_mem' := fun g _ => (map_zero (ρ (g,1))).symm
    add_mem' := by
      intro f k hf hk g v
      change f (σ g v) + k (σ g v) = ρ (g,1) (f v + k v)
      rw [map_add,hf g v,hk g v]
    smul_mem' := by
      intro c f hf g v
      change c • f (σ g v) = ρ (g,1) (c • f v)
      rw [map_smul,hf g v] }
  let κ : Representation ℂ T M := {
    toFun := fun t => {
      toFun := fun f => ⟨(ρ (1,t)).comp f.val,by
        intro g v
        change ρ (1,t) (f.val (σ g v)) = ρ (g,1) (ρ (1,t) (f.val v))
        rw [f.property g v,← End.mul_apply,← End.mul_apply,comm]⟩
      map_add' := fun f k => Subtype.ext (LinearMap.ext fun v => map_add (ρ (1,t)) _ _)
      map_smul' := fun c f => Subtype.ext (LinearMap.ext fun v => map_smul (ρ (1,t)) _ _) }
    map_one' := by
      apply LinearMap.ext; intro f; apply Subtype.ext; apply LinearMap.ext; intro v
      change ρ (1,1) (f.val v) = f.val v
      rw [show ((1 : G),(1 : T)) = 1 from rfl,map_one]; rfl
    map_mul' := by
      intro s t
      apply LinearMap.ext; intro f; apply Subtype.ext; apply LinearMap.ext; intro v
      change ρ (1,s*t) (f.val v) = ρ (1,s) (ρ (1,t) (f.val v))
      rw [← End.mul_apply,← map_mul]; simp }
  have : Nontrivial M := by
    refine ⟨⟨⟨A.toSubmodule.subtype,fun g v => rfl⟩,0,?_⟩⟩
    intro e
    obtain ⟨v,hv⟩ := exists_ne (0 : A.toSubmodule)
    apply hv
    exact Subtype.ext (congrArg (fun f : M => f.val v) e)
  obtain ⟨b,dim,dv⟩ := someEvaluation (E := M) σ hA ρ hρ κ M.subtype
    M.subtype_injective (fun (u : M) g v => (show ∀ g v, u.val (σ g v) = ρ (g,1) (u.val v)
      from u.property) g v) (fun _ _ _ => rfl)
  exact ⟨finrank ℂ A.toSubmodule,b,coordinates hA rfl,dv,by simpa using dim⟩

theorem universalEdge {p s : ℕ} (u : universal G p) (v : vertex G s) (ne : p ≠ s) :
    edge G p s := by
  by_contra e
  exact u.2 s ⟨u.1,v,ne,e⟩

variable [Finite T] {p q : ℕ}

theorem productVertex (up : universal G p) (uq : universal G q)
    (hT : ∀ r, r.Prime → r ∣ Nat.card T → r = p ∨ r = q) (r : ℕ) :
    vertex (G × T) r ↔ vertex G r := by
  constructor
  · rintro ⟨pr,d,hd,rd⟩
    obtain ⟨a,b,ha,hb,rfl⟩ := productDegree hd
    rcases pr.dvd_mul.mp rd with h|h
    · exact ⟨pr,a,ha,h⟩
    rcases hT r pr (h.trans hb) with rfl|rfl
    · exact up.1
    · exact uq.1
  rintro ⟨pr,d,hd,rd⟩
  exact ⟨pr,d,inflate (f := MonoidHom.fst G T) (fun g => ⟨(g,1),rfl⟩) hd,rd⟩

theorem productEdge (up : universal G p) (uq : universal G q)
    (hT : ∀ r, r.Prime → r ∣ Nat.card T → r = p ∨ r = q) {r s : ℕ}
    (pr : r.Prime) (ps : s.Prime) (ne : r ≠ s) :
    edge (G × T) r s ↔ edge G r s := by
  constructor
  · intro h
    have h' := h
    obtain ⟨d,hd,dv⟩ := h
    have vr := (productVertex up uq hT r).mp ⟨pr,d,hd,(dvd_mul_right r s).trans dv⟩
    have vs := (productVertex up uq hT s).mp ⟨ps,d,hd,(dvd_mul_left s r).trans dv⟩
    have sym {x y : ℕ} (e : edge G x y) : edge G y x := by
      unfold edge at e ⊢; simpa only [mul_comm] using e
    by_cases r1 : r = p
    · subst r; exact universalEdge up vs ne
    by_cases r2 : r = q
    · subst r; exact universalEdge uq vs ne
    by_cases s1 : s = p
    · subst s; exact sym (universalEdge up vr ne.symm)
    by_cases s2 : s = q
    · subst s; exact sym (universalEdge uq vr ne.symm)
    obtain ⟨a,b,ha,hb,rfl⟩ := productDegree hd
    have away {x : ℕ} (px : x.Prime) (x1 : x ≠ p) (x2 : x ≠ q) (h : x ∣ a*b) : x ∣ a :=
      (px.dvd_mul.mp h).resolve_right fun k => (hT x px (k.trans hb)).elim x1 x2
    exact ⟨a,ha,((Nat.coprime_primes pr ps).mpr ne).mul_dvd_of_dvd_of_dvd
      (away pr r1 r2 ((dvd_mul_right r s).trans dv))
      (away ps s1 s2 ((dvd_mul_left s r).trans dv))⟩
  rintro ⟨d,hd,dv⟩
  exact ⟨d,inflate (f := MonoidHom.fst G T) (fun g => ⟨(g,1),rfl⟩) hd,dv⟩

end
end Lewis
