import LewisFitting.Summand

/- Coprime action and assembly on one line. -/
namespace Lewis
variable {P Ω : Type} [Group P] {t y z : ℕ}

theorem powerIn {C : Subgroup P} {x : P} (cop : z.Coprime (orderOf x))
    (h : x^z ∈ C) : x ∈ C := by
  by_cases h1 : orderOf x = 1
  · rw [orderOf_eq_one_iff.mp h1]; exact C.one_mem
  by_cases h0 : orderOf x = 0
  · rw [h0,Nat.coprime_zero_right] at cop
    simpa [cop] using h
  obtain ⟨k,_,hk⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop (by omega)
  have u := C.pow_mem h k
  rwa [← pow_mul,← pow_mod_orderOf, hk,pow_one] at u

theorem coprimeRepeat (σ : MulAut P) (ord : σ ^ z = 1) (cop : z.Coprime (Nat.card P)) :
    displacement σ ⊤ = displacement σ (displacement σ ⊤) := by
  let D := displacement σ ⊤
  let E := displacement σ D
  have gen (x : P) : σ x * x⁻¹ ∈ D := Subgroup.subset_closure ⟨x,by trivial,rfl⟩
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x,_,rfl⟩
    let a := σ x * x⁻¹
    let f (i : ℕ) := (σ ^ i) x * x⁻¹
    have recu (i : ℕ) : f (i+1) = σ (f i) * a := by
      simp [f,a,pow_succ',MulAut.mul_apply,mul_assoc]
    have steps (i : ℕ) : f i ∈ D ∧ f i * (a ^ i)⁻¹ ∈ E := by
      induction i with
      | zero => simp [f]
      | succ i ih =>
        have u : σ (f i) * (f i)⁻¹ ∈ E := Subgroup.subset_closure ⟨_,ih.1,rfl⟩
        rw [recu]
        constructor
        · have v := D.mul_mem (gen (f i)) ih.1
          rw [inv_mul_cancel_right] at v
          exact D.mul_mem v (gen x)
        · simpa [pow_succ,mul_assoc] using E.mul_mem u ih.2
    have q := (steps z).2
    have e : f z = 1 := by simp [f,ord]
    rw [e,one_mul,Subgroup.inv_mem_iff] at q
    exact powerIn (cop.of_dvd_right (orderOf_dvd_natCard a)) q
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x,_,rfl⟩
    exact gen x

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

def projective (x y : V) (F : Type) [Field F] [Module F V] :=
  ∃ c : F, c ≠ 0 ∧ y = c • x

def lineStab (π : P →* (V ≃ₗ[F] V)) (x : V) : Subgroup P where
  carrier := {g | projective x (π g x) F}
  one_mem' := ⟨1,one_ne_zero,by simp⟩
  mul_mem' := by
    rintro g h ⟨a,ha,e⟩ ⟨b,hb,f⟩
    refine ⟨b*a,mul_ne_zero hb ha,?_⟩
    rw [map_mul,LinearEquiv.mul_apply,f,map_smul,e,mul_smul]
  inv_mem' := by
    rintro g ⟨a,ha,e⟩
    refine ⟨a⁻¹,inv_ne_zero ha,?_⟩
    apply (π g).injective
    rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one,map_smul,e,inv_smul_smul₀ ha]
    rfl

def vectorStab (π : P →* (V ≃ₗ[F] V)) (x : V) : Subgroup P where
  carrier := {g | π g x = x}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    change π (g*h) x = x
    rw [map_mul,LinearEquiv.mul_apply,show π h x = x from hh]; exact hg
  inv_mem' := by
    intro g hg
    change π g⁻¹ x = x
    apply (π g).injective
    rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one]
    exact Eq.symm hg

theorem invariantScalar (π : P →* (V ≃ₗ[F] V)) (x : V)
    (σ : MulAut P) (q : V ≃ₗ[F] V) (fix : projective x (q x) F)
    (act : ∀ g w, π (σ g) (q w) = q (π g w)) (a : P) (ha : a ∈ lineStab π x) :
    σ a ∈ lineStab π x ∧ σ a * a⁻¹ ∈ vectorStab π x := by
  obtain ⟨c,hc,e⟩ := fix
  obtain ⟨b,hb,k⟩ := ha
  have u := act a x
  rw [e,map_smul,k,map_smul,e,smul_comm b] at u
  have s : π (σ a) x = b • x := by
    simpa only [inv_smul_smul₀ hc] using congrArg (fun v => c⁻¹ • v) u
  refine ⟨⟨b,hb,s⟩,?_⟩
  change π (σ a * a⁻¹) x = x
  have inv : π a⁻¹ x = b⁻¹ • x := by
    apply (π a).injective
    rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one,map_smul,k,inv_smul_smul₀ hb]
    rfl
  rw [map_mul,LinearEquiv.mul_apply,inv,map_smul,s,inv_smul_smul₀ hb]

/-- A point of Ω represents a Sylow group up to the other primary
factors. Incidence requires some representative fixing the line. -/
structure Line (t z : ℕ) (P Ω F V : Type) [Group P] [MulAction P Ω] [Field F]
    [AddCommGroup V] [Module F V] where
  cop : z.Coprime (Nat.card P)
  π : P →* (V ≃ₗ[F] V)
  x : V
  nz : x ≠ 0
  inc : Ω → V → Prop
  transport : ∀ g : P, ∀ c, inc c (π g x) → inc (g⁻¹ • c) x
  conjugate : ∀ c d, inc c x → inc d x → ∃ a ∈ lineStab π x, a • c = d
  realize : ∀ c, inc c x → ∃ (σ : MulAut P) (q : V ≃ₗ[F] V), σ ^ z = 1 ∧
    projective x (q x) F ∧ (∀ g w, π (σ g) (q w) = q (π g w)) ∧
    (∀ a : P, a • c = c → σ a = a) ∧ ∃ g, π (σ g * g⁻¹) x ≠ x

variable [MulAction P Ω]

def Line.pairs (l : Line t z P Ω F V) (y : ℕ) :=
  ∀ g, (∃ c, l.inc c l.x ∧ l.inc c (l.π g l.x)) ∨ ratio t y

theorem assemble [Finite P] [Group.IsNilpotent P] (l : Line t z P Ω F V) (pt : t.Prime)
    (pair : l.pairs y) : movedOrbit t y := by
  have cop := l.cop
  obtain ⟨c,hc,_⟩ := (pair 1).resolve_right (noRatio pt)
  obtain ⟨σ,q,ord,fix,act,comm,g,move⟩ := l.realize c hc
  have h := invariantScalar l.π l.x σ q fix act
  let o : OrbitData t y P Ω := {
    q := c
    J := lineStab l.π l.x
    J₀ := vectorStab l.π l.x
    σ := σ
    stable := fun a ha => (h a ha).1
    fixed := fun a ha => comm a (MulAction.mem_stabilizer_iff.mp ha)
    repeatDisp := coprimeRepeat σ ord cop
    scalar := fun a ha => (h a ha).2
    pairs := by
      intro a
      rcases pair a with ⟨d,hd,hda⟩ | bad
      · obtain ⟨u,hu,e⟩ := l.conjugate c d hc hd
        obtain ⟨v,hv,f⟩ := l.conjugate c _ hc (l.transport a d hda)
        exact Or.inl ⟨u,hu,v,hv,by rw [e,f,smul_inv_smul]⟩
      · exact Or.inr bad }
  exact ⟨P,Ω,_,_,inferInstance,inferInstance,o,fun sub => move (sub (Subgroup.subset_closure ⟨g,by trivial,rfl⟩))⟩

end Lewis
