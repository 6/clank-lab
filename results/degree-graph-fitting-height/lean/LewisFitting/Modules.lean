import LewisFitting.Selection

/- The completely reducible character module,
with degree data still required for its full point stabilizers. -/
namespace Lewis
variable {X Y M : Type} [Group X] [Group Y] [AddCommGroup M]

def Stable (ρ : Y →* AutA M) (L : AddSubgroup M) :=
  ∀ g : Y, ∀ x ∈ L, ρ g x ∈ L

def Atom (ρ : Y →* AutA M) (L : AddSubgroup M) :=
  L ≠ ⊥ ∧ Stable ρ L ∧ ∀ D ≤ L, Stable ρ D → D = ⊥ ∨ D = L

structure ModuleData (X M : Type) [Group X] [AddCommGroup M] where
  ρ : up X →* AutA M
  faith : ρ.ker = ⊥
  size : Nat.card M ∣ Nat.card (fit X)
  complement : ∀ B, Stable ρ B → ∃ A, Stable ρ A ∧ Disjoint A B ∧ A ⊔ B = ⊤
  deg : ∀ x k, degree (stab ρ x) k → degree X ((stab ρ x).index * k)
  orbit : ∀ x, degree X (stab ρ x).index

variable {ρ : Y →* AutA M} {L : AddSubgroup M}

def Stable.act (s : Stable ρ L) : Y →* AutA L where
  toFun g := {
    toFun := fun x => ⟨ρ g x.val,s g _ x.property⟩
    invFun := fun x => ⟨ρ g⁻¹ x.val,s _ _ x.property⟩
    left_inv := fun x => Subtype.ext (by simp)
    right_inv := fun x => Subtype.ext (by simp)
    map_add' := fun x y => Subtype.ext (map_add _ _ _)
    map_smul' := fun a x => Subtype.ext (map_smul _ _ _)
  }
  map_one' := LinearEquiv.ext (fun x => Subtype.ext
    (show ρ 1 x.val = x.val by rw [map_one]; rfl))
  map_mul' g h := LinearEquiv.ext (fun x => Subtype.ext
    (show ρ (g*h) x.val = ρ g (ρ h x.val) by rw [map_mul]; rfl))

def fixedBy (ρ : Y →* AutA M) (V : Subgroup Y) : AddSubgroup M where
  carrier := {x | ∀ g ∈ V, ρ g x = x}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := by
    intro x y hx hy g hg
    rw [map_add,hx g hg,hy g hg]
  neg_mem' := by
    intro x hx g hg
    rw [map_neg,hx g hg]

theorem fixedStable (ρ : Y →* AutA M) (V : Subgroup Y) [n : V.Normal] :
    Stable ρ (fixedBy ρ V) := by
  intro g x hx v hv
  have e := hx _ (n.conj_mem v hv g⁻¹)
  rw [inv_inv] at e
  calc
    ρ v (ρ g x) = ρ g (ρ (g⁻¹*v*g) x) := by
      simp [← LinearEquiv.mul_apply,← map_mul,← mul_assoc]
    _ = _ := by rw [e]

variable {V : Subgroup (up X)} {A B : AddSubgroup M} (d : ModuleData X M)

theorem stab_sum (sa : Stable d.ρ A) (sb : Stable d.ρ B) (dis : Disjoint A B)
    (x : A) (w : B) :
    stab sa.act x ⊓ stab sb.act w = stab d.ρ (x.val + w.val) := by
  ext g
  change sa.act g x = x ∧ sb.act g w = w ↔ d.ρ g (x.val+w.val) = x.val+w.val
  rw [map_add]
  constructor
  · rintro ⟨hx,hw⟩
    exact congrArg₂ (· + ·) (congrArg Subtype.val hx) (congrArg Subtype.val hw)
  intro eq
  have e : d.ρ g x.val - x.val = w.val - d.ρ g w.val := by
    apply sub_eq_sub_iff_add_eq_add.mpr
    rwa [add_comm w.val]
  have zero := AddSubgroup.disjoint_def.mp dis (A.sub_mem (sa g _ x.property) x.property)
    (e.symm ▸ B.sub_mem w.property (sb g _ w.property))
  have hx := sub_eq_zero.mp zero
  rw [hx] at eq
  exact ⟨Subtype.ext hx,Subtype.ext (add_left_cancel eq)⟩

def ModuleData.cut (sa : Stable d.ρ A) (dis : Disjoint A (fixedBy d.ρ V))
    (full : A ⊔ fixedBy d.ρ V = ⊤) [V.Normal] : SplitData X V A (fixedBy d.ρ V) where
  ρ := sa.act
  τ := (fixedStable d.ρ V).act
  faith := by
    apply eq_bot_iff.mpr
    intro g hg
    rw [← d.faith]
    apply LinearEquiv.ext
    intro x
    obtain ⟨a,ha,b,hb,rfl⟩ := AddSubgroup.mem_sup.mp
      (show x ∈ A ⊔ fixedBy d.ρ V by rw [full]; trivial)
    rw [map_add]
    exact congrArg₂ (· + ·)
      (congrArg Subtype.val (DFunLike.congr_fun (show sa.act g = 1 from hg.1) (⟨a,ha⟩ : A)))
      (congrArg Subtype.val (DFunLike.congr_fun
        (show (fixedStable d.ρ V).act g = 1 from hg.2) (⟨b,hb⟩ : fixedBy d.ρ V)))
  size := dvd_trans (AddSubgroup.card_addSubgroup_dvd_card _) d.size
  moved := by
    intro x ne le
    apply ne
    exact Subtype.ext (AddSubgroup.disjoint_def.mp dis x.property
      (fun g hg => congrArg Subtype.val (show sa.act g x = x from le hg)))
  fixed := fun g hg => LinearEquiv.ext (fun x => Subtype.ext (x.property g hg))
  deg := by
    intro x w k
    rw [stab_sum d sa _ dis]
    exact d.deg _ _
  orbit := by
    intro x w
    rw [stab_sum d sa _ dis]
    exact d.orbit _

theorem ModuleData.nonzero [V.Normal] (ne : V ≠ ⊥)
    (full : A ⊔ fixedBy d.ρ V = ⊤) : Nontrivial A := by
  apply (AddSubgroup.nontrivial_iff_ne_bot _).mpr
  intro e
  rw [e,bot_sup_eq] at full
  apply ne
  apply eq_bot_iff.mpr
  rw [← d.faith]
  intro g hg
  exact LinearEquiv.ext (fun x => (show x ∈ fixedBy d.ρ V by rw [full]; trivial) g hg)

include d in
theorem ModuleData.split [Finite M] : SplitSupply X := by
  intro a _ V nV _ ne
  obtain ⟨A,sa,dis,full⟩ := d.complement _ (fixedStable d.ρ V)
  exact ⟨A,_,_,_,inferInstance,d.nonzero ne full,⟨d.cut sa dis full⟩⟩

theorem Atom.contained (s : Atom d.ρ L) (sa : Stable d.ρ A)
    (full : A ⊔ fixedBy d.ρ V = ⊤)
    (mv : ∃ g ∈ V, ∃ x ∈ L, d.ρ g x ≠ x) : L ≤ A := by
  have stable : Stable d.ρ (L ⊓ A) := fun g _ hx =>
    ⟨s.2.1 g _ hx.1,sa g _ hx.2⟩
  rcases s.2.2 _ inf_le_left stable with eq|eq
  · obtain ⟨g,hg,x,hx,ne⟩ := mv
    obtain ⟨a,ha,b,hb,e⟩ := AddSubgroup.mem_sup.mp
      (show x ∈ A ⊔ fixedBy d.ρ V by rw [full]; trivial)
    have mem : d.ρ g x - x ∈ A := by
      rw [← e,map_add,hb g hg,add_sub_add_right_eq_sub]
      exact A.sub_mem (sa _ _ ha) ha
    have h : d.ρ g x - x ∈ L ⊓ A := ⟨L.sub_mem (s.2.1 g _ hx) hx,mem⟩
    rw [eq] at h
    exact (ne (sub_eq_zero.mp h)).elim
  exact inf_eq_left.mp eq

theorem ModuleData.separates [Finite M] {g : up X} (ng : g ≠ 1) :
    ∃ L, Atom d.ρ L ∧ ∃ x ∈ L, d.ρ g x ≠ x := by
  classical
  let S := {L : AddSubgroup M | Stable d.ρ L ∧ ∃ x ∈ L, d.ρ g x ≠ x}
  have nonempty : S.Nonempty := by
    refine ⟨⊤,fun _ _ _ => trivial,?_⟩
    by_contra! none
    apply ng
    have ker : g ∈ d.ρ.ker := LinearEquiv.ext (fun x => none x trivial)
    rw [d.faith] at ker
    exact Subgroup.mem_bot.mp ker
  obtain ⟨L,hL,minL⟩ := Set.Finite.exists_minimal (Set.toFinite S) nonempty
  obtain ⟨sl,x,hx,ne⟩ := hL
  refine ⟨L,⟨?_,sl,?_⟩,x,hx,ne⟩
  · intro e
    have : x = 0 := by rw [e] at hx; exact hx
    exact ne (by rw [this,map_zero])
  intro D le sd
  by_cases fix : ∀ x ∈ D, d.ρ g x = x
  · obtain ⟨B,sb,dis,full⟩ := d.complement _ sd
    obtain ⟨a,ha,b,hb,e⟩ := AddSubgroup.mem_sup.mp
      (show x ∈ B ⊔ D by rw [full]; trivial)
    have al : a ∈ L := by
      rw [← add_sub_cancel_right a b,e]
      exact L.sub_mem hx (le hb)
    have am : d.ρ g a ≠ a := fun f => ne (by rw [← e,map_add,f,fix _ hb])
    have sub : L ≤ L ⊓ B := minL ⟨fun h _ h' => ⟨sl h _ h'.1,sb h _ h'.2⟩,a,⟨al,ha⟩,am⟩ inf_le_left
    exact Or.inl (eq_bot_iff.mpr (fun x h => AddSubgroup.disjoint_def.mp dis (sub (le h)).2 h))
  push Not at fix
  exact Or.inr (le_antisymm le (minL ⟨sd,fix⟩ le))

structure Paired {C : Type} [AddCommGroup C] (s : Summand X C t)
    (d : ModuleData X M) (L : AddSubgroup M) : Prop where
  atom : Atom d.ρ L
  size : Nat.card L = Nat.card C
  exp : ∀ x ∈ L, t • x = 0
  same : ∀ g : up X, g ∈ s.ρ.ker ↔ ∀ x ∈ L, d.ρ g x = x

variable {t : ℕ} {C : Type} [AddCommGroup C] {s : Summand X C t}

theorem Paired.align [Finite M] (p : Paired s d L) : s.Aligned := by
  intro v h
  obtain ⟨_,V,nV,pV,mv⟩ := h
  obtain ⟨A,sa,dis,full⟩ := d.complement _ (fixedStable d.ρ V)
  have motion : ∃ g ∈ V, ∃ x ∈ L, d.ρ g x ≠ x := by
    by_contra! no
    exact mv (fun g hg => (p.same g).mpr (no g hg))
  have ne : V ≠ ⊥ := fun e => mv (e.symm ▸ bot_le)
  have sub := Atom.contained d p.atom sa full motion
  let J := L.comap A.subtype
  have eq : J.map A.subtype = L := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · exact fun hx => ⟨⟨x,sub hx⟩,hx,rfl⟩
  refine ⟨V,nV,pV,A,_,_,_,inferInstance,d.nonzero ne full,d.cut sa dis full,J,
    ?_,?_,?_,?_,?_⟩
  · intro bot
    exact p.atom.1 (by rw [← eq,bot,AddSubgroup.map_bot])
  · exact fun g x hx => p.atom.2.1 g x.val hx
  · rw [← p.size,← eq]
    exact Nat.card_congr (J.equivMapOfInjective _ A.subtype_injective).toEquiv
  · exact fun x hx => Subtype.ext (p.exp _ hx)
  intro g
  rw [p.same]
  exact ⟨fun h x hx => Subtype.ext (h _ hx),
    fun h x hx => congrArg Subtype.val (h ⟨x,sub hx⟩ hx)⟩

end Lewis
