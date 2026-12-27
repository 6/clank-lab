import LewisFitting.Block

/- Elementary differences isolate any line
missing from one side of an equality of two sums. -/
namespace Lewis
variable {M E : Type} [AddCommGroup M] [AddCommGroup E] {r : ℕ} [Fact r.Prime]
  [Module (ZMod r) E] {α : Multiplicative E →* AutA M} {v w u b : M}
  {x y z t : Functional (ZMod r) E}

local notation "ι" => Multiplicative.ofAdd

def Pure (α : Multiplicative E →* AutA M) (x : Functional (ZMod r) E) (v : M) :=
  v ≠ 0 ∧ ∃ W : AddSubgroup M, v ∈ W ∧ Block α x W

def diff (α : Multiplicative E →* AutA M) (a : E) : M →+ M :=
  (α (ι a)).toLinearMap.toAddMonoidHom - AddMonoidHom.id M

theorem Pure.fixed (p : Pure α x v) (a : E) : α (ι a) v = v ↔ x a = 0 := by
  obtain ⟨nv,W,hv,h⟩ := p
  exact h.2 _ hv nv a

theorem Pure.kill (p : Pure α x v) {a : E} (ha : x a = 0) : diff α a v = 0 :=
  sub_eq_zero.mpr ((p.fixed a).mpr ha)

theorem Pure.keep (p : Pure α x v) {a : E} (ha : x a ≠ 0) : Pure α x (diff α a v) := by
  refine ⟨sub_ne_zero.mpr (mt (p.fixed a).mp ha),?_⟩
  obtain ⟨_,W,hv,h⟩ := p
  exact ⟨W,W.sub_mem (h.1 _ _ hv) hv,h⟩

theorem reverseLine (p : projective x y (ZMod r)) : projective y x (ZMod r) := by
  obtain ⟨c,hc,rfl⟩ := p
  exact ⟨c⁻¹,inv_ne_zero hc,(inv_smul_smul₀ hc _).symm⟩

theorem distinguish (nx : x ≠ 0) (_ny : y ≠ 0) (ne : ¬projective x y (ZMod r)) :
    ∃ a, y a = 0 ∧ x a ≠ 0 := by
  by_contra! none
  obtain ⟨c,d,e⟩ := spanTwo y y x (fun a ha _ => none a ha)
  rw [← add_smul] at e
  exact ne (reverseLine ⟨c+d,fun h => nx (by rw [e,h,zero_smul]),e⟩)

theorem appears (nx : x ≠ 0) (ny : y ≠ 0) (nz : z ≠ 0) (nt : t ≠ 0)
    (ne : ¬projective x y (ZMod r)) (pv : Pure α x v) (pw : Pure α y w)
    (pu : Pure α z u) (pb : Pure α t b) (eq : v + w = u + b) :
    projective x z (ZMod r) ∨ projective x t (ZMod r) := by
  by_contra! no
  obtain ⟨a,ha,hax⟩ := distinguish nx ny ne
  obtain ⟨c,hc,hcx⟩ := distinguish nx nz no.1
  obtain ⟨d,hd,hdx⟩ := distinguish nx nt no.2
  have k := congrArg (diff α d) eq
  rw [map_add,map_add,pb.kill hd,add_zero] at k
  have l := congrArg (diff α c) k
  have comm (a b : E) (v : M) : diff α a (diff α b v) = diff α b (diff α a v) := by
    change α (ι a) (α (ι b) v - v) - (α (ι b) v - v) =
      α (ι b) (α (ι a) v - v) - (α (ι a) v - v)
    rw [map_sub,map_sub,actsCommute,sub_sub_eq_add_sub,sub_sub_eq_add_sub]
    abel
  rw [map_add,comm c d u,pu.kill hc,map_zero] at l
  have j := congrArg (diff α a) l
  rw [map_add,comm a c (diff α d w),comm a d w,pw.kill ha,map_zero,map_zero,add_zero,map_zero] at j
  exact (((pv.keep hdx).keep hcx).keep hax).1 j

variable {H : Type} [Group H] {ρ : H →* AutA M} {j : Multiplicative E →* H}

structure Plane (j : Multiplicative E →* H) (r : ℕ) [Fact r.Prime] [Module (ZMod r) E] where
  inj : Function.Injective j
  π : up H →* (Functional (ZMod r) E ≃ₗ[ZMod r] Functional (ZMod r) E)
  back : H → E → E
  conj : ∀ h a, j (ι (back h a)) = h⁻¹ * j (ι a) * h
  dual : ∀ h x a, π (proj H h) x a = x (back h a)

variable (l : Plane j r)

theorem Plane.translate (p : Pure (ρ.comp j) x v) (h : H) :
    Pure (ρ.comp j) (l.π (proj H h) x) (ρ h v) := by
  obtain ⟨nv,W,hv,s⟩ := p
  refine ⟨by simpa using nv,W.map (ρ h).toLinearMap.toAddMonoidHom,⟨_,hv,rfl⟩,?_,?_⟩
  · rintro a _ ⟨b,hb,rfl⟩
    refine ⟨_,s.1 (ι (l.back h a.toAdd)) b hb,?_⟩
    change ρ h (ρ (j (ι (l.back h a.toAdd))) b) = ρ (j a) (ρ h b)
    rw [l.conj,← LinearEquiv.mul_apply,← map_mul,← mul_assoc,← mul_assoc,mul_inv_cancel,
      one_mul,map_mul,LinearEquiv.mul_apply]
    rfl
  · rintro _ ⟨b,hb,rfl⟩ nb a
    change ρ (j (ι a)) (ρ h b) = ρ h b ↔ _
    have nz : b ≠ 0 := fun e => nb (by rw [e]; exact map_zero _)
    rw [l.dual,← s.2 b hb nz,MonoidHom.comp_apply,l.conj,← (ρ h).injective.eq_iff
      (a := ρ (h⁻¹ * j (ι a) * h) b),← LinearEquiv.mul_apply (ρ h),← map_mul,← mul_assoc,
      ← mul_assoc,mul_inv_cancel,one_mul,map_mul,LinearEquiv.mul_apply]

theorem Plane.perm (nx : x ≠ 0) (ny : y ≠ 0) (pv : Pure (ρ.comp j) x v)
    (pw : Pure (ρ.comp j) y w) :
    ∃ u : M, (∀ a, x a = 0 → y a = 0 → ρ (j (ι a)) u = u) ∧
      ∀ h : H, ρ h u = u → permutes l.π (proj H h) x y := by
  by_cases same : projective x y (ZMod r)
  · refine ⟨v,fun a h _ => (pv.fixed a).mpr h,fun h fix => Or.inl ?_⟩
    have tr := l.translate pv h
    rw [fix] at tr
    have f : projective x (l.π (proj H h) x) (ZMod r) := by
      by_contra ne
      obtain ⟨a,ha,k⟩ := distinguish nx (by simpa using nx) ne
      exact k ((pv.fixed a).mp ((tr.fixed a).mpr ha))
    exact ⟨f,projTrans (reverseLine same) (projTrans f (projMap (π := l.π) same _))⟩
  refine ⟨v+w,fun a ha hb => ?_,fun h fix => ?_⟩
  · exact (map_add _ _ _).trans (congrArg₂ (· + ·) ((pv.fixed a).mpr ha) ((pw.fixed a).mpr hb))
  rw [map_add] at fix
  have f := l.translate pv h
  have g := l.translate pw h
  have nz : l.π (proj H h) x ≠ 0 := by simpa using nx
  have nt : l.π (proj H h) y ≠ 0 := by simpa using ny
  rcases appears nx ny nz nt same pv pw f g fix.symm with a|a <;>
    rcases appears ny nx nz nt (mt reverseLine same) pw pv f g
      ((add_comm _ _).trans fix.symm) with b|b
  · exact (same (projTrans a (reverseLine b))).elim
  · exact .inl ⟨a,b⟩
  · exact .inr ⟨a,b⟩
  · exact (same (projTrans a (reverseLine b))).elim

variable {G : Type} [Group G] {ι' : Multiplicative E →* up G}

theorem Plane.support (p : Plane ι' r) (d : ModuleData G M)
    {R : Subgroup (up G)} (sub : ∀ a, ι' a ∈ R)
    (nx : x ≠ 0) (ny : y ≠ 0) (pv : Pure (d.ρ.comp ι') x v)
    (pw : Pure (d.ρ.comp ι') y w) :
    Nonempty (Support G (proj (up G)) p.π R x y) := by
  classical
  obtain ⟨u,k,perm⟩ := p.perm nx ny pv pw
  let f : up G → E := fun h => if he : ∃ a : E, ι' (ι a) = h then he.choose else 0
  have fe (a : E) : f (ι' (ι a)) = a := by
    unfold f
    split
    next e => exact congrArg Multiplicative.toAdd (p.inj e.choose_spec)
    next e => exact (e ⟨a,rfl⟩).elim
  refine ⟨⟨stab d.ρ u,d.orbit u,d.deg u,perm,f,?_,?_⟩⟩
  · intro h a _ comm z
    unfold f
    split
    next e =>
      rw [p.dual]
      apply congrArg z
      apply_fun Multiplicative.ofAdd using Multiplicative.ofAdd.injective
      apply p.inj
      rw [p.conj,e.choose_spec,comm.inv_left.eq, mul_assoc,inv_mul_cancel,mul_one]
    next => simp
  · intro a ha
    exact Submodule.subset_span ⟨_,⟨sub _,k a ha.1 ha.2⟩,fe a⟩

end Lewis
