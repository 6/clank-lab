import LewisFitting.Rational

/- Support on one or two occurring lines. -/
namespace Lewis
open scoped commutatorElement
variable {G H K E F Ω : Type} [Group G] [Group H] [Group K] [Field F]
  [AddCommGroup E] [Module F E] {r y z t : ℕ}

theorem centralOn [Finite H] {R C Y : Subgroup H} [R.Normal] (p : r.Prime)
    (b : y.Prime) (ne : r ≠ y) (hr : IsPGroup r R) (hy : IsPGroup y Y)
    (norm : C ≤ Subgroup.normalizer (Y : Set H)) {h a : H}
    (hh : h ∈ Y) (ha : a ∈ R) (hc : a ∈ C) : Commute h a := by
  let : Fact r.Prime := ⟨p⟩
  let : Fact y.Prime := ⟨b⟩
  have d := IsPGroup.disjoint_of_ne r y ne _ _ hr hy
  have eq : ⁅h,a⁆ = 1 := by
    apply Subgroup.mem_bot.mp
    apply d.le_bot
    refine ⟨Subgroup.commutator_le_right ⊤ R
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top h) ha),?_⟩
    rw [commutatorElement_def,mul_assoc,mul_assoc,← mul_assoc a]
    exact Y.mul_mem hh ((Subgroup.mem_normalizer_iff.mp (norm hc) _).mp (Y.inv_mem hh))
  exact commutatorElement_eq_one_iff_mul_comm.mp eq

abbrev Functional (F E : Type) [Field F] [AddCommGroup E] [Module F E] := E →ₗ[F] F

variable {π : K →* (Functional F E ≃ₗ[F] Functional F E)} {f : H →* K}
  {R : Subgroup H} {x w : Functional F E}

/-- The intersection is spanned over the field by the rational
points fixed by the support stabilizer. Only that inclusion is needed. -/
structure Support (G : Type) [Group G] (f : H →* K)
    (π : K →* (Functional F E ≃ₗ[F] Functional F E))
    (R : Subgroup H) (x w : Functional F E) where
  C : Subgroup H
  orbit : degree G C.index
  deg : ∀ k, degree C k → degree G (C.index*k)
  perm : ∀ h ∈ C, permutes π (f h) x w
  point : H → E
  dual : ∀ h : H, ∀ a ∈ R, Commute h a → ∀ v, (π (f h) v) (point a) = v (point a)
  span : LinearMap.ker x ⊓ LinearMap.ker w ≤
    Submodule.span F (point '' ((R : Set H) ∩ (C : Set H)))

theorem Support.small [Finite H] [R.Normal] (s : Support G f π R x w)
    (p : r.Prime) (b : y.Prime) (ne : r ≠ y) (hr : IsPGroup r R) {Y : Subgroup H}
    (hy : IsPGroup y Y) (norm : s.C ≤ Subgroup.normalizer (Y : Set H))
    {h : H} (hh : h ∈ Y) (v : Functional F E) :
    ∃ c d : F, π (f h) v - v = c • x + d • w := by
  apply spanTwo
  intro u hu hw
  have incl : Submodule.span F (s.point '' ((R : Set H) ∩ (s.C : Set H))) ≤
      LinearMap.ker (π (f h) v - v) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,⟨ha,hc⟩,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
    exact s.dual h a ha (centralOn p b ne hr hy norm hh ha hc) v
  exact incl (s.span (show u ∈ LinearMap.ker x ⊓ LinearMap.ker w from ⟨hu,hw⟩))

theorem Support.alternative [HasIto] [Group.IsSolvable H] [Finite H] [Finite K] [R.Normal] (hf : Function.Surjective f)
    (p : r.Prime) (hr : IsPGroup r R) (ry : r ≠ y)
    (gap : miss G z y) (oy : y ≠ 2) (oz : z ≠ 2) (_ty : t ≠ y)
    (d : YQ K y z) (e : d.visible π)
    {T : Subgroup K} [T.Normal] (pt : y.Coprime (Nat.card T)) {g : K} (hg : g ∈ T) (nx : x ≠ 0)
    (s : Support G f π R x (π g x)) :
    (∃ S : Sylow z K, (S : Subgroup K) ≤ lineStab π x ⊓ lineStab π (π g x)) ∨ ratio t y := by
  let : Fact z.Prime := ⟨gap.1.1⟩
  let : Fact y.Prime := ⟨gap.2.1.1⟩
  by_cases div : z ∣ s.C.index
  · right
    have i : Inertia G z s.C :=
      ⟨1,by rwa [mul_one],by rw [mul_one]; exact s.orbit,by rw [mul_one]; exact s.deg⟩
    obtain ⟨Y,sub,norm,_⟩ := Good.of_inertia gap i
    obtain ⟨b,eq,he⟩ := d.transport e (Y.mapSurjective hf)
    have hh : b.h ∈ (b.Y : Subgroup K) := b.member
    have fixed := oddPrimary gap.2.1.1 oy b.Y.isPGroup' hh
    rw [eq,Sylow.coe_mapSurjective] at hh
    obtain ⟨h,hy,eh⟩ := Subgroup.mem_map.mp hh
    refine False.elim (b.obstruction gap.2.1.1 gap.1.1 oy he pt hg nx ?_)
    rw [← eh] at fixed ⊢
    obtain ⟨j,k⟩ := oddFix (s.perm h (sub hy)) fixed
    exact ⟨j,k,s.small p gap.2.1.1 ry hr Y.isPGroup' norm hy⟩
  · left
    obtain ⟨S,hs⟩ := liftSylow (Classical.arbitrary (Sylow z s.C)) div
    have le : (S : Subgroup H) ≤ s.C := by rw [hs]; exact Subgroup.map_subtype_le _
    refine ⟨S.mapSurjective hf,?_⟩
    intro k hk
    have odd := oddPrimary gap.1.1 oz (S.mapSurjective hf).isPGroup' hk
    rw [Sylow.coe_mapSurjective] at hk
    obtain ⟨h,hm,rfl⟩ := Subgroup.mem_map.mp hk
    exact oddFix (s.perm h (le hm)) odd

end Lewis
