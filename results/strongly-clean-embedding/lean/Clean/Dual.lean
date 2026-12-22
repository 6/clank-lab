import Clean.Local

namespace Clean
open Module LinearMap
noncomputable section
universe u v
variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V]

lemma onAnnihilator (T : End K V) (i : U →ₗ[K] V)
    (pre : ∀ x, T x ∈ i.range → x ∈ i.range) (f : Dual K V) (hf : i.dualMap f = 0) :
    ∃ g : Dual K V, i.dualMap g = 0 ∧ T.dualMap g = f := by
  obtain ⟨g,hg⟩ := factor (T.coprod i) (f.comp (fst K V U)) (by
    rintro ⟨v,x⟩ hx
    change T v + i x = 0 at hx
    obtain ⟨w,rfl⟩ := pre v ⟨-x, by rw [map_neg,eq_neg_of_add_eq_zero_left hx]⟩
    exact LinearMap.congr_fun hf w)
  refine ⟨g, ?_, ?_⟩
  · ext x; simpa using hg (0,x)
  · ext x; simpa using hg (x,0)

/-- Glue a commuting projection on the kernel to the identity on the section. -/
lemma glue (T : End K V) (A : End K U) (r : V →ₗ[K] U) (s : U →ₗ[K] V)
    (hr : ∀ x, r (T x) = A (r x)) (hs : ∀ x, T (s x) = s (A x))
    (rs : ∀ x, r (s x) = x) (ha : Function.Bijective ⇑(A - 1))
    (lift : ∀ x, r x = 0 → ∃ y, r y = 0 ∧ T y = x) : SC T := by
  let j := r.ker.subtype
  let F : End K r.ker := T.restrict (by
    intro x hx
    exact show r (T x) = 0 by rw [hr,show r x = 0 from hx,map_zero])
  have sur : Function.Surjective F := by
    intro x
    obtain ⟨y,hy,he⟩ := lift x x.property
    exact ⟨⟨y,hy⟩,Subtype.ext he⟩
  obtain ⟨e,he,et,hu⟩ := surjSC F sur
  let p : V →ₗ[K] r.ker := (LinearMap.id - s.comp r).codRestrict r.ker (by
    intro x; change r (x - s (r x)) = 0; rw [map_sub,rs,sub_self])
  have rj (x) : r (j x) = 0 := x.property
  have pj (x) : p (j x) = x := by
    apply Subtype.ext; change j x - s (r (j x)) = j x; rw [rj,map_zero,sub_zero]
  have ps (x) : p (s x) = 0 := by
    apply Subtype.ext; change s x - s (r (s x)) = 0; rw [rs,sub_self]
  have pt (x) : p (T x) = F (p x) := by
    apply Subtype.ext; change T x - s (r (T x)) = T (x - s (r x)); rw [hr,map_sub,hs]
  let E := s.comp r + j.comp (e.comp p)
  have ej (x) : E (j x) = j (e x) := by
    change s (r (j x)) + j (e (p (j x))) = _
    rw [rj,pj,map_zero,zero_add]
  have es (x) : E (s x) = s x := by
    change s (r (s x)) + j (e (p (s x))) = _
    rw [rs,ps,map_zero,map_zero,add_zero]
  have re (x) : r (E x) = r x := by
    change r (s (r x) + j (e (p x))) = _; rw [map_add,rs,rj,add_zero]
  refine ⟨E, ?_, ?_, (End.isUnit_iff _).mpr ?_⟩
  · ext x
    change E (s (r x) + j (e (p x))) = _
    rw [map_add,es,ej,show e (e (p x)) = e (p x) from LinearMap.congr_fun he _]; rfl
  · ext x
    change s (r (T x)) + j (e (p (T x))) = T (s (r x) + j (e (p x)))
    rw [hr,pt,map_add,hs,show e (F (p x)) = F (e (p x)) from LinearMap.congr_fun et _]
    rfl
  · have compat (x) : r ((T-E) x) = (A-1) (r x) := by
      rw [sub_apply,map_sub,hr,re]; rfl
    apply bijSub j _ (F-e) r.ker.subtype_injective _ ((End.isUnit_iff _).mp hu)
    · intro x hx
      refine ⟨⟨x, show r x = 0 from ha.1 ?_⟩,rfl⟩
      rw [← compat,hx,map_zero,map_zero]
    · intro x
      obtain ⟨u,hu'⟩ := ha.2 (r x)
      refine ⟨s u, ⟨x - (T-E) (s u), ?_⟩,rfl⟩
      rw [mem_ker,map_sub,compat,rs,hu',sub_self]
    · intro x; rw [sub_apply,ej,sub_apply,map_sub]; rfl

theorem dual_clean (K : Type u) [Field K] : DualClean.{u,v} K := by
  intro V _ _ T
  let i := (primary T).subtype
  have pre (x) : T x ∈ i.range → x ∈ i.range := by
    simp only [i, Submodule.range_subtype]
    exact primary_pre T x
  obtain ⟨s,rs,hs⟩ := sectionDual T (onPrimary T) i (primary T).subtype_injective
    (fun _ => rfl) pre (nilPrimary T)
  refine glue T.dualMap (onPrimary T).dualMap i.dualMap s (fun _ => rfl)
    hs rs ?_ (onAnnihilator T i pre)
  have h := nilMinusOne _ (nilPrimary T)
  rw [show (onPrimary T).dualMap - 1 = (onPrimary T - 1).dualMap by ext; simp]
  exact show Function.Bijective ⇑((onPrimary T - 1).dualMap) from
    ⟨dualMap_injective_iff.mpr h.2,dualMap_surjective_iff.mpr h.1⟩
end
end Clean
