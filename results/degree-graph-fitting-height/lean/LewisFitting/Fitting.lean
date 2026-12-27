import LewisFitting.Summand

/- Fitting's theorem by quotienting out
the normal core of one Sylow subgroup at a time. -/
namespace Lewis
variable {K : Type} [Group K] [Finite K] {p : ℕ} [Fact p.Prime]

theorem imageNo (P : Sylow p K) :
    ¬ p ∣ Nat.card ((fit K).map (QuotientGroup.mk' (P : Subgroup K).normalCore)) := by
  let f := QuotientGroup.mk' (P : Subgroup K).normalCore
  let ns := {M : Subgroup K | M.Normal ∧ Group.IsNilpotent M}
  have no (s : Set (Subgroup K)) : s ⊆ ns → ¬ p ∣ Nat.card ((sSup s : Subgroup K).map f) := by
    induction s, Set.toFinite s using Set.Finite.induction_on with
    | empty => simp [(Fact.out : p.Prime).not_dvd_one]
    | @insert M s _ _ ih =>
      intro sub d
      rw [sSup_insert,Subgroup.map_sup] at d
      obtain ⟨mn,mnil⟩ := sub (Set.mem_insert M s)
      have : (M.map f).Normal := mn.map f (QuotientGroup.mk'_surjective _)
      rcases (Fact.out : p.Prime).dvd_mul.mp (dvd_trans d (cardSup _ _)) with k | k
      · exact ih (Set.Subset.trans (Set.subset_insert _ _) sub) k
      let S := Classical.arbitrary (Sylow p M)
      have : (S : Subgroup M).Characteristic := S.characteristic_of_normal inferInstance
      have h := Subgroup.normal_le_normalCore.mpr ((S.isPGroup'.map M.subtype).le_sylow_of_normal P)
      have le : (S : Subgroup M) ≤ (f.comp M.subtype).ker := by
        intro x hx
        exact QuotientGroup.eq_one_iff _ |>.mpr (h (Subgroup.mem_map.mpr ⟨x,hx,rfl⟩))
      apply S.not_dvd_index
      apply dvd_trans _ (Subgroup.index_dvd_of_le le)
      rwa [Subgroup.index_ker,MonoidHom.range_comp,Subgroup.range_subtype]
  exact no ns (Set.Subset.refl _)

instance fitNil (K : Type) [Group K] [Finite K] : Group.IsNilpotent (fit K) := by
  apply (Group.isNilpotent_of_finite_tfae.out 4 1).mp
  intro p hp S
  let U := (S : Subgroup (fit K)).map (fit K).subtype
  obtain ⟨P,_⟩ := (S.isPGroup'.map (fit K).subtype).exists_le_sylow
  let N := (P : Subgroup K).normalCore
  let f := QuotientGroup.mk' N
  have bot : U.map f = ⊥ := by
    by_contra ne
    obtain ⟨x,nx⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp ne
    exact imageNo P (dvd_trans (Summand.dvdPrimary hp.out
      ((S.isPGroup'.map (fit K).subtype).map f) x.property (fun e => nx (Subtype.ext e)))
      (Subgroup.card_dvd_of_le (Subgroup.map_mono (Subgroup.map_subtype_le _))))
  have sub : U ≤ N := by simpa [f] using (Subgroup.map_eq_bot_iff U).mp bot
  have eq : N.subgroupOf (fit K) = (S : Subgroup (fit K)) := by
    apply S.is_maximal' ((P.isPGroup'.to_le (P : Subgroup K).normalCore_le).comap_of_injective
      (fit K).subtype (fit K).subtype_injective)
    exact fun x hx => sub (Subgroup.mem_map.mpr ⟨x,hx,rfl⟩)
  rw [← eq]
  infer_instance

end Lewis
