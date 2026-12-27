import LewisFitting.Evaluation
import Mathlib.GroupTheory.Frattini

/- Supplements inside the Frattini quotient. -/
namespace Lewis
open Subgroup
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

theorem phiFit : frattini X ≤ fit X :=
  le_sSup (s := {N : Subgroup X | N.Normal ∧ Group.IsNilpotent N})
    ⟨inferInstance,frattini_nilpotent⟩

theorem cutNormal {M : Subgroup X} (m : IsCoatom M) : (fit X ⊓ M).Normal := by
  by_cases le : fit X ≤ M
  · rw [inf_eq_left.mpr le]; infer_instance
  have sub : M ≤ normalizer (fit X ⊓ M : Subgroup X) := by
    intro g hg
    apply mem_normalizer_iff.mpr
    intro x
    simp only [mem_inf,← mem_normalizer_iff.mp (show g ∈ normalizer (fit X) by
      rw [normalizer_eq_top_iff.mpr (fitNormal X)]; trivial) x,
      ← mem_normalizer_iff.mp (le_normalizer hg) x]
  apply normalizer_eq_top_iff.mp
  apply m.lt_iff.mp
  apply lt_of_le_not_ge sub
  intro h
  have lt := Group.normalizerCondition_of_isNilpotent (M.subgroupOf (fit X))
    (lt_top_iff_ne_top.mpr (mt subgroupOf_eq_top.mp le))
  obtain ⟨x,hx,nx⟩ := SetLike.exists_of_lt lt
  apply nx
  apply h
  apply mem_normalizer_iff.mpr
  intro a
  have fa := mem_normalizer_iff.mp (le_normalizer x.property) a
  exact ⟨fun k => ⟨fa.mp k.1,(mem_normalizer_iff.mp hx ⟨a,k.1⟩).mp k.2⟩,
    fun k => ⟨fa.mpr k.1,(mem_normalizer_iff.mp hx ⟨a,fa.mpr k.1⟩).mpr k.2⟩⟩

theorem supplement (A : Subgroup X) [A.Normal] (le : A ≤ fit X) :
    ∃ C : Subgroup X, frattini X ≤ C ∧ (fit X ⊓ C).Normal ∧ A ⊔ C = ⊤ ∧ A ⊓ C ≤ frattini X := by
  suffices ∀ C : Subgroup X, frattini X ≤ C → (fit X ⊓ C).Normal → A ⊔ C = ⊤ →
      ∃ D : Subgroup X, frattini X ≤ D ∧ (fit X ⊓ D).Normal ∧ A ⊔ D = ⊤ ∧ A ⊓ D ≤ frattini X from
    this ⊤ le_top (by rw [inf_top_eq]; infer_instance) (sup_top_eq _)
  intro C
  induction C using WellFoundedLT.induction with
  | ind C ih =>
    intro pc nc top
    by_cases done : A ⊓ C ≤ frattini X
    · exact ⟨C,pc,nc,top,done⟩
    simp only [frattini,Order.radical,le_iInf_iff] at done
    push Not at done
    obtain ⟨M,m,bad⟩ := done
    have n : (A ⊓ C).Normal := by
      have e : A ⊓ C = A ⊓ (fit X ⊓ C) := by rw [← inf_assoc,inf_eq_left.mpr le]
      rw [e]; infer_instance
    have join := m.lt_iff.mp (show M < (A ⊓ C) ⊔ M from
      lt_of_le_not_ge le_sup_right fun h => bad (le_trans le_sup_left h))
    refine ih (C ⊓ M) (lt_of_le_not_ge inf_le_left
      (fun h => bad (le_trans inf_le_right (le_trans h inf_le_right))))
      (le_inf pc (frattini_le_coatom m)) ?_ ?_
    · have : (fit X ⊓ M).Normal := cutNormal m
      rw [show fit X ⊓ (C ⊓ M) = (fit X ⊓ C) ⊓ (fit X ⊓ M) by
        rw [inf_inf_distrib_left]]
      infer_instance
    apply eq_top_iff.mpr
    rw [← top]
    apply sup_le le_sup_left
    intro c hc
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup_of_normal_left.mp
      (show c ∈ (A ⊓ C) ⊔ M by rw [join]; trivial)
    exact mem_sup_of_normal_left.mpr ⟨a,ha.1,b,⟨(C.mul_mem_cancel_left ha.2).mp hc,hb⟩,rfl⟩

theorem fitCommutator [Group.IsSolvable X] : ⁅fit X,fit X⁆ ≤ frattini X := by
  let F := fit X
  obtain ⟨C,_,n,top,bot⟩ := supplement ⁅F,F⁆ (commutator_le_self _)
  let D := F ⊓ C
  have : D.Normal := n
  have eq : F ≤ ⁅F,F⁆ ⊔ D := by
    intro x hx
    obtain ⟨a,ha,c,hc,rfl⟩ := mem_sup_of_normal_left.mp (show x ∈ ⁅F,F⁆ ⊔ C by rw [top]; trivial)
    exact mem_sup_of_normal_left.mpr ⟨a,ha,c,⟨(F.mul_mem_cancel_left
      (commutator_le_self F ha)).mp hx,hc⟩,rfl⟩
  have sub (k : ℕ) : F ≤ derivedSeries X k ⊔ D := by
    induction k with
    | zero => simp
    | succ k ih =>
      apply le_trans eq
      apply sup_le _ le_sup_right
      apply le_trans (commutator_mono ih ih)
      rw [commutator_sup_left,commutator_sup_right,derivedSeries_succ]
      exact sup_le (sup_le le_sup_left ((commutator_le_left _ _).trans le_sup_right))
        ((commutator_le_right _ _).trans le_sup_right)
  obtain ⟨k,hk⟩ := Group.IsSolvable.solvable (G := X)
  have h := sub k
  rw [hk,bot_sup_eq] at h
  exact le_trans (le_inf le_rfl ((commutator_le_self F).trans (h.trans inf_le_right))) bot

omit [Finite X] in
theorem mapNorm {Y : Type} [Group Y] (f : X →* Y) (S : Subgroup X) :
    (normalizer S).map f ≤ normalizer (S.map f) := by
  rintro _ ⟨x,hx,rfl⟩
  apply mem_normalizer_iff.mpr
  intro a
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact ⟨_,(mem_normalizer_iff.mp hx b).mp hb,by simp⟩
  rintro ⟨b,hb,eq⟩
  exact ⟨_,(mem_normalizer_iff''.mp hx b).mp hb,by simp [eq,mul_assoc]⟩

theorem liftNil (N : Subgroup X) [n : N.Normal] (tr : ⁅⁅N,N⁆,N⁆ ≤ frattini X) :
    Group.IsNilpotent N := by
  let D := (frattini X).subgroupOf N
  let f := QuotientGroup.mk' D
  have sur := QuotientGroup.mk'_surjective D
  have nil : Group.IsNilpotent (N ⧸ D) := by
    apply Subgroup.nilpotent_iff_lowerCentralSeries.mpr
    refine ⟨2,?_⟩
    have sub : ⁅⁅(⊤ : Subgroup N),(⊤ : Subgroup N)⁆,(⊤ : Subgroup N)⁆ ≤ f.ker := by
      change _ ≤ (QuotientGroup.mk' D).ker
      rw [QuotientGroup.ker_mk']
      apply (map_le_iff_le_comap (f := N.subtype) (H := frattini X)).mp
      rw [map_commutator,map_commutator,Subgroup.map_top,range_subtype]
      exact tr
    have a := (Subgroup.map_eq_bot_iff _).mpr sub
    rw [map_commutator,map_commutator,map_top_of_surjective _ sur] at a
    exact a
  apply (Group.isNilpotent_of_finite_tfae.out 4 1).mp
  intro p hp S
  have norm : ((S : Subgroup N) ⊔ D).Normal := by
    have h : ((S : Subgroup N).map f).Normal :=
      inferInstanceAs ((S.mapSurjective sur : Subgroup (N ⧸ D))).Normal
    have k := normal_comap (H := (S : Subgroup N).map f) f
    rw [comap_map_eq,show f.ker = D from QuotientGroup.ker_mk' D] at k
    exact k
  have gen : normalizer (S : Subgroup N) ⊔ D = ⊤ := by
    have k := S.normalizer_sup_eq_top' (show (S : Subgroup N) ≤ _ ⊔ D from
      le_sup_left (a := (S : Subgroup N)))
    change normalizer (S : Subgroup N) ⊔ ((S : Subgroup N) ⊔ D) = ⊤ at k
    rwa [← sup_assoc,sup_of_le_left le_normalizer] at k
  have sub : N ≤ normalizer ((S : Subgroup N).map N.subtype) ⊔ frattini X := by
    have k := congrArg (fun L : Subgroup N => L.map N.subtype) gen
    change (_ ⊔ D : Subgroup N).map N.subtype = (⊤ : Subgroup N).map N.subtype at k
    rw [Subgroup.map_top,range_subtype,Subgroup.map_sup] at k
    apply k.ge.trans
    exact sup_le_sup (mapNorm _ _) (map_le_iff_le_comap.mpr le_rfl)
  have eq := frattini_nongenerating (eq_top_iff.mpr (le_trans
    S.normalizer_sup_eq_top.ge (sup_le le_sup_left sub)))
  exact (normalizer_eq_top_iff.mp eq).of_map_subtype

theorem faithfulFit [Group.IsSolvable X] (A : Subgroup X) [A.Normal]
    (hc : ⁅fit X,A⁆ ≤ frattini X) : A ≤ fit X := by
  have h (i : ℕ) : A ⊓ derivedSeries X i ≤ fit X := by
    obtain ⟨n,hn⟩ := Group.IsSolvable.solvable (G := X)
    suffices ∀ j, A ⊓ derivedSeries X j ≤ fit X →
        ∀ k ≤ j, A ⊓ derivedSeries X k ≤ fit X from by
      by_cases h : i ≤ n
      · exact this n (by simp [hn]) i h
      exact inf_le_right.trans ((derivedSeries_antitone X (le_of_not_ge h)).trans (by simp [hn]))
    intro j
    induction j with
    | zero => intro h k hk; simpa [Nat.eq_zero_of_le_zero hk] using h
    | succ j ih =>
      intro h k hk
      rcases Nat.eq_or_lt_of_le hk with rfl|lt
      · exact h
      apply ih _ k (Nat.le_of_lt_succ lt)
      let N := A ⊓ derivedSeries X j
      have sub : ⁅N,N⁆ ≤ fit X := le_trans (le_inf ((commutator_le_self N).trans inf_le_left)
        (commutator_mono inf_le_right inf_le_right)) h
      exact le_sSup (s := {B : Subgroup X | B.Normal ∧ Group.IsNilpotent B})
        (a := N) ⟨inferInstance,liftNil N ((commutator_mono sub inf_le_left).trans hc)⟩
  simpa using h 0

end Lewis
