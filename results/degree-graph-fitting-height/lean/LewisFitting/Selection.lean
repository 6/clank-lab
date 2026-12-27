import LewisFitting.Detection

/- Move a normal primary subgroup and lift its
commutator to a second action on a different prime. -/
namespace Lewis
open scoped commutatorElement
variable {K A G : Type} [Group K] [Group G] [AddCommGroup A] {t u : ℕ}

theorem normalPrimary [Group.IsSolvable K] [Finite K] [Nontrivial K] :
    ∃ t : ℕ, t.Prime ∧ ∃ T : Subgroup K, T.Normal ∧ IsPGroup t T ∧ T ≠ ⊥ := by
  have pos : fit K ≠ ⊥ := by
    intro bad
    obtain ⟨n,hn⟩ := Group.IsSolvable.solvable (G := K)
    induction n with
    | zero => exact top_ne_bot hn
    | succ n ih =>
      apply ih
      have nil : Group.IsNilpotent (derivedSeries K n) := by
        apply Subgroup.isNilpotent_of_lowerCentralSeries_eq_bot (n := 1)
        exact hn
      apply eq_bot_iff.mpr
      rw [← bad]
      exact le_sSup (s := {M : Subgroup K | M.Normal ∧ Group.IsNilpotent M})
        (a := derivedSeries K n) ⟨inferInstance,nil⟩
  obtain ⟨t,pt,d⟩ := Nat.exists_prime_and_dvd (mt Subgroup.card_eq_one.mp pos)
  exact ⟨t,pt,fitPrime ⟨pt,d⟩⟩

theorem noncentral [Group.IsSolvable K] [Finite K] (h : ¬ Group.IsNilpotent K) :
    ∃ u : ℕ, u.Prime ∧ ∃ U : Subgroup K, U.Normal ∧ IsPGroup u U ∧
      ∃ c ∈ U, c ∈ derivedSeries K 1 ∧ c ≠ 1 := by
  have : Nontrivial (up K) := QuotientGroup.nontrivial_iff.mpr fun e => by
    have nil : Group.IsNilpotent (fit K) := inferInstance
    rw [e] at nil
    exact h (Group.isNilpotent_top.mp nil)
  obtain ⟨t,pt,T,nT,pT,ne⟩ := normalPrimary (K := up K)
  obtain ⟨q,nq⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp ne
  obtain ⟨x,e⟩ := QuotientGroup.mk'_surjective (fit K) q.val
  obtain ⟨u,pu,_,U,nU,pU,a,ha,neq⟩ := detects pt pT
    (show proj K x ∈ T from e.symm ▸ q.property) (by rw [show proj K x = _ from e]; exact fun eq => nq (Subtype.ext eq))
  exact ⟨u,pu,U,nU,pU,⁅x,a⁆,Subgroup.commutator_le_right ⊤ _
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) ha),
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _),
    mt commutatorElement_eq_one_iff_mul_comm.mp neq⟩

structure Step (K : Type) [Group K] (u t : ℕ) where
  pu : u.Prime
  pt : t.Prime
  ut : u ≠ t
  U : Subgroup (up K)
  nU : U.Normal
  pU : IsPGroup u U
  T : Subgroup K
  nT : T.Normal
  pT : IsPGroup t T
  x : K
  mem : proj K x ∈ U
  der : proj K x ∈ derivedSeries (up K) 1
  pow : ∃ n : ℕ, x^(u^n) = 1
  a : K
  ha : a ∈ T
  move : x*a ≠ a*x

theorem twoPrimes [Finite K] [Group.IsSolvable K] (h : ¬ Group.IsNilpotent (up K)) :
    ∃ u t, Nonempty (Step K u t) := by
  obtain ⟨u,pu,U,nU,pU,c,hc,dc,nc⟩ := noncentral h
  let : Fact u.Prime := ⟨pu⟩
  obtain ⟨n,hn⟩ := pU ⟨c,hc⟩
  obtain ⟨P,hp⟩ := pElement (g := c) pu ⟨n,congrArg Subtype.val hn⟩
  obtain ⟨S,e⟩ := Sylow.mapSurjective_surjective (QuotientGroup.mk'_surjective (fit K)) u P
  rw [← e] at hp
  obtain ⟨x,hx,eq⟩ := Subgroup.mem_map.mp (show c ∈ (S : Subgroup K).map (proj K) from hp)
  obtain ⟨k,hk⟩ := S.isPGroup' ⟨x,hx⟩
  obtain ⟨t,pt,tu,T,nT,pT,a,ha,mv⟩ := detects pu pU
    (show proj K x ∈ U from eq.symm ▸ hc) (by rw [eq]; exact nc)
  exact ⟨u,t,⟨⟨pu,pt,tu.symm,U,nU,pU,T,nT,pT,x,eq.symm ▸ hc,eq.symm ▸ dc,
    ⟨k,congrArg Subtype.val hk⟩,a,ha,mv⟩⟩⟩

def Compatible (K : Type) [Group K] : Prop :=
  ∀ u t, ∀ b : Step K u t, ∃ (p : ℕ) (A : Type) (_ : AddCommGroup A) (_ : Finite A)
    (d : Summand K A p), u ≠ p ∧ d.Aligned ∧ proj K b.x ∉ d.ρ.ker

theorem select [Finite G] [Group.IsSolvable G] (c : Compatible (second G))
    (w : WeightSupply G) : Select G := by
  intro h
  obtain ⟨u,t,⟨b⟩⟩ := twoPrimes (K := second G) h
  obtain ⟨p,A,_,_,d,upDiff,al,ne⟩ := c u t b
  have m : d.derivedMoves := fun le => ne (le b.der)
  exact ⟨p,u,A,_,inferInstance,d,upDiff,⟨b.pu,b.U,b.nU,b.pU,fun le => ne (le b.mem)⟩,m,al,detection w d m⟩

end Lewis
