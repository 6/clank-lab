import LewisFitting.Summand

/- The nonabelian bottom alternative. -/
namespace Lewis
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] [Group.IsSolvable G] {r t : ℕ}

structure Bottom (G : Type) [Group G] (r t : ℕ) where
  R : Subgroup (up G)
  normal : R.Normal
  prime : r.Prime
  primary : IsPGroup r R
  rt : r ≠ t
  x : up G
  derived : x ∈ derivedSeries (up G) 2
  power : ∃ n : ℕ, x^(t^n) = 1
  a : up G
  mem : a ∈ R
  move : x*a ≠ a*x

variable (b : Bottom G r t)
instance : b.R.Normal := b.normal

theorem Bottom.abelian [HasCDPS36] [HasIto] (pt : t.Prime) (split : SplitSupply G) (central : CentralSupply G)
    (unique : ∀ r, universal G r → r = t) : abel b.R := by
  have ne : b.a ≠ 1 := fun e => b.move (by simp [e])
  have vr : vertex G r := vertexOfUp ⟨b.prime,dvd_trans
    (Summand.dvdPrimary b.prime b.primary b.mem ne) (Subgroup.card_subgroup_dvd_card _)⟩
  obtain ⟨s,m⟩ : ∃ s, miss G r s := by
    by_contra! none
    exact b.rt (unique r ⟨vr,none⟩)
  by_cases div : divides (up G) s
  · have nt : b.R ≠ ⊥ := fun e => ne (Subgroup.mem_bot.mp (e ▸ b.mem))
    obtain ⟨A,B,_,_,_,_,⟨d⟩⟩ := split r b.prime b.R b.normal b.primary nt
    let : Fact s.Prime := ⟨div.1⟩
    have h := d.combined m b.primary
    have hd := map_derivedSeries_le_derivedSeries d.ρ.rangeRestrict 2
      (Subgroup.mem_map.mpr ⟨b.x,b.derived,rfl⟩)
    have eq : d.ρ.rangeRestrict b.x = 1 := by
      obtain ⟨q,_,ex,alt⟩ := classify div.1 (h.div d.faith div.2) h.points
      rcases alt with ⟨eq,_,ha⟩|⟨L,_,_,_,⟨semi⟩⟩
      · subst q
        have diff : 2 ≠ t := (d.nine b.prime b.primary ha) ▸ b.rt
        obtain ⟨n,hn⟩ := exceptional ha ex d.ρ.range ⟨_,hd⟩
        obtain ⟨k,hk⟩ := b.power
        have u : d.ρ.rangeRestrict b.x ^ (2^n) = 1 := congrArg Subtype.val hn
        have v : d.ρ.rangeRestrict b.x ^ (t^k) = 1 := by rw [← map_pow,hk,map_one]
        have c := ((Nat.coprime_primes Nat.prime_two pt).mpr diff).pow n k
        exact orderOf_eq_one_iff.mp ((c.of_dvd_left (orderOf_dvd_of_pow_eq_one u)).eq_one_of_dvd
          (orderOf_dvd_of_pow_eq_one v))
      · rwa [semi.metabelian,Subgroup.mem_bot] at hd
    exfalso
    apply b.move
    apply commutatorElement_eq_one_iff_mul_comm.mp
    have hx : b.x ∈ d.ρ.ker := congrArg Subtype.val eq
    have hc : ⁅b.x,b.a⁆ ∈ d.ρ.ker ⊓ d.τ.ker := ⟨Subgroup.commutator_le_left _ ⊤
      (Subgroup.commutator_mem_commutator hx (Subgroup.mem_top _)),Subgroup.commutator_le_right ⊤ _
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (d.fixed b.mem))⟩
    rwa [d.faith,Subgroup.mem_bot] at hc
  · obtain ⟨D,A,_,_,_,⟨d⟩⟩ := central s m.2.1 div
    obtain ⟨S,hS⟩ := b.primary.exists_le_sylow
    exact fun x hx a ha => (restrictionII d (reverseMiss G m)).2 S x (hS hx) a (hS ha)

end Lewis
