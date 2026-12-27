import LewisFitting.Omega

/- Assemble the actual moved weight and its
one- and two-line support characters. -/
namespace Lewis
open scoped commutatorElement
variable {G M E : Type} [Group G] [AddCommGroup M] [AddCommGroup E]
  {r t y z : ℕ} [Fact r.Prime] [Module (ZMod r) E]

theorem seeWeight [Finite G] [Group.IsSolvable G] [Finite M] (d : ModuleData G M)
    (b : Bottom G r t) (k : YQ (second G) y z) (hz : high G z)
    {g : second G} (hg : g ∈ fit (second G)) (e : proj (up G) b.x = ⁅k.q,g⁆)
    {j : Multiplicative E →* up G} (p : Plane j r) (sub : ∀ a, j a ∈ b.R)
    (a : E) (move : b.x * j (.ofAdd a) ≠ j (.ofAdd a) * b.x) :
    Occurs b k := by
  let δ := p.back b.x a - a
  have ne : j (.ofAdd δ) ≠ 1 := by
    intro eq
    unfold δ at eq
    rw [sub_eq_add_neg] at eq
    change j (.ofAdd (p.back b.x a) * (.ofAdd a)⁻¹) = 1 at eq
    rw [map_mul,map_inv,p.conj,mul_inv_eq_one] at eq
    exact move (by rw [mul_assoc, inv_mul_eq_iff_eq_mul] at eq; exact eq.symm)
  have ord : (Multiplicative.ofAdd δ)^r = 1 :=
    congrArg Multiplicative.ofAdd (show r • δ = 0 by
      rw [← Nat.cast_smul_eq_nsmul (ZMod r),ZMod.natCast_self,zero_smul])
  obtain ⟨W,s,h⟩ := detectBlock d b.prime b.primary j _ (sub _) ne ord
  have : Nontrivial W := (AddSubgroup.nontrivial_iff_ne_bot W).mpr s.1
  obtain ⟨v,nv⟩ := exists_ne (0:W)
  have nz : v.val ≠ 0 := fun f => nv (Subtype.ext f)
  obtain ⟨mv,nr⟩ := h v.val v.property nz
  obtain ⟨x,xd,bl⟩ := kernelBlock (δ := δ) s v.property mv nr
  have nx : x ≠ 0 := fun f => xd (by rw [f]; rfl)
  have moved : p.π ⁅k.q,g⁆ x ≠ x := by
    rw [← e]
    intro fix
    exact xd (by unfold δ; rw [map_sub,← p.dual,fix,sub_self])
  have nq : p.π k.q ≠ 1 := by
    intro eq
    apply moved
    rw [map_commutatorElement,eq,commutatorElement_def]
    simp
  have cz : (z : ZMod r) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp
    (fun dv => b.outside hz ((Nat.prime_dvd_prime_iff_eq b.prime hz.2.1.1).mp dv))
  refine ⟨ZMod r,E,_,_,_,p.π,x,nx,⟨cz,nq⟩,⟨g,hg,moved⟩,?_⟩
  intro u _
  obtain ⟨l,rfl⟩ := QuotientGroup.mk'_surjective (fit (up G)) u
  have pv : Pure (d.ρ.comp j) x v.val := ⟨nz,W,v.property,bl⟩
  exact p.support d sub nx (by simpa using nx) pv (p.translate pv l)

theorem weightSupply (G : Type) [Group G] [Finite G] [Group.IsSolvable G] : WeightSupply G := by
  intro t y z pt _ hz _ _ _ k r b ab cen g hg e
  obtain ⟨S,nS,le,exp,a,mv⟩ := omegaSubgroup ab b.prime pt b.rt b.primary b.mem b.move b.power
  let : CommGroup S := { show Group S from inferInstance with
    mul_comm := fun a c => Subtype.ext (ab _ (le a.property) _ (le c.property)) }
  let : Fact r.Prime := ⟨b.prime⟩
  let : Module (ZMod r) (Additive S) := AddCommGroup.zmodModule (fun x => congrArg Additive.ofMul (exp x.toMul))
  let j : Multiplicative (Additive S) →* up G := {
    toFun := fun x => x.toAdd.toMul.val
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  obtain ⟨p⟩ := makePlane (r := r) j (fun _ _ eq =>
    congrArg (fun c => Multiplicative.ofAdd (Additive.ofMul c)) (Subtype.ext eq : _ = _))
    (fun h c => ⟨.ofAdd (.ofMul (MulAut.conjNormal h⁻¹ c.toAdd.toMul)),by
      change h⁻¹ * _ * (h⁻¹)⁻¹ = _; rw [inv_inv]; rfl⟩)
    (fun h hh c => Subgroup.mem_centralizer_iff.mp (cen hh) _ (le c.toAdd.toMul.property))
  obtain ⟨M,_,_,d,_⟩ := characterModule G
  exact seeWeight d b k hz hg e p (fun u => le u.toAdd.toMul.property) (.ofMul a) mv

theorem fromCentral [HasIto] [HasCDPS36] [HasZsigmondy] [HasCDPS35] [Finite G] [Group.IsSolvable G] (c : CentralSupply G) :
    Claim G := fromTwo c (weightSupply G)

end Lewis
