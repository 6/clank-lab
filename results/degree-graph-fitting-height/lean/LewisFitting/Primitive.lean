import LewisFitting.Summand
import Mathlib.FieldTheory.Finite.Basic

/- Primitive divisors and the scalar order. -/
namespace Lewis
variable {t s n z : ℕ}

theorem modOne (pt : t.Prime) (pz : z.Prime) :
    z ∣ t^n-1 ↔ t^n % z = 1 := by
  rw [← Nat.modEq_iff_dvd' (Nat.one_le_pow n t pt.pos)]
  unfold Nat.ModEq
  rw [Nat.mod_eq_of_lt pz.one_lt,eq_comm]

theorem getPrimitive [HasZsigmondy] (pt : t.Prime) (ps : s.Prime) (st : s ≠ t)
    (hn : 0 < n) (sn : s ∣ n) (no : ¬ s ∣ t^n-1) :
    s ≠ 2 ∧ 2 < n ∧ ∃ z, z ≠ t ∧ primitive t n z := by
  have cop : Nat.Coprime s t := (Nat.coprime_primes ps pt).mpr st
  have odd : s ≠ 2 := by
    rintro rfl
    have u := Nat.ModEq.pow_totient cop.symm
    rw [Nat.totient_prime ps,show 2-1 = (1:ℕ) by decide,pow_one] at u
    apply no
    rw [← Nat.modEq_iff_dvd' (Nat.one_le_pow n t pt.pos)]
    simpa using (u.pow n).symm
  have he : 2 < n := by have := Nat.le_of_dvd hn sn; have := ps.two_le; omega
  have hex : ¬ (t = 2 ∧ n = 6) := by
    rintro ⟨rfl,rfl⟩
    have eq : s = 3 := by
      rcases ps.dvd_mul.mp (show s ∣ 2*3 from sn) with h | h
      · exact (odd ((Nat.prime_dvd_prime_iff_eq ps Nat.prime_two).mp h)).elim
      · exact (Nat.prime_dvd_prime_iff_eq ps Nat.prime_three).mp h
    exact no (by rw [eq]; decide)
  obtain ⟨z,p,h,k⟩ := HasZsigmondy.out t n pt.one_lt he hex
  have nz : ¬ z ∣ t := by
    intro d
    have e := (modOne pt p).mp h
    rw [Nat.mod_eq_zero_of_dvd (dvd_pow d hn.ne')] at e
    contradiction
  have u := Nat.ModEq.pow_totient (p.coprime_iff_not_dvd.mpr nz).symm
  rw [Nat.totient_prime p] at u
  refine ⟨odd,he,z,fun eq => nz (eq ▸ dvd_refl _),p,?_,(modOne pt p).mp h,?_⟩
  · by_contra! bad
    exact k (z-1) (by have := p.two_le; omega) (by omega)
      ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ pt.pos)).mp u.symm)
  · exact fun i hi hin e => k i hi hin ((modOne pt p).mpr e)

variable {A F : Type} [AddCommGroup A] [Field F]
    {J : Subgroup (AutA A)}

/-- The published divisibilities, for a semilinear group in coordinates. -/
theorem Semi.published [HasCDPS35] [Finite A] [Finite F] [Finite J] [CharP F t] (pt : t.Prime)
    (size : Nat.card A = t^n) (ps : s.Prime) (div : s ∣ Nat.card J) (d : Semi J s t F)
    (D : Sylow s J) (fixed : ∀ x : A, ∃ P : Sylow s J, ∀ g ∈ P, g.val x = x) :
    Nat.card (D : Subgroup J) ∣ n ∧
    (t^n-1)/(t^(n/Nat.card (D : Subgroup J))-1) ∣ Nat.card d.C ∧
    (Nat.card (D : Subgroup J)).Coprime (t^n-1) := by
  let : Fact s.Prime := ⟨ps⟩
  let : Fact t.Prime := ⟨pt⟩
  let e := d.coord
  let : DistribMulAction J F := {
    smul := fun g x => e (g.val (e.symm x))
    one_smul := fun x => e.apply_symm_apply x
    mul_smul := fun g h x => by
      change e (g.val (h.val (e.symm x))) = e (g.val (e.symm (e (h.val (e.symm x)))))
      rw [e.symm_apply_apply]
    smul_zero := fun g => by change e (g.val (e.symm 0)) = 0; simp
    smul_add := fun g x y => by
      change e (g.val (e.symm (x+y))) = e (g.val (e.symm x)) + e (g.val (e.symm y))
      simp }
  have act (g : J) (x : F) : g • x = e (g.val (e.symm x)) := rfl
  have : FaithfulSMul J F := ⟨fun {g h} k => Subtype.ext (LinearEquiv.ext fun x => by
    have u := k (e x)
    rw [act,act,e.symm_apply_apply] at u
    exact e.injective u)⟩
  have scalars : {g : J | ∃ c : F, ∀ x : F, g • x = c * x} = (d.C : Set J) := by
    ext g
    rw [SetLike.mem_coe,d.scalar]
    exact ⟨fun ⟨c,h⟩ => ⟨c,fun x => by have u := h (e x); rwa [act,e.symm_apply_apply] at u⟩,
      fun ⟨c,h⟩ => ⟨c,fun x => (h _).trans (by rw [e.apply_symm_apply])⟩⟩
  have num : {g : J | ∃ c : F, ∀ x : F, g • x = c * x}.ncard = Nat.card d.C := by
    rw [scalars]; rfl
  have out := HasCDPS35.out F t n pt ((Nat.card_congr e.toEquiv).symm.trans size) J
    (fun g => by
      obtain ⟨c,i,nc,h⟩ := d.action g
      exact ⟨c,iterateFrobeniusEquiv F t i,nc,fun x => (h _).trans (by
        rw [e.apply_symm_apply,iterateFrobeniusEquiv_def])⟩)
    s ps div (by rw [num]; exact d.coprime) D (fun x => by
      obtain ⟨P,hP⟩ := fixed (e.symm x)
      obtain ⟨h,rfl⟩ := MulAction.exists_smul_eq J D P
      refine ⟨h,fun g hg => ?_⟩
      have m : h*g*h⁻¹ ∈ h • D := Sylow.smul_def (g := h) (P := D) ▸
        Subgroup.smul_mem_pointwise_smul g (MulAut.conj h) _ hg
      rw [act,hP _ m,e.apply_symm_apply])
  rw [num] at out
  exact out

theorem Semi.arithmetic [HasCDPS35] [Finite A] [Finite F] [Finite J] [CharP F t] (d : Semi J s t F) (pt : t.Prime)
    (size : Nat.card A = t^n) (ps : s.Prime) (div : s ∣ Nat.card J)
    (h : Points J.subtype s) :
    s ∣ n ∧ ¬ s ∣ t^n-1 ∧ ∀ z, primitive t n z → z ∣ Nat.card d.C := by
  let : Fact s.Prime := ⟨ps⟩
  let D := Classical.arbitrary (Sylow s J)
  let k := Nat.card (D : Subgroup J)
  have sd : s ∣ k := D.dvd_card_of_dvd_card div
  have fixed : ∀ x : A, ∃ P : Sylow s J, ∀ g ∈ P, g.val x = x := by
    intro x
    by_cases hx : x = 0
    · exact ⟨D,fun g _ => by rw [hx,map_zero]⟩
    obtain ⟨P,fix,_⟩ := h x hx
    exact ⟨P,fix⟩
  obtain ⟨kn,dd,cop⟩ := d.published pt size ps div D fixed
  refine ⟨dvd_trans sd kn,ps.coprime_iff_not_dvd.mp (cop.of_dvd_left sd),?_⟩
  intro z hz
  have npos : 0 < n := by
    by_contra! bad
    have eq : n = 0 := Nat.eq_zero_of_le_zero bad
    have c := cop.of_dvd_left sd
    rw [eq,pow_zero,Nat.sub_self,Nat.coprime_zero_right] at c
    exact ps.ne_one c
  have kp : 1 < k := lt_of_lt_of_le ps.one_lt (Nat.le_of_dvd Nat.card_pos sd)
  have small := Nat.div_lt_self npos kp
  have pos := Nat.div_pos (Nat.le_of_dvd npos kn) (by omega : 0 < k)
  have a : t^(n/k)-1 ∣ t^n-1 := by
    have h' := Nat.sub_dvd_pow_sub_pow (t^(n/k)) 1 k
    rw [← pow_mul,Nat.div_mul_cancel kn,one_pow] at h'
    exact h'
  have big := (modOne pt hz.1).mpr hz.2.2.1
  have mul : z ∣ (t^n-1)/(t^(n/k)-1) * (t^(n/k)-1) := by
    rw [Nat.div_mul_cancel a]; exact big
  exact dvd_trans ((hz.1.dvd_mul.mp mul).resolve_right
    (fun u => hz.2.2.2 _ pos small ((modOne pt hz.1).mp u))) dd

end Lewis
