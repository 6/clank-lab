import LewisFitting.Weights

/- Separate the three translates directly over
the prime field, avoiding scalar extension of the support intersection. -/
namespace Lewis
open scoped commutatorElement
variable {K F V : Type} [Group K] [Field F] [AddCommGroup V] [Module F V]
  {t y z : ℕ} {π : K →* (V ≃ₗ[F] V)} {h q g : K} {v : V} {a : F}

theorem threeTranslate (nz : a ≠ 0)
    (rec : ∀ v, π h (π h v) = (1+a) • π h v - a • v)
    {i : ℕ} (act : q*h = h*q^i) (v : V) :
    π q (π q v - π (q^i) v) = π (q^(i*i)) (π q v - π (q^i) v) := by
  have act2 : q^i*h = h*q^(i*i) := by
    rw [pow_mul]
    exact (show SemiconjBy h (q^i) q from act.symm).pow_right i |>.symm
  have eq (w : V) : π q (π h w) = π h (π (q^i) w) := by
    rw [← LinearEquiv.mul_apply,← map_mul,act,map_mul,LinearEquiv.mul_apply]
  have e (w : V) :
      (1+a) • π h (π (q^i) w - π (q^(i*i)) w) = a • (π q w - π (q^(i*i)) w) := by
    have u := congrArg (π q) (rec w)
    rw [eq, ← LinearEquiv.mul_apply (π (q^i)), ← map_mul,act2,map_mul,LinearEquiv.mul_apply,
      rec,map_sub,map_smul,map_smul,eq] at u
    rw [map_sub,smul_sub,smul_sub]
    exact sub_eq_sub_iff_sub_eq_sub.mp u.symm
  have u := congrArg (π q) (e v)
  rw [map_smul,eq,map_sub,← LinearEquiv.mul_apply (π (q^i)) (π (q^(i*i))),← map_mul,
    ((Commute.refl q).pow_pow i (i*i)).eq,map_mul,LinearEquiv.mul_apply,e,map_smul] at u
  have j := smul_right_injective V nz u.symm
  rw [map_sub,← LinearEquiv.mul_apply (π q) (π (q^(i*i))),← map_mul,
    ((Commute.refl q).pow_right (i*i)).eq,map_mul,LinearEquiv.mul_apply] at j
  rw [map_sub,map_sub]
  exact sub_eq_sub_iff_sub_eq_sub.mp j

theorem equalPower [Finite K] (p : z.Prime) (ord : orderOf q = z)
    {j : ℕ} (ne : q^j ≠ q) (e : π q v = π (q^j) v) : π q v = v := by
  let C : Subgroup K := {
    carrier := {g | π g v = v}
    one_mem' := by simp
    mul_mem' := by
      intro a b ha hb
      change π (a*b) v = v
      rw [map_mul, LinearEquiv.mul_apply, show π b v = v from hb]; exact ha
    inv_mem' := by
      intro a ha
      change π a⁻¹ v = v
      rw [map_inv]; exact ((π a).symm_apply_eq).mpr (show π a v = v from ha).symm }
  let u := q⁻¹ * q^j
  have mem : u ∈ C := by
    change π (q⁻¹ * q^j) v = v
    rw [map_mul,LinearEquiv.mul_apply,← e,← LinearEquiv.mul_apply,← map_mul,inv_mul_cancel,map_one]; rfl
  have sub : Subgroup.zpowers u ≤ Subgroup.zpowers q :=
    Subgroup.zpowers_le.mpr (Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers _))
      (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _))
  have card : Nat.card (Subgroup.zpowers q) = z := (Nat.card_zpowers _).trans ord
  have card' := ((Nat.dvd_prime p).mp ((Subgroup.card_dvd_of_le sub).trans (dvd_of_eq card))).resolve_left
    (by rw [Nat.card_zpowers]; exact fun h => ne (inv_mul_eq_one.mp (orderOf_eq_one_iff.mp h)).symm)
  have eq := Subgroup.eq_of_le_of_card_ge sub (le_of_eq (card.trans card'.symm))
  exact (Subgroup.zpowers_le.mpr mem) (show q ∈ Subgroup.zpowers u by rw [eq]; exact Subgroup.mem_zpowers q)

theorem noNarrow [Finite K] (p : z.Prime) (ord : orderOf q = z)
    (cz : (z:F) ≠ 0) (nz : a ≠ 0)
    (rec : ∀ v, π h (π h v) = (1+a) • π h v - a • v)
    {i : ℕ} (act : q*h = h*q^i) (nc : q*h ≠ h*q) (odd : Nat.Coprime 2 (orderOf h)) :
    π q = 1 := by
  have act2 : q^i*h = h*q^(i*i) := by
    rw [pow_mul]
    exact (show SemiconjBy h (q^i) q from act.symm).pow_right i |>.symm
  have diff : q^(i*i) ≠ q := by
    intro eq
    rw [eq] at act2
    have mem : h^2 ∈ Subgroup.centralizer ({q} : Set K) := by
      rw [Subgroup.mem_centralizer_iff]
      rintro _ rfl
      rw [pow_two,← mul_assoc,act,mul_assoc,act2,mul_assoc]
    exact nc ((Subgroup.mem_centralizer_iff.mp (powerIn odd mem)) q rfl)
  ext v
  let w := π q v - π (q^i) v
  have fix : π q w = w := equalPower p ord diff (threeTranslate nz rec act v)
  have fp (n : ℕ) : π (q^n) w = w := by
    simpa using eigenPow (π := π) (v := w) (u := (1:F)) (by simpa using fix) n
  have step (j : ℕ) : π (q^j) v - π ((q^i)^j) v = j • w := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, pow_succ',map_mul,map_mul,LinearEquiv.mul_apply,LinearEquiv.mul_apply,
        ← sub_add_sub_cancel _ (π (q^j) (π (q^i) v)),← map_sub,show π q v - π (q^i) v = w from rfl,
        fp,← LinearEquiv.mul_apply,← map_mul,((Commute.refl q).pow_pow j i).eq,map_mul,
        LinearEquiv.mul_apply,← map_sub,ih,map_nsmul,fp,add_smul,one_smul,add_comm]
  have u := step z
  rw [← ord,pow_orderOf_eq_one,← pow_mul,mul_comm,pow_mul,pow_orderOf_eq_one,one_pow,sub_self,ord] at u
  have wz : w = 0 := smul_right_injective V cz (by simp [Nat.cast_smul_eq_nsmul,u.symm])
  exact equalPower p ord (show q^i ≠ q from fun e => nc (by rwa [e] at act)) (sub_eq_zero.mp wz)

def YQ.visible (d : YQ K y z) (π : K →* (V ≃ₗ[F] V)) :=
  (z : F) ≠ 0 ∧ π d.q ≠ 1

theorem YQ.obstruction (d : YQ K y z) (py : y.Prime) (pz : z.Prime) (oy : y ≠ 2)
    (e : d.visible π) {T : Subgroup K} [T.Normal] [Finite K] (pt : y.Coprime (Nat.card T))
    (hg : g ∈ T) (nx : v ≠ 0) (n : narrow π d.h g v) : False := by
  have hh := d.member
  obtain ⟨m,hm⟩ := d.Y.isPGroup' ⟨d.h,hh⟩
  have ho : d.h ^ (y^m) = 1 := congrArg Subtype.val hm
  have odd := (((Nat.coprime_primes Nat.prime_two py).mpr oy.symm).pow_right m).of_dvd_right
    (orderOf_dvd_of_pow_eq_one ho)
  obtain ⟨⟨a,na,ha⟩,⟨b,hb,fb⟩,small⟩ := n
  have hcomm : ⁅g,d.h⁆ ∈ T := Subgroup.commutator_le_left T ⊤
    (Subgroup.commutator_mem_commutator hg (Subgroup.mem_top _))
  have hk : ⁅g,d.h⁆ ^ Nat.card T = 1 := congrArg Subtype.val (show (⟨_,hcomm⟩ : T)^Nat.card T = 1 from pow_card_eq_one')
  have nv : π g v ≠ 0 := by simpa using nx
  have one : a / b = 1 := by
    have hy : (a / b) ^ (y^m) = 1 := by rw [div_pow,eigenOrder ha nx ho,eigenOrder fb nv ho,div_one]
    have hc := eigenOrder (commRatio ha fb hb) nv hk
    exact orderOf_eq_one_iff.mp (((pt.pow_left m).of_dvd_left
      (orderOf_dvd_of_pow_eq_one hy)).eq_one_of_dvd (orderOf_dvd_of_pow_eq_one hc))
  have ab := (div_eq_one_iff_eq hb).mp one
  subst b
  have ord := d.orderZ
  rw [d.gen,Nat.card_zpowers] at ord
  apply e.2
  refine noNarrow pz ord e.1 na ?_ d.norm d.faithful odd
  intro w
  obtain ⟨c,d',eq⟩ := small w
  have f : π d.h (π d.h w - w) = a • (π d.h w - w) := by
    rw [eq,map_add,map_smul,map_smul,ha,fb,smul_add,smul_comm c,smul_comm d']
  rw [map_sub,smul_sub] at f
  rw [add_smul,one_smul,add_sub_assoc,← f,add_comm,sub_add_cancel]
theorem YQ.transport [Finite K] [Fact y.Prime] (d : YQ K y z) (e : d.visible π)
    (S : Sylow y K) : ∃ b : YQ K y z, b.Y = S ∧ b.visible π := by
  obtain ⟨g,hg⟩ := conjugateAll (P := d.Y) S
  let f := (MulAut.conj g).toMonoidHom
  have inj : Function.Injective f := (MulAut.conj g).injective
  let b : YQ K y z := {
    Y := S
    h := f d.h
    Q := d.Q.map f
    q := f d.q
    member := by
      change f d.h ∈ (S : Subgroup K)
      rw [hg]; exact Subgroup.mem_map.mpr ⟨_,d.member,rfl⟩
    orderZ := by rw [Subgroup.card_map_of_injective inj,d.orderZ]
    gen := by rw [d.gen,MonoidHom.map_zpowers]
    i := d.i
    norm := by rw [← map_mul,d.norm,map_mul,map_pow]
    faithful := by rw [← map_mul,← map_mul]; exact fun h => d.faithful (inj h) }
  refine ⟨b,rfl,e.1,fun eq => e.2 ?_⟩
  have conj : b.q * g = g * d.q := by
    change g * d.q * g⁻¹ * g = _
    simp [mul_assoc]
  have u := congrArg π conj
  rw [map_mul,map_mul,eq,one_mul] at u
  exact (mul_left_cancel (u.symm.trans (mul_one _).symm))

end Lewis
