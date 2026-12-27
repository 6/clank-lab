import LewisFitting.Orbit

/- The splitting field action is on the left. -/
namespace Lewis
open scoped commutatorElement
variable {K F V : Type} [Group K] [Field F] [AddCommGroup V] [Module F V]
  {t y z : ℕ} {π : K →* (V ≃ₗ[F] V)} {h q g : K} {v : V} {u : F}

theorem eigenPow (e : π q v = u • v) (n : ℕ) : π (q^n) v = u^n • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,map_mul,LinearEquiv.mul_apply,e,map_smul,ih,pow_succ',mul_smul]

theorem eigenOrder (e : π q v = u • v) (nv : v ≠ 0) {n : ℕ} (ord : q^n = 1) : u^n = 1 := by
  apply smul_left_injective F nv
  change u^n • v = (1 : F) • v
  rw [← eigenPow e,ord,map_one,one_smul]
  rfl

theorem separates (e : π q v = u • v) (nv : v ≠ 0) (ne : u ≠ 1)
    (p : z.Prime) (ord : q ^ z = 1) {i j : ℕ} (diff : q^i ≠ q^j) : u^i ≠ u^j := by
  have nz : u ≠ 0 := by
    intro hz
    exact nv ((π q).injective (by rw [e,hz,zero_smul,map_zero]))
  let a := Units.mk0 u nz
  let : Fact z.Prime := ⟨p⟩
  have oa : orderOf a = z := orderOf_eq_prime (Units.ext (eigenOrder e nv ord))
    (fun eq => ne (congrArg Units.val eq))
  intro eq
  apply diff
  have m := pow_eq_pow_iff_modEq.mp (show a^i = a^j from Units.ext eq)
  rw [oa] at m
  have oq : orderOf q = z := orderOf_eq_prime ord (by intro h; exact diff (by simp [h]))
  exact pow_eq_pow_iff_modEq.mpr (oq.symm ▸ m)

theorem three (e : π q v = u • v) (nv : v ≠ 0) (ne : u ≠ 1)
    (p : z.Prime) (ord : q ^ z = 1) {i : ℕ} (act : q*h = h*q^i)
    (nc : q*h ≠ h*q) (odd : Nat.Coprime 2 (orderOf h)) :
    ∃ u₁ u₂ : F, π q (π h v) = u₁ • π h v ∧ π q (π h (π h v)) = u₂ • π h (π h v) ∧
      u₂ ≠ u ∧ u₂ ≠ u₁ := by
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
  have diff' : q^(i*i) ≠ q^i := by
    intro eq
    rw [eq,← act] at act2
    rw [mul_right_cancel act2] at act
    exact nc act
  refine ⟨u^i,u^(i*i),?_,?_,?_,separates e nv ne p ord diff'⟩
  · rw [← LinearEquiv.mul_apply,← map_mul,act,map_mul,LinearEquiv.mul_apply,eigenPow e,map_smul]
  · rw [← LinearEquiv.mul_apply,← map_mul,act,map_mul,LinearEquiv.mul_apply,
        ← LinearEquiv.mul_apply (π (q^i)),← map_mul,act2,map_mul,LinearEquiv.mul_apply,
        eigenPow e,map_smul,map_smul]
  · simpa using separates e nv ne p ord (show q^(i*i) ≠ q^1 by simpa using diff)

theorem commRatio {x : V} {a b : F} (e : π h x = a • x)
    (f : π h (π g x) = b • π g x) (nz : b ≠ 0) :
    π ⁅g,h⁆ (π g x) = (a/b) • π g x := by
  have k : ⁅g,h⁆ * h * g = g * h := by simp [commutatorElement_def,mul_assoc]
  have u := congrArg (fun r => π r x) k
  simp only [map_mul,LinearEquiv.mul_apply,f,e,map_smul] at u
  rw [div_eq_inv_mul,mul_smul,← u,inv_smul_smul₀ nz]

structure YQ (K : Type) [Group K] (y z : ℕ) where
  Y : Sylow y K
  h : K
  Q : Subgroup K
  q : K
  member : h ∈ Y
  orderZ : Nat.card Q = z
  gen : Q = Subgroup.zpowers q
  i : ℕ
  norm : q*h = h*q^i
  faithful : q*h ≠ h*q

def YQ.sees (d : YQ K y z) (π : K →* (V ≃ₗ[F] V)) :=
  ∃ v : V, ∃ u : F, v ≠ 0 ∧ u ≠ 1 ∧ π d.q v = u • v

def narrow (π : K →* (V ≃ₗ[F] V)) (h g : K) (x : V) :=
  projective x (π h x) F ∧ projective (π g x) (π h (π g x)) F ∧
    ∀ w, ∃ c d : F, π h w - w = c • x + d • π g x

theorem YQ.ratio (d : YQ K y z) (py : y.Prime) (pz : z.Prime) (oy : y ≠ 2)
    (ty : t ≠ y) (e : d.sees π) {T : Subgroup K} [T.Normal] [Finite K] (pt : y.Coprime (Nat.card T))
    (hg : g ∈ T) (nx : v ≠ 0) (n : narrow π d.h g v) : Lewis.ratio t y := by
  have hh := d.member
  obtain ⟨m,hm⟩ := d.Y.isPGroup' ⟨d.h,hh⟩
  have ho : d.h ^ (y^m) = 1 := congrArg Subtype.val hm
  have odd := (((Nat.coprime_primes Nat.prime_two py).mpr oy.symm).pow_right m).of_dvd_right
    (orderOf_dvd_of_pow_eq_one ho)
  obtain ⟨x,u,nz,ne,eq⟩ := e
  have ord := d.orderZ
  rw [d.gen,Nat.card_zpowers] at ord
  obtain ⟨u₁,u₂,f₁,f₂,d₀,d₁⟩ := three eq nz ne pz
    (show d.q^z = 1 from (congrArg (fun n => d.q^n) ord.symm).trans (pow_orderOf_eq_one _)) d.norm d.faithful odd
  obtain ⟨⟨a,_,ha⟩,⟨b,hb,fb⟩,small⟩ := n
  have hcomm : ⁅g,d.h⁆ ∈ T := Subgroup.commutator_le_left T ⊤
    (Subgroup.commutator_mem_commutator hg (Subgroup.mem_top _))
  have hk : ⁅g,d.h⁆ ^ Nat.card T = 1 := congrArg Subtype.val (show (⟨_,hcomm⟩ : T)^Nat.card T = 1 from pow_card_eq_one')
  have nv : π g v ≠ 0 := by simpa using nx
  have nh : π d.h (π d.h x) ≠ 0 := by simpa using nz
  have one : a / b = 1 := by
    have hy : (a / b) ^ (y^m) = 1 := by rw [div_pow,eigenOrder ha nx ho,eigenOrder fb nv ho,div_one]
    have hc := eigenOrder (commRatio ha fb hb) nv hk
    exact orderOf_eq_one_iff.mp (((pt.pow_left m).of_dvd_left
      (orderOf_dvd_of_pow_eq_one hy)).eq_one_of_dvd (orderOf_dvd_of_pow_eq_one hc))
  let bad : BadPair t y F V := {
    H := (π d.h).toLinearMap
    Q := (π d.q).toLinearMap
    μ := v
    ν := π g v
    a := a
    b := b
    hb := hb
    prime := py
    diff := ty
    yOrders := ⟨m,eigenOrder ha nx ho,eigenOrder fb nv ho⟩
    tOrder := ⟨0,by rw [one,one_pow]⟩
    hμ := ha
    hν := fb
    moved := small
    v := x
    u₀ := u
    u₁ := u₁
    u₂ := u₂
    q₀ := eq
    q₁ := f₁
    q₂ := f₂
    nz := nh
    d₀ := d₀
    d₁ := d₁ }
  exact ⟨F,V,_,_,_,⟨bad⟩⟩

theorem YQ.conjugate [Finite K] [Fact y.Prime] (d : YQ K y z) (e : d.sees π)
    (S : Sylow y K) : ∃ b : YQ K y z, b.Y = S ∧ b.sees π := by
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
  obtain ⟨v,u,hv,hu,he⟩ := e
  refine ⟨b,rfl,π g v,u,by simpa using hv,hu,?_⟩
  have conj : b.q * g = g * d.q := by
    change g * d.q * g⁻¹ * g = _
    simp [mul_assoc]
  rw [← LinearEquiv.mul_apply,← map_mul,conj,map_mul,LinearEquiv.mul_apply,he,map_smul]

theorem projTrans {x y w : V} (a : projective x y F) (b : projective y w F) :
    projective x w F := by
  obtain ⟨u,hu,rfl⟩ := a
  obtain ⟨v,hv,rfl⟩ := b
  exact ⟨v*u,mul_ne_zero hv hu,(mul_smul _ _ _).symm⟩

theorem projMap {x y : V} (a : projective x y F) (k : K) :
    projective (π k x) (π k y) F := by
  obtain ⟨u,hu,rfl⟩ := a
  exact ⟨u,hu,map_smul _ _ _⟩

def permutes (π : K →* (V ≃ₗ[F] V)) (k : K) (x w : V) :=
  (projective x (π k x) F ∧ projective w (π k w) F) ∨
  (projective x (π k w) F ∧ projective w (π k x) F)

theorem oddFix {k : K} {x w : V} (p : permutes π k x w) (odd : Nat.Coprime 2 (orderOf k)) :
    projective x (π k x) F ∧ projective w (π k w) F := by
  rcases p with h | ⟨h,j⟩
  · exact h
  have sq (a b : V) (ha : projective a (π k b) F) (hb : projective b (π k a) F) :
      k ^ 2 ∈ lineStab π a := by
    change projective a (π (k^2) a) F
    rw [pow_two,map_mul,LinearEquiv.mul_apply]
    exact projTrans ha (projMap (π := π) hb k)
  exact ⟨powerIn odd (sq x w h j),powerIn odd (sq w x j h)⟩

theorem oddPrimary {S : Subgroup K} {p : ℕ} (pr : p.Prime) (od : p ≠ 2)
    (pt : IsPGroup p S) {k : K} (hk : k ∈ S) : Nat.Coprime 2 (orderOf k) := by
  obtain ⟨i,hi⟩ := pt ⟨k,hk⟩
  exact (((Nat.coprime_primes Nat.prime_two pr).mpr od.symm).pow_right i).of_dvd_right
    (orderOf_dvd_of_pow_eq_one (show k^(p^i) = 1 from congrArg Subtype.val hi))

variable {E : Type} [AddCommGroup E] [Module F E]

theorem spanTwo (a b w : E →ₗ[F] F) (van : ∀ x, a x = 0 → b x = 0 → w x = 0) :
    ∃ c d : F, w = c • a + d • b := by
  let f := a.prod b
  have le : f.ker ≤ w.ker := by
    unfold f; rw [LinearMap.ker_prod]
    exact fun x hx => van x hx.1 hx.2
  let l := (f.ker.liftQ w le).comp f.quotKerEquivRange.symm.toLinearMap
  obtain ⟨j,hj⟩ := l.exists_extend
  refine ⟨j (1,0),j (0,1),?_⟩
  ext x
  have e := LinearMap.congr_fun hj (f.quotKerEquivRange (Submodule.Quotient.mk x))
  simp only [LinearMap.comp_apply,Submodule.subtype_apply,LinearMap.quotKerEquivRange_apply_mk,
    l,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,Submodule.liftQ_apply] at e
  have u : f x = (a x) • ((1,0) : F × F) + (b x) • ((0,1) : F × F) := by
    ext <;> simp [f]
  rw [← e,u,map_add,map_smul,map_smul]
  simp [mul_comm]

end Lewis
