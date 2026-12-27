import LewisFitting.Lines

/- Detect coprime movement on elements of
order r. The dual action factors through the entire Fitting quotient. -/
namespace Lewis
variable {H A : Type} [Group H] [CommGroup A] {r t : ℕ}

theorem torsionMoves (pr : r.Prime) (pt : t.Prime) (rt : r ≠ t)
    (hr : IsPGroup r A) (σ : MulAut A) (ord : ∃ i, σ^(t^i) = 1)
    {v : A} (mv : σ v ≠ v) : ∃ a : A, a^r = 1 ∧ σ a ≠ a := by
  by_contra! none
  obtain ⟨i,hi⟩ := ord
  obtain ⟨n,hn⟩ := hr v
  apply mv
  clear mv
  induction n generalizing v with
  | zero => simp at hn; rw [hn,map_one]
  | succ n ih =>
    rw [pow_succ',pow_mul] at hn
    have eq := ih hn
    let d := σ v * v⁻¹
    have od : d^r = 1 := by rw [show d = _ from rfl,mul_pow,← map_pow,eq,inv_pow,mul_inv_cancel]
    have step (m : ℕ) : (σ^m) v = d^m * v := by
      induction m with
      | zero => simp
      | succ j h =>
        rw [pow_succ',MulAut.mul_apply,h,map_mul,map_pow,none d od,pow_succ,mul_assoc]
        simp [d,mul_assoc]
    have u := step (t^i)
    rw [hi] at u
    have dt : d^(t^i) = 1 := mul_right_cancel (u.symm.trans (one_mul _).symm)
    exact mul_inv_eq_one.mp (orderOf_eq_one_iff.mp
      (((((Nat.coprime_primes pr pt).mpr rt).pow_right i).of_dvd_left
        (orderOf_dvd_of_pow_eq_one od)).eq_one_of_dvd (orderOf_dvd_of_pow_eq_one dt)))

theorem omegaSubgroup {R : Subgroup H} [n : R.Normal] (ab : abel R)
    (pr : r.Prime) (pt : t.Prime) (rt : r ≠ t) (hr : IsPGroup r R)
    {x v : H} (mem : v ∈ R) (mv : x*v ≠ v*x) (ord : ∃ i, x^(t^i) = 1) :
    ∃ S : Subgroup H, S.Normal ∧ S ≤ R ∧ (∀ a : S, a^r = 1) ∧
      ∃ a : S, x*a.val ≠ a.val*x := by
  let S : Subgroup H := {
    carrier := {a | a ∈ R ∧ a^r = 1}
    one_mem' := ⟨R.one_mem,one_pow _⟩
    mul_mem' := by
      intro a b ha hb
      refine ⟨R.mul_mem ha.1 hb.1,?_⟩
      rw [(show Commute a b from ab _ ha.1 _ hb.1).mul_pow,ha.2,hb.2,one_mul]
    inv_mem' := fun {a} ha => ⟨R.inv_mem ha.1,by rw [inv_pow,ha.2,inv_one]⟩
  }
  let : CommGroup R := { show Group R from inferInstance with
    mul_comm := fun a b => Subtype.ext (ab _ a.property _ b.property) }
  have move : MulAut.conjNormal x (⟨v,mem⟩ : R) ≠ ⟨v,mem⟩ := fun e =>
    mv (mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val e))
  obtain ⟨a,ha,ne⟩ := torsionMoves pr pt rt hr (MulAut.conjNormal x) (by
    obtain ⟨i,hi⟩ := ord
    exact ⟨i,by rw [← map_pow,hi,map_one]⟩) move
  refine ⟨S,⟨fun a h g => ⟨n.conj_mem _ h.1 g,?_⟩⟩,fun _ h => h.1,
    fun b => Subtype.ext b.property.2,⟨a.val,a.property,congrArg Subtype.val ha⟩,fun e =>
    ne (Subtype.ext (mul_inv_eq_iff_eq_mul.mpr e))⟩
  change (MulAut.conj g a)^r = 1
  rw [← map_pow,h.2,map_one]

variable {E : Type} [AddCommGroup E] [Fact r.Prime] [Module (ZMod r) E]

theorem makePlane (j : Multiplicative E →* H) (inj : Function.Injective j)
    (norm : ∀ h a, ∃ b, j b = h⁻¹ * j a * h)
    (central : ∀ h ∈ fit H, ∀ a, j a * h = h * j a) :
    Nonempty (Plane j r) := by
  choose b hb using norm
  let a : H → E →+ E := fun h => {
    toFun := fun x => (b h (.ofAdd x)).toAdd
    map_zero' := by
      apply_fun Multiplicative.ofAdd using Multiplicative.ofAdd.injective
      apply inj
      change j (b h 1) = j 1
      rw [hb,map_one,mul_one,inv_mul_cancel]
    map_add' := by
      intro x y
      apply_fun Multiplicative.ofAdd using Multiplicative.ofAdd.injective
      apply inj
      change j (b h (.ofAdd x * .ofAdd y)) = j (b h (.ofAdd x) * b h (.ofAdd y))
      simp [hb,mul_assoc]
  }
  have conj (h : H) (v : E) : j (.ofAdd (a h v)) = h⁻¹ * j (.ofAdd v) * h := hb _ _
  have unit (v : E) : a 1 v = v := by
    apply_fun Multiplicative.ofAdd using Multiplicative.ofAdd.injective
    apply inj
    simp [conj]
  have mul (g h : H) (v : E) : a (g*h) v = a h (a g v) := by
    apply_fun Multiplicative.ofAdd using Multiplicative.ofAdd.injective
    apply inj
    simp [conj,mul_assoc]
  let B := Functional (ZMod r) E
  let f (h : H) (x : B) := x.comp ((a h).toZModLinearMap r)
  let ρ : H →* (B ≃ₗ[ZMod r] B) := {
    toFun := fun h => {
      toFun := f h
      invFun := f h⁻¹
      left_inv := fun x => LinearMap.ext (fun v => congrArg x
        (show a h (a h⁻¹ v) = v by rw [← mul,inv_mul_cancel,unit]))
      right_inv := fun x => LinearMap.ext (fun v => congrArg x
        (show a h⁻¹ (a h v) = v by rw [← mul,mul_inv_cancel,unit]))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    map_one' := LinearEquiv.ext (fun x => LinearMap.ext (fun v => congrArg x (unit v)))
    map_mul' := fun g h => LinearEquiv.ext (fun x => LinearMap.ext (fun v => congrArg x (mul g h v)))
  }
  have le : fit H ≤ ρ.ker := by
    intro h hh
    apply LinearEquiv.ext
    intro x
    apply LinearMap.ext
    intro v
    change x (a h v) = x v
    apply congrArg x
    apply_fun Multiplicative.ofAdd using Multiplicative.ofAdd.injective
    apply inj
    rw [conj,mul_assoc,central h hh,inv_mul_cancel_left]
  exact ⟨⟨inj,QuotientGroup.lift (fit H) ρ le,fun h => a h,conj,fun _ _ _ => rfl⟩⟩

end Lewis
