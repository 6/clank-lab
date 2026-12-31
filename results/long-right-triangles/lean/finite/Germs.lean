import Axes
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp

/-!
Eventually in E is equivalent to admitting an everywhere E-valued
representative, since one can replace the initial segment by 0 or 1. -/
noncomputable section
open Filter Complex Topology Graham.Axes
namespace Graham.Germs
abbrev R := Germ (atTop : Filter ℕ) ℂ
abbrev rep (f : ℕ → ℂ) : R := Germ.ofFun f
abbrev C (z : ℂ) : R := Germ.const z

def G (E : Subfield ℂ) : AddSubgroup R where
  carrier := {g | ∃ f, (∀ᶠ n in atTop, f n ∈ E) ∧ Tendsto f atTop (𝓝 0) ∧ rep f = g}
  zero_mem' := ⟨fun _ => 0,Eventually.of_forall fun _ => E.zero_mem,tendsto_const_nhds,rfl⟩
  add_mem' := by
    rintro _ _ ⟨f,h,l,rfl⟩ ⟨g,k,m,rfl⟩
    exact ⟨fun n => f n + g n,(h.and k).mono fun _ e => E.add_mem e.1 e.2, by simpa using l.add m,rfl⟩
  neg_mem' := by
    rintro _ ⟨f,h,l,rfl⟩
    exact ⟨fun n => -f n,h.mono fun _ e => E.neg_mem e,by simpa using l.neg,rfl⟩

def U (E : Subfield ℂ) : Subgroup Rˣ where
  carrier := {g | ∃ f, (∀ᶠ n in atTop, UnitIn E (f n)) ∧ Tendsto f atTop (𝓝 1) ∧ rep f = g.val}
  one_mem' := ⟨fun _ => 1,Eventually.of_forall fun _ => .one,tendsto_const_nhds,rfl⟩
  mul_mem' := by
    rintro a b ⟨f,h,l,hf⟩ ⟨g,k,m,hg⟩
    exact ⟨fun n => f n * g n,(h.and k).mono fun _ e => e.1.mul e.2, by simpa using l.mul m, by
      change rep f * rep g = a.val * b.val
      rw [hf,hg]⟩
  inv_mem' := by
    rintro a ⟨f,h,l,hf⟩
    refine ⟨fun n => (f n)⁻¹,h.mono fun n e =>
      ⟨E.inv_mem e.1,by rw [norm_inv,e.2,inv_one]⟩,by simpa using l.inv₀ one_ne_zero,?_⟩
    apply a.mul_right_inj.mp
    rw [Units.mul_inv,← hf]
    exact Germ.coe_eq.mpr (h.mono fun n e => mul_inv_cancel₀ e.ne)

variable {E : Subfield ℂ}
def val (t : U E) : R := t.val.val
def p (t : U E) : G E := by
  refine ⟨val t - 1,?_⟩
  obtain ⟨f,h,l,e⟩ := t.property
  exact ⟨fun n => f n - 1,h.mono fun n a => E.sub_mem a.1 E.one_mem,
    by simpa using l.sub (tendsto_const_nhds (x := (1:ℂ))),
    congrArg (· - 1) e⟩

lemma liftUnit (f : ℕ → ℂ) (h : ∀ᶠ n in atTop, UnitIn E (f n)) (l : Tendsto f atTop (𝓝 1)) :
    ∃ t : U E, val t = rep f := by
  have e : rep f * rep (fun n => (f n)⁻¹) = 1 :=
    Germ.coe_eq.mpr (h.mono fun n a => mul_inv_cancel₀ a.ne)
  exact ⟨⟨Units.mkOfMulEqOne _ _ e, f,h,l,rfl⟩,rfl⟩

def scale {z : ℂ} (hz : z ∈ E) (x : G E) : G E := by
  refine ⟨C z * x.val,?_⟩
  obtain ⟨f,h,l,e⟩ := x.property
  exact ⟨fun n => z * f n,h.mono fun n a => E.mul_mem hz a,by simpa using l.const_mul z,
    congrArg (C z * ·) e⟩

lemma undo {z : ℂ} (hz : z ∈ E) (ne : z ≠ 0) (x : G E) :
    scale hz (scale (E.inv_mem hz) x) = x := by
  apply Subtype.ext
  change C z * (C z⁻¹ * x.val) = x.val
  rw [← mul_assoc,show C z * C z⁻¹ = 1 from congrArg C (mul_inv_cancel₀ ne),one_mul]

def Z {z : ℂ} (hz : z ∈ E) (ne : z ≠ 0) : G E ≃+ G E where
  toFun := scale hz
  invFun := scale (E.inv_mem hz)
  right_inv := undo hz ne
  left_inv := by
    intro x
    apply Subtype.ext
    change C z⁻¹ * (C z * x.val) = x.val
    rw [← mul_assoc,show C z⁻¹ * C z = 1 from congrArg C (inv_mul_cancel₀ ne),one_mul]
  map_add' _ _ := Subtype.ext (mul_add _ _ _)

lemma diagonal {z : ℂ} (hz : z ∈ E) (ne : z ≠ 0) (diff : z ≠ 1) :
    Function.Surjective (fun x => Z hz ne x - x) := by
  intro x
  let y := scale (E.inv_mem (E.sub_mem hz E.one_mem)) x
  refine ⟨y, ?_⟩
  have e := congrArg Subtype.val (undo (E.sub_mem hz E.one_mem) (sub_ne_zero.mpr diff) x)
  change (C z - 1) * y.val = x.val at e
  rw [sub_mul,one_mul] at e
  exact Subtype.ext e

lemma third (x : G E) : ∃ y : G E, (3:ℕ) • y = x := by
  have h : (3:ℂ) ∈ E := by exact_mod_cast natCast_mem E 3
  refine ⟨scale (E.inv_mem h) x,?_⟩
  refine Eq.trans ?_ (undo h (by norm_num) x)
  generalize scale (E.inv_mem h) x = y
  apply Subtype.ext
  change (3:ℕ) • y.val = C 3 * y.val
  rw [show C 3 = 3 from rfl]
  simp [nsmul_eq_mul]

lemma infinite_order (E : Subfield ℂ) : ∃ d : G E, ∀ m : ℕ, (2^m:ℕ) • d ≠ 0 := by
  let f (n : ℕ) : ℂ := 1 / ((n:ℂ) + 1)
  have l : Tendsto f atTop (𝓝 0) := by
    simpa [f, Function.comp_def] using
      (Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let d : G E := ⟨rep f,f,Eventually.of_forall fun n =>
    E.div_mem E.one_mem (E.add_mem (natCast_mem E _) E.one_mem),l,rfl⟩
  refine ⟨d,fun m h => ?_⟩
  have e : rep (fun n => (2^m:ℕ) • f n) = rep (fun _ => 0) := congrArg Subtype.val h
  obtain ⟨n,hn⟩ := (Germ.coe_eq.mp e).exists
  have nz : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  simp [nsmul_eq_mul,f,nz] at hn

#print axioms infinite_order
end Graham.Germs
