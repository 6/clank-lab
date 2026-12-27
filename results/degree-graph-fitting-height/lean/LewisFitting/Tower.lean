import LewisFitting.Fitting
import Mathlib.GroupTheory.RegularWreathProduct
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ZMod

/- Solvable {p,q}-groups of arbitrarily large Fitting height. -/
namespace Lewis
open scoped commutatorElement
open RegularWreathProduct

/-- Fitting height at most n: n successive quotients by the Fitting subgroup are trivial. -/
def heightLE : ℕ → (G : Type) → [Group G] → Prop
  | 0, G, _ => Subsingleton G
  | n + 1, G, _ => heightLE n (up G)

theorem leFit {G : Type} [Group G] {N : Subgroup G} (n : N.Normal) (h : Group.IsNilpotent N) :
    N ≤ fit G :=
  le_sSup (s := {N : Subgroup G | N.Normal ∧ Group.IsNilpotent N}) ⟨n,h⟩

theorem fitMap {G H : Type} [Group G] [Group H] (f : G →* H) (sur : Function.Surjective f) :
    fit G ≤ (fit H).comap f := by
  apply sSup_le
  rintro N ⟨n,h⟩
  rw [← Subgroup.map_le_iff_le_comap]
  exact leFit (n.map f sur) (Group.nilpotent_of_surjective (f.subgroupMap N)
    (f.subgroupMap_surjective N))

theorem heightLE_of_surjective : ∀ (n : ℕ) {G H : Type} [Group G] [Group H] (f : G →* H),
    Function.Surjective f → heightLE n G → heightLE n H
  | 0, _, _, _, _, _, sur, h => by
    have : Subsingleton _ := h
    exact sur.subsingleton
  | n + 1, G, H, _, _, f, sur, h =>
    heightLE_of_surjective n (QuotientGroup.map (fit G) (fit H) f (fitMap f sur)) (by
      intro y
      obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (fit H) y
      obtain ⟨x,rfl⟩ := sur y
      exact ⟨QuotientGroup.mk' (fit G) x,rfl⟩) h

theorem heightLE_four (G : Type) [Group G] [Finite G] :
    heightLE 4 G ↔ heightAtMostFour G := by
  change Subsingleton (up (third G)) ↔ Group.IsNilpotent (third G)
  constructor
  · intro h
    have e : fit (third G) = ⊤ := QuotientGroup.subgroup_eq_top_of_subsingleton _ h
    have := fitNil (third G)
    rw [e] at this
    exact Group.isNilpotent_top.mp this
  intro h
  have e : fit (third G) = ⊤ := top_le_iff.mp
    (leFit inferInstance (Group.isNilpotent_top.mpr h))
  constructor
  intro a b
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (fit (third G)) a
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (fit (third G)) b
  exact QuotientGroup.eq.mpr (by rw [e]; trivial)

section wreath
variable (p : ℕ) (T : Type) [Group T]

abbrev Wr := (Multiplicative (ZMod p)) ≀ᵣ T
abbrev Fn := T → ZMod p

def base : Multiplicative (Fn p T) →* Wr p T where
  toFun f := ⟨fun x => Multiplicative.ofAdd (f.toAdd x),1⟩
  map_one' := rfl
  map_mul' f g := by
    apply RegularWreathProduct.ext
    · funext x; simp
    · simp

variable {p T}
def shift (t : T) : Module.End (ZMod p) (Fn p T) :=
  LinearMap.funLeft (ZMod p) (ZMod p) (t⁻¹ * ·)

theorem shiftPow (t : T) (n : ℕ) : (shift (p := p) t)^n = shift (t^n) := by
  induction n with
  | zero => apply LinearMap.ext; intro f; funext x; simp [shift,LinearMap.funLeft]
  | succ n ih =>
    rw [pow_succ,ih]
    apply LinearMap.ext; intro f; funext x
    simp [shift,LinearMap.funLeft,pow_succ,mul_assoc]

/-- Translation by t minus the identity on functions T → ZMod p. -/
def shiftSub (t : T) : Module.End (ZMod p) (Fn p T) := shift t - 1

theorem commBase (x : Wr p T) (f : Fn p T) :
    ⁅x,base p T (.ofAdd f)⁆ = base p T (.ofAdd (shiftSub x.right f)) := by
  rw [commutatorElement_def]
  apply RegularWreathProduct.ext
  · funext y
    apply Multiplicative.toAdd.injective
    simp [base,shiftSub,shift,LinearMap.funLeft,sub_eq_add_neg]
  · simp [base]

theorem inKer {x : Wr p T} (h : x.right = 1) :
    ∃ f : Fn p T, x = base p T (.ofAdd f) :=
  ⟨fun y => (x.left y).toAdd,RegularWreathProduct.ext rfl h⟩

theorem kerPGroup : IsPGroup p (rightHom : Wr p T →* T).ker := by
  rintro ⟨x,hx⟩
  obtain ⟨f,rfl⟩ := inKer (x := x) hx
  refine ⟨1,Subtype.ext ?_⟩
  change (base p T (.ofAdd f))^(p^1) = 1
  rw [← map_pow,pow_one,← ofAdd_nsmul]
  have : p • f = 0 := by funext y; simp
  rw [this]; rfl

theorem fitWreath [Fact p.Prime] {q : ℕ} (pq : p.Coprime q)
    (h : IsPGroup q (fit T)) : fit (Wr p T) ≤ (rightHom : Wr p T →* T).ker := by
  apply sSup_le
  rintro N ⟨nn,nil⟩ x hx
  have sur : Function.Surjective (rightHom : Wr p T →* T) := fun t => ⟨inl t,rfl⟩
  obtain ⟨m,hm⟩ := h ⟨x.right,fitMap _ sur (leFit nn nil hx)⟩
  have hm : x.right^(q^m) = 1 := congrArg Subtype.val hm
  obtain ⟨n,hn⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries N).mp nil
  let D : Module.End (ZMod p) (Fn p T) := shiftSub x.right
  have all (k : ℕ) (f : Fn p T) :
      base p T (.ofAdd ((D^(k+1)) f)) ∈ N.lowerCentralSeries k := by
    induction k with
    | zero =>
      rw [zero_add,pow_one,← commBase]
      change _ ∈ N
      rw [commutatorElement_def,mul_assoc,mul_assoc]
      exact N.mul_mem hx (by
        rw [← mul_assoc]; exact nn.conj_mem _ (N.inv_mem hx) _)
    | succ k ih =>
      rw [pow_succ',Module.End.mul_apply,← commBase,← commutatorElement_inv]
      exact Subgroup.inv_mem _ (Subgroup.commutator_mem_commutator ih hx)
  have zero : D^(n+1) = 0 := by
    apply LinearMap.ext; intro f; funext y
    have e := all n f
    rw [hn,Subgroup.mem_bot] at e
    exact congrArg (fun w : Wr p T => (w.left y).toAdd) e
  have : CharP (Module.End (ZMod p) (Fn p T)) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (Module.End (ZMod p) (Fn p T))).injective p
  have big : D^(p^(n+1)) = 0 :=
    pow_eq_zero_of_le (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le zero
  rw [show D = shift x.right - 1 from rfl,sub_pow_char_pow_of_commute _ _ (Commute.one_right _),one_pow,sub_eq_zero,shiftPow] at big
  have one : x.right^(p^(n+1)) = 1 := by
    classical
    have e := congrFun (congrArg (fun a : Module.End (ZMod p) (Fn p T) =>
      a (Pi.single 1 1)) big) (x.right^(p^(n+1)))
    simp only [shift,LinearMap.funLeft_apply,inv_mul_cancel,Pi.single_eq_same,
      Module.End.one_apply] at e
    by_contra ne
    rw [Pi.single_eq_of_ne ne] at e
    exact one_ne_zero e
  change x.right = 1
  exact orderOf_eq_one_iff.mp (((pq.pow (n+1) m).of_dvd_left
    (orderOf_dvd_of_pow_eq_one one)).eq_one_of_dvd (orderOf_dvd_of_pow_eq_one hm))

end wreath

theorem tower (n : ℕ) : ∀ {p q : ℕ}, p.Prime → q.Prime → p ≠ q →
    ∃ (T : Type) (_ : Group T) (_ : Finite T) (_ : Group.IsSolvable T),
      (∀ r, r.Prime → r ∣ Nat.card T → r = p ∨ r = q) ∧ ¬ heightLE n T ∧
      IsPGroup q (fit T) := by
  induction n with
  | zero =>
    intro p q pp pq ne
    have : Fact q.Prime := ⟨pq⟩
    have hq : IsPGroup q (Multiplicative (ZMod q)) := IsPGroup.of_card (n := 1) (by simp)
    refine ⟨Multiplicative (ZMod q),inferInstance,inferInstance,inferInstance,?_,?_,
      hq.to_subgroup _⟩
    · intro r pr hr
      exact .inr ((Nat.prime_dvd_prime_iff_eq pr pq).mp (by simpa using hr))
    · exact fun h => not_subsingleton _ (h : Subsingleton (Multiplicative (ZMod q)))
  | succ n ih =>
    intro p q pp pq ne
    obtain ⟨T,_,_,_,pr,ht,fp⟩ := ih pq pp ne.symm
    have : Fact q.Prime := ⟨pq⟩
    have le := fitWreath (p := q) ((Nat.coprime_primes pq pp).mpr ne.symm) fp
    refine ⟨Wr q T,inferInstance,inferInstance,?_,?_,?_,(kerPGroup (p := q) (T := T)).to_le le⟩
    · exact Group.isSolvable_of_ker_le_range (base q T) rightHom (by
        intro x hx
        obtain ⟨f,rfl⟩ := inKer (x := x) hx
        exact ⟨_,rfl⟩)
    · intro r hr d
      rw [RegularWreathProduct.card] at d
      rcases hr.dvd_mul.mp d with d|d
      · exact .inr ((Nat.prime_dvd_prime_iff_eq hr pq).mp (by simpa using hr.dvd_of_dvd_pow d))
      · exact (pr r hr d).symm
    · intro h
      apply ht
      exact heightLE_of_surjective n (QuotientGroup.lift (fit (Wr q T)) rightHom le)
        (fun t => ⟨QuotientGroup.mk' _ (inl t),rfl⟩) h

end Lewis
