import Clean.Divisible

namespace Clean
open Module LinearMap
noncomputable section
variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V]

def primary (T : End K V) : Submodule K V where
  carrier := {x | ∃ n : ℕ, (T^n) x = 0}
  zero_mem' := ⟨0,map_zero _⟩
  add_mem' := by
    rintro x y ⟨m,hm⟩ ⟨n,hn⟩
    refine ⟨m+n, ?_⟩
    rw [map_add,show (T^(m+n)) x = 0 by rw [add_comm,pow_add,End.mul_apply,hm,map_zero],
        pow_add,End.mul_apply,hn,map_zero,add_zero]
  smul_mem' := by
    rintro a x ⟨n,hn⟩
    exact ⟨n, by rw [map_smul,hn,smul_zero]⟩

variable (T : End K V)

lemma primary_pre (x) (h : T x ∈ primary T) : x ∈ primary T := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n+1, by rw [pow_succ,End.mul_apply,hn]⟩

def onPrimary : End K (primary T) :=
  T.restrict (by
    rintro x ⟨n,hn⟩
    exact ⟨n, by rw [← End.mul_apply,← pow_succ,pow_succ',End.mul_apply,hn,map_zero]⟩)

lemma nilPrimary : LocalNil (onPrimary T) := by
  intro x
  obtain ⟨n,hn⟩ := x.property
  have e (m : ℕ) : ((onPrimary T ^ m) x).val = (T^m) x.val := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ',pow_succ' T,End.mul_apply,End.mul_apply,← ih]; rfl
  exact ⟨n,Subtype.ext ((e n).trans hn)⟩

lemma nilMinusOne (h : LocalNil T) : Function.Bijective ⇑(T - 1) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have e : T x = x := sub_eq_zero.mp hx
    obtain ⟨n,hn⟩ := h x
    have f (m : ℕ) : (T^m) x = x := by
      induction m with
      | zero => rfl
      | succ m ih => rw [pow_succ',End.mul_apply,ih,e]
    exact (f n).symm.trans hn
  · intro x
    obtain ⟨n,hn⟩ := h x
    induction n generalizing x with
    | zero => exact ⟨0, (map_zero _).trans (show x = 0 from hn).symm⟩
    | succ n ih =>
      rw [pow_succ,End.mul_apply] at hn
      obtain ⟨y,hy⟩ := ih (T x) hn
      exact ⟨y-x, by rw [map_sub,hy,sub_apply,End.one_apply,sub_sub_cancel]⟩

/-- Lift bijectivity on a subspace through injectivity and surjectivity modulo it. -/
lemma bijSub (i : U →ₗ[K] V) (F : End K V) (G : End K U)
    (hi : Function.Injective i) (onU : ∀ x, F (i x) = i (G x))
    (hg : Function.Bijective G) (inj : ∀ x, F x = 0 → x ∈ i.range)
    (sur : ∀ x, ∃ y, x - F y ∈ i.range) : Function.Bijective F := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨u,rfl⟩ := inj x hx
    rw [onU] at hx
    have hu := hg.1 (show G u = G 0 from hi (by rw [hx,map_zero,map_zero]))
    rw [hu,map_zero]
  · intro x
    obtain ⟨y,u,hu⟩ := sur x
    obtain ⟨v,rfl⟩ := hg.2 u
    exact ⟨i v + y, by rw [map_add,onU,hu,sub_add_cancel]⟩

theorem surjSC (h : Function.Surjective T) : SC T := by
  let i := (primary T).subtype
  have hs : Function.Surjective (onPrimary T) := by
    intro x
    obtain ⟨y,hy⟩ := h x.val
    exact ⟨⟨y, primary_pre T y (hy.symm ▸ x.property)⟩, Subtype.ext hy⟩
  obtain ⟨b,hb,bt⟩ := retractLocal T (onPrimary T) i (primary T).subtype_injective
    (fun _ => rfl) hs (nilPrimary T)
  let e := i.comp b
  refine ⟨e, ?_, ?_, (End.isUnit_iff _).mpr ?_⟩
  · ext x; change i (b (i (b x))) = _; rw [hb]; rfl
  · ext x; change i (b (T x)) = _; rw [bt]; rfl
  · apply bijSub i _ (onPrimary T - 1) (primary T).subtype_injective _
      (nilMinusOne _ (nilPrimary T))
    · intro x hx
      rw [show i = (primary T).subtype from rfl,Submodule.range_subtype]
      apply primary_pre
      rw [show T x = i (b x) from sub_eq_zero.mp hx]
      exact (b x).property
    · intro x
      obtain ⟨y,rfl⟩ := h x
      exact ⟨y,b y, by rw [sub_apply,sub_sub_cancel]; rfl⟩
    · intro x
      change T (i x) - i (b (i x)) = i (onPrimary T x - x)
      rw [hb,map_sub]; rfl
end
end Clean
