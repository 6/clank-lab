import LewisFitting.Divisor

/- Coordinates in the split group, the full
inertia subgroup and the extension on it. -/
namespace Lewis.Central
open Subgroup Representation
noncomputable section
variable {X : Type} [Group X] {P D : Subgroup X} [P.Normal]
  (h : IsComplement' P D) (C : Subgroup D)

def left (g : X) : P := (h.equiv g).1
def right (g : X) : D := (h.equiv g).2

omit [P.Normal] in
theorem product (g : X) : (left h g).val * (right h g).val = g :=
  h.equiv_fst_mul_equiv_snd g

omit [P.Normal] in
theorem unique {g : X} (a : P) (b : D) (e : a.val * b.val = g) :
    left h g = a ∧ right h g = b := by
  have eq : h.equiv g = (a,b) := h.equiv.eq_symm_apply.mp e.symm
  exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩

theorem mul (g k : X) :
    left h (g*k) = left h g * MulAut.conjNormal (right h g).val (left h k) ∧
    right h (g*k) = right h g * right h k := by
  apply unique
  change ((left h g).val * ((right h g).val * (left h k).val * (right h g).val⁻¹)) *
    ((right h g).val * (right h k).val) = _
  simp only [mul_assoc,inv_mul_cancel_left,product]
  rw [← mul_assoc, product]

def f : X →* D where
  toFun := right h
  map_one' := (unique h 1 1 (one_mul _)).2
  map_mul' g k := (mul h g k).2

theorem sur : Function.Surjective (f h) :=
  fun b => ⟨b.val,(unique h 1 b (one_mul _)).2⟩

abbrev T := C.comap (f h)
theorem le : P ≤ T h C := fun a ha => by
  change right h a ∈ C
  rw [(unique h ⟨a,ha⟩ 1 (mul_one _)).2]
  exact C.one_mem

abbrev i := inclusion (le h C)

def q : T h C →* C :=
  ((f h).comp (T h C).subtype).codRestrict C fun t => t.property

theorem onto : Function.Surjective (q h C) := by
  intro c
  obtain ⟨g,e⟩ := sur h c.val
  exact ⟨⟨g,show f h g ∈ C from e.symm ▸ c.property⟩,Subtype.ext e⟩

theorem van (a : P) : q h C (i h C a) = 1 :=
  Subtype.ext (unique h a 1 (mul_one _)).2

variable (s : Simple P) (U : Representation ℂ C s.V)
  (intw : ∀ g a, U g * s.ρ a = s.ρ (alpha C g a) * U g)

include intw in
def tau : Representation ℂ (T h C) s.V where
  toFun t := s.ρ (left h t.val) * U (q h C t)
  map_one' := by
    rw [Subgroup.coe_one,(unique h (g := 1) 1 1 (one_mul _)).1,map_one,map_one,map_one,one_mul]
  map_mul' t u := by
    have a : left h (t*u).val = left h t.val * alpha C (q h C t) (left h u.val) :=
      (mul h t.val u.val).1
    rw [a,map_mul,map_mul,map_mul,mul_assoc,mul_assoc,← mul_assoc (U _),intw,mul_assoc]

theorem restrict (a : P) : tau h C s U intw (i h C a) = s.ρ a := by
  change s.ρ (left h a.val) * U (q h C (i h C a)) = _
  rw [van,map_one,mul_one,(unique h a 1 (mul_one _)).1]

theorem full {p : ℕ} (x : A P p) (g : X)
    (inv : ∀ a, x.toMul.val (MulAut.conjNormal g a) = x.toMul.val a) :
    g ∈ T h (St D x) := by
  apply (stable x (right h g)).mpr
  intro a
  rw [← stableP x (left h g) (MulAut.conjNormal (right h g).val a)]
  change x.toMul.val ((MulAut.conjNormal (H := N P) (left h g).val *
    MulAut.conjNormal (H := N P) (right h g).val) a) = _
  rw [← map_mul,product,inv]

end
end Lewis.Central
