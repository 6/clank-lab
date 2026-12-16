import Winding

/- Compare the quotient directly with all
   3 × 3 monomial actions of product one. -/
namespace Marin.Paths
open Rigidity
noncomputable section
set_option maxHeartbeats 2400000
variable (r : Root)

def step (i : Fin 4) (c : Labels.Code) : Labels.Code :=
  (!c.1,(gen i).1 - c.2.1,(swap (gen i) (Labels.apply c (0,0))).2,
    (swap (gen i) (Labels.apply c (1,0))).2)

lemma code (w) : ∃ c, axes w = Labels.apply c := by
  have add : ∀ i c x, swap (gen i) (Labels.apply c x) = Labels.apply (step i c) x := by
    decide +kernel
  induction w with
  | nil => exact ⟨(false,0,0,0),funext (by decide : ∀ x, axes [] x = _)⟩
  | cons i w ih =>
    obtain ⟨c,hc⟩ := ih
    exact ⟨step i c,funext fun x => by simp [axes,hc,add]⟩

def encode (c : Labels.Code) : DeckWord :=
  let (b,t,u,v) := c
  let D := fun j : Fin 3 => [1,j.succ]
  (if t = 0 then [] else if t = 1 then [1,0] else [0,1]) ++
    (if b then [0] else []) ++ D (-v) ++ [0] ++ D (u+v) ++ [0]

lemma encode_ok : ∀ c x, axes (encode c) x = Labels.apply c x := by decide +kernel

def Monomial (x y : X) : Prop :=
  ∃ c : Labels.Code, ∀ j : Fin 3,
    let p := Labels.apply c (j,0)
    coord y p.1 = phase r p.2 * coord x j

theorem quotient_iff (x y : X) : proj r x = proj r y ↔ Monomial r x y := by
  rw [fiber]
  have atAxis (w) (j) : coord (move r w x) (axes w (j,0)).1 =
      phase r (axes w (j,0)).2 * coord x j := by
    have h := move_read r w x (j,0)
    unfold read at h
    rw [show phase r 0 = 1 by rfl,div_one,div_eq_iff (phase_ne r _),mul_comm (coord _ _)] at h
    exact h
  constructor
  · rintro ⟨w,rfl⟩
    obtain ⟨c,e⟩ := code w
    refine ⟨c,fun j => ?_⟩
    simpa only [e] using atAxis w j
  · rintro ⟨c,h⟩
    refine ⟨encode c,?_⟩
    have k (i) : coord (move r (encode c) x) i = coord y i := by
      obtain ⟨j,hj⟩ := (show ∀ a i, ∃ j, (Labels.apply a (j,0)).1 = i by decide) c i
      rw [← hj,h]
      simpa only [encode_ok] using atAxis (encode c) j
    exact Subtype.ext (Prod.ext (k 0) (Prod.ext (k 1) (k 2)))

lemma roots (a b : ℂ) : b^3 = a^3 ↔ ∃ j, b = phase r j * a := by
  constructor
  · intro h
    have u := r.cube
    have t : r.ω^2 + r.ω + 1 = 0 := by
      apply (mul_eq_zero.mp (show (r.ω-1)*(r.ω^2+r.ω+1) = 0 by
        linear_combination u)).resolve_left (sub_ne_zero.mpr r.prim)
    have z : (b-a) * (b-r.ω*a) * (b-r.ω^2*a) = 0 := by
      linear_combination h - a*b*(b-a)*t + a^2*(b-a)*u
    rcases mul_eq_zero.mp z with q|q
    · rcases mul_eq_zero.mp q with k|k
      · exact ⟨0,by simpa [phase] using sub_eq_zero.mp k⟩
      · exact ⟨1,by simpa [phase] using sub_eq_zero.mp k⟩
    · exact ⟨2,sub_eq_zero.mp q⟩
  · rintro ⟨j,rfl⟩
    rw [mul_pow,phase_cube,one_mul]

def hyperplane (p : Mirror) (x : V) : ℂ :=
  if p.1 = 0 then x.2.2 - phase r p.2 * x.2.1
  else if p.1 = 1 then x.2.1 - phase r p.2 * x.1
  else x.2.2 - phase r (-p.2) * x.1

theorem complement (x : V) : Regular x ↔ ∀ p, hyperplane r p x ≠ 0 := by
  constructor
  · rintro ⟨a,b,c⟩ ⟨i,j⟩
    unfold hyperplane
    split_ifs
    · exact fun h => c ((roots r _ _).mpr ⟨_,sub_eq_zero.mp h⟩).symm
    · exact fun h => a ((roots r _ _).mpr ⟨_,sub_eq_zero.mp h⟩).symm
    · exact fun h => b ((roots r _ _).mpr ⟨_,sub_eq_zero.mp h⟩).symm
  · intro h
    refine ⟨?_,?_,?_⟩ <;> intro e <;> obtain ⟨j,hj⟩ := (roots r _ _).mp e.symm
    · exact h (1,j) (sub_eq_zero.mpr hj)
    · apply h (2,-j)
      change x.2.2 - phase r (- -j) * x.1 = 0
      rw [neg_neg,hj,sub_self]
    · exact h (0,j) (sub_eq_zero.mpr hj)

lemma form_eq (x : X) (p) : form r p x = hyperplane r p x.val := rfl

lemma at_center (i) (p) : hyperplane r p (disc r i 0) = 0 ↔ p = gen i := by
  have one (j) : phase r j = 1 ↔ j = 0 :=
    ⟨fun h => faithful_phase r (show phase r j = phase r 0 from h),fun h => by rw [h]; rfl⟩
  have n (j) : ‖phase r j‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 3 ≠ 0)).mp
    rw [← norm_pow,phase_cube,norm_one,one_pow]
  obtain ⟨a,b⟩ := p
  induction i using Fin.cases with
  | zero =>
    fin_cases a <;> norm_num [hyperplane,disc,gen,sub_eq_zero,one]
  | succ j =>
    have g : gen j.succ = (1,j) := (by decide : ∀ k : Fin 3, gen k.succ = (1,k)) j
    fin_cases a <;> norm_num [hyperplane,disc,g,sub_eq_zero]
    all_goals try
      intro h
      have := congrArg norm h
      norm_num [norm_mul,norm_div,n] at this
    all_goals try
      rw [← mul_assoc,eq_comm,mul_eq_right₀ (by norm_num : (1:ℂ)/2 ≠ 0),
          mul_inv_eq_one₀ (phase_ne r _),(faithful_phase r).eq_iff]

#print axioms quotient_iff
#print axioms complement
#print axioms at_center
end
end Marin.Paths
