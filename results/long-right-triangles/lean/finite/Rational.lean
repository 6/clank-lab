import Axes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith


noncomputable section
open Complex Filter
namespace Graham.Axes

/-- Coordinates of an element of ℚ(i). -/
lemma coords (z : k) : ∃ a b : ℚ, z.val.re = a ∧ z.val.im = b := by
  obtain ⟨z,hz⟩ := z
  change ∃ a b : ℚ, z.re = a ∧ z.im = b
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact ⟨0,1,by simp⟩
  | algebraMap r => exact ⟨r,0,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,b,ha,hb⟩ := hx
    obtain ⟨c,d,hc,hd⟩ := hy
    exact ⟨a+c,b+d,by simp [ha,hb,hc,hd]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a,b,ha,hb⟩ := hx
    obtain ⟨c,d,hc,hd⟩ := hy
    exact ⟨a*c-b*d,a*d+b*c,by simp [ha,hb,hc,hd]⟩
  | inv x _ hx =>
    obtain ⟨a,b,ha,hb⟩ := hx
    exact ⟨a/(a*a+b*b),-b/(a*a+b*b),by simp [inv_re,inv_im,normSq_apply,ha,hb]⟩

def coreSpace (V : Submodule ℚ ℂ) : Space where
  carrier := {z | ∀ u : k, u.val * z ∈ V}
  zero_mem' u := by simp
  add_mem' := by
    intro x y hx hy u
    rw [mul_add]
    exact V.add_mem (hx u) (hy u)
  smul_mem' := by
    intro r x hx u
    rw [IntermediateField.smul_def, smul_eq_mul, ← mul_assoc]
    exact hx (u*r)

def ray (r : ℚ) : ℂ := ((1-r*r : ℚ) : ℂ) + ((2*r : ℚ) : ℂ)*I
def turn (r : ℚ) : ℂ := (((1+r*r : ℚ) : ℂ))⁻¹ * ray r

lemma turn_ok {E : Subfield ℂ} (hi : I ∈ E) (r : ℚ) : UnitIn E (turn r) := by
  have pos : 0 < 1 + r*r := by nlinarith [sq_nonneg r]
  have rat (K : Subfield ℂ) (q : ℚ) : (q : ℂ) ∈ K := SubfieldClass.ratCast_mem K q
  constructor
  · exact E.mul_mem (E.inv_mem (rat E _))
      (E.add_mem (rat E _) (E.mul_mem (rat E _) hi))
  rw [turn,norm_mul,norm_inv, ← Complex.ofReal_ratCast, norm_real,Real.norm_eq_abs,
    abs_of_pos (Rat.cast_pos.mpr pos)]
  have e : ‖ray r‖ = ((1+r*r:ℚ) : ℝ) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (Rat.cast_nonneg.mpr pos.le)).mp
    rw [← normSq_eq_norm_sq,normSq_apply]
    simp [ray]
    ring
  rw [e,inv_mul_cancel₀ (Rat.cast_pos.mpr pos).ne']

lemma two_turns {r s : ℚ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ne : r ≠ s)
    (V : Submodule ℚ ℂ) (z : ℂ) (h : turn r * z ∈ V) (g : turn s * z ∈ V) :
    z ∈ coreSpace V := by
  have undo (t : ℚ) (e : turn t * z ∈ V) : ray t * z ∈ V := by
    have nz : ((1+t*t : ℚ) : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr (by nlinarith [sq_nonneg t])
    simpa only [Rat.smul_def, turn, ← mul_assoc, mul_inv_cancel₀ nz, one_mul]
      using V.smul_mem (1+t*t) e
  intro u
  obtain ⟨a,b,ha,hb⟩ := coords u
  have hu : (u : ℂ) = a + (b : ℂ)*I := by apply Complex.ext <;> simp [ha,hb]
  let D := 2*(s-r)*(1+r*s)
  have nd : D ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr ne.symm))
    (by nlinarith [mul_nonneg hr hs])
  have lin := V.add_mem (V.smul_mem ((2*s*a-(1-s*s)*b)/D) (undo r h))
    (V.smul_mem (((1-r*r)*b-2*r*a)/D) (undo s g))
  rw [Rat.smul_def, Rat.smul_def] at lin
  rw [hu]
  convert lin using 1
  simp only [ray,Rat.cast_div]
  field_simp [Rat.cast_ne_zero.mpr nd]
  dsimp [D]
  push_cast
  ring

variable {E : Subfield ℂ} {J : Type} [Finite J] {q : J → ℂ}

/-- Each site may use its own repeated assignment. -/
lemma pigeon (hi : I ∈ E) (V : Submodule ℚ ℂ)
    (hit : ∀ x, UnitIn E x → ∃ j, x*q j ∈ V) : Hits E q (coreSpace V) := by
  intro x hx
  choose f hf using fun n : ℕ => hit _ ((turn_ok hi n).mul hx)
  obtain ⟨m,n,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite f
  refine ⟨f m,two_turns (Nat.cast_nonneg m) (Nat.cast_nonneg n)
    (by exact_mod_cast ne) V _ ?_ ?_⟩
  · simpa only [mul_assoc] using hf m
  · rw [e]; simpa only [mul_assoc] using hf n

/-- Assignments on all unit sites can be used because
a finite assignment extends (and coincident tests can share an answer). -/
theorem finite_tests (hi : I ∈ E) (hq : ∀ j, UnitIn E (q j))
    (axes : ∀ j, Axis E (q j)) :
    ∃ S : Finset {z // UnitIn E z}, ∀ f : {z // UnitIn E z} → J,
      let V := Submodule.span ℚ ((fun z => z.val * q (f z)) '' (S : Set {z // UnitIn E z}))
      (1 : ℂ) ∈ V ∧ I ∈ V := by
  classical
  by_contra! bad
  let X := {z // UnitIn E z}
  choose f hf using bad
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  let W (S : Finset X) := Submodule.span ℚ ((fun z : X => z.val * q (f S z)) '' (S : Set X))
  let V : Submodule ℚ ℂ := {
    carrier := {x | ∀ᶠ S in U, x ∈ W S}
    zero_mem' := Eventually.of_forall fun S => (W S).zero_mem
    add_mem' := fun {_ _} a b => (Eventually.and a b).mono fun S h => (W S).add_mem h.1 h.2
    smul_mem' := fun r _ a => Eventually.mono a fun S h => (W S).smul_mem r h }
  have hit : ∀ x, UnitIn E x → ∃ j, x*q j ∈ V := by
    intro x hx
    let z : X := ⟨x,hx⟩
    have mem : ∀ᶠ S : Finset X in U, z ∈ S :=
      ((eventually_ge_atTop ({z} : Finset X)).filter_mono (Ultrafilter.of_le _)).mono
        fun _ h => h (Finset.mem_singleton_self _)
    exact Ultrafilter.eventually_exists_iff.mp (mem.mono fun S h =>
      ⟨f S z,Submodule.subset_span ⟨z,h,rfl⟩⟩)
  have e := cover _ hq axes (pigeon hi V hit)
  have both (u : k) : ∀ᶠ S in U, u.val ∈ W S := by
    have h : u.val * 1 ∈ V := e u
    rw [mul_one] at h
    exact h
  obtain ⟨S,h,g⟩ := ((both 1).and (both ⟨I,IntermediateField.subset_adjoin ℚ _ (by simp)⟩)).exists
  exact hf S ⟨h,g⟩

#print axioms finite_tests
end Graham.Axes
