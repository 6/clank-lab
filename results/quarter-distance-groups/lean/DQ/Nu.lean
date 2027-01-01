import DQ.Three

/-! The autocorrelation `nu` of an odd sign function, and the extremal situation of Theorem 6. -/
namespace DQ

variable {G : Type*} [Group G] [Finite G]

theorem avg_nonneg {α : Type*} [Finite α] {f : α → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f := by
  unfold avg; exact div_nonneg (Finset.sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)

theorem avg_eq_zero {α : Type*} [Finite α] [Nonempty α] {f : α → ℝ} (h : ∀ x, 0 ≤ f x) (h0 : avg f = 0) (x : α) : f x = 0 := by
  let _ := Fintype.ofFinite α
  have n : (Nat.card α : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have : ∑ x, f x = 0 := by
    have k : avg f = (∑ x, f x) / Nat.card α := by
      rfl
    rw [k, div_eq_zero_iff] at h0; exact h0.resolve_right n
  exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ => h x).1 this x (Finset.mem_univ x)

theorem avg_pos {α : Type*} [Finite α] [Nonempty α] {f : α → ℝ} (h : ∀ x, 0 ≤ f x) (x : α) (hx : f x ≠ 0) : 0 < avg f :=
  lt_of_le_of_ne (avg_nonneg h) fun k => hx (avg_eq_zero h k.symm x)

/-- `ν(x) = E_y F(y) F(xy)`. -/
noncomputable def nu (F : G → ℝ) (x : G) : ℝ := avg fun y => F y * F (x * y)

variable {F : G → ℝ} {z : G}

theorem nu_abs_le (hF : Sgn F) (x : G) : |nu F x| ≤ 1 :=
  abs_avg_le fun y => by rw [abs_mul, hF.abs, hF.abs, one_mul]

theorem nu_one (hF : Sgn F) : nu F 1 = 1 := by
  unfold nu; simp only [one_mul, hF.sq]; exact avg_const _

theorem nu_pair (a b : G) : avg (fun y => F (a * y) * F (b * y)) = nu F (b * a⁻¹) := by
  unfold nu; rw [← avg_equiv (Equiv.mulLeft a) (fun y => F y * F (b * a⁻¹ * y))]
  congr 1; funext y; simp [mul_assoc]

theorem nu_inv (x : G) : nu F x⁻¹ = nu F x := by
  have := nu_pair (F := F) x 1
  rw [one_mul] at this; rw [← this]; unfold nu; congr 1; funext y; rw [one_mul, mul_comm]

theorem nu_z (oF : Odd' z F) (x : G) : nu F (z * x) = - nu F x := by
  unfold nu; rw [← neg_one_mul, ← avg_mul]; congr 1; funext y; rw [mul_assoc, oF]; ring

theorem nu_tri (hF : Sgn F) (x y : G) : nu F x + nu F y ≤ 1 + nu F (x * y) := by
  have e1 : nu F x = avg fun w => F (y * w) * F (x * y * w) := by rw [nu_pair]; simp
  have e2 : nu F y = avg fun w => F w * F (y * w) := rfl
  have e3 : nu F (x * y) = avg fun w => F w * F (x * y * w) := rfl
  rw [e1, e2, e3, ← avg_add, ← avg_const (α := G) 1, ← avg_add]
  apply avg_mono; intro w
  rcases hF w with a | a <;> rcases hF (y * w) with b | b <;> rcases hF (x * y * w) with c | c <;>
    rw [a, b, c] <;> norm_num

theorem nu_tri' (hF : Sgn F) (x y : G) : nu F x - nu F y ≤ 1 - nu F (x * y) := by
  have h := nu_tri hF x⁻¹ (x * y)
  rw [nu_inv, inv_mul_cancel_left] at h; linarith

theorem nu_abs_tri (hF : Sgn F) (oF : Odd' z F) (zc : ∀ x, z * x = x * z) (x y : G) :
    |nu F x| + |nu F y| ≤ 1 + |nu F (x * y)| := by
  have e : ∀ a : G, ∃ b, (b = a ∨ b = z * a) ∧ nu F b = |nu F a| := by
    intro a
    rcases abs_cases (nu F a) with ⟨h, _⟩ | ⟨h, _⟩
    · exact ⟨a, Or.inl rfl, h.symm⟩
    · exact ⟨z * a, Or.inr rfl, by rw [nu_z oF, h]⟩
  obtain ⟨a, ha, ha'⟩ := e x
  obtain ⟨b, hb, hb'⟩ := e y
  have t := nu_tri hF a b
  rw [ha', hb'] at t
  have : nu F (a * b) ≤ |nu F (x * y)| := by
    have c1 : nu F (z * (x * y)) ≤ |nu F (x * y)| := by rw [nu_z oF]; exact neg_le_abs _
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact le_abs_self _
    · rwa [← mul_assoc, ← zc, mul_assoc]
    · rwa [mul_assoc]
    · have : z * x * (z * y) = z * (z * (x * y)) := by rw [mul_assoc, ← mul_assoc x, ← zc x, mul_assoc z x]
      rw [this, nu_z oF, nu_z oF, neg_neg]; exact le_abs_self _
  linarith

theorem tri_eq_nu : tri F F F = avg fun x => F x * nu F x := by
  unfold tri nu; congr 1; funext x; rw [← avg_mul]; congr 1; funext y; ring

/-- The extremal situation. -/
structure Ext (F : G → ℝ) (z : G) : Prop where
  sF : Sgn F
  oF : Odd' z F
  zc : ∀ x, z * x = x * z
  eq : ∀ g, nu F g = 0 → ∀ x, |nu F x| + |nu F (x⁻¹ * g)| = 1
  sg : ∀ x, F x * nu F x = |nu F x|

theorem half_avg (hF : Sgn F) (oF : Odd' z F) (zc : ∀ x, z * x = x * z) {g : G} (hg : nu F g = 0) :
    avg (fun x => 1 - |nu F x| - |nu F (x⁻¹ * g)|) = 1 - 2 * avg (fun x => |nu F x|) ∧
    ∀ x, 0 ≤ 1 - |nu F x| - |nu F (x⁻¹ * g)| := by
  constructor
  · rw [avg_sub, avg_sub, avg_const]
    have : avg (fun x => |nu F (x⁻¹ * g)|) = avg (fun x => |nu F x|) :=
      avg_equiv ((Equiv.inv G).trans (Equiv.mulRight g)) (fun x => |nu F x|)
    rw [this]; ring
  · intro x
    have := nu_abs_tri hF oF zc x (x⁻¹ * g)
    rw [mul_inv_cancel_left, hg, abs_zero] at this; linarith

theorem F_nu_le (hF : Sgn F) (x : G) : F x * nu F x ≤ |nu F x| := by
  calc _ ≤ |F x * nu F x| := le_abs_self _
    _ = _ := by rw [abs_mul, hF.abs, one_mul]

/-- First sentence of Theorem 6. -/
theorem zero_le_half (hF : Sgn F) (oF : Odd' z F) (zc : ∀ x, z * x = x * z) {g : G} (hg : nu F g = 0) :
    tri F F F ≤ 1/2 := by
  obtain ⟨a, b⟩ := half_avg hF oF zc hg
  have := avg_nonneg b
  rw [tri_eq_nu]
  have := avg_mono (F_nu_le hF)
  linarith

theorem Ext.mk' (hF : Sgn F) (oF : Odd' z F) (zc : ∀ x, z * x = x * z) {g : G} (hg : nu F g = 0)
    (ht : tri F F F = 1/2) : Ext F z := by
  rw [tri_eq_nu] at ht
  have m := avg_mono (F_nu_le hF)
  have h : avg (fun x => |nu F x|) = 1/2 := by
    obtain ⟨a, b⟩ := half_avg hF oF zc hg
    have := avg_nonneg b; linarith
  refine ⟨hF, oF, zc, ?_, ?_⟩
  · intro g hg x
    obtain ⟨a, b⟩ := half_avg hF oF zc hg
    have := avg_eq_zero b (by rw [a, h]; norm_num) x
    linarith
  · intro x
    have := avg_eq_zero (f := fun x => |nu F x| - F x * nu F x) (fun x => sub_nonneg.2 (F_nu_le hF x))
      (by rw [avg_sub, h, ht]; norm_num) x
    linarith

namespace Ext
variable (E : Ext F z)
include E

theorem F_one : F 1 = 1 := by have := E.sg 1; rw [nu_one E.sF] at this; simpa using this
theorem le1 (x : G) : |nu F x| ≤ 1 := nu_abs_le E.sF x
theorem mulr {g : G} (hg : nu F g = 0) (x : G) : |nu F (x * g)| = 1 - |nu F x| := by
  have := E.eq g hg x⁻¹; rw [inv_inv, nu_inv] at this; linarith
theorem mull {g : G} (hg : nu F g = 0) (x : G) : |nu F (g * x)| = 1 - |nu F x| := by
  have := E.eq g hg (g * x); rw [show (g * x)⁻¹ * g = x⁻¹ by group, nu_inv] at this; linarith

theorem S_cases {s : G} (hs : |nu F s| = 1) : nu F s = 1 ∨ nu F s = -1 := by
  rcases abs_cases (nu F s) with ⟨h, _⟩ | ⟨h, _⟩
  · left; linarith
  · right; linarith

theorem F_mul {s : G} (hs : |nu F s| = 1) (y : G) : F (s * y) = nu F s * F y := by
  rcases E.S_cases hs with h | h
  · have := avg_eq_zero (f := fun y => 1 - F y * F (s * y))
      (fun y => by rcases E.sF y with a | a <;> rcases E.sF (s * y) with b | b <;> rw [a, b] <;> norm_num)
      (by rw [avg_sub, avg_const]; show 1 - nu F s = 0; rw [h]; ring) y
    rw [h]; linear_combination (-(F y)) * this - (F (s * y)) * E.sF.sq y
  · have := avg_eq_zero (f := fun y => 1 + F y * F (s * y))
      (fun y => by rcases E.sF y with a | a <;> rcases E.sF (s * y) with b | b <;> rw [a, b] <;> norm_num)
      (by rw [avg_add, avg_const]; show 1 + nu F s = 0; rw [h]; ring) y
    rw [h]; linear_combination (F y) * this - (F (s * y)) * E.sF.sq y

theorem nu_of_F {s : G} {c : ℝ} (h : ∀ y, F (s * y) = c * F y) : nu F s = c := by
  unfold nu
  have : ∀ y, F y * F (s * y) = c := fun y => by rw [h]; linear_combination c * E.sF.sq y
  simp only [this]; exact avg_const _

theorem nu_mul {s : G} (hs : |nu F s| = 1) (x : G) : nu F (s * x) = nu F s * nu F x := by
  unfold nu; rw [← avg_mul]; congr 1; funext y
  rw [mul_assoc, E.F_mul hs]; unfold nu; ring
theorem nu_mul' {s : G} (hs : |nu F s| = 1) (x : G) : nu F (x * s) = nu F x * nu F s := by
  rw [← nu_inv, mul_inv_rev, E.nu_mul (by rwa [nu_inv]), nu_inv, nu_inv, mul_comm]
theorem S_mul {s t : G} (hs : |nu F s| = 1) (ht : |nu F t| = 1) : |nu F (s * t)| = 1 := by
  rw [E.nu_mul hs, abs_mul, hs, ht, one_mul]
omit E in
theorem S_inv {s : G} (hs : |nu F s| = 1) : |nu F s⁻¹| = 1 := by rwa [nu_inv]

/-- `F` is the sign of `ν` where `ν ≠ 0`. -/
theorem F_eq {x : G} {c m : ℝ} (hm : 0 < m) (hc : c = 1 ∨ c = -1) (h : nu F x = c * m) : F x = c := by
  have := E.sg x
  rw [h, abs_mul, abs_of_pos hm] at this
  have a : |c| = 1 := by rcases hc with r | r <;> rw [r] <;> norm_num
  have : F x * c = 1 := by
    rw [a] at this; have q : (F x * c - 1) * m = 0 := by linear_combination this
    rcases mul_eq_zero.1 q with k | k
    · linarith
    · exact absurd k hm.ne'
  rcases hc with r | r <;> rw [r] at this ⊢ <;> linarith

theorem F_abs {x : G} : nu F x = F x * |nu F x| := by
  have := E.sg x; linear_combination (F x) * this - (nu F x) * E.sF.sq x

theorem F_inv {x : G} (h : nu F x ≠ 0) : F x⁻¹ = F x :=
  E.F_eq (abs_pos.2 h) (E.sF x) (by rw [nu_inv]; exact E.F_abs)

theorem F_mul' {s x : G} (hs : |nu F s| = 1) (h : nu F x ≠ 0) : F (x * s) = nu F s * F x := by
  have k : nu F (x * s) ≠ 0 := by
    rw [E.nu_mul' hs]; exact mul_ne_zero h (fun q => by rw [q] at hs; norm_num at hs)
  rw [← E.F_inv k, mul_inv_rev, E.F_mul (S_inv hs), nu_inv, E.F_inv h]

theorem S_F {s : G} (hs : |nu F s| = 1) : F s = nu F s := by
  have := E.F_mul hs 1; rwa [mul_one, E.F_one, mul_one] at this

/-- Two zeros differ by an element of `S`. -/
theorem ZZ {g k : G} (hg : nu F g = 0) (hk : nu F k = 0) : |nu F (k * g⁻¹)| = 1 := by
  rw [E.mulr (by rwa [nu_inv]), hk, abs_zero, sub_zero]
theorem ZZ' {g k : G} (hg : nu F g = 0) (hk : nu F k = 0) : |nu F (g⁻¹ * k)| = 1 := by
  rw [E.mull (by rwa [nu_inv]), hk, abs_zero, sub_zero]
theorem conjS {g s : G} (hg : nu F g = 0) (hs : |nu F s| = 1) : |nu F (g⁻¹ * s * g)| = 1 := by
  rw [mul_assoc]; exact E.ZZ' hg (by rw [E.nu_mul hs, hg, mul_zero])
theorem conjS' {g s : G} (hg : nu F g = 0) (hs : |nu F s| = 1) : |nu F (g * s * g⁻¹)| = 1 :=
  E.ZZ hg (by rw [E.nu_mul' hs, hg, zero_mul])

/-- The jump argument. -/
theorem jump {r : G} (hr : |nu F r| ≠ 1) (mx : ∀ x, |nu F x| ≠ 1 → |nu F x| ≤ nu F r) {g : G} (hg : nu F g = 0)
    {y : G} (h1 : nu F y ≠ 0) (h2 : nu F (r * y) ≠ 0) : F (r * y) = F y := by
  have key : ∀ w, nu F w ≠ 0 → 1 - nu F r ≤ |nu F w| := by
    intro w hw
    have := E.mull hg w
    have : |nu F (g * w)| ≠ 1 := fun k => hw (abs_eq_zero.1 (by linarith))
    have := mx _ this; linarith
  have k1 := key _ h1
  have k2 := key _ h2
  have l : nu F r < 1 := lt_of_le_of_ne (le_of_abs_le (E.le1 r)) fun k => hr (by rw [k, abs_one])
  have t1 := nu_tri E.sF r y
  have t2 := nu_tri' E.sF r y
  have f1 := E.F_abs (x := y)
  have f2 := E.F_abs (x := r * y)
  rcases E.sF y with a | a <;> rcases E.sF (r * y) with b | b <;> rw [a] at f1 <;> rw [b] at f2 <;> rw [a, b] <;> linarith

end Ext
end DQ
