import DQ.Case3

/-! Averages over finite types, the triple correlation `t`, and Lemmas 1 and 2. -/
namespace DQ
open Finset

/-- The average of a real function on a finite type. -/
noncomputable def avg {α : Type*} [Finite α] (f : α → ℝ) : ℝ :=
  letI := Fintype.ofFinite α
  (∑ x, f x) / Nat.card α

section basic
variable {α β : Type*} [Finite α] [Finite β]

theorem avg_add (f g : α → ℝ) : avg (fun x => f x + g x) = avg f + avg g := by
  simp only [avg, sum_add_distrib, add_div]
theorem avg_mul (c : ℝ) (f : α → ℝ) : avg (fun x => c * f x) = c * avg f := by
  simp only [avg, ← mul_sum, mul_div_assoc]
theorem avg_mul_right (c : ℝ) (f : α → ℝ) : avg (fun x => f x * c) = avg f * c := by
  simp only [avg, ← sum_mul, div_mul_eq_mul_div]
theorem avg_sub (f g : α → ℝ) : avg (fun x => f x - g x) = avg f - avg g := by
  simp only [avg, sum_sub_distrib, sub_div]
theorem avg_const [Nonempty α] (c : ℝ) : avg (fun _ : α => c) = c := by
  let _ := Fintype.ofFinite α
  have : (Nat.card α : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  simp only [avg, sum_const, card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card] at *
  field_simp
theorem avg_mono {f g : α → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g := by
  simp only [avg]; exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)
theorem avg_equiv (e : α ≃ β) (f : β → ℝ) : avg (fun x => f (e x)) = avg f := by
  let _ := Fintype.ofFinite α; let _ := Fintype.ofFinite β
  simp only [avg, Nat.card_congr e]; congr 1
  exact Fintype.sum_equiv e _ _ fun _ => rfl
theorem avg_comm (f : α → β → ℝ) : avg (fun x => avg (f x)) = avg (fun y => avg fun x => f x y) := by
  simp only [avg, ← sum_div]; rw [sum_comm, div_div, div_div, mul_comm]
theorem abs_avg_le [Nonempty α] {f : α → ℝ} {c : ℝ} (h : ∀ x, |f x| ≤ c) : |avg f| ≤ c := by
  rw [abs_le]; constructor
  · rw [← avg_const (α := α) (-c)]; exact avg_mono fun x => (abs_le.1 (h x)).1
  · rw [← avg_const (α := α) c]; exact avg_mono fun x => (abs_le.1 (h x)).2
end basic

/-- Values in `{1, -1}`. -/
def Sgn {α : Type*} (f : α → ℝ) : Prop := ∀ x, f x = 1 ∨ f x = -1

theorem Sgn.sq {α : Type*} {f : α → ℝ} (h : Sgn f) (x : α) : f x * f x = 1 := by
  rcases h x with h | h <;> rw [h] <;> norm_num
theorem Sgn.abs {α : Type*} {f : α → ℝ} (h : Sgn f) (x : α) : |f x| = 1 := by
  rcases h x with h | h <;> rw [h] <;> norm_num

variable {G : Type*} [Group G] [Finite G]

/-- Correlation. -/
noncomputable def cor {α : Type*} [Finite α] (f ψ : α → ℝ) : ℝ := avg fun x => f x * ψ x

/-- The triple correlation `E f(x) g(y) h(xy)`. -/
noncomputable def tri (f g h : G → ℝ) : ℝ := avg fun x => avg fun y => f x * g y * h (x * y)

/-- A multiplicative sign function. -/
def SHom {G : Type*} [Group G] (ψ : G → ℝ) : Prop := Sgn ψ ∧ ∀ x y, ψ (x * y) = ψ x * ψ y

omit [Finite G] in
theorem SHom.one {ψ : G → ℝ} (h : SHom ψ) : ψ 1 = 1 := by
  have := h.2 1 1; rw [mul_one] at this
  rcases h.1 1 with k | k
  · exact k
  · rw [k] at this; norm_num at this
omit [Finite G] in
theorem SHom.inv {ψ : G → ℝ} (h : SHom ψ) (x : G) : ψ x⁻¹ = ψ x := by
  have := h.2 x x⁻¹; rw [mul_inv_cancel, h.one] at this
  have s := h.1.sq x
  calc ψ x⁻¹ = (ψ x * ψ x) * ψ x⁻¹ := by rw [s, one_mul]
    _ = ψ x * (ψ x * ψ x⁻¹) := by ring
    _ = ψ x := by rw [← this, mul_one]

theorem cor_le_one {f ψ : G → ℝ} (hf : Sgn f) (hψ : Sgn ψ) : |cor f ψ| ≤ 1 :=
  abs_avg_le fun x => by rw [abs_mul, hf.abs, hψ.abs, one_mul]

theorem cor_inv {f ψ : G → ℝ} (hψ : SHom ψ) : cor (fun x => f x⁻¹) ψ = cor f ψ := by
  rw [cor, cor, ← avg_equiv (Equiv.inv G) (fun x => f x * ψ x)]
  simp only [Equiv.inv_apply, hψ.inv]

/-- Cyclic rotation of the three roles. -/
theorem tri_rot (f g h : G → ℝ) : tri f g h = tri g (fun x => h x⁻¹) (fun x => f x⁻¹) := by
  unfold tri
  rw [avg_comm]; congr 1; funext y
  rw [← avg_equiv ((Equiv.inv G).trans (Equiv.mulRight y⁻¹)) (fun x => f x * g y * h (x * y))]
  congr 1; funext u
  simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulRight, inv_mul_cancel_right, mul_inv_rev]
  ring

/-- Lemma 1, one role. -/
theorem lemma1 {f g h ψ : G → ℝ} (hf : Sgn f) (hg : Sgn g) (hh : Sgn h) (hψ : SHom ψ) :
    Bd (cor f ψ) (cor g ψ) (cor h ψ) (tri f g h) := by
  set u := cor f ψ with hu
  set v := cor g ψ with hv
  set w := cor h ψ with hw
  let k : G → ℝ := fun x => avg fun y => g y * h (x * y)
  let R : G → ℝ := fun x => k x - v * w * ψ x
  have shift : ∀ x, avg (fun y => ψ y * h (x * y)) = ψ x * w := by
    intro x
    rw [hw, cor, ← avg_equiv (Equiv.mulLeft x) (fun y => h y * ψ y), ← avg_mul]
    congr 1; funext y
    simp only [Equiv.coe_mulLeft, hψ.2]
    linear_combination (-(h (x*y) * ψ y)) * hψ.1.sq x
  have vv : avg (fun y => g y * ψ y) = v := rfl
  -- `|R| ≤ 1 - |vw|`, from `2|pq| ≤ p² + q²`
  have key : ∀ (e : ℝ), e * e = 1 → ∀ x, e * R x ≤ 1 - |v * w| := by
    intro e he x
    have p : ∀ y, 2 * (e * (g y * h (x * y))) - 2 * e * w * ψ x * (g y * ψ y) - 2 * e * v * (ψ y * h (x * y))
        + 2 * e * v * w * ψ x ≤ 2 - 2 * v * (g y * ψ y) + v * v - 2 * w * ψ x * (ψ y * h (x * y)) + w * w := by
      intro y
      have a1 := hg.sq y
      have a2 := hh.sq (x * y)
      have a3 := hψ.1.sq y
      have a4 := hψ.1.sq x
      have q := mul_self_nonneg ((g y - v * ψ y) - e * (h (x * y) - w * ψ x * ψ y))
      have : ((g y - v * ψ y) - e * (h (x * y) - w * ψ x * ψ y)) * ((g y - v * ψ y) - e * (h (x * y) - w * ψ x * ψ y))
        = 2 - 2 * v * (g y * ψ y) + v * v - 2 * w * ψ x * (ψ y * h (x * y)) + w * w
          - (2 * (e * (g y * h (x * y))) - 2 * e * w * ψ x * (g y * ψ y) - 2 * e * v * (ψ y * h (x * y)) + 2 * e * v * w * ψ x) := by
        linear_combination a1 + v * v * a3 + (h (x*y) - w * ψ x * ψ y)^2 * he + a2 + w * w * ψ x * ψ x * a3 + w * w * a4
          - 2 * e * v * w * ψ x * a3
      linarith
    have q := avg_mono p
    simp only [avg_sub, avg_add, avg_mul, avg_const] at q
    rw [vv, shift x] at q
    have a4 := hψ.1.sq x
    have q' : 2 * (e * k x) - 2 * e * w * ψ x * v ≤ 2 - v * v - w * w := by
      have : avg (fun y => g y * h (x * y)) = k x := rfl
      rw [this] at q
      nlinarith
    have : 2 * |v * w| ≤ v * v + w * w := by
      rw [abs_mul]; nlinarith [mul_self_nonneg (|v| - |w|), abs_mul_abs_self v, abs_mul_abs_self w]
    simp only [R]; linarith
  -- the mean of `ψ R` is zero
  have mR : avg (fun x => ψ x * R x) = 0 := by
    have k1 : avg (fun x => ψ x * k x) = v * w := by
      have : ∀ x, ψ x * k x = avg fun y => g y * (ψ x * h (x * y)) := by
        intro x; rw [← avg_mul]; congr 1; funext y; ring
      simp only [this]
      rw [avg_comm]
      have : ∀ y, avg (fun x => g y * (ψ x * h (x * y))) = g y * ψ y * w := by
        intro y
        rw [avg_mul, mul_assoc]; congr 1
        rw [hw, cor, ← avg_equiv (Equiv.mulRight y) (fun x => h x * ψ x), ← avg_mul]
        congr 1; funext x
        simp only [Equiv.coe_mulRight, hψ.2]
        linear_combination (-(h (x*y) * ψ x)) * hψ.1.sq y
      simp only [this]; rw [avg_mul_right, vv]
    have : ∀ x, ψ x * R x = ψ x * k x + (-(v * w)) := by
      intro x; simp only [R]; linear_combination (-(v * w)) * hψ.1.sq x
    simp only [this]; rw [avg_add, k1, avg_const]; ring
  have tR : tri f g h = u * (v * w) + avg (fun x => f x * R x) := by
    have : ∀ x, avg (fun y => f x * g y * h (x * y)) = v * w * (f x * ψ x) + f x * R x := by
      intro x
      have : (fun y => f x * g y * h (x * y)) = fun y => f x * (g y * h (x * y)) := by funext y; ring
      rw [this, avg_mul]; simp only [R, k]; ring
    unfold tri; simp only [this]; rw [avg_add, avg_mul, hu, cor]; ring
  have fin : ∀ e : ℝ, (e = 1 ∨ e = -1) → e * (1 - |v * w|) * u + avg (fun x => f x * R x) ≤ 1 - |v * w| := by
    intro e he
    have ee : e * e = 1 := by rcases he with h | h <;> rw [h] <;> norm_num
    have p : ∀ x, e * (1 - |v * w|) * (f x * ψ x) + f x * R x ≤ (1 - |v * w|) + e * (ψ x * R x) := by
      intro x
      have k1 := key 1 (by norm_num) x
      have k2 := key (-1) (by norm_num) x
      rcases he with h | h <;> rcases hf x with h' | h' <;> rcases hψ.1 x with h'' | h'' <;>
        rw [h, h', h''] <;> linarith
    have := avg_mono p
    rw [avg_add, avg_mul, avg_add, avg_const, avg_mul, mR] at this
    have c : avg (fun x => f x * ψ x) = u := rfl
    rw [c] at this; linarith
  unfold Bd; rw [tR]
  rcases abs_cases u with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · have := fin 1 (Or.inl rfl); linarith
  · have := fin (-1) (Or.inr rfl); linarith

/-- Lemma 1, all roles. -/
theorem lemma1_tri {f g h ψ : G → ℝ} (hf : Sgn f) (hg : Sgn g) (hh : Sgn h) (hψ : SHom ψ) :
    Tri (cor f ψ) (cor g ψ) (cor h ψ) (tri f g h) := by
  have i : ∀ {k : G → ℝ}, Sgn k → Sgn fun x => k x⁻¹ := fun hk x => hk x⁻¹
  refine ⟨lemma1 hf hg hh hψ, ?_, ?_⟩
  · have := lemma1 hg (i hh) (i hf) hψ
    rw [← tri_rot, cor_inv hψ, cor_inv hψ] at this; exact this.swap
  · have e : tri f g h = tri (fun x => h x⁻¹) f (fun x => g x⁻¹) := by
      rw [tri_rot f g h, tri_rot g]; simp only [inv_inv]
    have := lemma1 (i hh) hf (i hg) hψ
    rw [← e, cor_inv hψ, cor_inv hψ] at this
    exact this

/-- Lemma 2, first half, for one correlation. -/
theorem Bd.big {u v w t : ℝ} (h : Bd u v w t) (ht : 1/2 < t) (hu : 1/2 < |u|) (_ : |u| ≤ 1) :
    1/2 < |v * w| ∧ 0 < u * (v * w) := by
  unfold Bd at h
  have e : |u * (v * w)| = |u| * |v * w| := abs_mul _ _
  have n := abs_nonneg (v * w)
  have pos : 0 < u * (v * w) := by
    by_contra hc
    rw [abs_of_nonpos (not_lt.1 hc)] at e
    nlinarith
  rw [abs_of_pos pos] at e
  refine ⟨?_, pos⟩
  by_contra hc
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 2 * |u| - 1) (sub_nonneg.2 (not_lt.1 hc))]

/-- Lemma 2, first half. -/
theorem Tri.big {u v w t : ℝ} (h : Tri u v w t) (ht : 1/2 < t) (hu : 1/2 < |u|) (hu1 : |u| ≤ 1)
    (hv1 : |v| ≤ 1) (hw1 : |w| ≤ 1) :
    1/2 < |v| ∧ 1/2 < |w| ∧ 1/2 < |v * w| ∧ 1/2 < |u * w| ∧ 1/2 < |u * v| ∧ 0 < u * (v * w) := by
  obtain ⟨p, q⟩ := h.1.big ht hu hu1
  have p' := p; rw [abs_mul] at p'
  have hv : 1/2 < |v| := by nlinarith [abs_nonneg v, abs_nonneg w]
  have hw : 1/2 < |w| := by nlinarith [abs_nonneg v, abs_nonneg w]
  exact ⟨hv, hw, p, (h.2.1.big ht hv hv1).1, (h.2.2.big ht hw hw1).1, q⟩

/-- Lemma 2, second half: two different homomorphisms. -/
theorem two_homs {f ψ φ : G → ℝ} (hf : Sgn f) (hψ : SHom ψ) (hφ : SHom φ) (hne : ψ ≠ φ) :
    |cor f ψ| + |cor f φ| ≤ 1 := by
  have z : avg (fun x => ψ x * φ x) = 0 := by
    obtain ⟨g, hg⟩ := Function.ne_iff.1 hne
    have m : ψ g * φ g = -1 := by
      rcases hψ.1 g with a | a <;> rcases hφ.1 g with b | b
      · exact absurd (a.trans b.symm) hg
      · rw [a, b]; norm_num
      · rw [a, b]; norm_num
      · exact absurd (a.trans b.symm) hg
    have : avg (fun x => ψ x * φ x) = (-1) * avg (fun x => ψ x * φ x) := by
      conv_lhs => rw [← avg_equiv (Equiv.mulLeft g) (fun x => ψ x * φ x)]
      rw [← avg_mul]; congr 1; funext x
      simp only [Equiv.coe_mulLeft, hψ.2, hφ.2]
      linear_combination (ψ x * φ x) * m
    linarith
  have fin : ∀ e d : ℝ, (e = 1 ∨ e = -1) → (d = 1 ∨ d = -1) → e * cor f ψ + d * cor f φ ≤ 1 := by
    intro e d he hd
    have p : ∀ x, e * (f x * ψ x) + d * (f x * φ x) ≤ 1 + e * d * (ψ x * φ x) := by
      intro x
      rcases he with h | h <;> rcases hd with h1 | h1 <;> rcases hf x with h2 | h2 <;>
        rcases hψ.1 x with h3 | h3 <;> rcases hφ.1 x with h4 | h4 <;> rw [h, h1, h2, h3, h4] <;> norm_num
    have := avg_mono p
    rw [avg_add, avg_mul, avg_mul, avg_add, avg_const, avg_mul, z] at this
    simpa [cor] using this
  rcases abs_cases (cor f ψ) with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases abs_cases (cor f φ) with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h, h']
  · have := fin 1 1 (by simp) (by simp); linarith
  · have := fin 1 (-1) (by simp) (by simp); linarith
  · have := fin (-1) 1 (by simp) (by simp); linarith
  · have := fin (-1) (-1) (by simp) (by simp); linarith

end DQ
