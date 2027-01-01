import DQ.Five

/-! Section 3: from maps between groups to sign functions on a central extension by a group of order two. -/
namespace DQ
universe u

section cover
variable {Γ G : Type*} [Group Γ] [Finite Γ] [Group G] [Finite G]

/-- `p` is onto with kernel `{1, z}`, `z` a central involution. -/
structure Cover (p : Γ →* G) (z : Γ) : Prop where
  surj : Function.Surjective p
  ker : ∀ x, p x = 1 ↔ x = 1 ∨ x = z
  z1 : z ≠ 1
  zz : z * z = 1
  zc : ∀ x, z * x = x * z

namespace Cover
variable {p : Γ →* G} {z : Γ} (C : Cover p z)
include C

omit [Finite Γ] [Finite G] in
theorem pz : p z = 1 := (C.ker z).2 (Or.inr rfl)
omit [Finite Γ] [Finite G] in
theorem pzx (x : Γ) : p (z * x) = p x := by rw [map_mul, C.pz, one_mul]
omit [Finite Γ] [Finite G] in
theorem fib {a b : Γ} (h : p a = p b) : a = b ∨ a = z * b := by
  have : p (a * b⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
  rcases (C.ker _).1 this with k | k
  · left; exact mul_inv_eq_one.1 k
  · right; exact mul_inv_eq_iff_eq_mul.1 k

/-- Averages of functions that are invariant under `z` descend along any section. -/
theorem avg_even {l : G → Γ} (hl : ∀ g, p (l g) = g) {f : Γ → ℝ} (hf : ∀ x, f (z * x) = f x) :
    avg f = avg fun g => f (l g) := by
  have bij : Function.Bijective (Sum.elim l (fun g => z * l g)) := by
    constructor
    · rintro (a | a) (b | b) h
      · have := congrArg p h; simp only [Sum.elim_inl, hl] at this; rw [this]
      · exfalso
        have h' : l a = z * l b := h
        have := congrArg p h'; rw [C.pzx, hl, hl] at this
        rw [this] at h'; exact C.z1 (mul_eq_right.1 h'.symm)
      · exfalso
        have h' : z * l a = l b := h
        have := congrArg p h'; rw [C.pzx, hl, hl] at this
        rw [this] at h'; exact C.z1 (mul_eq_right.1 h')
      · have h' : z * l a = z * l b := h
        have := congrArg p h'; rw [C.pzx, C.pzx, hl, hl] at this; rw [this]
    · intro x
      rcases C.fib (show p x = p (l (p x)) by rw [hl]) with h | h
      · exact ⟨Sum.inl (p x), h.symm⟩
      · exact ⟨Sum.inr (p x), h.symm⟩
  rw [← avg_equiv (Equiv.ofBijective _ bij) f]
  let _ := Fintype.ofFinite G
  have c : (Nat.card (G ⊕ G) : ℝ) = 2 * Nat.card G := by rw [Nat.card_sum]; push_cast; ring
  have n : (Nat.card G : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have e : avg (fun x => f (Equiv.ofBijective _ bij x)) = ((∑ g, f (l g)) + ∑ g, f (z * l g)) / (2 * Nat.card G) := by
    unfold avg; rw [c]; congr 1
    refine Eq.trans (Finset.sum_congr (by ext; simp) fun _ _ => rfl)
      (Fintype.sum_sum_type (fun x => f (Sum.elim l (fun g => z * l g) x)))
  have e1 : avg (fun g => f (l g)) = (∑ g, f (l g)) / Nat.card G := rfl
  simp only [hf] at e
  rw [e, e1]; field_simp; ring

theorem tri_even {l : G → Γ} (hl : ∀ g, p (l g) = g) {F : Γ → ℝ} (oF : Odd' z F) :
    tri F F F = avg fun x => avg fun y => F (l x) * F (l y) * F (l x * l y) := by
  unfold tri
  have inner : ∀ a : Γ, avg (fun b => F a * F b * F (a * b)) = avg fun y => F a * F (l y) * F (a * l y) := by
    intro a
    refine C.avg_even hl (f := fun b => F a * F b * F (a * b)) fun x => ?_
    show F a * F (z * x) * F (a * (z * x)) = _
    rw [← mul_assoc a, ← C.zc a, mul_assoc z, oF, oF]; ring
  simp only [inner]
  refine C.avg_even hl (f := fun a => avg fun y => F a * F (l y) * F (a * l y)) fun x => ?_
  show avg (fun y => F (z * x) * F (l y) * F (z * x * l y)) = _
  congr 1; funext y; rw [mul_assoc z, oF, oF]; ring

/-- An odd homomorphism splits the extension. -/
theorem split {ψ : Γ → ℝ} (hψ : SHom ψ) (oψ : ψ z = -1) : ∃ s : G →* Γ, (∀ g, p (s g) = g) ∧ ∀ g, ψ (s g) = 1 := by
  classical
  have ex : ∀ g, ∃ x, p x = g ∧ ψ x = 1 := by
    intro g
    obtain ⟨x, hx⟩ := C.surj g
    rcases hψ.1 x with h | h
    · exact ⟨x, hx, h⟩
    · exact ⟨z * x, by rw [C.pzx, hx], by rw [hψ.2, oψ, h]; norm_num⟩
  choose s h1 h2 using ex
  have uniq : ∀ a b, p a = p b → ψ a = 1 → ψ b = 1 → a = b := by
    intro a b h ha hb
    rcases C.fib h with k | k
    · exact k
    · exfalso; rw [k, hψ.2, oψ, hb] at ha; norm_num at ha
  refine ⟨MonoidHom.mk' s fun x y => ?_, h1, h2⟩
  exact uniq _ _ (by rw [map_mul, h1, h1, h1]) (h2 _) (by rw [hψ.2, h2, h2, one_mul])

end Cover
end cover

/-- Indicator. -/
noncomputable def ind (P : Prop) : ℝ := by classical exact if P then 1 else 0
theorem ind_t {P : Prop} (h : P) : ind P = 1 := by simp [ind, h]
theorem ind_f {P : Prop} (h : ¬ P) : ind P = 0 := by simp [ind, h]
theorem ind_nn (P : Prop) : 0 ≤ ind P := by
  by_cases h : P
  · rw [ind_t h]; norm_num
  · rw [ind_f h]

section maps
variable {G T : Type*} [Group G] [Finite G] [Group T]

/-- Probability that a map fails to respect a product. -/
noncomputable def dl (σ : G → T) : ℝ := avg fun x => avg fun y => ind (σ x * σ y ≠ σ (x * y))

/-- Probability that two maps differ. -/
noncomputable def et (σ φ : G → T) : ℝ := avg fun x => ind (σ x ≠ φ x)

/-- `σ` is close to a homomorphism. -/
def Good (σ : G → T) : Prop := ∃ φ : G →* T, et σ φ < 3/10

/-- The first two moments of the number of `x, y, xy` in a set. -/
theorem moments (v : G → ℝ) (c d : ℝ) :
    avg (fun x => avg fun y => c * (v x + v y + v (x * y)) + d * (v x * v y + v x * v (x * y) + v y * v (x * y)))
      = 3 * c * avg v + 3 * d * (avg v * avg v) := by
  have a1 : ∀ x : G, avg (fun y => v (x * y)) = avg v := fun x => avg_equiv (Equiv.mulLeft x) v
  have a2 : ∀ y : G, avg (fun x => v (x * y)) = avg v := fun y => avg_equiv (Equiv.mulRight y) v
  have inner : ∀ x, avg (fun y => c * (v x + v y + v (x * y)) + d * (v x * v y + v x * v (x * y) + v y * v (x * y)))
      = c * (v x + avg v + avg v) + d * (v x * avg v + v x * avg v + avg fun y => v y * v (x * y)) := by
    intro x
    rw [avg_add, avg_mul, avg_mul, avg_add, avg_add, avg_add, avg_add, avg_const, avg_mul, avg_mul, a1]
  simp only [inner]
  have last : avg (fun x => avg fun y => v y * v (x * y)) = avg v * avg v := by
    rw [avg_comm]
    have : ∀ y, avg (fun x => v y * v (x * y)) = v y * avg v := fun y => by rw [avg_mul, a2]
    simp only [this]; rw [avg_mul_right]
  rw [avg_add, avg_mul, avg_mul, avg_add, avg_add, avg_add, avg_add, avg_const, avg_mul_right, last]; ring

/-- A map close to a homomorphism to within `3/10` is much closer (inequality (11)). -/
theorem sharpen {σ : G → T} {φ : G →* T} (hd : dl σ ≤ 1/4) (he : et σ φ < 3/10) : et σ φ ≤ 11/100 := by
  have key := moments (fun x => ind (σ x ≠ φ x)) 1 (-2)
  have le : avg (fun x => avg fun y => (1:ℝ) * (ind (σ x ≠ φ x) + ind (σ y ≠ φ y) + ind (σ (x * y) ≠ φ (x * y)))
      + (-2) * (ind (σ x ≠ φ x) * ind (σ y ≠ φ y) + ind (σ x ≠ φ x) * ind (σ (x * y) ≠ φ (x * y))
        + ind (σ y ≠ φ y) * ind (σ (x * y) ≠ φ (x * y)))) ≤ dl σ := by
    unfold dl
    refine avg_mono fun x => avg_mono fun y => ?_
    have nn := ind_nn (σ x * σ y ≠ σ (x * y))
    have val : ∀ w, (σ w = φ w ∧ ind (σ w ≠ φ w) = 0) ∨ (σ w ≠ φ w ∧ ind (σ w ≠ φ w) = 1) := by
      intro w
      by_cases h : σ w = φ w
      · exact Or.inl ⟨h, ind_f (by simpa using h)⟩
      · exact Or.inr ⟨h, ind_t h⟩
    rcases val x with ⟨a, a'⟩ | ⟨a, a'⟩ <;> rcases val y with ⟨b, b'⟩ | ⟨b, b'⟩ <;>
      rcases val (x * y) with ⟨c, c'⟩ | ⟨c, c'⟩ <;> rw [a', b', c'] <;> try linarith
    · rw [ind_t (P := σ x * σ y ≠ σ (x * y)) (by rw [a, b, ← map_mul]; exact fun h => c h.symm)]; norm_num
    · rw [ind_t (P := σ x * σ y ≠ σ (x * y)) (by rw [a, c, map_mul]; exact fun h => b (mul_left_cancel h))]; norm_num
    · rw [ind_t (P := σ x * σ y ≠ σ (x * y)) (by rw [b, c, map_mul]; exact fun h => a (mul_right_cancel h))]; norm_num
  rw [key] at le
  have : avg (fun x => ind (σ x ≠ φ x)) = et σ φ := rfl
  rw [this] at le
  by_contra hc
  push Not at hc
  nlinarith [mul_pos (sub_pos.2 hc) (sub_pos.2 he)]

end maps

/-- What Sections 1 and 2 give for a map that is not close to a homomorphism: the passing pairs are read off from a window. -/
def Windowed {G : Type u} [Group G] [Finite G] (P : G → G → Prop) : Prop :=
  ∃ (Γ : Type u) (_ : Group Γ) (_ : Finite Γ) (p : Γ →* G) (z : Γ) (F : Γ → ℝ) (N : Subgroup Γ) (r : Γ) (M : ℕ),
    Cover p z ∧ Sgn F ∧ Odd' z F ∧ Window F z N r M ∧
      ∀ a b : Γ, P (p a) (p b) ↔ F a * F b * F (a * b) = 1

/-- One step up a central extension of `T`. -/
theorem lift_step {G T : Type u} [Group G] [Finite G] [Group T] [Finite T] {n k : ℕ} (hG : Nat.card G = 2 ^ n)
    (hT : Nat.card T = 2 ^ k) {T' : Type u} [Group T'] (π : T →* T') {t : T} (Cπ : ∀ x, π x = 1 ↔ x = 1 ∨ x = t)
    (sπ : Function.Surjective π) (t1 : t ≠ 1) (tt : t * t = 1) (tc : ∀ x, t * x = x * t)
    (σ : G → T) (hd : dl σ ≤ 1/4) (hg : Good fun x => π (σ x)) :
    Good σ ∨ (1/4 ≤ dl σ ∧ Windowed fun x y => σ x * σ y = σ (x * y)) := by
  classical
  obtain ⟨φ, hφ⟩ := hg
  -- the failure of `σ` dominates that of `π ∘ σ`
  have hd' : dl (fun x => π (σ x)) ≤ dl σ := by
    unfold dl
    refine avg_mono fun x => avg_mono fun y => ?_
    by_cases h : σ x * σ y = σ (x * y)
    · rw [ind_f (P := π (σ x) * π (σ y) ≠ _) (by rw [← map_mul, h]; simp)]; exact ind_nn _
    · rw [ind_t h]
      by_cases h' : π (σ x) * π (σ y) = π (σ (x * y))
      · rw [ind_f (by simpa using h')]; norm_num
      · rw [ind_t h']
  have hη := sharpen (φ := φ) (hd'.trans hd) hφ
  set η := et (fun x => π (σ x)) φ with hηd
  -- the extension
  let Γ : Subgroup (G × T) := (φ.comp (MonoidHom.fst G T)).eqLocus (π.comp (MonoidHom.snd G T))
  have mΓ : ∀ q : G × T, q ∈ Γ ↔ φ q.1 = π q.2 := fun q => Iff.rfl
  have pt : π t = 1 := (Cπ t).2 (Or.inr rfl)
  let z : Γ := ⟨(1, t), by rw [mΓ]; simp [pt]⟩
  let p : Γ →* G := (MonoidHom.fst G T).comp Γ.subtype
  have pv : ∀ x : Γ, p x = x.1.1 := fun _ => rfl
  have C : Cover p z := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro g; obtain ⟨s, hs⟩ := sπ (φ g); exact ⟨⟨(g, s), hs.symm⟩, rfl⟩
    · intro x
      constructor
      · intro h
        have h1 : x.1.1 = 1 := h
        have h2 : π x.1.2 = 1 := by have := (mΓ x.1).1 x.2; rw [h1, map_one] at this; exact this.symm
        rcases (Cπ _).1 h2 with a | a
        · left; exact Subtype.ext (Prod.ext h1 a)
        · right; exact Subtype.ext (Prod.ext h1 a)
      · rintro (rfl | rfl)
        · exact map_one p
        · rfl
    · intro h; exact t1 (congrArg (fun x : Γ => x.1.2) h)
    · exact Subtype.ext (Prod.ext (one_mul _) tt)
    · intro x; exact Subtype.ext (Prod.ext ((one_mul _).trans (mul_one _).symm) (tc _))
  obtain ⟨N0, hN0⟩ : ∃ m, Nat.card Γ = 2 ^ m := by
    have h1 : Nat.card Γ ∣ 2 ^ (n + k) := by
      rw [pow_add, ← hG, ← hT, ← Nat.card_prod]; exact Subgroup.card_subgroup_dvd_card Γ
    obtain ⟨m, _, h⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h1; exact ⟨m, h⟩
  -- the section
  have exl : ∀ g, ∃ x : Γ, p x = g ∧ (π (σ g) = φ g → x.1.2 = σ g) := by
    intro g
    by_cases h : π (σ g) = φ g
    · exact ⟨⟨(g, σ g), h.symm⟩, rfl, fun _ => rfl⟩
    · obtain ⟨x, hx⟩ := C.surj g; exact ⟨x, hx, fun k => absurd k h⟩
  choose l hl hls using exl
  let v : G → ℝ := fun g => ind (π (σ g) ≠ φ g)
  have v01 : ∀ g, (π (σ g) = φ g ∧ v g = 0) ∨ (π (σ g) ≠ φ g ∧ v g = 1) := by
    intro g
    by_cases h : π (σ g) = φ g
    · exact Or.inl ⟨h, ind_f (by simpa using h)⟩
    · exact Or.inr ⟨h, ind_t h⟩
  have av : avg v = η := rfl
  have η0 : 0 ≤ η := avg_nonneg fun x => ind_nn _
  let c : ℝ → G → ℝ := fun e g => if π (σ g) = φ g then 1 else e
  let F : ℝ → Γ → ℝ := fun e x => c e (p x) * if x = l (p x) then 1 else -1
  have sF : ∀ e, (e = 1 ∨ e = -1) → Sgn (F e) := by
    intro e he x
    simp only [F, c]
    rcases he with r | r <;> split_ifs <;> simp [r]
  have oF : ∀ e, Odd' z (F e) := by
    intro e x
    simp only [F, C.pzx]
    by_cases h : x = l (p x)
    · have : z * x ≠ l (p x) := by rw [← h]; intro k; exact C.z1 (mul_eq_right.1 k)
      rw [if_pos h, if_neg this]; ring
    · have : z * x = l (p x) := by
        rcases C.fib (show p x = p (l (p x)) by rw [hl]) with k | k
        · exact absurd k h
        · conv_lhs => rw [k]
          rw [← mul_assoc, C.zz, one_mul]
      rw [if_neg h, if_pos this]; ring
  have Fl : ∀ e g, F e (l g) = c e g := by intro e g; simp only [F, hl, if_true, mul_one]
  let θ : G → G → ℝ := fun x y => if l x * l y = l (x * y) then 1 else -1
  have Fll : ∀ e x y, F e (l x * l y) = c e (x * y) * θ x y := by
    intro e x y; simp only [F, θ, map_mul, hl]
  have tF : ∀ e, tri (F e) (F e) (F e) = avg fun x => avg fun y => c e x * c e y * (c e (x * y) * θ x y) := by
    intro e; rw [C.tri_even hl (oF e)]; simp only [Fl, Fll]
  have θ1 : ∀ x y, -1 ≤ θ x y ∧ θ x y ≤ 1 := by intro x y; simp only [θ]; split_ifs <;> norm_num
  -- off `V` the test of `F` is the test of `σ`
  have θσ : ∀ x y, π (σ x) = φ x → π (σ y) = φ y → π (σ (x * y)) = φ (x * y) →
      θ x y = 1 - 2 * ind (σ x * σ y ≠ σ (x * y)) := by
    intro x y hx hy hxy
    have : l x * l y = l (x * y) ↔ σ x * σ y = σ (x * y) := by
      rw [← hls x hx, ← hls y hy, ← hls (x * y) hxy]
      constructor
      · intro h; exact congrArg (fun q : Γ => q.1.2) h
      · intro h; refine Subtype.ext (Prod.ext ?_ h)
        show p (l x) * p (l y) = p (l (x * y)); rw [hl, hl, hl]
    by_cases h : σ x * σ y = σ (x * y)
    · simp only [θ]; rw [if_pos (this.2 h), ind_f (by simpa using h)]; ring
    · simp only [θ]; rw [if_neg (fun k => h (this.1 k)), ind_t h]; ring
  -- a homomorphism close to `F` gives one close to `σ`
  have good : ∀ e, (e = 1 ∨ e = -1) → ∀ ψ : Γ → ℝ, SHom ψ → ψ z = -1 → 7/10 < cor (F e) ψ → Good σ := by
    intro e he ψ hψ oψ hc
    obtain ⟨s, s1, s2⟩ := C.split hψ oψ
    refine ⟨((MonoidHom.snd G T).comp Γ.subtype).comp s, ?_⟩
    have ce : cor (F e) ψ = avg fun g => c e g * ψ (l g) := by
      unfold cor
      rw [C.avg_even hl (f := fun x => F e x * ψ x) (fun x => by rw [oF e, hψ.2, oψ]; ring)]
      simp only [Fl]
    have pw : ∀ g, ind (σ g ≠ (((MonoidHom.snd G T).comp Γ.subtype).comp s) g) ≤ 1/2 - 1/2 * (c e g * ψ (l g)) + v g := by
      intro g
      have b : ind (σ g ≠ (((MonoidHom.snd G T).comp Γ.subtype).comp s) g) ≤ 1 := by
        by_cases h : (σ g ≠ (((MonoidHom.snd G T).comp Γ.subtype).comp s) g)
        · rw [ind_t h]
        · rw [ind_f h]; norm_num
      rcases v01 g with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h']
      · have cg : c e g = 1 := if_pos h
        rw [cg]
        rcases hψ.1 (l g) with k | k
        · rw [k, ind_f]; · norm_num
          have : l g = s g := by
            rcases C.fib (show p (l g) = p (s g) by rw [hl, s1]) with q | q
            · exact q
            · exfalso; rw [q, hψ.2, oψ, s2] at k; norm_num at k
          intro q; apply q; show σ g = (s g).1.2; rw [← this, hls g h]
        · rw [k]; linarith
      · have : c e g * ψ (l g) ≤ 1 := by
          have : c e g = e := if_neg h
          rw [this]; rcases he with r | r <;> rcases hψ.1 (l g) with q | q <;> rw [r, q] <;> norm_num
        linarith
    have := avg_mono pw
    rw [avg_add, avg_sub, avg_const, avg_mul, ← ce, av] at this
    show avg _ < _; linarith
  have sqb : ∀ x : ℝ, 1 ≤ 2 * (x * x) → 7/10 < |x| := by
    intro x hx; rw [← abs_mul_abs_self] at hx; nlinarith [abs_nonneg x]
  rcases η0.eq_or_lt with h0 | hpos
  · -- `π ∘ σ = φ`
    have all : ∀ g, π (σ g) = φ g := by
      intro g
      have := avg_eq_zero (fun x => ind_nn (π (σ x) ≠ φ x)) h0.symm g
      by_contra h; rw [ind_t h] at this; norm_num at this
    have c1 : ∀ g, c 1 g = 1 := fun g => if_pos (all g)
    have t1' : tri (F 1) (F 1) (F 1) = 1 - 2 * dl σ := by
      rw [tF]; simp only [c1, one_mul]
      have : ∀ x y, θ x y = 1 - 2 * ind (σ x * σ y ≠ σ (x * y)) := fun x y => θσ x y (all _) (all _) (all _)
      simp only [this]
      unfold dl; rw [← avg_mul, ← avg_const (α := G) 1, ← avg_sub]
      congr 1; funext x; rw [avg_sub, avg_const, avg_const, avg_mul]
    by_cases hn : Near (F 1) z
    · left
      obtain ⟨ψ, hψ, oψ, hc⟩ := hn
      refine good 1 (Or.inl rfl) ψ hψ oψ ?_
      have b := sqb _ hc
      have b1 := cor_le_one (sF 1 (Or.inl rfl)) hψ.1
      have : 0 < cor (F 1) ψ := by
        by_contra hneg
        have h := (lemma1_tri (sF 1 (Or.inl rfl)) (sF 1 (Or.inl rfl)) (sF 1 (Or.inl rfl)) hψ).1
        unfold Bd at h
        rw [t1', abs_of_nonpos (not_lt.1 hneg), abs_mul_self] at h
        rw [abs_of_nonpos (not_lt.1 hneg)] at b b1
        nlinarith
      rwa [abs_of_pos this] at b
    · right
      obtain ⟨e1, e2⟩ := extremal hN0 C.zz C.zc (sF 1 (Or.inl rfl)) (oF 1) hn
      rw [t1'] at e1 e2
      refine ⟨by linarith, ?_⟩
      obtain ⟨N, r, M, W⟩ := e2 (by linarith)
      refine ⟨Γ, inferInstance, inferInstance, p, z, F 1, N, r, M, C, sF 1 (Or.inl rfl), oF 1, W, ?_⟩
      -- the test does not depend on the lifts
      have inv : ∀ a b : Γ, F 1 a * F 1 b * F 1 (a * b) = θ (p a) (p b) := by
        intro a b
        have base : F 1 (l (p a)) * F 1 (l (p b)) * F 1 (l (p a) * l (p b)) = θ (p a) (p b) := by
          rw [Fl, Fl, Fll, c1, c1, c1]; ring
        have oL : ∀ a b : Γ, F 1 (z * a) * F 1 b * F 1 (z * a * b) = F 1 a * F 1 b * F 1 (a * b) := by
          intro a b; rw [mul_assoc z, oF, oF]; ring
        have oR : ∀ a b : Γ, F 1 a * F 1 (z * b) * F 1 (a * (z * b)) = F 1 a * F 1 b * F 1 (a * b) := by
          intro a b; rw [← mul_assoc a, ← C.zc a, mul_assoc z, oF, oF]; ring
        rw [← base]
        generalize hu : l (p a) = u
        generalize hw : l (p b) = w
        have ha : a = u ∨ a = z * u := C.fib (by rw [← hu, hl])
        have hb : b = w ∨ b = z * w := C.fib (by rw [← hw, hl])
        rcases ha with h | h <;> rcases hb with h' | h' <;> rw [h, h']
        · rw [oR]
        · rw [oL]
        · rw [oL, oR]
      intro a b
      rw [inv, θσ _ _ (all _) (all _) (all _)]
      by_cases h : σ (p a) * σ (p b) = σ (p a * p b)
      · rw [ind_f (by simpa using h)]; simpa using h
      · rw [ind_t h]; constructor
        · intro k; exact absurd k h
        · intro k; norm_num at k
  · -- two opposite choices of sign over `V`
    left
    have sum : 1 < tri (F 1) (F 1) (F 1) + tri (F (-1)) (F (-1)) (F (-1)) := by
      have m := moments v 2 (-8)
      rw [av] at m
      have le : 2 * (1 - 2 * dl σ) + (3 * 2 * η + 3 * (-8) * (η * η)) ≤
          tri (F 1) (F 1) (F 1) + tri (F (-1)) (F (-1)) (F (-1)) := by
        rw [← m, tF, tF]
        have e1 : 2 * (1 - 2 * dl σ) = avg fun x => avg fun y => 2 * (1 - 2 * ind (σ x * σ y ≠ σ (x * y))) := by
          have : ∀ x, avg (fun y => 2 * (1 - 2 * ind (σ x * σ y ≠ σ (x * y)))) = 2 * (1 - 2 * avg fun y => ind (σ x * σ y ≠ σ (x * y))) := by
            intro x; rw [avg_mul, avg_sub, avg_const, avg_mul]
          simp only [this]; rw [avg_mul, avg_sub, avg_const, avg_mul]; rfl
        rw [e1, ← avg_add, ← avg_add]
        refine avg_mono fun x => ?_
        rw [← avg_add, ← avg_add]
        refine avg_mono fun y => ?_
        have dn := ind_nn (σ x * σ y ≠ σ (x * y))
        obtain ⟨θa, θb⟩ := θ1 x y
        -- exactly one of the three in `V` makes `σ` fail
        have fail : ¬ (π (σ x) * π (σ y) = π (σ (x * y))) → ind (σ x * σ y ≠ σ (x * y)) = 1 := by
          intro h; apply ind_t; intro k; exact h (by rw [← map_mul, k])
        rcases v01 x with ⟨a, a'⟩ | ⟨a, a'⟩ <;> rcases v01 y with ⟨b, b'⟩ | ⟨b, b'⟩ <;>
          rcases v01 (x * y) with ⟨d, d'⟩ | ⟨d, d'⟩ <;> simp only [c, a, b, d, a', b', d', if_true, if_false]
        · rw [θσ x y a b d]; linarith
        · rw [fail (by rw [a, b, ← map_mul]; exact fun k => d k.symm)]; linarith
        · rw [fail (by rw [a, d, map_mul]; exact fun k => b (mul_left_cancel k))]; linarith
        · linarith
        · rw [fail (by rw [b, d, map_mul]; exact fun k => a (mul_right_cancel k))]; linarith
        · linarith
        · linarith
        · linarith
      nlinarith
    have : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ 1/2 < tri (F e) (F e) (F e) := by
      by_cases h : 1/2 < tri (F 1) (F 1) (F 1)
      · exact ⟨1, Or.inl rfl, h⟩
      · exact ⟨-1, Or.inr rfl, by linarith⟩
    obtain ⟨e, he, ht⟩ := this
    obtain ⟨ψ, hψ, oψ, q, -, -, pos⟩ := three_functions hN0 C.zz C.zc (sF e he) (sF e he) (sF e he) (oF e) (oF e) (oF e) ht
    refine good e he ψ hψ oψ ?_
    rw [abs_mul_self] at q
    have b := sqb _ (by linarith : 1 ≤ 2 * (cor (F e) ψ * cor (F e) ψ))
    have : 0 < cor (F e) ψ := by
      by_contra hneg
      have := mul_nonneg (neg_nonneg.2 (not_lt.1 hneg)) (mul_self_nonneg (cor (F e) ψ)); linarith
    rwa [abs_of_pos this] at b

/-- **Section 3.** A map from a 2-group to a 2-group that fails on at most a quarter of the pairs is close to a homomorphism, or
fails on exactly a quarter, given by a window. -/
theorem quarter {G : Type u} [Group G] [Finite G] {n : ℕ} (hG : Nat.card G = 2 ^ n) (k : ℕ) :
    ∀ (T : Type u) [Group T] [Finite T], Nat.card T = 2 ^ k → ∀ σ : G → T, dl σ ≤ 1/4 →
      Good σ ∨ (1/4 ≤ dl σ ∧ Windowed fun x y => σ x * σ y = σ (x * y)) := by
  induction k with
  | zero =>
    intro T _ _ hT σ _
    left
    have : Subsingleton T := (Nat.card_eq_one_iff_unique.1 (by simpa using hT)).1
    refine ⟨1, ?_⟩
    have : ∀ x, ind (σ x ≠ (1 : G →* T) x) = 0 := fun x => ind_f (by simpa using Subsingleton.elim _ _)
    unfold et; simp only [this]; rw [avg_const]; norm_num
  | succ k ih =>
    intro T _ _ hT σ hd
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    -- a central involution
    have pT : IsPGroup 2 T := IsPGroup.of_card hT
    haveI : Nontrivial T := Finite.one_lt_card_iff_nontrivial.1 (by rw [hT]; exact Nat.one_lt_two_pow (Nat.succ_ne_zero k))
    haveI := pT.center_nontrivial
    obtain ⟨m, hm0, hm⟩ := (pT.to_subgroup (Subgroup.center T)).nontrivial_iff_card.1 inferInstance
    obtain ⟨t', ht'⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center T) 2 (by rw [hm]; exact dvd_pow_self 2 hm0.ne')
    let t : T := t'
    have ot : orderOf t = 2 := by rw [← ht']; exact Subgroup.orderOf_coe t'
    have tt : t * t = 1 := by have := pow_orderOf_eq_one t; rwa [ot, pow_two] at this
    have t1 : t ≠ 1 := by intro h; rw [h, orderOf_one] at ot; norm_num at ot
    have tc : ∀ x, t * x = x * t := fun x => ((Subgroup.mem_center_iff.1 t'.2) x).symm
    let Z := Subgroup.zpowers t
    haveI nZ : Z.Normal := by
      constructor
      rintro a ⟨j, rfl⟩ g
      refine ⟨j, ?_⟩
      have : Commute t g := tc g
      show t ^ j = g * t ^ j * g⁻¹
      rw [← (this.zpow_left j).eq, mul_inv_cancel_right]
    have mZ : ∀ x, x ∈ Z ↔ x = 1 ∨ x = t := by
      intro x
      constructor
      · rintro ⟨j, rfl⟩
        rcases Int.even_or_odd' j with ⟨i, rfl | rfl⟩
        · left; show t ^ (2 * i) = 1; rw [zpow_mul, show t ^ (2:ℤ) = 1 by rw [zpow_two, tt], one_zpow]
        · right; show t ^ (2 * i + 1) = t; rw [zpow_add_one, zpow_mul, show t ^ (2:ℤ) = 1 by rw [zpow_two, tt], one_zpow, one_mul]
      · rintro (rfl | rfl)
        · exact Z.one_mem
        · exact Subgroup.mem_zpowers _
    have cZ : Nat.card Z = 2 := by rw [Nat.card_zpowers, ot]
    have cQ : Nat.card (T ⧸ Z) = 2 ^ k := by
      have := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
      rw [hT, cZ, pow_succ] at this; exact (Nat.eq_of_mul_eq_mul_right (by norm_num) this).symm
    let π := QuotientGroup.mk' Z
    have Cπ : ∀ x, π x = 1 ↔ x = 1 ∨ x = t := fun x => by rw [← mZ]; exact QuotientGroup.eq_one_iff x
    have hd' : dl (fun x => π (σ x)) ≤ dl σ := by
      unfold dl
      refine avg_mono fun x => avg_mono fun y => ?_
      by_cases h : σ x * σ y = σ (x * y)
      · rw [ind_f (P := π (σ x) * π (σ y) ≠ _) (by rw [← map_mul, h]; simp)]; exact ind_nn _
      · rw [ind_t h]
        by_cases h' : π (σ x) * π (σ y) = π (σ (x * y))
        · rw [ind_f (by simpa using h')]; norm_num
        · rw [ind_t h']
    rcases ih (T ⧸ Z) cQ (fun x => π (σ x)) (hd'.trans hd) with h | ⟨h1, h2⟩
    · exact lift_step hG hT π Cπ (QuotientGroup.mk'_surjective Z) t1 tt tc σ hd h
    · right
      refine ⟨h1.trans hd', ?_⟩
      -- the two failure sets have the same size and one contains the other
      have eq : ∀ x y, π (σ x) * π (σ y) = π (σ (x * y)) ↔ σ x * σ y = σ (x * y) := by
        have nn : ∀ x y, 0 ≤ ind (σ x * σ y ≠ σ (x * y)) - ind (π (σ x) * π (σ y) ≠ π (σ (x * y))) := by
          intro x y
          by_cases h : σ x * σ y = σ (x * y)
          · rw [ind_f (P := π (σ x) * π (σ y) ≠ _) (by rw [← map_mul, h]; simp)]; have := ind_nn (σ x * σ y ≠ σ (x * y)); linarith
          · rw [ind_t h]
            by_cases h' : π (σ x) * π (σ y) = π (σ (x * y))
            · rw [ind_f (by simpa using h')]; norm_num
            · rw [ind_t h']; norm_num
        have z0 : avg (fun x => avg fun y => ind (σ x * σ y ≠ σ (x * y)) - ind (π (σ x) * π (σ y) ≠ π (σ (x * y)))) = 0 := by
          have : ∀ x, avg (fun y => ind (σ x * σ y ≠ σ (x * y)) - ind (π (σ x) * π (σ y) ≠ π (σ (x * y))))
            = avg (fun y => ind (σ x * σ y ≠ σ (x * y))) - avg fun y => ind (π (σ x) * π (σ y) ≠ π (σ (x * y))) := fun x => avg_sub _ _
          simp only [this]; rw [avg_sub]
          show dl σ - dl (fun x => π (σ x)) = 0; linarith
        intro x y
        have a := avg_eq_zero (fun x => avg_nonneg fun y => nn x y) z0 x
        have b := avg_eq_zero (fun y => nn x y) a y
        constructor
        · intro h; by_contra h'; rw [ind_t h', ind_f (by simpa using h)] at b; norm_num at b
        · intro h; rw [← map_mul, h]
      obtain ⟨Γ, i1, i2, p, z, F, N, r, M, a, b, c, d, e⟩ := h2
      exact ⟨Γ, i1, i2, p, z, F, N, r, M, a, b, c, d, fun x y => by rw [← e]; exact (eq _ _).symm⟩

/-- A bijection close to a homomorphism makes the groups isomorphic. -/
theorem iso_of_good {G T : Type u} [Group G] [Finite G] [Group T] (σ : G ≃ T) (h : Good σ) : Nonempty (G ≃* T) := by
  obtain ⟨φ, hφ⟩ := h
  have inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro k hk
    by_contra hne
    have pw : ∀ x, (1:ℝ) ≤ ind (σ x ≠ φ x) + ind (σ (k * x) ≠ φ (k * x)) := by
      intro x
      by_cases a : σ x = φ x
      · have b : σ (k * x) ≠ φ (k * x) := by
          intro b; rw [map_mul φ, hk, one_mul, ← a] at b
          exact hne (mul_eq_right.1 (σ.injective b))
        rw [ind_t b]; have := ind_nn (σ x ≠ φ x); linarith
      · rw [ind_t a]; have := ind_nn (σ (k * x) ≠ φ (k * x)); linarith
    have := avg_mono pw
    have q : avg (fun x => ind (σ (k * x) ≠ φ (k * x))) = avg fun x => ind (σ x ≠ φ x) :=
      avg_equiv (Equiv.mulLeft k) (fun x => ind (σ x ≠ φ x))
    rw [avg_const, avg_add, q] at this
    have e : avg (fun x => ind (σ x ≠ φ x)) = et σ φ := rfl
    rw [e] at this; linarith
  haveI : Finite T := Finite.of_equiv G σ
  have bij : Function.Bijective φ := (Nat.bijective_iff_injective_and_card φ).2 ⟨inj, Nat.card_congr σ⟩
  exact ⟨MulEquiv.ofBijective φ bij⟩

end DQ
