import CdTwo.Complex

/-!
The count, made on the cubes of `X n` itself: `count` says
`2 S + V < E + 3 C` for odd `n > 2 ^ 64`.
-/

open Finset

namespace CdTwo

open Lab Cell

variable {n : ℕ}

instance [NeZero n] : Fintype (Lab n) :=
  Fintype.ofEquiv (Bool × Bool × Bool × ZMod n)
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
      invFun := fun x => (x.a, x.b, x.r, x.u)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

instance [NeZero n] : Fintype (Cell n) :=
  Fintype.ofEquiv (Bool × Lab n ⊕ Bool × Lab n × Lab n)
    { toFun := fun s => match s with | .inl p => .v p.1 p.2 | .inr p => .e p.1 p.2.1 p.2.2
      invFun := fun c => match c with | .v σ x => .inl (σ, x) | .e σ x y => .inr (σ, x, y)
      left_inv := by rintro (_ | _) <;> rfl
      right_inv := by rintro (_ | _) <;> rfl }

open Classical in
noncomputable instance [NeZero n] : Fintype (X n).Cube :=
  inferInstanceAs (Fintype {c : Fin 3 → Cell n // (∀ i, (c i).ok) ∧ VC c})

/-- The number of cubes of dimension `k`. -/
noncomputable def cnt (n : ℕ) [NeZero n] (k : ℕ) : ℕ :=
  Fintype.card {c : (X n).Cube // ((X n).col c).card = k}

/-! ### Neighbours with a prescribed bit -/

/-- The three bits. -/
abbrev Bits := Bool × Bool × Bool

/-- The bits of a label. -/
def bit (x : Lab n) : Bits := (x.a, x.b, x.r)

/-- Adjacency in `T` between a left and a right label, in either orientation. -/
def Tb (x y : Bits) : Bool := (x.2.2 == y.2.2 && x.1 == y.1) || (x.2.2 != y.2.2 && x.2.1 == y.2.1)

/-- The bits of the right neighbour in matching `t`. -/
def rb (x : Bits) (s : Bool) (t : Fin 4) : Bits :=
  (if t = 0 then x.1 else !x.1, if t = 1 then x.2.1 else !x.2.1, s)

/-- `2 + 2 [a ≠ a'] + 2 [b ≠ b']`. -/
def wt (x x' : Bits) : ℕ := 2 + (if x.1 = x'.1 then 0 else 2) + if x.2.1 = x'.2.1 then 0 else 2

/-- Choices for a new right label: joined to `x` in `Γ` and to `x'` in `T`. -/
abbrev PA (x x' : Lab n) := {y : Lab n // Γ x y ∧ Tb (bit x') (bit y) = true}

/-- Choices for a new left label: joined to `y'` in `Γ` and to `y` in `T`. -/
abbrev PB (y y' : Lab n) := {x : Lab n // Γ x y' ∧ Tb (bit x) (bit y) = true}

/-- The right neighbour of `x` in matching `t` with third bit `s`. -/
def rn (x : Lab n) (s : Bool) (t : Fin 4) : Lab n :=
  ⟨(rb (bit x) s t).1, (rb (bit x) s t).2.1, s, x.u + sh n x.a x.b x.r s t⟩

/-- The left neighbour of `y` in matching `t` with third bit `r`. -/
def ln (y : Lab n) (r : Bool) (t : Fin 4) : Lab n :=
  ⟨(rb (bit y) r t).1, (rb (bit y) r t).2.1, r,
    y.u - sh n (rb (bit y) r t).1 (rb (bit y) r t).2.1 r y.r t⟩

lemma Γ_iff (x y : Lab n) :
    Γ x y ↔ ∃ t : Fin 4, (t = 2 → x.u ≠ 0) ∧ y = rn x y.r t := by
  rcases x with ⟨a, b, r, u⟩; rcases y with ⟨c, d, s, v⟩
  simp only [Γ, rn, rb, bit, Lab.mk.injEq]
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, ⟨h3, h4⟩ | h3⟩)
    · exact ⟨0, by simp, by simp [h1, h2, h3]⟩
    · exact ⟨1, by simp, by simp [h1, h2, h3]⟩
    · exact ⟨2, by simp [h4], by simp [h1, h2, h3]⟩
    · exact ⟨3, by simp, by simp [h1, h2, h3]⟩
  · rintro ⟨t, h0, h1, h2, -, h3⟩
    fin_cases t
    · left; simpa [h1, h2] using h3
    · right; left; simpa [h1, h2] using h3
    · right; right; simp at h0; simp [h1, h2, h0]; left; simpa using h3
    · right; right; simp [h1, h2]; right; simpa using h3

lemma rn_ln (x y : Lab n) (t : Fin 4) : y = rn x y.r t ↔ x = ln y x.r t := by
  rcases x with ⟨a, b, r, u⟩; rcases y with ⟨c, d, s, v⟩
  simp only [rn, ln, rb, bit, Lab.mk.injEq, eq_sub_iff_add_eq]
  fin_cases t <;> simp <;>
    · constructor
      · rintro ⟨rfl, rfl, rfl⟩; simp
      · rintro ⟨rfl, rfl, h⟩; simp [← h]

lemma sh_ne (hn : Odd n) (hn1 : 1 < n) (a b r s : Bool) : sh n a b r s 2 ≠ sh n a b r s 3 := by
  intro h
  have := sh_step (n := n) a b r s
  rw [← h, sub_self] at this
  have hu := sh_unit hn a b r s 2
  rw [← this] at hu
  have : Fact (1 < n) := ⟨hn1⟩
  exact not_isUnit_zero hu

lemma rn_inj (hn : Odd n) (hn1 : 1 < n) (x : Lab n) {s s' : Bool} {t t' : Fin 4}
    (h : rn x s t = rn x s' t') : s = s' ∧ t = t' := by
  have h1 := congrArg Lab.a h
  have h2 := congrArg Lab.b h
  have h3 : s = s' := congrArg Lab.r h
  subst h3
  have h4 : x.u + sh n x.a x.b x.r s t = x.u + sh n x.a x.b x.r s t' := congrArg Lab.u h
  have h4 := add_left_cancel h4
  have ne := sh_ne hn hn1 x.a x.b x.r s
  refine ⟨rfl, ?_⟩
  simp only [rn, rb, bit] at h1 h2
  fin_cases t <;> fin_cases t' <;> simp at h1 h2 h4 ⊢ <;> first
    | exact ne h4
    | exact ne h4.symm

lemma ln_inj (hn : Odd n) (hn1 : 1 < n) (y : Lab n) {r r' : Bool} {t t' : Fin 4}
    (h : ln y r t = ln y r' t') : r = r' ∧ t = t' := by
  have h1 := congrArg Lab.a h
  have h2 := congrArg Lab.b h
  have h3 : r = r' := congrArg Lab.r h
  subst h3
  have h4 : y.u - sh n (rb (bit y) r t).1 (rb (bit y) r t).2.1 r y.r t =
    y.u - sh n (rb (bit y) r t').1 (rb (bit y) r t').2.1 r y.r t' := congrArg Lab.u h
  have h4 := sub_right_injective h4
  have ne := sh_ne hn hn1 (!y.a) (!y.b) r y.r
  refine ⟨rfl, ?_⟩
  simp only [ln, rb, bit] at h1 h2 h4
  fin_cases t <;> fin_cases t' <;> simp at h1 h2 h4 ⊢ <;> first
    | exact ne h4
    | exact ne h4.symm

section bounds

variable [NeZero n]

open Classical in
noncomputable instance (x x' : Lab n) : Fintype (PA x x') := inferInstanceAs (Fintype {y // _})
open Classical in
noncomputable instance (x x' : Lab n) : Fintype (PB x x') := inferInstanceAs (Fintype {y // _})

/-- Matchings allowed by the bits. -/
abbrev OkA (x x' : Bits) := {p : Bool × Fin 4 // Tb x' (rb x p.1 p.2) = true}
abbrev OkB (y y' : Bits) := {p : Bool × Fin 4 // Tb (rb y' p.1 p.2) y = true}

lemma okA_card : ∀ x x' : Bits, Fintype.card (OkA x x') = wt x x' := by decide
lemma okB_card : ∀ y y' : Bits, Fintype.card (OkB y y') = wt y y' := by decide
lemma okA_two : ∀ x x' : Bits, 2 ≤ Fintype.card {p : OkA x x' // p.1.2 ≠ 2} := by decide
lemma okB_two : ∀ x x' : Bits, 2 ≤ Fintype.card {p : OkB x x' // p.1.2 ≠ 2} := by decide

lemma PA_le (x x' : Lab n) : Fintype.card (PA x x') ≤ wt (bit x) (bit x') := by
  rw [← okA_card]
  have ex : ∀ y : PA x x', ∃ p : OkA (bit x) (bit x'), y.1 = rn x p.1.1 p.1.2 := by
    rintro ⟨y, h, hT⟩
    obtain ⟨t, -, ht⟩ := (Γ_iff x y).mp h
    refine ⟨⟨(y.r, t), ?_⟩, ht⟩
    rw [ht] at hT; exact hT
  choose f hf using ex
  exact Fintype.card_le_of_injective f fun _ _ h => Subtype.ext (by rw [hf, hf, h])

lemma PB_le (y y' : Lab n) : Fintype.card (PB y y') ≤ wt (bit y) (bit y') := by
  rw [← okB_card]
  have ex : ∀ x : PB y y', ∃ p : OkB (bit y) (bit y'), x.1 = ln y' p.1.1 p.1.2 := by
    rintro ⟨x, h, hT⟩
    obtain ⟨t, -, ht⟩ := (Γ_iff x y').mp h
    have ht := (rn_ln x y' t).mp ht
    refine ⟨⟨(x.r, t), ?_⟩, ht⟩
    rw [ht] at hT; exact hT
  choose f hf using ex
  exact Fintype.card_le_of_injective f fun _ _ h => Subtype.ext (by rw [hf, hf, h])

lemma PA_ge (hn : Odd n) (hn1 : 1 < n) (x x' : Lab n) (hx : x.u ≠ 0) :
    wt (bit x) (bit x') ≤ Fintype.card (PA x x') := by
  rw [← okA_card]
  let f : OkA (bit x) (bit x') → PA x x' := fun p =>
    ⟨rn x p.1.1 p.1.2, (Γ_iff _ _).mpr ⟨p.1.2, fun _ => hx, rfl⟩, p.2⟩
  refine Fintype.card_le_of_injective f fun p p' h => ?_
  obtain ⟨h1, h2⟩ := rn_inj hn hn1 x (congrArg Subtype.val h)
  exact Subtype.ext (Prod.ext h1 h2)

lemma PA_two (hn : Odd n) (hn1 : 1 < n) (x x' : Lab n) : 2 ≤ Fintype.card (PA x x') := by
  refine (okA_two (bit x) (bit x')).trans ?_
  let f : {p : OkA (bit x) (bit x') // p.1.2 ≠ 2} → PA x x' := fun p =>
    ⟨rn x p.1.1.1 p.1.1.2, (Γ_iff _ _).mpr ⟨p.1.1.2, fun h => absurd h p.2, rfl⟩, p.1.2⟩
  refine Fintype.card_le_of_injective f fun p p' h => ?_
  obtain ⟨h1, h2⟩ := rn_inj hn hn1 x (congrArg Subtype.val h)
  exact Subtype.ext (Subtype.ext (Prod.ext h1 h2))

lemma PB_two (hn : Odd n) (hn1 : 1 < n) (y y' : Lab n) : 2 ≤ Fintype.card (PB y y') := by
  refine (okB_two (bit y) (bit y')).trans ?_
  let f : {p : OkB (bit y) (bit y') // p.1.2 ≠ 2} → PB y y' := fun p =>
    ⟨ln y' p.1.1.1 p.1.1.2, (Γ_iff _ _).mpr ⟨p.1.1.2, fun h => absurd h p.2,
      (rn_ln _ _ _).mpr rfl⟩, p.1.2⟩
  refine Fintype.card_le_of_injective f fun p p' h => ?_
  obtain ⟨h1, h2⟩ := ln_inj hn hn1 y' (congrArg Subtype.val h)
  exact Subtype.ext (Subtype.ext (Prod.ext h1 h2))

end bounds

/-! ### Edge cells -/

/-- The edge of `T` between a left label `x` and a right label `y`. -/
def ed (x y : Lab n) : Cell n := if x.r = y.r then .e false x y else .e true y x

lemma ed_isE (x y : Lab n) : (ed x y).isE = true := by unfold ed; split_ifs <;> rfl

lemma ed_has (x y : Lab n) (τ : Bool) (z : Lab n) :
    (ed x y).Has τ z ↔ (τ = false ∧ z = x) ∨ (τ = true ∧ z = y) := by
  unfold ed; split_ifs <;> cases τ <;> simp [Has]

lemma ed_ok {x y : Lab n} (h : Tb (bit x) (bit y) = true) : (ed x y).ok := by
  unfold ed
  simp only [Tb, bit, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  split_ifs with hr
  · rcases h with h | h
    · exact ⟨hr, h.2⟩
    · exact absurd hr h.1
  · rcases h with h | h
    · exact absurd h.1 hr
    · refine ⟨?_, h.2.symm⟩
      revert hr; cases x.r <;> cases y.r <;> simp

lemma ed_inj {x y x' y' : Lab n} (h : ed x y = ed x' y') : x = x' ∧ y = y' := by
  constructor
  · have : (ed x' y').Has false x := by rw [← h, ed_has]; simp
    rw [ed_has] at this; simpa using this
  · have : (ed x' y').Has true y := by rw [← h, ed_has]; simp
    rw [ed_has] at this; simpa using this

lemma eq_ed {c : Cell n} (hE : c.isE = true) (ho : c.ok) :
    ∃ x y, c = ed x y ∧ Tb (bit x) (bit y) = true := by
  cases c with
  | v => simp [isE] at hE
  | e σ x y =>
    cases σ
    · obtain ⟨h1, h2⟩ : x.r = y.r ∧ x.a = y.a := ho
      exact ⟨x, y, by simp [ed, h1], by simp [Tb, bit, h1, h2]⟩
    · obtain ⟨h1, h2⟩ : x.r = !y.r ∧ x.b = y.b := ho
      exact ⟨y, x, by simp [ed, h1], by simp [Tb, bit, h1, h2]⟩

lemma v_has (σ τ : Bool) (x z : Lab n) : (Cell.v σ x).Has τ z ↔ σ = τ ∧ z = x := Iff.rfl

/-! ### Sums over labels -/

section sums

variable [NeZero n]

/-- Labels are bits and a cyclic coordinate. -/
def split3 : (Fin 3 → Lab n) ≃ (Fin 3 → Bits) × (Fin 3 → ZMod n) where
  toFun x := (fun i => bit (x i), fun i => (x i).u)
  invFun p := fun i => ⟨(p.1 i).1, (p.1 i).2.1, (p.1 i).2.2, p.2 i⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma card_lab : Fintype.card (Lab n) = 8 * n := by
  have : Fintype.card (Lab n) = Fintype.card (Bool × Bool × Bool × ZMod n) :=
    Fintype.card_congr (Equiv.symm
      { toFun := fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
        invFun := fun x => (x.a, x.b, x.r, x.u)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })
  rw [this]; simp [Fintype.card_prod, ZMod.card]; ring

lemma sum_bits (F : (Fin 3 → Bits) → ℕ) :
    ∑ x : Fin 3 → Lab n, F (fun i => bit (x i)) = n ^ 3 * ∑ β, F β := by
  rw [← (split3 (n := n)).symm.sum_comp, Fintype.sum_prod_type]
  have : ∀ β : Fin 3 → Bits, ∑ u : Fin 3 → ZMod n,
      F (fun i => bit ((split3 (n := n)).symm (β, u) i)) = n ^ 3 * F β := by
    intro β
    have e : ∀ u : Fin 3 → ZMod n, (fun i => bit ((split3 (n := n)).symm (β, u) i)) = β :=
      fun u => rfl
    simp only [e, sum_const, card_univ, Fintype.card_pi, ZMod.card, prod_const, Fintype.card_fin,
      smul_eq_mul]
  simp only [this, mul_sum]

lemma sum_bits_ne (F : (Fin 3 → Bits) → ℕ) (f : (Fin 3 → Lab n) → ℕ)
    (hf : ∀ x, (∀ i, (x i).u ≠ 0) → F (fun i => bit (x i)) ≤ f x) :
    (n - 1) ^ 3 * ∑ β, F β ≤ ∑ x, f x := by
  classical
  rw [← (split3 (n := n)).symm.sum_comp, Fintype.sum_prod_type, mul_sum]
  refine sum_le_sum fun β _ => ?_
  let S : Finset (Fin 3 → ZMod n) := Fintype.piFinset fun _ => univ.erase 0
  have hS : S.card = (n - 1) ^ 3 := by
    simp [S, Fintype.card_piFinset, card_erase_of_mem, ZMod.card]
  calc (n - 1) ^ 3 * F β = ∑ _u ∈ S, F β := by rw [sum_const, hS, smul_eq_mul]
    _ ≤ ∑ u ∈ S, f ((split3 (n := n)).symm (β, u)) := by
        refine sum_le_sum fun u hu => ?_
        have hu : ∀ i, u i ≠ 0 := fun i => (mem_erase.mp (Fintype.mem_piFinset.mp hu i)).1
        exact hf ((split3 (n := n)).symm (β, u)) hu
    _ ≤ _ := sum_le_sum_of_subset (subset_univ S)

lemma sum3 : ∑ β : Fin 3 → Bits, ∏ j, wt (β (j + 2)) (β j) = 31744 := by decide +kernel

lemma sum2 : ∀ k : Fin 3, ∑ β : Fin 3 → Bits, wt (β k) (β (k + 1)) * wt (β (k + 1)) (β (k + 2)) =
    8192 := by decide +kernel

end sums

/-! ### Cubes of each dimension -/

section cubes

variable [NeZero n]

lemma f3 (j : Fin 3) : j + 1 + 2 = j ∧ j + 1 ≠ j ∧ j + 2 ≠ j ∧ j + 2 ≠ j + 1 ∧ j + 2 + 1 = j ∧
    j + 1 + 1 = j + 2 := by revert j; decide

lemma col_card {c : (X n).Cube} : ((X n).col c).card = (univ.filter fun i => (c.1 i).isE = true).card :=
  rfl

lemma C_ge (hn : Odd n) (hn1 : 1 < n) : 31744 * (n - 1) ^ 3 ≤ cnt n 3 := by
  classical
  let D := Σ x : Fin 3 → Lab n, ∀ j, PA (x (j + 2)) (x j)
  have hD : 31744 * (n - 1) ^ 3 ≤ Fintype.card D := by
    rw [Fintype.card_sigma, mul_comm, ← sum3]
    refine sum_bits_ne (fun β => ∏ j, wt (β (j + 2)) (β j)) _ fun x hx => ?_
    rw [Fintype.card_pi]
    exact prod_le_prod fun j _ => PA_ge hn hn1 _ _ (hx _)
  refine hD.trans ?_
  let f : D → {c : (X n).Cube // ((X n).col c).card = 3} := fun p =>
    ⟨⟨fun j => ed (p.1 j) (p.2 j).1, fun j => ed_ok (p.2 j).2.2, fun j x y hx hy => by
      rw [ed_has] at hx hy
      obtain rfl : x = p.1 j := by simpa using hx
      obtain rfl : y = (p.2 (j + 1)).1 := by simpa using hy
      have aux : ∀ k, k = j → ∀ y, Γ (p.1 k) y → Γ (p.1 j) y := by rintro _ rfl _ h; exact h
      exact aux _ (f3 j).1 _ (p.2 (j + 1)).2.1⟩, by
      rw [col_card, filter_true_of_mem fun i _ => ed_isE _ _]; rfl⟩
  refine Fintype.card_le_of_injective f ?_
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  have h : ∀ j, ed (x j) (y j).1 = ed (x' j) (y' j).1 := fun j =>
    congrFun (congrArg (fun c => c.1.1) h) j
  obtain rfl : x = x' := funext fun j => (ed_inj (h j)).1
  obtain rfl : y = y' := funext fun j => Subtype.ext (ed_inj (h j)).2
  rfl

lemma E_ge (hn : Odd n) (hn1 : 1 < n) : 6144 * n ^ 3 ≤ cnt n 1 := by
  classical
  let DA := Σ p : Fin 3 × (Fin 3 → Lab n), PA (p.2 (p.1 + 2)) (p.2 p.1)
  let DB := Σ p : Fin 3 × (Fin 3 → Lab n), PB (p.2 p.1) (p.2 (p.1 + 1))
  have base : Fintype.card (Fin 3 × (Fin 3 → Lab n)) = 3 * (8 * n) ^ 3 := by
    simp [Fintype.card_prod, card_lab]
  have hA : 3 * (8 * n) ^ 3 * 2 ≤ Fintype.card DA := by
    rw [Fintype.card_sigma, ← base, ← smul_eq_mul, ← card_univ, ← sum_const]
    exact sum_le_sum fun p _ => PA_two hn hn1 _ _
  have hB : 3 * (8 * n) ^ 3 * 2 ≤ Fintype.card DB := by
    rw [Fintype.card_sigma, ← base, ← smul_eq_mul, ← card_univ, ← sum_const]
    exact sum_le_sum fun p _ => PB_two hn hn1 _ _
  have hD : 6144 * n ^ 3 ≤ Fintype.card (DA ⊕ DB) := by
    rw [Fintype.card_sum]; calc _ = 3 * (8 * n) ^ 3 * 2 + 3 * (8 * n) ^ 3 * 2 := by ring
      _ ≤ _ := add_le_add hA hB
  refine hD.trans ?_
  have one : ∀ (k : Fin 3) (c : Cell n) (σ : Bool) (x : Fin 3 → Lab n), c.isE = true →
      (univ.filter fun i => (if i = k then c else Cell.v σ (x i)).isE = true).card = 1 := by
    intro k c σ x hc
    rw [card_eq_one]; refine ⟨k, ?_⟩; ext i
    by_cases h : i = k
    · simp only [mem_filter, mem_univ, true_and, mem_singleton, h, ite_true, hc]
    · simp only [mem_filter, mem_univ, true_and, mem_singleton, h, ite_false,
        show (Cell.v σ (x i)).isE = false from rfl, Bool.false_eq_true]
  let cA : DA → Fin 3 → Cell n := fun p i =>
    if i = p.1.1 then ed (p.1.2 p.1.1) p.2.1 else .v false (p.1.2 i)
  let cB : DB → Fin 3 → Cell n := fun p i =>
    if i = p.1.1 then ed p.2.1 (p.1.2 p.1.1) else .v true (p.1.2 i)
  have okA : ∀ p, (∀ i, (cA p i).ok) ∧ VC (cA p) := by
    rintro ⟨⟨k, x⟩, y, h1, h2⟩
    refine ⟨fun i => ?_, fun i a b ha hb => ?_⟩
    · by_cases h : i = k
      · simp only [cA, h, ite_true]; exact ed_ok h2
      · simp only [cA, h, ite_false]; trivial
    · by_cases h : i + 1 = k
      · subst h
        have h1 : Γ (x i) y := by have := h1; simp only [(f3 i).1] at this; exact this
        simp only [cA, (f3 i).2.1.symm, ite_false, ite_true, v_has, ed_has] at ha hb
        obtain rfl := ha.2
        obtain rfl : b = y := by simpa using hb
        exact h1
      · simp only [cA, h, ite_false, v_has] at hb; exact absurd hb.1 (by simp)
  have okB : ∀ p, (∀ i, (cB p i).ok) ∧ VC (cB p) := by
    rintro ⟨⟨k, y⟩, x, h1, h2⟩
    refine ⟨fun i => ?_, fun i a b ha hb => ?_⟩
    · by_cases h : i = k
      · simp only [cB, h, ite_true]; exact ed_ok h2
      · simp only [cB, h, ite_false]; trivial
    · by_cases h : i = k
      · subst h
        simp only [cB, (f3 i).2.1, ite_false, ite_true, v_has, ed_has] at ha hb
        obtain rfl := hb.2
        obtain rfl : a = x := by simpa using ha
        exact h1
      · simp only [cB, h, ite_false, v_has] at ha; exact absurd ha.1 (by simp)
  let f : DA ⊕ DB → {c : (X n).Cube // ((X n).col c).card = 1} := fun s => match s with
    | .inl p => ⟨⟨cA p, okA p⟩, one _ _ _ _ (ed_isE _ _)⟩
    | .inr p => ⟨⟨cB p, okB p⟩, one _ _ _ _ (ed_isE _ _)⟩
  -- the changed coordinate, and the labels, can be read off
  have key : ∀ (σ σ' : Bool) (k k' : Fin 3) (c c' : Cell n) (x x' : Fin 3 → Lab n),
      c.isE = true → c'.isE = true →
      (fun i => if i = k then c else Cell.v σ (x i)) = (fun i => if i = k' then c' else .v σ' (x' i)) →
      k = k' ∧ c = c' ∧ σ = σ' ∧ ∀ i, i ≠ k → x i = x' i := by
    intro σ σ' k k' c c' x x' hc hc' h
    have hk : k = k' := by
      by_contra hne
      have := congrFun h k
      simp only [ite_true, hne, ite_false] at this
      rw [this] at hc; simp [isE] at hc
    subst hk
    have h1 := congrFun h k
    simp only [ite_true] at h1
    have h2 : ∀ i, i ≠ k → σ = σ' ∧ x i = x' i := fun i hi => by
      have := congrFun h i
      simpa [hi] using this
    exact ⟨rfl, h1, (h2 (k + 1) (f3 k).2.1).1, fun i hi => (h2 i hi).2⟩
  refine Fintype.card_le_of_injective f ?_
  rintro (⟨⟨k, x⟩, y⟩ | ⟨⟨k, x⟩, y⟩) (⟨⟨k', x'⟩, y'⟩ | ⟨⟨k', x'⟩, y'⟩) h
  · obtain ⟨rfl, h2, -, h4⟩ := key _ _ _ _ _ _ _ _ (ed_isE _ _) (ed_isE _ _)
      (congrArg (fun c => c.1.1) h)
    obtain ⟨e1, e2⟩ := ed_inj h2
    obtain rfl : x = x' := funext fun i => by
      by_cases hi : i = k
      · rw [hi]; exact e1
      · exact h4 i hi
    obtain rfl : y = y' := Subtype.ext e2
    rfl
  · have := (key _ _ _ _ _ _ _ _ (ed_isE _ _) (ed_isE _ _) (congrArg (fun c => c.1.1) h)).2.2.1
    exact absurd this (by simp)
  · have := (key _ _ _ _ _ _ _ _ (ed_isE _ _) (ed_isE _ _) (congrArg (fun c => c.1.1) h)).2.2.1
    exact absurd this (by simp)
  · obtain ⟨rfl, h2, -, h4⟩ := key _ _ _ _ _ _ _ _ (ed_isE _ _) (ed_isE _ _)
      (congrArg (fun c => c.1.1) h)
    obtain ⟨e1, e2⟩ := ed_inj h2
    obtain rfl : x = x' := funext fun i => by
      by_cases hi : i = k
      · rw [hi]; exact e2
      · exact h4 i hi
    obtain rfl : y = y' := Subtype.ext e1
    rfl

lemma S_le : cnt n 2 ≤ 49152 * n ^ 3 := by
  classical
  let DA := Σ p : Fin 3 × (Fin 3 → Lab n),
    PA (p.2 p.1) (p.2 (p.1 + 1)) × PA (p.2 (p.1 + 1)) (p.2 (p.1 + 2))
  let DB := Σ p : Fin 3 × (Fin 3 → Lab n),
    PB (p.2 p.1) (p.2 (p.1 + 1)) × PB (p.2 (p.1 + 1)) (p.2 (p.1 + 2))
  have sum' : ∑ p : Fin 3 × (Fin 3 → Lab n), wt (bit (p.2 p.1)) (bit (p.2 (p.1 + 1))) *
      wt (bit (p.2 (p.1 + 1))) (bit (p.2 (p.1 + 2))) = 24576 * n ^ 3 := by
    rw [Fintype.sum_prod_type]
    have : ∀ k : Fin 3, ∑ x : Fin 3 → Lab n, wt (bit (x k)) (bit (x (k + 1))) *
        wt (bit (x (k + 1))) (bit (x (k + 2))) = n ^ 3 * 8192 := fun k => by
      rw [← sum2 k]
      exact sum_bits fun β => wt (β k) (β (k + 1)) * wt (β (k + 1)) (β (k + 2))
    simp only [this, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring
  have hA : Fintype.card DA ≤ 24576 * n ^ 3 := by
    rw [Fintype.card_sigma, ← sum']
    refine sum_le_sum fun p _ => ?_
    rw [Fintype.card_prod]; exact Nat.mul_le_mul (PA_le _ _) (PA_le _ _)
  have hB : Fintype.card DB ≤ 24576 * n ^ 3 := by
    rw [Fintype.card_sigma, ← sum']
    refine sum_le_sum fun p _ => ?_
    rw [Fintype.card_prod]; exact Nat.mul_le_mul (PB_le _ _) (PB_le _ _)
  -- each square comes from one of these choices
  have ex : ∀ c : {c : (X n).Cube // ((X n).col c).card = 2}, ∃ s : DA ⊕ DB, c.1.1 = match s with
      | .inl p => fun i => if i = p.1.1 then .v false (p.1.2 i) else
          if i = p.1.1 + 1 then ed (p.1.2 i) p.2.1.1 else ed (p.1.2 i) p.2.2.1
      | .inr p => fun i => if i = p.1.1 then ed p.2.1.1 (p.1.2 i) else
          if i = p.1.1 + 1 then ed p.2.2.1 (p.1.2 i) else .v true (p.1.2 i) := by
    rintro ⟨⟨c, ho, hV⟩, hc⟩
    have hc : (univ.filter fun i => (c i).isE = true).card = 2 := hc
    obtain ⟨m, hm, hm'⟩ : ∃ m, (c m).isE = false ∧ ∀ i, i ≠ m → (c i).isE = true := by
      have : (univ.filter fun i => ¬ (c i).isE = true).card = 1 := by
        have := card_filter_add_card_filter_not (s := (univ : Finset (Fin 3)))
          (fun i => (c i).isE = true)
        rw [hc, card_univ, Fintype.card_fin] at this; omega
      obtain ⟨m, hm⟩ := card_eq_one.mp this
      refine ⟨m, ?_, fun i hi => ?_⟩
      · have : m ∈ univ.filter fun i => ¬ (c i).isE = true := by rw [hm]; simp
        simpa using this
      · by_contra h
        have : i ∈ univ.filter fun i => ¬ (c i).isE = true := by simpa using h
        rw [hm] at this; exact hi (by simpa using this)
    obtain ⟨σ, l, hl⟩ : ∃ σ l, c m = .v σ l := by
      cases h : c m with
      | v σ l => exact ⟨σ, l, rfl⟩
      | e => rw [h] at hm; simp [isE] at hm
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := f3 m
    obtain ⟨x1, y1, h1, t1⟩ := eq_ed (hm' (m + 1) g2) (ho _)
    obtain ⟨x2, y2, h2, t2⟩ := eq_ed (hm' (m + 2) g3) (ho _)
    have v12 : Γ x1 y2 := by
      have := hV (m + 1) x1 y2 (by rw [h1, ed_has]; simp) (by rw [g6, h2, ed_has]; simp)
      exact this
    cases σ
    · have v01 : Γ l y1 := hV m l y1 (by rw [hl]; exact ⟨rfl, rfl⟩) (by rw [h1, ed_has]; simp)
      let x : Fin 3 → Lab n := fun i => if i = m then l else if i = m + 1 then x1 else x2
      have e0 : x m = l := by simp [x]
      have e1 : x (m + 1) = x1 := by simp [x, g2]
      have e2 : x (m + 2) = x2 := by simp [x, g3, g4]
      refine ⟨.inl ⟨(m, x), ⟨y1, by show Γ (x m) _ ∧ Tb (bit (x (m + 1))) _ = true; rw [e0, e1]; exact ⟨v01, t1⟩⟩,
        ⟨y2, by show Γ (x (m + 1)) _ ∧ Tb (bit (x (m + 2))) _ = true; rw [e1, e2]; exact ⟨v12, t2⟩⟩⟩, ?_⟩
      funext i
      show c i = if i = m then .v false (x i) else if i = m + 1 then ed (x i) y1 else ed (x i) y2
      rcases cases3 m i with rfl | rfl | rfl
      · simp only [ite_true, e0]; exact hl
      · simp only [g2, ite_false, ite_true, e1]; exact h1
      · simp only [g3, g4, ite_false, e2]; exact h2
    · have v20 : Γ x2 l := by
        have := hV (m + 2) x2 l (by rw [h2, ed_has]; simp) (by rw [g5, hl]; exact ⟨rfl, rfl⟩)
        exact this
      let y : Fin 3 → Lab n := fun i => if i = m then l else if i = m + 1 then y1 else y2
      have e0 : y m = l := by simp [y]
      have e1 : y (m + 1) = y1 := by simp [y, g2]
      have e2 : y (m + 2) = y2 := by simp [y, g3, g4]
      have a1 : m + 1 + 2 = m := g1
      refine ⟨.inr ⟨(m + 1, y), ⟨x1, by show Γ _ (y (m + 1 + 1)) ∧ Tb _ (bit (y (m + 1))) = true; rw [g6, e1, e2]; exact ⟨v12, t1⟩⟩,
        ⟨x2, by show Γ _ (y (m + 1 + 2)) ∧ Tb _ (bit (y (m + 1 + 1))) = true; rw [g6, a1, e0, e2]; exact ⟨v20, t2⟩⟩⟩, ?_⟩
      funext i
      show c i = if i = m + 1 then ed x1 (y i) else if i = m + 1 + 1 then ed x2 (y i) else .v true (y i)
      rw [g6]
      rcases cases3 m i with rfl | rfl | rfl
      · simp only [g2.symm, g3.symm, ite_false, e0]; exact hl
      · simp only [ite_true, e1]; exact h1
      · simp only [g4, ite_false, ite_true, e2]; exact h2
  choose f hf using ex
  have : cnt n 2 ≤ Fintype.card (DA ⊕ DB) := by
    refine Fintype.card_le_of_injective f fun c c' h => Subtype.ext (Subtype.ext ?_)
    rw [hf c, hf c', h]
  rw [Fintype.card_sum] at this
  omega

lemma V_le : cnt n 0 ≤ 1024 * n ^ 3 + 4096 * n ^ 2 := by
  classical
  let D := (Bool × (Fin 3 → Lab n)) ⊕ ((Fin 3 → Bool) × Lab n × Lab n × Bool × Fin 4)
  have hD : Fintype.card D = 1024 * n ^ 3 + 4096 * n ^ 2 := by
    simp [D, Fintype.card_sum, Fintype.card_prod, card_lab]; ring
  rw [← hD]
  have key : ∀ f : Fin 3 → Bool, (∃ σ, ∀ i, f i = σ) ∨ ∃ i, f i = false ∧ f (i + 1) = true := by
    decide
  let pt : (Fin 3 → Bool) → Fin 3 := fun f =>
    if h : ∃ i, f i = false ∧ f (i + 1) = true then h.choose else 0
  -- the cells are recovered from the code
  have ex : ∀ c : {c : (X n).Cube // ((X n).col c).card = 0}, ∃ s : D, c.1.1 = match s with
      | .inl p => fun i => .v p.1 (p.2 i)
      | .inr (g, x, z, s, t) => fun i => .v (g i) (if i = pt g then x else
          if i = pt g + 1 then rn x s t else z) := by
    rintro ⟨⟨c, ho, hV⟩, hc⟩
    have hc : (univ.filter fun i => (c i).isE = true).card = 0 := hc
    have hv : ∀ i, ∃ p : Bool × Lab n, c i = .v p.1 p.2 := by
      intro i
      have : i ∉ univ.filter fun i => (c i).isE = true := by
        rw [card_eq_zero.mp hc]; simp
      cases h : c i with
      | v σ l => exact ⟨(σ, l), rfl⟩
      | e => rw [mem_filter, h] at this; exact absurd ⟨mem_univ _, rfl⟩ this
    choose p hp using hv
    rcases key fun i => (p i).1 with ⟨σ, h⟩ | h
    · exact ⟨.inl (σ, fun i => (p i).2), funext fun i => by
        show c i = .v σ (p i).2; rw [hp i, h i]⟩
    · have hpt : pt (fun i => (p i).1) = h.choose := dite_eq_left h
      obtain ⟨h1, h2⟩ := h.choose_spec
      rw [← hpt] at h1 h2
      set k := pt fun i => (p i).1 with hk
      have hG : Γ (p k).2 (p (k + 1)).2 := hV k _ _ (by rw [hp]; exact ⟨h1, rfl⟩)
        (by rw [hp]; exact ⟨h2, rfl⟩)
      obtain ⟨t, -, ht⟩ := (Γ_iff _ _).mp hG
      refine ⟨.inr (fun i => (p i).1, (p k).2, (p (k + 2)).2, (p (k + 1)).2.r, t), ?_⟩
      funext i
      show c i = .v (p i).1 (if i = k then (p k).2 else if i = k + 1 then rn (p k).2 _ t else _)
      rw [← ht, hp i]
      obtain ⟨-, g2, g3, g4, -, -⟩ := f3 k
      rcases cases3 k i with e | e | e
      · simp [e]
      · simp only [e, g2, ite_false, ite_true]
      · simp only [e, g3, g4, ite_false]
  choose f hf using ex
  refine Fintype.card_le_of_injective f fun c c' h => Subtype.ext (Subtype.ext ?_)
  rw [hf c, hf c', h]

/-- **The count.** Edges and cubes outweigh squares and vertices. -/
theorem count (hn : Odd n) (hn2 : 2 ^ 64 < n) : 2 * cnt n 2 + cnt n 0 < cnt n 1 + 3 * cnt n 3 := by
  have h1 := E_ge hn (by omega)
  have h2 := S_le (n := n)
  have h3 := C_ge hn (by omega)
  have h0 := V_le (n := n)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h3
  have hm : 1000 ≤ m := by omega
  have a : 1000 * m ^ 2 ≤ m ^ 3 := by
    rw [pow_succ m 2, mul_comm]; exact Nat.mul_le_mul_left _ hm
  have b : 1000 * m ≤ m ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hm
  have e3 : (m + 1) ^ 3 = m ^ 3 + 3 * m ^ 2 + 3 * m + 1 := by ring
  have e2 : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
  rw [e3] at h1 h2 h0
  rw [e2] at h0
  omega

end cubes
end CdTwo
