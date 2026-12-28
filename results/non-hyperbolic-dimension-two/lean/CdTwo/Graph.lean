import CdTwo.Flat

/-!
The label graph `Γ`, for any odd `n > 2 ^ 64`. The main theorem uses `n = 2 ^ 65 + 1`.

* `sqFree`: it has no four-cycle.
* `uniq₁`, `uniq₂`: one neighbour with equal first (second) bit and given third bit.
* `tree₁`, `tree₂`: the induced graphs on four cells are trees, given as a rank and a parent for
  every vertex.
-/

namespace CdTwo

/-- A label: three bits and a cyclic coordinate. -/
@[ext] structure Lab (n : ℕ) where
  a : Bool
  b : Bool
  r : Bool
  u : ZMod n
  deriving DecidableEq

namespace Lab

/-- The number `8 a + 4 b + 2 r + s`. -/
def idx (a b r s : Bool) : ℕ := 8 * a.toNat + 4 * b.toNat + 2 * r.toNat + s.toNat

/-- The shift `2 ^ (4 j + t)`. -/
def sh (n : ℕ) (a b r s : Bool) (t : ℕ) : ZMod n := ((2 ^ (4 * idx a b r s + t) : ℕ) : ZMod n)

variable {n : ℕ}

/-- The four matchings: `x` is a left label and `y` a right one. -/
def Γ (x y : Lab n) : Prop :=
  (y.a = x.a ∧ y.b = !x.b ∧ y.u = x.u + sh n x.a x.b x.r y.r 0) ∨
  (y.a = !x.a ∧ y.b = x.b ∧ y.u = x.u + sh n x.a x.b x.r y.r 1) ∨
  (y.a = !x.a ∧ y.b = !x.b ∧ ((y.u = x.u + sh n x.a x.b x.r y.r 2 ∧ x.u ≠ 0) ∨
    y.u = x.u + sh n x.a x.b x.r y.r 3))

/-! ### No four-cycle -/

/-- The bits of both ends and the number of the matching, for an edge with shift `2 ^ e`. -/
def Code (x y : Lab n) (e : ℕ) : Prop :=
  y.u = x.u + ((2 ^ e : ℕ) : ZMod n) ∧ ∃ t, e = 4 * idx x.a x.b x.r y.r + t ∧
    ((t = 0 ∧ y.a = x.a ∧ y.b = !x.b) ∨ (t = 1 ∧ y.a = !x.a ∧ y.b = x.b) ∨
      ((t = 2 ∨ t = 3) ∧ y.a = !x.a ∧ y.b = !x.b))

lemma Γ.code {x y : Lab n} (h : Γ x y) : ∃ e, Code x y e := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, ⟨h3, -⟩ | h3⟩
  · exact ⟨_, h3, 0, rfl, .inl ⟨rfl, h1, h2⟩⟩
  · exact ⟨_, h3, 1, rfl, .inr (.inl ⟨rfl, h1, h2⟩)⟩
  · exact ⟨_, h3, 2, rfl, .inr (.inr ⟨.inl rfl, h1, h2⟩)⟩
  · exact ⟨_, h3, 3, rfl, .inr (.inr ⟨.inr rfl, h1, h2⟩)⟩

lemma idx_lt (a b r s : Bool) : idx a b r s < 16 := by
  cases a <;> cases b <;> cases r <;> cases s <;> decide

lemma idx_inj {a b r s a' b' r' s' : Bool} (h : idx a b r s = idx a' b' r' s') :
    a = a' ∧ b = b' ∧ r = r' ∧ s = s' := by
  revert h; revert a b r s a' b' r' s'; decide

lemma Code.lt {x y : Lab n} {e : ℕ} (h : Code x y e) : e < 64 := by
  obtain ⟨-, t, rfl, h⟩ := h
  have := idx_lt x.a x.b x.r y.r
  omega

/-- The exponent determines the bits. -/
lemma Code.bits {x y x' y' : Lab n} {e : ℕ} (h : Code x y e) (h' : Code x' y' e) :
    (x.a = x'.a ∧ x.b = x'.b ∧ x.r = x'.r) ∧ (y.a = y'.a ∧ y.b = y'.b ∧ y.r = y'.r) := by
  obtain ⟨-, t, h1, h2⟩ := h
  obtain ⟨-, t', h1', h2'⟩ := h'
  have e1 : idx x.a x.b x.r y.r = idx x'.a x'.b x'.r y'.r ∧ t = t' := by omega
  obtain ⟨e2, rfl⟩ := e1
  obtain ⟨e3, e4, e5, e6⟩ := idx_inj e2
  refine ⟨⟨e3, e4, e5⟩, ?_, ?_, e6⟩ <;> rw [e3, e4] at h2 <;> grind

lemma pow_aux {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d) (h : 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d) :
    ¬ a < c := by
  intro hac
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hac
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hcd
  have h' : 2 ^ a * (1 + 2 ^ l) = 2 ^ a * (2 * (2 ^ m + 2 ^ (m + m'))) := by
    calc _ = 2 ^ a + 2 ^ (a + l) := by ring
      _ = _ := h
      _ = _ := by ring
  have h2 := Nat.eq_of_mul_eq_mul_left (by positivity) h'
  have p1 : 0 < 2 ^ m := by positivity
  have p2 : 0 < 2 ^ (m + m') := by positivity
  cases l with
  | zero => omega
  | succ l => rw [pow_succ] at h2; omega

/-- A sum of two powers of two determines them. -/
lemma pow_sum {a b c d : ℕ} (h : 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have main : ∀ {a b c d : ℕ}, a ≤ b → c ≤ d → 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d → a = c ∧ b = d := by
    intro a b c d h1 h2 h
    have e : a = c := le_antisymm (not_lt.mp (pow_aux h2 h1 h.symm)) (not_lt.mp (pow_aux h1 h2 h))
    subst e
    exact ⟨rfl, Nat.pow_right_injective le_rfl (Nat.add_left_cancel h)⟩
  rcases le_total a b with h1 | h1 <;> rcases le_total c d with h2 | h2
  · exact .inl (main h1 h2 h)
  · exact .inr (main h1 h2 (by omega))
  · exact .inr ((main h1 h2 (by omega)).symm)
  · exact .inl ((main h1 h2 (by omega)).symm)

theorem sqFree (hn : 2 ^ 64 < n) : Flat.SqFree (Γ : Lab n → Lab n → Prop) := by
  intro x x' y y' h1 h2 h3 h4
  obtain ⟨e1, c1⟩ := h1.code
  obtain ⟨e2, c2⟩ := h2.code
  obtain ⟨e3, c3⟩ := h3.code
  obtain ⟨e4, c4⟩ := h4.code
  have eq : ((2 ^ e1 + 2 ^ e4 : ℕ) : ZMod n) = ((2 ^ e2 + 2 ^ e3 : ℕ) : ZMod n) := by
    have s1 := c1.1; have s2 := c2.1; have s3 := c3.1; have s4 := c4.1
    rw [Nat.cast_add, Nat.cast_add]
    linear_combination s2 + s3 - s1 - s4
  have small : ∀ e e' : ℕ, e < 64 → e' < 64 → 2 ^ e + 2 ^ e' < n := by
    intro e e' h h'
    have a : 2 ^ e ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have b : 2 ^ e' ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have eqN : 2 ^ e1 + 2 ^ e4 = 2 ^ e2 + 2 ^ e3 := by
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).mp eq
    rwa [Nat.mod_eq_of_lt (small _ _ c1.lt c4.lt), Nat.mod_eq_of_lt (small _ _ c2.lt c3.lt)] at this
  rcases pow_sum eqN with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · right
    obtain ⟨-, h1, h2, h3⟩ := c1.bits c2
    exact Lab.ext h1 h2 h3 (c1.1.trans c2.1.symm)
  · left
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := c1.bits c3
    exact Lab.ext h1 h2 h3 (add_right_cancel (c1.1.symm.trans c3.1))

/-! ### One neighbour with an equal bit -/

/-- The right neighbour of `x` with equal first bit and third bit `s`. -/
def nb₁ (x : Lab n) (s : Bool) : Lab n := ⟨x.a, !x.b, s, x.u + sh n x.a x.b x.r s 0⟩

/-- The right neighbour of `x` with equal second bit and third bit `s`. -/
def nb₂ (x : Lab n) (s : Bool) : Lab n := ⟨!x.a, x.b, s, x.u + sh n x.a x.b x.r s 1⟩

/-- The left neighbour of `y` with equal first bit and third bit `r`. -/
def bn₁ (y : Lab n) (r : Bool) : Lab n := ⟨y.a, !y.b, r, y.u - sh n y.a (!y.b) r y.r 0⟩

/-- The left neighbour of `y` with equal second bit and third bit `r`. -/
def bn₂ (y : Lab n) (r : Bool) : Lab n := ⟨!y.a, y.b, r, y.u - sh n (!y.a) y.b r y.r 1⟩

lemma nb₁_iff (x y : Lab n) : (Γ x y ∧ y.a = x.a) ↔ y = nb₁ x y.r := by
  rcases x with ⟨a, b, r, u⟩; rcases y with ⟨c, d, s, v⟩
  simp only [Γ, nb₁, Lab.mk.injEq]; cases a <;> cases c <;> simp

lemma nb₂_iff (x y : Lab n) : (Γ x y ∧ y.b = x.b) ↔ y = nb₂ x y.r := by
  rcases x with ⟨a, b, r, u⟩; rcases y with ⟨c, d, s, v⟩
  simp only [Γ, nb₂, Lab.mk.injEq]; cases b <;> cases d <;> simp

lemma bn₁_iff (x y : Lab n) : (Γ x y ∧ y.a = x.a) ↔ x = bn₁ y x.r := by
  rcases x with ⟨a, b, r, u⟩; rcases y with ⟨c, d, s, v⟩
  simp only [Γ, bn₁, Lab.mk.injEq, eq_sub_iff_add_eq]
  cases a <;> cases b <;> cases c <;> cases d <;> simp [eq_comm]

lemma bn₂_iff (x y : Lab n) : (Γ x y ∧ y.b = x.b) ↔ x = bn₂ y x.r := by
  rcases x with ⟨a, b, r, u⟩; rcases y with ⟨c, d, s, v⟩
  simp only [Γ, bn₂, Lab.mk.injEq, eq_sub_iff_add_eq]
  cases a <;> cases b <;> cases c <;> cases d <;> simp [eq_comm]

/-! ### The trees -/

/-- The graph `Γ` between the left labels in `A` and the right labels in `B` is a tree, given by
a root on the left, a rank for each vertex, and a parent for each vertex but the root. Every
neighbour of a vertex other than its parent has larger rank. -/
structure Rooted (A B : Lab n → Prop) where
  o : Lab n
  ρA : Lab n → ℕ
  ρB : Lab n → ℕ
  pA : Lab n → Lab n
  pB : Lab n → Lab n
  oA : A o
  oρ : ρA o = 0
  hA : ∀ x, A x → x ≠ o → B (pA x) ∧ Γ x (pA x) ∧ ρB (pA x) < ρA x
  hB : ∀ y, B y → A (pB y) ∧ Γ (pB y) y ∧ ρA (pB y) < ρB y
  uA : ∀ x y, A x → B y → Γ x y → ρB y ≤ ρA x → y = pA x
  uB : ∀ x y, A x → B y → Γ x y → ρA x ≤ ρB y → x = pB y

/-- The position of `u` on the path `0, δ, 2 δ, ...`. -/
noncomputable def pos (δ u : ZMod n) : ℕ := (u * δ⁻¹).val

lemma pos_zero (δ : ZMod n) : pos δ 0 = 0 := by simp [pos]

lemma pos_step [NeZero n] (hn : 1 < n) {δ u : ZMod n} (hδ : IsUnit δ) (hu : u ≠ 0) :
    pos δ u = pos δ (u - δ) + 1 := by
  have : Fact (1 < n) := ⟨hn⟩
  have e : (u - δ) * δ⁻¹ = u * δ⁻¹ - 1 := by
    rw [sub_mul, ZMod.mul_inv_of_unit _ hδ]
  have h0 : u * δ⁻¹ ≠ 0 := by
    intro h
    apply hu
    have := congrArg (· * δ) h
    simpa [mul_assoc, ZMod.inv_mul_of_unit _ hδ] using this
  have h1 : (u * δ⁻¹).val ≠ 0 := fun h => h0 ((ZMod.val_eq_zero _).mp h)
  unfold pos
  rw [e, ZMod.val_sub (by rw [ZMod.val_one]; omega), ZMod.val_one]; omega

lemma sh_step (a b r s : Bool) : sh n a b r s 3 - sh n a b r s 2 = sh n a b r s 2 := by
  unfold sh; rw [pow_add, pow_add]; push_cast; ring

lemma sh_unit (hn : Odd n) (a b r s : Bool) (t : ℕ) : IsUnit (sh n a b r s t) := by
  unfold sh; rw [ZMod.isUnit_iff_coprime]
  exact Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hn)

/-- Fixed second bit on the left and first bit on the right. -/
theorem tree₁ (hn : Odd n) (hn1 : 1 < n) (b r c s : Bool) :
    Nonempty (Rooted (fun x : Lab n => x.b = b ∧ x.r = r) (fun y => y.a = c ∧ y.r = s)) := by
  have : NeZero n := ⟨by omega⟩
  set δ := sh n (!c) b r s 2 with hδ
  set h3 := sh n (!c) b r s 3 with hh3
  have h32 : h3 = δ + δ := by rw [← sub_eq_iff_eq_add]; exact sh_step _ _ _ _
  have st : ∀ u : ZMod n, u ≠ 0 → pos δ u = pos δ (u - δ) + 1 :=
    fun u hu => pos_step hn1 (sh_unit hn _ _ _ _ _) hu
  have lt : ∀ u, pos δ u < n := fun u => ZMod.val_lt _
  refine ⟨{
    o := ⟨!c, b, r, 0⟩
    ρA := fun x => if x.a = c then 2 * n else 2 * pos δ x.u
    ρB := fun y => if y.b = b then 2 * n else 2 * pos δ (y.u - h3) + 1
    pA := fun x => if x.a = c then nb₁ x s else ⟨c, !b, s, x.u + δ⟩
    pB := fun y => if y.b = b then bn₂ y r else ⟨!c, b, r, y.u - h3⟩
    oA := ⟨rfl, rfl⟩
    oρ := by simp [pos_zero]
    hA := ?_, hB := ?_, uA := ?_, uB := ?_ }⟩
  · rintro ⟨a, b', r', u⟩ ⟨rfl, rfl⟩ hx
    by_cases ha : a = c
    · subst ha
      have := lt (u + sh n a b' r' s 0 - h3)
      refine ⟨?_, ?_, ?_⟩
      · simp [nb₁]
      · simp [nb₁, Γ]
      · simp [nb₁]; omega
    · have ha' : a = !c := by revert ha; cases a <;> cases c <;> simp
      subst ha'
      have hu : u ≠ 0 := fun h => hx (by rw [h])
      have e : u + δ - h3 = u - δ := by rw [h32]; ring
      refine ⟨by simp, by simp [Γ, hu, hδ], ?_⟩
      have := st u hu
      simp [e]; omega
  · rintro ⟨c', d, s', v⟩ ⟨rfl, rfl⟩
    by_cases hd : d = b
    · subst hd
      have := lt (v - sh n (!c') d r s' 1)
      refine ⟨by simp [bn₂], by simp [bn₂, Γ], ?_⟩
      simp [bn₂]; omega
    · have hd' : d = !b := by revert hd; cases d <;> cases b <;> simp
      subst hd'
      refine ⟨by simp, by simp [Γ, hh3], by simp⟩
  · rintro ⟨a, b', r', u⟩ ⟨c', d, s', v⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ hG hle
    rcases hG with ⟨h1, h2, h3'⟩ | ⟨h1, h2, h3'⟩ | ⟨h1, h2, ⟨h3', h4⟩ | h3'⟩ <;>
      dsimp only at h1 h2 h3' hle ⊢
    · subst h1 h2 h3'; simp [nb₁]
    · subst h2 h3'
      have := lt u
      have ha : a ≠ c' := by rw [h1]; cases a <;> simp
      simp [ha] at hle; omega
    · have ha : a = !c' := by rw [h1]; simp
      subst ha h2 h3'; simp [hδ]
    · have ha : a = !c' := by rw [h1]; simp
      subst ha h2 h3'; simp [hh3] at hle
  · rintro ⟨a, b', r', u⟩ ⟨c', d, s', v⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ hG hle
    rcases hG with ⟨h1, h2, h3'⟩ | ⟨h1, h2, h3'⟩ | ⟨h1, h2, ⟨h3', h4⟩ | h3'⟩ <;>
      dsimp only at h1 h2 h3' hle ⊢
    · subst h1 h2
      have := lt (v - h3)
      simp at hle; omega
    · have ha : a = !c' := by rw [h1]; simp
      subst ha h2 h3'; simp [bn₂]
    · have ha : a = !c' := by rw [h1]; simp
      subst ha h2 h3'
      have e : u + sh n (!c') b' r' s' 2 - h3 = u - δ := by rw [h32, ← hδ]; ring
      have := st u h4
      simp [e] at hle; omega
    · have ha : a = !c' := by rw [h1]; simp
      subst ha h2 h3'; simp [hh3]

/-- Fixed first bit on the left and second bit on the right. -/
theorem tree₂ (hn : Odd n) (hn1 : 1 < n) (a r d s : Bool) :
    Nonempty (Rooted (fun x : Lab n => x.a = a ∧ x.r = r) (fun y => y.b = d ∧ y.r = s)) := by
  have : NeZero n := ⟨by omega⟩
  set δ := sh n a (!d) r s 2 with hδ
  set h3 := sh n a (!d) r s 3 with hh3
  have h32 : h3 = δ + δ := by rw [← sub_eq_iff_eq_add]; exact sh_step _ _ _ _
  have st : ∀ u : ZMod n, u ≠ 0 → pos δ u = pos δ (u - δ) + 1 :=
    fun u hu => pos_step hn1 (sh_unit hn _ _ _ _ _) hu
  have lt : ∀ u, pos δ u < n := fun u => ZMod.val_lt _
  refine ⟨{
    o := ⟨a, !d, r, 0⟩
    ρA := fun x => if x.b = d then 2 * n else 2 * pos δ x.u
    ρB := fun y => if y.a = a then 2 * n else 2 * pos δ (y.u - h3) + 1
    pA := fun x => if x.b = d then nb₂ x s else ⟨!a, d, s, x.u + δ⟩
    pB := fun y => if y.a = a then bn₁ y r else ⟨a, !d, r, y.u - h3⟩
    oA := ⟨rfl, rfl⟩
    oρ := by simp [pos_zero]
    hA := ?_, hB := ?_, uA := ?_, uB := ?_ }⟩
  · rintro ⟨a', b, r', u⟩ ⟨rfl, rfl⟩ hx
    by_cases hb : b = d
    · subst hb
      have := lt (u + sh n a' b r' s 1 - h3)
      refine ⟨by simp [nb₂], by simp [nb₂, Γ], ?_⟩
      simp [nb₂]; omega
    · have hb' : b = !d := by revert hb; cases b <;> cases d <;> simp
      subst hb'
      have hu : u ≠ 0 := fun h => hx (by rw [h])
      have e : u + δ - h3 = u - δ := by rw [h32]; ring
      refine ⟨by simp, by simp [Γ, hu, hδ], ?_⟩
      have := st u hu
      simp [e]; omega
  · rintro ⟨c, d', s', v⟩ ⟨rfl, rfl⟩
    by_cases hc : c = a
    · subst hc
      have := lt (v - sh n c (!d') r s' 0)
      refine ⟨by simp [bn₁], by simp [bn₁, Γ], ?_⟩
      simp [bn₁]; omega
    · have hc' : c = !a := by revert hc; cases c <;> cases a <;> simp
      subst hc'
      refine ⟨by simp, by simp [Γ, hh3], by simp⟩
  · rintro ⟨a', b, r', u⟩ ⟨c, d', s', v⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ hG hle
    rcases hG with ⟨h1, h2, h3'⟩ | ⟨h1, h2, h3'⟩ | ⟨h1, h2, ⟨h3', h4⟩ | h3'⟩ <;>
      dsimp only at h1 h2 h3' hle ⊢
    · have hb : b = !d' := by rw [h2]; simp
      subst h1 hb h3'
      have := lt u
      simp at hle; omega
    · subst h1 h2 h3'; simp [nb₂]
    · have hb : b = !d' := by rw [h2]; simp
      subst h1 hb h3'; simp [hδ]
    · have hb : b = !d' := by rw [h2]; simp
      subst h1 hb h3'; simp [hh3] at hle
  · rintro ⟨a', b, r', u⟩ ⟨c, d', s', v⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ hG hle
    rcases hG with ⟨h1, h2, h3'⟩ | ⟨h1, h2, h3'⟩ | ⟨h1, h2, ⟨h3', h4⟩ | h3'⟩ <;>
      dsimp only at h1 h2 h3' hle ⊢
    · have hb : b = !d' := by rw [h2]; simp
      subst h1 hb h3'; simp [bn₁]
    · subst h1 h2
      have := lt (v - h3)
      simp at hle; omega
    · have hb : b = !d' := by rw [h2]; simp
      subst h1 hb h3'
      have e : u + sh n a' (!d') r' s' 2 - h3 = u - δ := by rw [h32, ← hδ]; ring
      have := st u h4
      simp [e] at hle; omega
    · have hb : b = !d' := by rw [h2]; simp
      subst h1 hb h3'; simp [hh3]

end Lab
end CdTwo
