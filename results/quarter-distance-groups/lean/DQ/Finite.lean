import DQ.Index
import DQ.Check0
import DQ.Check1
import DQ.Check2
import DQ.Check4
import Mathlib.Algebra.Group.MinimalAxioms

/-! The finite step: every construction on one of the six groups of order 64 gives one of the six again. -/
namespace DQ

theorem allB_iff {n : Nat} {f : Nat → Bool} : allB n f = true ↔ ∀ x, x < n → f x = true := by
  induction n with
  | zero => simp [allB]
  | succ n ih =>
    have : allB (n + 1) f = (f n && allB n f) := by
      show fc n (fun n => and (f n) (allB _ f)) = _
      rw [fc_eq]
    simp only [this, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ x hx
      rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | h
      · exact h2 x h
      · rw [h]; exact h1
    · intro h; exact ⟨h n (Nat.lt_succ_self n), fun x hx => h x (Nat.lt_succ_of_lt hx)⟩

theorem look_lt (t x : Nat) : look t x < 64 := Nat.mod_lt _ (by norm_num)
theorem look_col (k x y : Nat) : look (col (tabN k) y) x = mu k x y := rfl

/-- The six groups, on `Fin 64`. -/
def K (_ : Fin 6) : Type := Fin 64

section
variable (k : Fin 6)

theorem ck0 (y : Nat) (hy : y < 64) : (mu k 0 y = y ∧ mu k y 0 = y ∧ mu k (iv k y) y = 0 ∧
    mu k (mu k (mu k y y) (mu k y y)) (mu k (mu k y y) (mu k y y)) = 0) ∧
    (y = 0 ∨ (pr k y < y ∧ (la k y = 1 ∨ la k y = 2) ∧ mu k (pr k y) (la k y) = y)) ∧
    ∀ x, x < 64 → mu k (mu k x y) 1 = mu k x (mu k y 1) ∧ mu k (mu k x y) 2 = mu k x (mu k y 2) := by
  have h := allB_iff.1 grp_ok k k.2
  unfold grpCk at h
  simp only [fc_eq, look_col] at h
  have h := allB_iff.1 h y hy
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, allB_iff, Nat.ble_eq] at h
  obtain ⟨a, b, c, d, e, f⟩ := h
  exact ⟨⟨a, b, c, d⟩, by rcases e with e | ⟨e1, e2, e3⟩; exacts [Or.inl e, Or.inr ⟨e1, e2, e3⟩], f⟩

theorem ck (x : Nat) (hx : x < 64) : (mu k 0 x = x ∧ mu k x 0 = x ∧ mu k (iv k x) x = 0 ∧
    mu k (mu k (mu k x x) (mu k x x)) (mu k (mu k x x) (mu k x x)) = 0) ∧
    (x = 0 ∨ (pr k x < x ∧ (la k x = 1 ∨ la k x = 2) ∧ mu k (pr k x) (la k x) = x)) ∧
    ∀ y, y < 64 → mu k (mu k x y) 1 = mu k x (mu k y 1) ∧ mu k (mu k x y) 2 = mu k x (mu k y 2) :=
  ⟨(ck0 k x hx).1, (ck0 k x hx).2.1, fun y hy => (ck0 k y hy).2.2 x hx⟩

theorem mu_lt (x y : Nat) : mu k x y < 64 := look_lt _ _

theorem mu_assoc (x z : Nat) (hx : x < 64) (hz : z < 64) (y : Nat) : y < 64 → mu k (mu k x z) y = mu k x (mu k z y) := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    intro hy
    rcases (ck k y hy).2.1 with h | ⟨h1, h2, h3⟩
    · rw [h, (ck k _ (mu_lt k x z)).1.2.1, (ck k z hz).1.2.1]
    · have hp : pr k y < 64 := look_lt _ _
      have g : ∀ u v, u < 64 → v < 64 → mu k (mu k u v) (la k y) = mu k u (mu k v (la k y)) := by
        intro u v hu hv; rcases h2 with h | h <;> rw [h]
        · exact ((ck k u hu).2.2 v hv).1
        · exact ((ck k u hu).2.2 v hv).2
      rw [← h3, ← g _ _ (mu_lt k x z) hp, ih _ h1 hp, g _ _ hx (mu_lt k z _), g _ _ hz hp]

instance : Mul (K k) := ⟨fun x y => (⟨mu k (Fin.val (n := 64) x) (Fin.val (n := 64) y), mu_lt k _ _⟩ : Fin 64)⟩
instance : One (K k) := ⟨(⟨0, by norm_num⟩ : Fin 64)⟩
instance : Inv (K k) := ⟨fun x => (⟨iv k (Fin.val (n := 64) x), look_lt _ _⟩ : Fin 64)⟩

instance : Group (K k) :=
  Group.ofLeftAxioms
    (fun x y z => Fin.ext (n := 64) (mu_assoc k _ _ (Fin.is_lt (n := 64) x) (Fin.is_lt (n := 64) y) _ (Fin.is_lt (n := 64) z)))
    (fun x => Fin.ext (n := 64) (ck k _ (Fin.is_lt (n := 64) x)).1.1)
    (fun x => Fin.ext (n := 64) (ck k _ (Fin.is_lt (n := 64) x)).1.2.2.1)

instance : Finite (K k) := inferInstanceAs (Finite (Fin 64))

variable {k}
def vl (x : K k) : Nat := Fin.val (n := 64) x
def mk (x : Nat) (h : x < 64) : K k := (⟨x, h⟩ : Fin 64)
theorem vl_lt (x : K k) : vl x < 64 := Fin.is_lt (n := 64) x
theorem vl_mk (x : Nat) (h : x < 64) : vl (mk (k := k) x h) = x := rfl
theorem vl_inj {x y : K k} (h : vl x = vl y) : x = y := Fin.ext (n := 64) h
theorem vl_mul (x y : K k) : vl (x * y) = mu k (vl x) (vl y) := rfl
theorem vl_one : vl (1 : K k) = 0 := rfl
theorem vl_inv (x : K k) : vl x⁻¹ = iv k (vl x) := rfl

theorem pow8 (x : K k) : x ^ 8 = 1 := by
  have := (ck k _ (vl_lt x)).1.2.2.2
  have e : x ^ 8 = (x * x) * (x * x) * ((x * x) * (x * x)) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  rw [e]; exact vl_inj this

variable (k)
theorem card_K : Nat.card (K k) = 64 := by
  show Nat.card (Fin 64) = 64; simp

/-- A map to a group that respects right multiplication by the two generators is a homomorphism. -/
theorem hom_of_gen {T : Type*} [Group T] (F : K k → T)
    (h1 : ∀ x, F (x * mk 1 (by norm_num)) = F x * F (mk 1 (by norm_num)))
    (h2 : ∀ x, F (x * mk 2 (by norm_num)) = F x * F (mk 2 (by norm_num))) : ∀ x y, F (x * y) = F x * F y := by
  have F1 : F 1 = 1 := by have := h1 1; rw [one_mul] at this; exact right_eq_mul.1 this
  have : ∀ n, ∀ y : K k, vl y = n → ∀ x, F (x * y) = F x * F y := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro y hy x
      rcases (ck k _ (vl_lt y)).2.1 with h | ⟨a, b, c⟩
      · have : y = 1 := vl_inj h
        rw [this, mul_one, F1, mul_one]
      · have hp : pr k (vl y) < 64 := look_lt _ _
        have ih := ih (pr k (vl y)) (by rw [← hy]; exact a) (mk _ hp) rfl
        rcases b with b | b <;> rw [b] at c
        · have e : y = mk _ hp * mk 1 (by norm_num) := vl_inj c.symm
          rw [e, ← mul_assoc, h1, ih, h1, mul_assoc]
        · have e : y = mk _ hp * mk 2 (by norm_num) := vl_inj c.symm
          rw [e, ← mul_assoc, h2, ih, h2, mul_assoc]
  exact fun x y => this _ y rfl x
end

/-! ### The list of constructions -/

theorem th_eq (k : Fin 6) (m Θ : Nat) (θ : Nat → Nat) (h0 : θ 0 = 0) (g : goodCk k m (θ 1) (θ 2) Θ = true)
    (hg : ∀ x, x < 64 → x ≠ 0 → θ x = dmN m (θ (pr k x)) (θ (la k x))) :
    ∀ x, x < 64 → look Θ x = θ x := by
  simp only [goodCk, fc_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, allB_iff] at g
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    by_cases h : x = 0
    · rw [h, g.1, h0]
    · rcases (ck k x hx).2.1 with h' | ⟨a, b, _⟩
      · exact absurd h' h
      · rcases g.2 x hx with g | g
        · exact absurd g h
        · rw [g, ih _ a (by omega), hg x hx h]
          rcases b with b | b <;> rw [b] <;> rfl

/-- The code of an element. -/
def cd (m : Nat) (e : ℕ) (i : ℤ) : ℕ := 2 * (i % (2 * (m:ℤ))).toNat + e

theorem cd_mul {m : Nat} (hm : m = 1 ∨ m = 2 ∨ m = 4) {e f g : ℕ} {i j l : ℤ} (he : e < 2) (hf : f < 2)
    (hg : g = (e + f) % 2) (hl : 2 * (m:ℤ) ∣ l - (if f = 1 then j - i else i + j)) :
    cd m g l = dmN m (cd m e i) (cd m f j) := by
  have hf' : f = 0 ∨ f = 1 := by omega
  have he' : e = 0 ∨ e = 1 := by omega
  rcases hm with rfl | rfl | rfl <;> rcases he' with rfl | rfl <;> rcases hf' with rfl | rfl <;>
    simp only [cd, dmN, cond_eq_ite, Nat.beq_eq] at * <;> norm_num at hl hg ⊢ <;> (try split_ifs) <;> omega

theorem st_eq {m : Nat} (hm : m = 1 ∨ m = 2 ∨ m = 4) {k : Fin 6} (h x y : K k) {e f : ℕ} {i j : ℤ} (he : e < 2) (hf : f < 2)
    (hi : W m i) (hj : W m j) :
    st m (col (tabN k) (vl y)) (col (tabN k) (vl h)) (col (tabN k) (iv k (vl h))) (cd m e i) (cd m f j) (vl x) = vl (x * y * h ^ sg m (if f = 1 then j - i else i + j)) := by
  obtain ⟨i1, i2⟩ := hi
  obtain ⟨j1, j2⟩ := hj
  have wi : ∀ (e : ℕ) (i : ℤ), e < 2 → -(m:ℤ) < i → i ≤ m → (wn m (cd m e i) : ℤ) = i + m - 1 := by
    intro e i he i1 i2
    unfold wn cd
    rcases hm with rfl | rfl | rfl <;> push_cast at * <;> omega
  have a := wi e i he i1 i2
  have b := wi f j hf j1 j2
  have pf : cd m f j % 2 = f := by unfold cd; omega
  have m1 : 1 ≤ m := by omega
  unfold st
  simp only [fc_eq, look_col, cond_eq_ite, Nat.beq_eq, Nat.ble_eq, pf]
  generalize wn m (cd m e i) = u at a
  generalize wn m (cd m f j) = v at b
  have hf' : f = 0 ∨ f = 1 := by omega
  rcases hf' with rfl | rfl
  · rw [if_neg zero_ne_one, if_neg zero_ne_one]
    by_cases c : 3 * m + 1 ≤ u + v + 2
    · rw [if_pos c, show sg m (i + j) = 1 from if_pos (by omega), zpow_one]; rfl
    · rw [if_neg c]
      by_cases d : u + v + 2 ≤ m
      · rw [if_pos d, show sg m (i + j) = -1 by unfold sg; rw [if_neg (by omega), if_pos (by omega)], zpow_neg_one]; rfl
      · rw [if_neg d, show sg m (i + j) = 0 by unfold sg; rw [if_neg (by omega), if_neg (by omega)], zpow_zero, mul_one]; rfl
  · rw [if_pos rfl, if_pos rfl]
    by_cases c : u + m + 1 ≤ v
    · rw [if_pos c, show sg m (j - i) = 1 from if_pos (by omega), zpow_one]; rfl
    · rw [if_neg c]
      by_cases d : v + m ≤ u
      · rw [if_pos d, show sg m (j - i) = -1 by unfold sg; rw [if_neg (by omega), if_pos (by omega)], zpow_neg_one]; rfl
      · rw [if_neg d, show sg m (j - i) = 0 by unfold sg; rw [if_neg (by omega), if_neg (by omega)], zpow_zero, mul_one]; rfl

theorem main_ok {m : Nat} (hm : m = 1 ∨ m = 2 ∨ m = 4) (k : Fin 6) : mainCk k m = true := by
  rcases hm with rfl | rfl | rfl
  · exact allB_iff.1 main1 k k.2
  · exact allB_iff.1 main2 k k.2
  · exact allB_iff.1 main4 k k.2

/-- **The six are closed**: a construction on one of the six groups gives one of the six. -/
theorem closed (k : Fin 6) {T : Type} [Group T] (σ : K k ≃ T) {m : Nat} (hm : m = 1 ∨ m = 2 ∨ m = 4) {h : K k} {e : K k → ℕ}
    {i : K k → ℤ} (P : Pre σ m h e i) : ∃ j : Fin 6, Nonempty (K j ≃* T) := by
  let θ : Nat → Nat := fun x => if hx : x < 64 then cd m (e (mk x hx)) (i (mk x hx)) else 0
  have θv : ∀ x : K k, θ (vl x) = cd m (e x) (i x) := by
    intro x; simp only [θ]; rw [dif_pos (vl_lt x)]; rfl
  have θm : ∀ x y : K k, θ (vl (x * y)) = dmN m (θ (vl x)) (θ (vl y)) := by
    intro x y; rw [θv, θv, θv]; exact cd_mul hm (P.e2 x) (P.e2 y) (P.em x y) (P.im x y)
  have θ1 : θ 0 = 0 := by
    have a := P.em 1 1
    have b := P.im 1 1
    have c := P.e2 1
    rw [mul_one] at a b
    have a' : e 1 = 0 := by omega
    rw [a', if_neg (by norm_num)] at b
    have c := W_unique (P.iW 1) (show W m 0 from ⟨by linarith [P.m1], by linarith [P.m1]⟩)
      (by have := (dvd_neg (α := ℤ)).2 b; rw [show -(i 1 - (i 1 + i 1)) = i 1 - 0 by ring] at this; exact this)
    have q := θv 1
    rw [a', c] at q
    rw [show θ 0 = θ (vl (1 : K k)) from rfl, q]; simp [cd]
  have cl : ∀ (e : ℕ) (i : ℤ), e < 2 → cd m e i < 4 * m := by
    intro e i he; unfold cd
    rcases hm with rfl | rfl | rfl <;> push_cast <;> omega
  have θl : ∀ x : K k, θ (vl x) < 4 * m := by
    intro x; rw [θv]; exact cl _ _ (P.e2 x)
  have M := main_ok hm k
  unfold mainCk at M
  simp only [fc_eq] at M
  let g1 : K k := mk 1 (by norm_num)
  let g2 : K k := mk 2 (by norm_num)
  have M := allB_iff.1 (allB_iff.1 M (θ 1) (θl g1)) (θ 2) (θl g2)
  generalize bld k m (θ 1) (θ 2) 64 = Θ at M
  rw [Bool.and_eq_true] at M
  obtain ⟨good, M⟩ := M
  have E : ∀ x : K k, look Θ (vl x) = θ (vl x) := by
    intro x
    refine th_eq k m Θ θ θ1 good ?_ _ (vl_lt x)
    intro y hy hy0
    rcases (ck k y hy).2.1 with h' | ⟨_, _, c⟩
    · exact absurd h' hy0
    · have : θ (mu k (pr k y) (la k y)) = dmN m (θ (pr k y)) (θ (la k y)) :=
        θm (mk (pr k y) (look_lt _ _)) (mk (la k y) (look_lt _ _))
      rw [c] at this; exact this
  have H1 : homCk (col (tabN k) 1) (col (tabN k) 2) m (θ 1) (θ 2) Θ = true := by
    unfold homCk; rw [allB_iff]
    intro x hx
    rw [fc_eq, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq]
    have a1 := E (mk x hx * g1)
    have a2 := E (mk x hx * g2)
    have a3 := E (mk x hx)
    rw [θm] at a1 a2
    rw [← a3] at a1 a2
    exact ⟨a1, a2⟩
  have H2 : topCk Θ = true := by
    unfold topCk
    rw [Bool.not_eq_true', Bool.eq_false_iff, Ne, allB_iff]
    intro q
    obtain ⟨x, x1, x2⟩ := P.top
    have := q (vl x) (vl_lt x)
    rw [E, θv, x1, x2] at this
    have c : cd m 0 1 = 2 := by unfold cd; rcases hm with rfl | rfl | rfl <;> norm_num
    rw [c] at this; simp at this
  rw [H1, H2] at M
  simp only [Bool.and_self, Bool.not_true, Bool.false_or] at M
  have M := allB_iff.1 M (vl h) (vl_lt h)
  have G : ∀ g : K k, genCk k (θ (vl g)) (vl h) (vl g) = true := by
    intro g
    have p : θ (vl g) % 2 = e g := by rw [θv]; unfold cd; have := P.e2 g; omega
    unfold genCk; rw [fc_eq, p, cond_eq_ite]
    have := P.e2 g
    have t : e g = 0 ∨ e g = 1 := by omega
    rcases t with t | t <;> rw [t]
    · have := congrArg vl (P.hc g t)
      rw [if_neg (by decide), Nat.beq_eq]; exact this
    · have := congrArg vl (P.hi g t)
      rw [if_pos (by decide), Nat.beq_eq]; exact this
  have H3 : hCk k (θ 1) (θ 2) Θ (vl h) = true := by
    unfold hCk
    have t1 : genCk k (θ 1) (vl h) 1 = true := G g1
    have t2 : genCk k (θ 2) (vl h) 2 = true := G g2
    have t3 : look Θ (vl h) = 0 := by rw [E, θv, P.eh, P.ih]; simp [cd]
    have t4 : Nat.beq (vl h) 0 = false := by
      rw [Bool.eq_false_iff, Ne, Nat.beq_eq]; exact fun q => P.h1 (vl_inj q)
    rw [t1, t2, t3, t4]; rfl
  rw [H3] at M
  simp only [Bool.not_true, Bool.false_or, List.any_eq_true] at M
  obtain ⟨w, -, hw⟩ := M
  simp only [isoCk, fc_eq, Bool.and_eq_true, Nat.beq_eq, allB_iff, Nat.ble_eq] at hw
  obtain ⟨-, -, -, -, hj, hw⟩ := hw
  let j : Fin 6 := ⟨w.j, hj⟩
  let f : K j → K k := fun x => mk (look w.φ (vl x)) (look_lt _ _)
  have ST : ∀ x y z : K k, vl z = st m (col (tabN k) (vl y)) (col (tabN k) (vl h)) (col (tabN k) (iv k (vl h)))
      (look Θ (vl x)) (look Θ (vl y)) (vl x) → σ z = σ x * σ y := by
    intro x y z hz
    rw [P.tw]; congr 1; apply vl_inj
    rw [hz, E, E, θv, θv]; exact st_eq hm h x y (P.e2 x) (P.e2 y) (P.iW x) (P.iW y)
  have hom := hom_of_gen j (fun x => σ (f x)) (fun x => ST _ _ _ (hw (vl x) (vl_lt x)).2.1)
    (fun x => ST _ _ _ (hw (vl x) (vl_lt x)).2.2)
  have inj : Function.Injective fun x => σ (f x) := by
    intro x y hxy
    have : look w.φ (vl x) = look w.φ (vl y) := congrArg vl (σ.injective hxy)
    apply vl_inj
    rw [← (hw (vl x) (vl_lt x)).1, ← (hw (vl y) (vl_lt y)).1, this]
  haveI : Finite T := Finite.of_equiv _ σ
  have bij := (Nat.bijective_iff_injective_and_card _).2 ⟨inj, by rw [card_K, ← Nat.card_congr σ, card_K]⟩
  exact ⟨j, ⟨MulEquiv.ofBijective (MonoidHom.mk' _ hom) bij⟩⟩

end DQ
