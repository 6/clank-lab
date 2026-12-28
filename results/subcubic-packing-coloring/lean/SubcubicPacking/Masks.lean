-- Lists of colors as bit masks.
import SubcubicPacking.Tiny

namespace Square
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option linter.unusedVariables false

structure B where
  a : Prop
  b : Prop
  c : Prop
  d : Prop
  e : Prop
instance : OrOp B := ⟨fun x y => ⟨x.a ∨ y.a, x.b ∨ y.b, x.c ∨ y.c, x.d ∨ y.d, x.e ∨ y.e⟩⟩
instance : AndOp B := ⟨fun x y => ⟨x.a ∧ y.a, x.b ∧ y.b, x.c ∧ y.c, x.d ∧ y.d, x.e ∧ y.e⟩⟩
instance : Complement B := ⟨fun x => ⟨¬ x.a, ¬ x.b, ¬ x.c, ¬ x.d, ¬ x.e⟩⟩
instance : OfNat B 0 := ⟨⟨False, False, False, False, False⟩⟩
instance : OfNat B 31 := ⟨⟨True, True, True, True, True⟩⟩
def low (x : B) : B := ⟨x.a, x.b ∧ ¬ x.a, x.c ∧ ¬ x.a ∧ ¬ x.b, x.d ∧ ¬ x.a ∧ ¬ x.b ∧ ¬ x.c, x.e ∧ ¬ x.a ∧ ¬ x.b ∧ ¬ x.c ∧ ¬ x.d⟩
def sel (h : Prop) (x y : B) : B := ⟨(h ∧ x.a) ∨ (¬ h ∧ y.a), (h ∧ x.b) ∨ (¬ h ∧ y.b), (h ∧ x.c) ∨ (¬ h ∧ y.c), (h ∧ x.d) ∨ (¬ h ∧ y.d), (h ∧ x.e) ∨ (¬ h ∧ y.e)⟩

theorem same (x y : B) : x = y ↔ (x.a ↔ y.a) ∧ (x.b ↔ y.b) ∧ (x.c ↔ y.c) ∧ (x.d ↔ y.d) ∧ (x.e ↔ y.e) := by
  cases x; cases y; simp [B.mk.injEq,eq_iff_iff]
theorem bor_a (x y : B) : (x ||| y).a ↔ x.a ∨ y.a := Iff.rfl
theorem bor_b (x y : B) : (x ||| y).b ↔ x.b ∨ y.b := Iff.rfl
theorem bor_c (x y : B) : (x ||| y).c ↔ x.c ∨ y.c := Iff.rfl
theorem bor_d (x y : B) : (x ||| y).d ↔ x.d ∨ y.d := Iff.rfl
theorem bor_e (x y : B) : (x ||| y).e ↔ x.e ∨ y.e := Iff.rfl
theorem band_a (x y : B) : (x &&& y).a ↔ x.a ∧ y.a := Iff.rfl
theorem band_b (x y : B) : (x &&& y).b ↔ x.b ∧ y.b := Iff.rfl
theorem band_c (x y : B) : (x &&& y).c ↔ x.c ∧ y.c := Iff.rfl
theorem band_d (x y : B) : (x &&& y).d ↔ x.d ∧ y.d := Iff.rfl
theorem band_e (x y : B) : (x &&& y).e ↔ x.e ∧ y.e := Iff.rfl
theorem inv_a (x : B) : (~~~x).a ↔ ¬ x.a := Iff.rfl
theorem inv_b (x : B) : (~~~x).b ↔ ¬ x.b := Iff.rfl
theorem inv_c (x : B) : (~~~x).c ↔ ¬ x.c := Iff.rfl
theorem inv_d (x : B) : (~~~x).d ↔ ¬ x.d := Iff.rfl
theorem inv_e (x : B) : (~~~x).e ↔ ¬ x.e := Iff.rfl
theorem nil_a  : (0 : B).a ↔ False := Iff.rfl
theorem nil_b  : (0 : B).b ↔ False := Iff.rfl
theorem nil_c  : (0 : B).c ↔ False := Iff.rfl
theorem nil_d  : (0 : B).d ↔ False := Iff.rfl
theorem nil_e  : (0 : B).e ↔ False := Iff.rfl
theorem all_a  : (31 : B).a ↔ True := Iff.rfl
theorem all_b  : (31 : B).b ↔ True := Iff.rfl
theorem all_c  : (31 : B).c ↔ True := Iff.rfl
theorem all_d  : (31 : B).d ↔ True := Iff.rfl
theorem all_e  : (31 : B).e ↔ True := Iff.rfl
theorem bottom_a (x : B) : (low x).a ↔ x.a := Iff.rfl
theorem bottom_b (x : B) : (low x).b ↔ x.b ∧ ¬ x.a := Iff.rfl
theorem bottom_c (x : B) : (low x).c ↔ x.c ∧ ¬ x.a ∧ ¬ x.b := Iff.rfl
theorem bottom_d (x : B) : (low x).d ↔ x.d ∧ ¬ x.a ∧ ¬ x.b ∧ ¬ x.c := Iff.rfl
theorem bottom_e (x : B) : (low x).e ↔ x.e ∧ ¬ x.a ∧ ¬ x.b ∧ ¬ x.c ∧ ¬ x.d := Iff.rfl
theorem sel_a (h : Prop) (x y : B) : (sel h x y).a ↔ (h ∧ x.a) ∨ (¬ h ∧ y.a) := Iff.rfl
theorem sel_b (h : Prop) (x y : B) : (sel h x y).b ↔ (h ∧ x.b) ∨ (¬ h ∧ y.b) := Iff.rfl
theorem sel_c (h : Prop) (x y : B) : (sel h x y).c ↔ (h ∧ x.c) ∨ (¬ h ∧ y.c) := Iff.rfl
theorem sel_d (h : Prop) (x y : B) : (sel h x y).d ↔ (h ∧ x.d) ∨ (¬ h ∧ y.d) := Iff.rfl
theorem sel_e (h : Prop) (x y : B) : (sel h x y).e ↔ (h ∧ x.e) ∨ (¬ h ∧ y.e) := Iff.rfl

def At1 (x : B) := ¬(x.a ∧ x.b) ∧
    ¬(x.a ∧ x.c) ∧
    ¬(x.a ∧ x.d) ∧
    ¬(x.a ∧ x.e) ∧
    ¬(x.b ∧ x.c) ∧
    ¬(x.b ∧ x.d) ∧
    ¬(x.b ∧ x.e) ∧
    ¬(x.c ∧ x.d) ∧
    ¬(x.c ∧ x.e) ∧
    ¬(x.d ∧ x.e)
def At2 (x : B) := ¬(x.a ∧ x.b ∧ x.c) ∧
    ¬(x.a ∧ x.b ∧ x.d) ∧
    ¬(x.a ∧ x.b ∧ x.e) ∧
    ¬(x.a ∧ x.c ∧ x.d) ∧
    ¬(x.a ∧ x.c ∧ x.e) ∧
    ¬(x.a ∧ x.d ∧ x.e) ∧
    ¬(x.b ∧ x.c ∧ x.d) ∧
    ¬(x.b ∧ x.c ∧ x.e) ∧
    ¬(x.b ∧ x.d ∧ x.e) ∧
    ¬(x.c ∧ x.d ∧ x.e)
def Sub (a b : B) := a ||| b = b
def Apart (a b : B) := a &&& b = 0
def Pick (a : B) := At1 a ∧ a ≠ 0
def Use (a b : B) := a ≠ 0 ∧ b ≠ 0 ∧ ¬ At1 (a ||| b)
def Trio (a b c : B) := Use a b ∧ Use b c ∧ Use c a ∧ ¬ At2 (a ||| b ||| c)
def avail (x y z m : B) := ~~~(x ||| y ||| z ||| m)
macro "bits" : tactic => `(tactic| (simp only [Trio, Use, Pick, At2, At1, Sub, Apart, avail, Ne, same,
    bor_a, bor_b, bor_c, bor_d, bor_e,
    band_a, band_b, band_c, band_d, band_e,
    inv_a, inv_b, inv_c, inv_d, inv_e,
    nil_a, nil_b, nil_c, nil_d, nil_e,
    all_a, all_b, all_c, all_d, all_e,
    bottom_a, bottom_b, bottom_c, bottom_d, bottom_e,
    sel_a, sel_b, sel_c, sel_d, sel_e] at * <;> tiny))

variable {V : Type}
theorem existsMask (P : V → Prop) (c : V → B) :
    ∃ m, (∀ t, P t → Sub (c t) m) ∧ (∀ k, (∀ t, P t → Sub (c t) k) → Sub m k) := by
  refine ⟨⟨∃ t, P t ∧ (c t).a, ∃ t, P t ∧ (c t).b, ∃ t, P t ∧ (c t).c, ∃ t, P t ∧ (c t).d, ∃ t, P t ∧ (c t).e⟩,?_,?_⟩
  · intro t ht
    simp only [Sub,same,bor_a,bor_b,bor_c,bor_d,bor_e]
    exact ⟨⟨fun h => h.elim (fun r => ⟨t,ht,r⟩) id,Or.inr⟩,
      ⟨fun h => h.elim (fun r => ⟨t,ht,r⟩) id,Or.inr⟩,
      ⟨fun h => h.elim (fun r => ⟨t,ht,r⟩) id,Or.inr⟩,
      ⟨fun h => h.elim (fun r => ⟨t,ht,r⟩) id,Or.inr⟩,
      ⟨fun h => h.elim (fun r => ⟨t,ht,r⟩) id,Or.inr⟩⟩
  · intro k hk
    simp only [Sub,same,bor_a,bor_b,bor_c,bor_d,bor_e] at *
    exact ⟨⟨fun h => h.elim (fun ⟨t,ht,r⟩ => (hk t ht).1.mp (.inl r)) id,Or.inr⟩,
      ⟨fun h => h.elim (fun ⟨t,ht,r⟩ => (hk t ht).2.1.mp (.inl r)) id,Or.inr⟩,
      ⟨fun h => h.elim (fun ⟨t,ht,r⟩ => (hk t ht).2.2.1.mp (.inl r)) id,Or.inr⟩,
      ⟨fun h => h.elim (fun ⟨t,ht,r⟩ => (hk t ht).2.2.2.1.mp (.inl r)) id,Or.inr⟩,
      ⟨fun h => h.elim (fun ⟨t,ht,r⟩ => (hk t ht).2.2.2.2.mp (.inl r)) id,Or.inr⟩⟩

theorem refl (a : B) : Sub a a := by bits
theorem zero (a : B) : Sub 0 a := by bits
theorem mono {x y z : B} (h : Sub x y) (i : Sub y z) : Sub x z := by bits
theorem sep {x y z : B} (h : Apart x y) (i : Sub z y) : Apart x z := by bits
theorem free {x : B} (h : x ≠ 31) : ∃ p, Pick p ∧ Apart p x := by
  exact ⟨low (~~~x), by bits⟩
theorem choose {x : B} (h : x ≠ 0) : ∃ p, Pick p ∧ Sub p x := by
  exact ⟨low x, by bits⟩
theorem picks {x y : B} (h : Use x y) :
    ∃ p q, Pick p ∧ Pick q ∧ Sub p x ∧ Sub q y ∧ p ≠ q := by
  let p := sel (x &&& (~~~y) = 0) (low x) (low (x &&& (~~~y)))
  refine ⟨p, low (y &&& (~~~p)), ?_⟩
  dsimp [p]; bits
theorem picks3 {x y z : B} (h : Trio x y z) :
    ∃ p q r, Pick p ∧ Pick q ∧ Pick r ∧ Sub p x ∧ Sub q y ∧ Sub r z ∧
    p ≠ q ∧ q ≠ r ∧ r ≠ p := by
  let p := sel (At2 (y ||| z)) (low (x &&& (~~~(y ||| z)))) (sel (At1 y) (low (x &&& (~~~y))) (sel (At1 z) (low (x &&& (~~~z))) (low x)))
  have a : Pick p ∧ Sub p x ∧ Use (y &&& (~~~p)) (z &&& (~~~p)) := by
    dsimp [p]; bits
  obtain ⟨q,r,b,c,d,e,f⟩ := picks a.2.2
  refine ⟨p,q,r,a.1,b,c,a.2.1,?_⟩
  clear h; bits
