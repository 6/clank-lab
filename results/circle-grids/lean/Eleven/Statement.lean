import Rectangle.Disks
import Mathlib.Analysis.Real.Sqrt

namespace Eleven
open Rectangle
noncomputable section

abbrev I := Fin 11
abbrev Labels := Equiv.Perm I

def outer (s : Bool) (j : Fin 4) : I :=
  if s then ⟨7 + j.val, by omega⟩ else ⟨j.val, by omega⟩

def mid (j : Fin 3) : I := ⟨4 + j.val, by omega⟩

/-- Coordinates measured from the lower left of the centre box in diameters. -/
def Pattern (x y : I → ℝ) (e : Labels) : Prop :=
  (∀ s j, x (e (outer s j)) = (if s then √3 else 0) ∧
    y (e (outer s j)) = (j.val : ℝ)) ∧
  (∀ j, x (e (mid j)) = √3 / 2 ∧ y (e (mid j)) = (j.val : ℝ) + 1/2)

def unit (r : ℝ) (x : I → ℝ) (i : I) := (x i - r) / (2*r)

def Staggered (r W H : ℝ) (x y : I → ℝ) : Prop :=
  W = 2*r*(1+√3) ∧ H = 8*r ∧ ∃ e, Pattern (unit r x) (unit r y) e

def area (r : ℝ) := 16*(1+√3)*r^2

/-- Arbitrary closed disks, including tangencies. Both orientations are allowed. -/
def Claim : Prop :=
  ∀ r : ℝ, 0 < r →
    (∃ W H x y, Packing (n := 11) r W H x y ∧ W*H = area r) ∧
    ∀ W H x y, Packing (n := 11) r W H x y →
      area r ≤ W*H ∧ (W*H = area r →
        Staggered r W H x y ∨ Staggered r H W y x)

def inward (s : Bool) (a x : ℝ) := if s then a-x else x

variable {a b : ℝ}

structure Near (p : Box 11 a b) (e : Labels) : Prop where
  lo : 1.730 ≤ a
  hi : a ≤ 1.733
  top : b ≤ 3.0032
  wall : ∀ s j, inward s a (p.x (e (outer s j))) ≤ 0.01
  between : ∀ s j, p.y (e (outer s j.castSucc)) ≤ p.y (e (mid j)) ∧
    p.y (e (mid j)) ≤ p.y (e (outer s j.succ))
  inside : ∀ s j, 0.01 ≤ inward s a (p.x (e (mid j)))

def Small (a b : ℝ) := (1+a)*(1+b) ≤ 4*(1+√3)

structure Inputs : Prop where
  sharp : ∀ r : ℝ, 0 < r → ∃ W H x y, Packing (n := 11) r W H x y ∧ W*H = area r
  thin : ∀ {a b}, Box 11 a b → Small a b → 0 ≤ a → a ≤ 7/8 → False
  localize : ∀ {a b} (p : Box 11 a b), Small a b → 7/8 ≤ a → a ≤ b → ∃ e, Near p e
  rigid : ∀ {a b} (p : Box 11 a b) (e), Small a b → Near p e →
    a = √3 ∧ b = 3 ∧ Pattern p.x p.y e

private theorem oriented (h : Inputs) {r W H : ℝ} {x y : I → ℝ}
    (z : Packing r W H x y) (hw : W ≤ H) (he : W*H ≤ area r) :
    W*H = area r ∧ Staggered r W H x y := by
  obtain ⟨hr,hx,hy,hs⟩ := packing_iff.mp z
  have hd : 0 < 2*r := by positivity
  let a := W/(2*r)-1
  let b := H/(2*r)-1
  have bounds {w : ℝ} {f : I → ℝ} (hf : ∀ i, r ≤ f i ∧ f i ≤ w-r) (i : I) :
      0 ≤ unit r f i ∧ unit r f i ≤ w/(2*r)-1 := by
    unfold unit
    constructor
    · exact div_nonneg (sub_nonneg.mpr (hf i).1) hd.le
    · field_simp
      linarith [(hf i).2]
  have sep (i j) (e : i ≠ j) :
      1 ≤ (unit r x i-unit r x j)^2 + (unit r y i-unit r y j)^2 := by
    unfold unit
    rw [← sub_div, ← sub_div, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right,
      div_pow, div_pow, ← add_div, le_div_iff₀ (by positivity), one_mul]
    exact hs i j e
  let p : Box 11 a b := ⟨_,_,bounds hx,bounds hy,sep⟩
  have ha := (p.hx 0).1.trans (p.hx 0).2
  have hab : a ≤ b := sub_le_sub (div_le_div_of_nonneg_right hw hd.le) le_rfl
  have sm : Small a b := by
    unfold Small a b
    rw [add_sub_cancel, add_sub_cancel, div_mul_div_comm, ← sq, div_le_iff₀ (by positivity)]
    unfold area at he
    linarith only [he]
  obtain ⟨e,hn⟩ := h.localize p sm (le_of_not_ge (h.thin p sm ha)) hab
  obtain ⟨ea,eb,pat⟩ := h.rigid p e sm hn
  have ew : W = 2*r*(1+√3) := by
    unfold a at ea
    field_simp at ea
    linarith
  have eh : H = 8*r := by
    unfold b at eb
    field_simp at eb
    linarith
  exact ⟨by rw [ew,eh]; unfold area; ring, ew,eh,e,pat⟩

theorem main_of_inputs (h : Inputs) : Claim := by
  intro r hr
  refine ⟨h.sharp r hr, ?_⟩
  intro W H x y p
  rcases lt_or_ge (area r) (W*H) with gt|he
  · exact ⟨gt.le,fun eq => (gt.ne eq.symm).elim⟩
  rcases le_total W H with hw|hw
  · obtain ⟨eq,g⟩ := oriented h p hw he
    exact ⟨eq.ge,fun _ => .inl g⟩
  obtain ⟨hr',hx,hy,hs⟩ := packing_iff.mp p
  have t : Packing r H W y x := packing_iff.mpr
    ⟨hr',hy,hx,fun i j hij => by rw [add_comm]; exact hs i j hij⟩
  obtain ⟨eq,g⟩ := oriented h t hw (by rwa [mul_comm])
  rw [mul_comm] at eq
  exact ⟨eq.ge,fun _ => .inr g⟩

end
end Eleven
