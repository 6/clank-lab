import Rectangle.Reduction

namespace Rectangle

/-- Closed Euclidean disks in a closed rectangle, with disjoint interiors.
The squared-distance definitions allow both wall and disk tangency. -/
structure Packing {n : ℕ} (r W H : ℝ) (x y : Fin n → ℝ) : Prop where
  radius : 0 < r
  inside : ∀ i u v, (u-x i)^2+(v-y i)^2 ≤ r^2 →
    0 ≤ u ∧ u ≤ W ∧ 0 ≤ v ∧ v ≤ H
  disjoint : ∀ i j, i ≠ j → ∀ u v,
    (u-x i)^2+(v-y i)^2 < r^2 → (u-x j)^2+(v-y j)^2 < r^2 → False

def Bound (n : ℕ) : Prop :=
  ∀ (r W H : ℝ) (x y : Fin n → ℝ), Packing r W H x y → (n : ℝ)*r^2/(W*H) ≤ 1/4

def Attains (n : ℕ) : Prop :=
  ∃ (r W H : ℝ) (x y : Fin n → ℝ), Packing r W H x y ∧ (n : ℝ)*r^2/(W*H) = 1/4

variable {n : ℕ} {r W H : ℝ} {x y : Fin n → ℝ}

theorem packing_iff : Packing r W H x y ↔ 0 < r ∧
    (∀ i, r ≤ x i ∧ x i ≤ W-r) ∧ (∀ i, r ≤ y i ∧ y i ≤ H-r) ∧
    (∀ i j, i ≠ j → (2*r)^2 ≤ (x i-x j)^2+(y i-y j)^2) := by
  constructor
  · intro z
    refine ⟨z.radius,?_,?_,?_⟩
    · intro i
      have l := (z.inside i (x i-r) (y i) (by ring_nf; exact le_rfl)).1
      have h := (z.inside i (x i+r) (y i) (by ring_nf; exact le_rfl)).2.1
      constructor <;> linarith
    · intro i
      have l := (z.inside i (x i) (y i-r) (by ring_nf; exact le_rfl)).2.2.1
      have h := (z.inside i (x i) (y i+r) (by ring_nf; exact le_rfl)).2.2.2
      constructor <;> linarith
    · intro i j h
      by_contra! e
      apply z.disjoint i j h ((x i+x j)/2) ((y i+y j)/2) <;> linarith only [e]
  · rintro ⟨hr,hx,hy,hs⟩
    refine ⟨hr,?_,?_⟩
    · intro i u v h
      have hu : -r ≤ u-x i ∧ u-x i ≤ r := by
        constructor <;> nlinarith [sq_nonneg (v-y i)]
      have hv : -r ≤ v-y i ∧ v-y i ≤ r := by
        constructor <;> nlinarith [sq_nonneg (u-x i)]
      refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hu,hv,hx i,hy i]
    · intro i j hij u v hi hj
      linarith only [hs i j hij,hi,hj,sq_nonneg (2*u-x i-x j),sq_nonneg (2*v-y i-y j)]

theorem bound_of_claim (hn : 0 < n) (hc : Claim n) : Bound n := by
  intro r W H x y z
  obtain ⟨hr,hx,hy,hs⟩ := packing_iff.mp z
  have hw : 0 < W := by linarith [hx ⟨0,hn⟩]
  have hh : 0 < H := by linarith [hy ⟨0,hn⟩]
  rw [div_le_iff₀ (mul_pos hw hh)]
  linarith only [hc r W H x y hr hx hy hs]

/-- Integer coordinates are sufficient for all the explicit examples. -/
def Test (n : ℕ) (r W H : ℤ) (x y : Fin n → ℤ) : Prop :=
  0 < r ∧ (∀ i, r ≤ x i ∧ x i ≤ W-r) ∧ (∀ i, r ≤ y i ∧ y i ≤ H-r) ∧
    (∀ i j, i ≠ j → (2*r)^2 ≤ (x i-x j)^2+(y i-y j)^2)

theorem realize (r W H : ℤ) (x y : Fin n → ℤ) (h : Test n r W H x y) :
    Packing (n:=n) (r : ℝ) W H (fun i => x i) (fun i => y i) := by
  obtain ⟨hr,hx,hy,hs⟩ := h
  apply packing_iff.mpr
  refine ⟨by exact_mod_cast hr, ?_, ?_, ?_⟩
  · intro i; exact_mod_cast hx i
  · intro i; exact_mod_cast hy i
  · intro i j hij; exact_mod_cast hs i j hij

def gridX (m : ℕ) (i : Fin n) : ℤ := 1+2*(i.val % m : ℕ)
def gridY (m : ℕ) (i : Fin n) : ℤ := 1+2*(i.val / m : ℕ)

theorem attainsNine : Attains 9 := by
  have h : Test 9 1 6 6 (gridX 3) (gridY 3) := by unfold Test; decide
  exact ⟨_,_,_,_,_,realize _ _ _ _ _ h,by norm_num⟩

theorem attainsTen : Attains 10 := by
  have h : Test 10 1 4 10 (gridX 2) (gridY 2) := by unfold Test; decide
  exact ⟨_,_,_,_,_,realize _ _ _ _ _ h,by norm_num⟩

/-- Ruda's positive control with the vertical row spacing rounded up. -/
def staggerX (i : Fin 11) : ℤ :=
  if i.val < 4 then 100+200*(i.val : ℤ)
  else if i.val < 7 then 200+200*((i.val : ℤ)-4)
  else 100+200*((i.val : ℤ)-7)
def staggerY (i : Fin 11) : ℤ := if i.val < 4 then 100 else if i.val < 7 then 274 else 448

theorem eleven : ¬ Bound 11 := by
  have h : Test 11 100 800 548 staggerX staggerY := by unfold Test; decide
  intro bad
  have := bad _ _ _ _ _ (realize _ _ _ _ _ h)
  norm_num at this

end Rectangle
