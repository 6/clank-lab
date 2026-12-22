import Std

/-!
Unit-step detours in a finite transverse slice. Coordinates start at zero.
Boxes are the nonempty projections after clipping. A family may be empty.
All paths record membership at both ends and every intervening vertex.
-/
namespace Sandpile.Detour

abbrev Point (m : Nat) := Fin m → Nat

variable {m L : Nat} {x y z : Point m} {P : Point m → Prop}

def Grid (L : Nat) (x : Point m) : Prop := ∀ i, x i < L

def Edge (x y : Point m) : Prop :=
  ∃ a, (x a + 1 = y a ∨ y a + 1 = x a) ∧ ∀ j, j ≠ a → x j = y j

inductive Walk (P : Point m → Prop) (x : Point m) : Point m → Prop
  | start : P x → Walk P x x
  | step {u v} : Walk P x u → Edge u v → P v → Walk P x v

theorem Walk.last (h : Walk P x y) : P y := by
  cases h with
  | start hp => exact hp
  | step _ _ hp => exact hp

theorem Walk.trans (h : Walk P x y) (g : Walk P y z) : Walk P x z := by
  induction g with
  | start => exact h
  | step _ e hp ih => exact ih.step e hp

theorem Walk.reverse (h : Walk P x y) : Walk P y x := by
  induction h with
  | start hp => exact .start hp
  | step h e hp ih =>
    obtain ⟨a, d, eq⟩ := e
    exact (Walk.step (.start hp) ⟨a, d.symm, fun j ne => (eq j ne).symm⟩ h.last).trans ih

def put (x : Point m) (i : Fin m) (t : Nat) : Point m :=
  fun j => if j = i then t else x j

@[simp] theorem put_at (i : Fin m) (t : Nat) : put x i t i = t := by simp [put]

theorem put_off {j i : Fin m} (h : j ≠ i) (t : Nat) : put x i t j = x j := by
  simp [put, h]

@[simp] theorem put_self (i : Fin m) : put x i (x i) = x := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · exact put_off h _

private theorem increasing (i : Fin m) {a b : Nat} (ab : a ≤ b)
    (ok : ∀ t, a ≤ t → t ≤ b → P (put x i t)) :
    Walk P (put x i a) (put x i b) := by
  induction ab with
  | refl => exact .start (ok a (by omega) (by omega))
  | @step b le ih =>
    refine (ih (fun t l r => ok t l (by omega))).step ?_ (ok (b+1) (Nat.le.step le) (Nat.le_refl _))
    exact ⟨i, .inl (by simp), fun j ne => by simp [put, ne]⟩

theorem line (i : Fin m) (b : Nat)
    (ok : ∀ t, min (x i) b ≤ t → t ≤ max (x i) b → P (put x i t)) :
    Walk P x (put x i b) := by
  by_cases h : x i ≤ b
  · rw [Nat.min_eq_left h, Nat.max_eq_right h] at ok
    simpa using increasing i h ok
  · have h' : b ≤ x i := by omega
    rw [Nat.min_eq_right h', Nat.max_eq_left h'] at ok
    simpa using (increasing i h' ok).reverse

theorem grid_connected (hx : Grid L x) (hy : Grid L y) : Walk (Grid L) x y := by
  let v : Nat → Point m := fun k j => if j.val < k then y j else x j
  have hv (k : Nat) : Grid L (v k) := by
    intro j
    dsimp [v]
    split
    · exact hy j
    · exact hx j
  have path (k : Nat) (hk : k ≤ m) : Walk (Grid L) x (v k) := by
    induction k with
    | zero => simpa [v] using Walk.start hx
    | succ k ih =>
      let i : Fin m := ⟨k, by omega⟩
      have eq : v (k+1) = put (v k) i (y i) := by
        funext j
        by_cases h : j = i
        · subst j
          simp [v, i]
        · rw [put_off h]
          have hn : j.val ≠ k := fun e => h (Fin.ext e)
          simp only [v]
          split <;> split <;> first | rfl | omega
      rw [eq]
      refine (ih (by omega)).trans (line i _ ?_)
      intro t _ hi j
      by_cases h : j = i
      · subst j
        rw [put_at]
        have := hv k i
        have := hy i
        omega
      · rw [put_off h]
        exact hv k j
  have eq : v m = y := by funext j; simp [v, j.isLt]
  rw [← eq]
  exact path m (by omega)

private theorem spare (dim : 6 ≤ m) (a b c d e : Fin m) :
    ∃ i, i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d ∧ i ≠ e := by
  apply Classical.byContradiction
  intro no
  have sub : List.finRange m ⊆ [a,b,c,d,e] := by
    intro i _
    apply Classical.byContradiction
    intro h
    simp at h
    exact no ⟨i, h⟩
  have le := (List.nodup_finRange m).length_le_of_subset sub
  simp at le
  omega

structure Box (m : Nat) where
  lo : Point m
  hi : Point m

variable {B C : Box m} {i j : Fin m}

def Inside (B : Box m) (x : Point m) : Prop :=
  ∀ i, B.lo i ≤ x i ∧ x i ≤ B.hi i

/-- The closed one-step enlargement intersected with the grid. -/
def Near (L : Nat) (B : Box m) (x : Point m) : Prop :=
  ∀ i, B.lo i ≤ x i + 1 ∧ x i ≤ B.hi i + 1 ∧ x i < L

def Proper (L : Nat) (B : Box m) : Prop :=
  ∀ i, B.lo i ≤ B.hi i ∧ B.hi i < L ∧ (0 < B.lo i ∨ B.hi i + 1 < L)

/-- A single fixed choice for each axis, also at a clipped face. -/
def out (B : Box m) (i : Fin m) : Nat :=
  if 0 < B.lo i then B.lo i - 1 else B.hi i + 1

def shift (B : Box m) (x : Point m) (i : Fin m) := put x i (out B i)

theorem Inside.near (h : Inside B x) (g : Grid L x) : Near L B x := by
  intro i
  have := h i
  exact ⟨by omega, by omega, g i⟩

theorem Near.grid (h : Near L B x) : Grid L x := fun i => (h i).2.2

theorem outside_shift : ¬ Inside B (shift B x i) := by
  intro h
  have k := h i
  simp only [shift, put_at, out] at k
  split at k <;> omega

private theorem corridor (b : Proper L B) (n : Near L B x)
    (i : Fin m) {t : Nat} (l : min (x i) (out B i) ≤ t)
    (r : t ≤ max (x i) (out B i)) : Near L B (put x i t) := by
  intro j
  by_cases h : j = i
  · subst j
    rw [put_at]
    have hb := b i
    have hn := n i
    unfold out at l r
    split at l <;> split at r <;> omega
  · rw [put_off h]
    exact n j

theorem near_shift (b : Proper L B) (n : Near L B x) (i : Fin m) :
    Near L B (shift B x i) :=
  corridor b n i (Nat.min_le_right _ _) (Nat.le_max_right _ _)

theorem shift_line (b : Proper L B) (n : Near L B x) (i : Fin m)
    (ok : ∀ y, Near L B y → (∀ j, j ≠ i → y j = x j) → P y) :
    Walk P x (shift B x i) := by
  refine line i _ ?_
  intro t l r
  exact ok _ (corridor b n i l r) (fun _ h => put_off h _)

theorem shift_edge {a : Fin m} (d : x a + 1 = y a ∨ y a + 1 = x a)
    (same : ∀ j, j ≠ a → x j = y j) (h : i ≠ a) :
    Edge (shift B x i) (shift B y i) := by
  refine ⟨a, ?_, ?_⟩
  · simpa [shift, put, Ne.symm h] using d
  · intro j ne
    simp [shift, put, same j ne]

theorem shift_comm (h : i ≠ j) :
    shift B (shift B x i) j = shift B (shift B x j) i := by
  funext a
  by_cases ha : a = i
  · subst a
    simp [shift, put, h]
  · simp [shift, put, ha]

def Witness (B : Box m) (x : Point m) (i : Fin m) : Prop :=
  x i < B.lo i ∨ B.hi i < x i

theorem witness_of_outside (h : ¬ Inside B x) : ∃ i, Witness B x i := by
  apply Classical.byContradiction
  intro no
  apply h
  intro i
  have hn : ¬ Witness B x i := fun w => no ⟨i,w⟩
  unfold Witness at hn
  omega

theorem Witness.excludes (h : Witness B x i) (e : y i = x i) : ¬ Inside B y := by
  intro mem
  have := mem i
  unfold Witness at h
  omega

private theorem shifted_witness (B : Box m) (x : Point m) (i : Fin m) :
    Witness B (shift B x i) i := by
  simp only [Witness, shift, put_at, out]
  split <;> omega

abbrev Family (m : Nat) := Box m → Prop

def Free (F : Family m) (x : Point m) : Prop := ∀ B, F B → ¬ Inside B x

def Safe (L : Nat) (P : Point m → Prop) (F : Family m) (x : Point m) : Prop :=
  Grid L x ∧ P x ∧ Free F x

/-- On the clipped enlargement, keeping one coordinate fixed preserves P. -/
def Protect (L : Nat) (B : Box m) (P : Point m → Prop) (x : Point m)
    (w : Fin m) : Prop := ∀ y, Near L B y → y w = x w → P y

/-- Local hypotheses for a single pass. P records earlier exclusions. -/
structure Pass (L : Nat) (P : Point m → Prop) (F : Family m) : Prop where
  dim : 6 ≤ m
  proper : ∀ B, F B → Proper L B
  isolated : ∀ B, F B → ∀ C, F C → ∀ x, Near L B x → Inside C x → C = B
  guard : ∀ B, F B → ∀ x, Near L B x → P x → ∃ w, Protect L B P x w

variable {F : Family m} {w v : Fin m} {s : Point m}

namespace Pass

variable (D : Pass L P F)
include D

theorem safe_near (f : F B) (n : Near L B x) (p : P x) (o : ¬ Inside B x) :
    Safe L P F x := by
  refine ⟨n.grid, p, ?_⟩
  intro C fc h
  have := D.isolated B f C fc x n h
  subst C
  exact o h

theorem safe_shift (f : F B) (n : Near L B x) (g : Protect L B P x w)
    (iw : i ≠ w) : Safe L P F (shift B x i) := by
  have hn := near_shift (D.proper B f) n i
  exact D.safe_near f hn (g _ hn (put_off iw.symm _)) outside_shift

/-- Entry or exit. Both the prior witness and a current exclusion survive. -/
theorem connect_end (f : F B) (n : Near L B x) (g : Protect L B P x w)
    (o : Witness B x v) (iw : i ≠ w) (iv : i ≠ v) :
    Walk (Safe L P F) x (shift B x i) := by
  apply shift_line (D.proper B f) n
  intro y ny same
  exact D.safe_near f ny (g y ny (same w iw.symm)) (o.excludes (same v iv.symm))

/-- Introduce a second shift while retaining the first one, then undo the first.
If the two axes agree, the fixed target makes the two shifted vertices equal. -/
theorem connect_shifts (f : F B) (n : Near L B x) (g : Protect L B P x w)
    (iw : i ≠ w) (jw : j ≠ w) :
    Walk (Safe L P F) (shift B x i) (shift B x j) := by
  by_cases h : i = j
  · subst j
    exact .start (D.safe_shift f n g iw)
  have leg (a b : Fin m) (aw : a ≠ w) (bw : b ≠ w) (ba : b ≠ a) :
      Walk (Safe L P F) (shift B x a) (shift B (shift B x a) b) := by
    have ga : Protect L B P (shift B x a) w :=
      fun y ny eq => g y ny (eq.trans (put_off aw.symm _))
    exact D.connect_end f (near_shift (D.proper B f) n a) ga
      (shifted_witness B x a) bw ba
  have first := leg i j iw jw (Ne.symm h)
  rw [shift_comm h] at first
  exact first.trans (leg j i jw iw h).reverse

/-- At an interior point we carry paths to all usable shifted copies.
At an exterior point the same property follows from the path to the point. -/
def Ready (L : Nat) (P : Point m → Prop) (F : Family m) (s : Point m)
    (B : Box m) (x : Point m) : Prop :=
  ∃ w v : Fin m, ∀ i, i ≠ w → i ≠ v → Walk (Safe L P F) s (shift B x i)

def Lifted (L : Nat) (P : Point m → Prop) (F : Family m) (s x : Point m) : Prop :=
  Walk (Safe L P F) s x ∨ ∃ B, F B ∧ Inside B x ∧ Ready L P F s B x

theorem ready_of_path (f : F B) (n : Near L B x) (path : Walk (Safe L P F) s x) :
    Ready L P F s B x := by
  obtain ⟨w,g⟩ := D.guard B f x n path.last.2.1
  obtain ⟨v,o⟩ := witness_of_outside (path.last.2.2 B f)
  exact ⟨w, v, fun _ iw iv => path.trans (D.connect_end f n g o iw iv)⟩

/-- Local detour for an edge in the enlargement. At most five axes are
forbidden, including the edge direction itself. -/
theorem lift_edge (f : F B) (r : Ready L P F s B x) (e : Edge x y)
    (ny : Near L B y) (py : P y) : Lifted L P F s y := by
  obtain ⟨w,v,r⟩ := r
  obtain ⟨a,d,same⟩ := e
  obtain ⟨u,g⟩ := D.guard B f y ny py
  have cross (b : Fin m) : ∃ i, i ≠ u ∧ i ≠ b ∧ Walk (Safe L P F) s (shift B y i) := by
    obtain ⟨i,iw,iv,iu,ib,ia⟩ := spare D.dim w v u b a
    exact ⟨i,iu,ib,(r i iw iv).step (shift_edge d same ia) (D.safe_shift f ny g iu)⟩
  by_cases hy : Inside B y
  · obtain ⟨i,iu,_,h⟩ := cross u
    exact .inr ⟨B,f,hy,u,u,fun _ ju _ => h.trans (D.connect_shifts f ny g iu ju)⟩
  · obtain ⟨b,o⟩ := witness_of_outside hy
    obtain ⟨i,iu,ib,h⟩ := cross b
    exact .inl (h.trans (D.connect_end f ny g o iu ib).reverse)

end Pass

theorem Edge.reverse (e : Edge x y) : Edge y x := by
  obtain ⟨a,d,h⟩ := e
  exact ⟨a,d.symm,fun j ne => (h j ne).symm⟩

theorem Edge.near (e : Edge x y) (h : Inside B x) (g : Grid L y) : Near L B y := by
  obtain ⟨a,d,same⟩ := e
  intro j
  have hi := h j
  have close : x j ≤ y j + 1 ∧ y j ≤ x j + 1 := by
    by_cases eq : j = a
    · subst j
      omega
    · rw [same j eq]
      omega
  exact ⟨by omega, by omega, g j⟩

theorem Walk.map {Q : Point m → Prop} (h : Walk P x y) (f : ∀ x, P x → Q x) :
    Walk Q x y := by
  induction h with
  | start p => exact .start (f _ p)
  | step _ e p ih => exact ih.step e (f _ p)

namespace Pass

variable (D : Pass L P F)
include D

theorem advance (r : Lifted L P F s x) (e : Edge x y) (gy : Grid L y) (py : P y) :
    Lifted L P F s y := by
  rcases r with path | ⟨B,f,h,ready⟩
  · by_cases free : Free F y
    · exact .inl (path.step e ⟨gy,py,free⟩)
    · have hit : ∃ B, F B ∧ Inside B y := by
        apply Classical.byContradiction
        intro no
        exact free (fun B f h => no ⟨B,f,h⟩)
      obtain ⟨B,f,h⟩ := hit
      exact D.lift_edge f (D.ready_of_path f (e.reverse.near h path.last.1) path)
        e (h.near gy) py
  · exact D.lift_edge f ready e (e.near h gy) py

/-- Eliminate all excursions into F, without losing P anywhere on the path. -/
theorem detour (path : Walk (fun z => Grid L z ∧ P z) x y)
    (fx : Free F x) (fy : Free F y) : Walk (Safe L P F) x y := by
  have lift : Lifted L P F x y := by
    clear fy
    induction path with
    | start h => exact .inl (.start ⟨h.1,h.2,fx⟩)
    | step _ e p ih => exact D.advance ih e p.1 p.2
  rcases lift with h | ⟨B,f,h,_⟩
  · exact h
  · exact False.elim (fy B f h)

theorem escape (gx : Grid L x) (px : P x) : ∃ y, Safe L P F y := by
  by_cases hit : ∃ B, F B ∧ Inside B x
  · obtain ⟨B,f,h⟩ := hit
    have n := h.near gx
    obtain ⟨w,g⟩ := D.guard B f x n px
    obtain ⟨i,iw,_⟩ := spare D.dim w w w w w
    exact ⟨_, D.safe_shift f n g iw⟩
  · exact ⟨x,gx,px,fun B f h => hit ⟨B,f,h⟩⟩

end Pass

/-- A single excursion can be replaced wholly within the clipped enlargement.
The earlier exclusions P hold throughout. The witness may vary by vertex. -/
theorem local_detour (dim : 6 ≤ m) (b : Proper L B)
    (guard : ∀ z, Near L B z → P z → ∃ w, Protect L B P z w)
    (path : Walk (fun z => Near L B z ∧ P z) x y)
    (ox : ¬ Inside B x) (oy : ¬ Inside B y) :
    Walk (fun z => Near L B z ∧ P z ∧ ¬ Inside B z) x y := by
  let Q := fun z => Near L B z ∧ P z
  let one : Family m := fun C => C = B
  have D : Pass L Q one := by
    refine ⟨dim, ?_, ?_, ?_⟩
    · intro C h
      change C = B at h
      subst C
      exact b
    · intro C h C' h' _ _ _
      exact Eq.trans h' (Eq.symm h)
    · intro C h z n p
      change C = B at h
      subst C
      obtain ⟨w,g⟩ := guard z n p.2
      exact ⟨w,fun u nu eq => ⟨nu,g u nu eq⟩⟩
  have free (z : Point m) (o : ¬ Inside B z) : Free one z := by
    intro C h
    change C = B at h
    subst C
    exact o
  have p : Walk (fun z => Grid L z ∧ Q z) x y :=
    path.map (fun _ h => ⟨h.1.grid,h⟩)
  exact (D.detour p (free x ox) (free y oy)).map
    (fun _ h => ⟨h.2.1.1,h.2.1.2,h.2.2 B rfl⟩)

/-! Discharge the local hypotheses using sup distance on the clipped boxes. -/

def Close (r : Nat) (x y : Point m) : Prop :=
  ∀ i, x i ≤ y i + r ∧ y i ≤ x i + r

/-- Distinct boxes have sup distance strictly greater than r. -/
def Separated (r : Nat) (F : Family m) : Prop :=
  ∀ B, F B → ∀ C, F C → ∀ x y, Inside B x → Inside C y → Close r x y → B = C

/-- Nonempty clipped boxes with sup diameter at most d. -/
def Bounded (L d : Nat) (F : Family m) : Prop :=
  ∀ B, F B → ∀ i, B.lo i ≤ B.hi i ∧ B.hi i < L ∧ B.hi i ≤ B.lo i + d

variable {r d : Nat} {S A : Family m}

theorem Bounded.proper (b : Bounded L d F) (short : d + 1 < L)
    (B : Box m) (f : F B) : Proper L B := by
  intro i
  have := b B f i
  exact ⟨this.1, this.2.1, by omega⟩

theorem Near.close_inside (n : Near L B x) (b : Proper L B) :
    ∃ y, Inside B y ∧ Close 1 x y := by
  refine ⟨fun i => max (B.lo i) (min (B.hi i) (x i)), ?_, ?_⟩
  · intro i
    have := b i
    dsimp
    omega
  · intro i
    have := n i
    dsimp
    omega

theorem Separated.isolated (sep : Separated r F) (gap : 1 ≤ r)
    (proper : ∀ B, F B → Proper L B)
    (B : Box m) (f : F B) (C : Box m) (g : F C) (x : Point m)
    (n : Near L B x) (h : Inside C x) : C = B := by
  obtain ⟨y,hy,cl⟩ := n.close_inside (proper B f)
  apply sep C g B f x y h hy
  intro i
  have := cl i
  omega

/-- At most one previously excluded box meets this one-step enlargement. -/
theorem unique_near (small : Bounded L d S) (sep : Separated r A)
    (gap : d + 2 ≤ r) (f : S B) {C' : Box m} (g : A C) (g' : A C')
    (n : Near L B x) (h : Inside C x) (n' : Near L B y) (h' : Inside C' y) :
    C = C' := by
  apply sep C g C' g' x y h h'
  intro i
  have hb := small B f i
  have hx := n i
  have hy := n' i
  omega

theorem protect_prior (dim : 6 ≤ m) (small : Bounded L d S) (sep : Separated r A)
    (gap : d + 2 ≤ r) (B : Box m) (f : S B) (x : Point m)
    (_ : Near L B x) (free : Free A x) : ∃ w, Protect L B (Free A) x w := by
  by_cases hit : ∃ C, A C ∧ ∃ y, Near L B y ∧ Inside C y
  · obtain ⟨C,g,y,ny,hy⟩ := hit
    obtain ⟨w,o⟩ := witness_of_outside (free C g)
    refine ⟨w, ?_⟩
    intro z nz eq C' g' hz
    have e := unique_near small sep gap f g g' ny hy nz hz
    subst C'
    exact o.excludes eq hz
  · refine ⟨⟨0, by omega⟩, ?_⟩
    intro z nz _ C g hz
    exact hit ⟨C,g,z,nz,hz⟩

variable {d₁ d₂ r₁ r₂ : Nat}

/-- S is the small family, A the large one. Only within-family gaps are needed.
The transverse hypotheses hold, for example, for diameters 2T₁ and 2T₂
and strict separation thresholds 10 and 100(2T₁+1), respectively. -/
structure Slice (L d₁ d₂ r₁ r₂ : Nat) (S A : Family m) : Prop where
  dim : 6 ≤ m
  small : Bounded L d₁ S
  large : Bounded L d₂ A
  short₁ : d₁ + 1 < L
  short₂ : d₂ + 1 < L
  sep₁ : Separated r₁ S
  sep₂ : Separated r₂ A
  gap₁ : 1 ≤ r₁
  gap₂ : d₁ + 2 ≤ r₂

namespace Slice

variable (H : Slice L d₁ d₂ r₁ r₂ S A)
include H

theorem large_pass : Pass L (fun _ => True) A := by
  have b := H.large.proper H.short₂
  have gap := H.gap₂
  exact ⟨H.dim, b, H.sep₂.isolated (by omega) b,
    fun _ _ _ _ _ => ⟨⟨0, Nat.lt_of_lt_of_le (by omega : 0 < 6) H.dim⟩, fun _ _ _ => trivial⟩⟩

theorem small_pass : Pass L (Free A) S := by
  have b := H.small.proper H.short₁
  exact ⟨H.dim, b, H.sep₁.isolated H.gap₁ b,
    protect_prior H.dim H.small H.sep₂ H.gap₂⟩

/-- A retained vertex exists even if the starting corner is covered. -/
theorem nonempty : ∃ x, Safe L (Free A) S x := by
  let x : Point m := fun _ => 0
  have gx : Grid L x := fun _ => Nat.lt_trans (Nat.zero_lt_succ _) H.short₂
  obtain ⟨y,hy⟩ := H.large_pass.escape gx trivial
  exact H.small_pass.escape hy.1 hy.2.2

/-- Full complement connectivity by grid edges, including boundary vertices. -/
theorem connected (hx : Safe L (Free A) S x) (hy : Safe L (Free A) S y) :
    Walk (Safe L (Free A) S) x y := by
  have base : Walk (fun z => Grid L z ∧ True) x y :=
    (grid_connected hx.1 hy.1).map (fun _ gz => ⟨gz,trivial⟩)
  have first := H.large_pass.detour base hx.2.1 hy.2.1
  exact H.small_pass.detour (first.map (fun _ h => ⟨h.1,h.2.2⟩)) hx.2.2 hy.2.2

end Slice

end Sandpile.Detour
