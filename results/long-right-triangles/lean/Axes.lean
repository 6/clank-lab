import Grid
import Local
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! We use an infinite pool
and pass to finitely many tests *after* the grid argument. Each quantifier
over pairs is along the same free ultrafilter. Finite conjunctions thus
preserve a common subpool, even for vector-valued assignments. -/
noncomputable section
open Filter
namespace Graham.Axes
abbrev k := IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ)
abbrev Space := Submodule k ℂ
def UnitIn (E : Subfield ℂ) (z : ℂ) : Prop := z ∈ E ∧ ‖z‖ = 1

variable {E : Subfield ℂ} {J : Type} [Finite J] {q : J → ℂ}

lemma UnitIn.one : UnitIn E 1 := ⟨E.one_mem,norm_one⟩
lemma UnitIn.mul {x y : ℂ} (hx : UnitIn E x) (hy : UnitIn E y) : UnitIn E (x*y) :=
  ⟨E.mul_mem hx.1 hy.1, by rw [norm_mul,hx.2,hy.2,mul_one]⟩
lemma UnitIn.ne {x : ℂ} (hx : UnitIn E x) : x ≠ 0 :=
  norm_ne_zero_iff.mp (hx.2 ▸ one_ne_zero : ‖x‖ ≠ 0)
lemma UnitIn.zpow {x : ℂ} (hx : UnitIn E x) (n : ℤ) : UnitIn E (x^n) :=
  ⟨zpow_mem hx.1 n, by rw [norm_zpow,hx.2,one_zpow]⟩

def pairs (w : ℕ → ℕ → ℂ) (s : Set ℕ) : Space :=
  Submodule.span k {z | ∃ m ∈ s, ∃ n ∈ s, m < n ∧ w m n = z}

/-- Single-coordinate tests. -/
structure Axis (E : Subfield ℂ) (a : ℂ) where
  w : ℕ → ℕ → ℂ
  unit : ∀ m n, m < n → UnitIn E (w m n)
  one : ∀ s : Set ℕ, s.Infinite → 1 ∈ pairs w s
  between : ∀ s : Set ℕ, s.Infinite → ∀ (x : ℂ) (V : Space) (L h : ℕ), h ≤ L →
    (∀ y ∈ pairs w s, x*y ∈ V) → (∀ y ∈ pairs w s, x*a^L*y ∈ V) →
    ∀ y ∈ pairs w s, x*a^h*y ∈ V

def along (w : ℕ → ℕ → ℂ) (V : Space) : Space where
  carrier := {x | ∀ᶠ m in hyperfilter ℕ, ∀ᶠ n in hyperfilter ℕ, x * w m n ∈ V}
  zero_mem' := Eventually.of_forall fun _ => Eventually.of_forall fun _ => by simp
  add_mem' := by
    intro x y hx hy
    exact (Eventually.and hx hy).mono fun m h => (h.1.and h.2).mono fun n h' =>
      by rw [add_mul]; exact V.add_mem h'.1 h'.2
  smul_mem' := by
    intro r x hx
    exact Eventually.mono hx fun m h => h.mono fun n h' =>
      by rw [smul_mul_assoc]; exact V.smul_mem r h'

lemma extend {V : Space} {x : ℂ} {s : Set ℕ} {w : ℕ → ℕ → ℂ}
    (mem : ∀ m ∈ s, ∀ n ∈ s, m < n → x * w m n ∈ V) :
    ∀ y ∈ pairs w s, x*y ∈ V := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨m,hm,n,hn,h,rfl⟩ := hz
    exact mem m hm n hn h
  | zero => simp
  | add _ _ _ _ h g => rw [mul_add]; exact V.add_mem h g
  | smul r _ _ h => rw [mul_smul_comm]; exact V.smul_mem r h

def Interval (a : ℂ) (V : Space) :=
  ∀ (x : ℂ) (L h : ℕ), h ≤ L → x ∈ V → x*a^L ∈ V → x*a^h ∈ V

variable {a : ℂ} (A : Axis E a) (V : Space)
lemma smaller : along A.w V ≤ V := by
  intro x hx
  obtain ⟨s,hs,h⟩ := pool (P := fun m n => x * A.w m n ∈ V) hx
  simpa using extend h 1 (A.one s hs)

lemma next : Interval a (along A.w V) := by
  intro x L h le hx hy
  by_contra bad
  have fail : ∀ᶠ m in hyperfilter ℕ, ∀ᶠ n in hyperfilter ℕ, x*a^h*A.w m n ∉ V :=
    (Ultrafilter.eventually_not.mpr bad).mono fun _ e => Ultrafilter.eventually_not.mpr e
  obtain ⟨s,hs,p⟩ := pool (P := fun m n => x*A.w m n ∈ V ∧ x*a^L*A.w m n ∈ V ∧
      x*a^h*A.w m n ∉ V) ((Eventually.and hx (Eventually.and hy fail)).mono
      fun _ e => e.1.and (e.2.1.and e.2.2))
  have all := A.between s hs x V L h le
    (extend fun _ hi _ hj lt => (p _ hi _ hj lt).1)
    (extend fun _ hi _ hj lt => (p _ hi _ hj lt).2.1)
  obtain ⟨i,hi⟩ := hs.nonempty
  obtain ⟨j,hj,lt⟩ := hs.exists_gt i
  exact (p _ hi _ hj lt).2.2 (all _ (Submodule.subset_span ⟨i,hi,j,hj,lt,rfl⟩))

def Hits (E : Subfield ℂ) (q : J → ℂ) (V : Space) :=
  ∀ x, UnitIn E x → ∃ j, x*q j ∈ V

lemma keep (hit : Hits E q V) : Hits E q (along A.w V) := by
  intro x hx
  have h : ∀ᶠ m in hyperfilter ℕ, ∀ᶠ n in hyperfilter ℕ, ∃ j, x*q j*A.w m n ∈ V :=
    Eventually.of_forall fun m =>
      ((eventually_gt_atTop m).filter_mono Nat.hyperfilter_le_atTop).mono fun n lt => by
        obtain ⟨j,hj⟩ := hit _ (hx.mul (A.unit m n lt))
        exact ⟨j,by rw [mul_right_comm]; exact hj⟩
  exact Ultrafilter.eventually_exists_iff.mp
    (h.mono fun _ e => Ultrafilter.eventually_exists_iff.mp e)

lemma refine_all (axes : ∀ j, Axis E (q j)) (hit : Hits E q V) (ds : List J) :
    ∃ W : Space, W ≤ V ∧ Hits E q W ∧ ∀ j ∈ ds, Interval (q j) W := by
  induction ds with
  | nil => exact ⟨V,le_rfl,hit,by simp⟩
  | cons j t ih =>
    obtain ⟨W,sub,cover,iv⟩ := ih
    refine ⟨_, (smaller (axes j) W).trans sub, keep (axes j) W cover, ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|bt
    · exact next _ _
    intro x L h le hx hy
    exact (Eventually.and hx hy).mono fun m e => (e.1.and e.2).mono fun n en => by
      rw [mul_right_comm]
      exact iv b bt _ L h le en.1 (by rw [mul_right_comm]; exact en.2)

def grid (hq : ∀ j, UnitIn E (q j)) : TriangleGrid.Grid J {z // UnitIn E z} where
  go j i x := ⟨x.val * q j ^ i, x.property.mul ((hq j).zpow i)⟩
  zero _ _ := Subtype.ext (by simp)
  add j i l x := Subtype.ext (by simp [zpow_add₀ (hq j).ne,mul_comm,mul_left_comm])
  comm _ _ _ _ _ := Subtype.ext (mul_right_comm _ _ _)

/-- Hit one successor everywhere, then use Grid.cover. -/
theorem cover (hq : ∀ j, UnitIn E (q j)) (axes : ∀ j, Axis E (q j))
    (hit : Hits E q V) : (1 : ℂ) ∈ V := by
  classical
  let _ := Fintype.ofFinite J
  let ds := (Finset.univ : Finset J).toList
  have hd (j : J) : j ∈ ds := by simp [ds]
  obtain ⟨W,sub,hit',iv⟩ := refine_all V axes hit ds
  let P := fun x : {z // UnitIn E z} => x.val ∈ W
  have cv : (grid hq).Intervals P := by
    intro a x i j l ij jl hi hl
    have shift (t : ℤ) (ht : i ≤ t) :
        x.val*q a^i*q a^(t-i).toNat = x.val*q a^t := by
      rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (hq a).ne, Int.toNat_of_nonneg (by omega),
        show i + (t-i) = t by omega]
    change x.val*q a^j ∈ W
    rw [← shift j ij]
    exact iv a (hd a) _ (l-i).toNat _ (by omega) hi (by rw [shift l (by omega)]; exact hl)
  apply sub
  apply (grid hq).cover P cv ds ⟨1,UnitIn.one⟩
  intro w _
  obtain ⟨j,hj⟩ := hit' _ (w ⟨1,UnitIn.one⟩).property
  exact ⟨j,hd j,by simpa [P,grid] using hj⟩

#print axioms cover
end Graham.Axes
