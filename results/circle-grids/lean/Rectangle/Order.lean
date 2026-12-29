import Rectangle.Interpolate
import Mathlib.Data.Fin.Tuple.Sort

/-! Bounds from consecutive gaps, in order of increasing abscissa. -/
namespace Rectangle

variable {a b B : ℝ}

structure Ordered (a b : ℝ) extends Box 10 a b where
  inc : Monotone x

theorem ordered (p : Box 10 a b) : Nonempty (Ordered a b) := by
  let u := Tuple.sort p.x
  exact ⟨⟨⟨p.x ∘ u, p.y ∘ u, fun i => p.hx _, fun i => p.hy _,
    fun i j h => p.sep _ _ (u.injective.ne h)⟩, Tuple.monotone_sort p.x⟩⟩

namespace Ordered
variable (z : Ordered a b)

def reflect : Ordered a b where
  x i := a - z.x i.rev
  y i := z.y i.rev
  hx i := by constructor <;> linarith only [z.hx i.rev]
  hy i := z.hy _
  sep i j h := by
    rw [sub_sub_sub_cancel_left, ← neg_sub (z.x i.rev), neg_sq]
    exact z.sep _ _ (Fin.rev_injective.ne h)
  inc := fun _ _ h => sub_le_sub_left (z.inc (Fin.rev_le_rev.mpr h)) _

theorem diff (i j : Fin 10) (h : i < j) {w d : ℝ}
    (hx : z.x j - z.x i ≤ w) (hwd : w^2+d^2 ≤ 1) :
    d ≤ |z.y i-z.y j| := by
  apply gap (z.sep _ _ h.ne) _ hwd
  rwa [abs_of_nonpos (sub_nonpos.mpr (z.inc h.le)), neg_sub]

theorem span {m : ℕ} (lo hi : Fin 10) (hm : 0 < m)
    (fit : lo.val + m ≤ hi.val) {w : ℝ}
    (hb : b < B) (_hB : 0 ≤ B)
    (h : w^2+(B/m)^2 ≤ 1) : w ≤ z.x hi - z.x lo := by
  by_contra! e
  let u : Fin (m+1) → Fin 10 := fun i => ⟨lo.val+i.val,by omega⟩
  have xu (i) : z.x lo ≤ z.x (u i) ∧ z.x (u i) ≤ z.x hi := by
    constructor <;> apply z.inc <;> rw [Fin.le_def] <;> simp only [u] <;> omega
  have hb0 := (z.hy 0).1.trans (z.hy 0).2
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨i,j,hij,hclose⟩ := collision hm (show 0 ≤ b/m by positivity)
    (Nat.lt_succ_self _) (z.y ∘ u)
    (fun i => ⟨(z.hy _).1, by rw [mul_div_cancel₀ _ hm'.ne']; exact (z.hy _).2⟩)
  have ne : u i ≠ u j := by
    intro eq; apply hij; apply Fin.ext; exact Nat.add_left_cancel (congrArg Fin.val eq)
  have dd := gap (z.sep _ _ ne) (show |z.x (u i)-z.x (u j)| ≤ w by
    rw [abs_le]; constructor <;> linarith only [e,xu i,xu j]) h
  exact (div_lt_div_of_pos_right hb hm').not_ge (dd.trans hclose)

/-- Four points close to the wall constrain the fifth. The optional
improvement u accounts for the horizontal offset of the two neighbours
that enclose the fifth point in vertical order. -/
theorem fifth {w f p q u r : ℝ}
    (hb : b < B) (hp : w^2+p^2 ≤ 1) (hq : f^2+q^2 ≤ 1)
    (hu : u ≤ 0 ∨ (B-2*p)^2+u^2 ≤ 1)
    (hr : (f-u)^2+r^2 ≤ 1)
    (he : B ≤ 3*p+q) (hi : B ≤ 2*p+q+r)
    (hw : z.x 3 ≤ w) : f ≤ z.x 4 := by
  by_contra! hf
  let v : Fin 4 → Fin 10 := fun i => i.castLE (by decide)
  let s := Tuple.sort (z.y ∘ v)
  let j := v ∘ s
  have js : Monotone (z.y ∘ j) := Tuple.monotone_sort (z.y ∘ v)
  have ji : Function.Injective j := by
    have hv : Function.Injective v := by intro i k h; exact Fin.ext (congrArg (fun x : Fin 10 => x.val) h)
    exact hv.comp s.injective
  have hj (i) : j i ≤ 3 := by change (s i).val ≤ 3; omega
  have near (i) : z.x (j i) ≤ w := (z.inc (hj i)).trans hw
  have step (i k) (c : i < k) : p ≤ z.y (j k)-z.y (j i) := by
    have h := gap (z.sep _ _ (ji.ne c.ne)) (show |z.x (j i)-z.x (j k)| ≤ w by
      rw [abs_le]; constructor <;>
        linarith only [near i,near k,(z.hx (j i)).1,(z.hx (j k)).1]) hp
    rwa [abs_of_nonpos (sub_nonpos.mpr (show z.y (j i) ≤ z.y (j k) from js c.le)), neg_sub] at h
  have away (i) : q ≤ |z.y (j i)-z.y 4| :=
    z.diff _ _ (lt_of_le_of_lt (hj i) (by decide)) (by linarith [(z.hx (j i)).1]) hq
  have h₁ := step 0 1 (by decide)
  have h₂ := step 1 2 (by decide)
  have h₃ := step 2 3 (by decide)
  have lo := (z.hy (j 0)).1
  have up := (z.hy (j 3)).2
  have between (i k) (c : i < k) (g : z.y (j k)-z.y (j i) ≤ b-2*p)
      (l : z.y (j i) ≤ z.y 4) (h : z.y 4 ≤ z.y (j k)) : False := by
    have off : u ≤ |z.x (j i)-z.x (j k)| := by
      rcases hu with ht|ht
      · exact ht.trans (abs_nonneg _)
      have t := z.sep _ _ (ji.ne c.ne)
      rw [add_comm] at t
      apply gap t _ ht
      rw [abs_of_nonpos (sub_nonpos.mpr (show z.y (j i) ≤ z.y (j k) from js c.le)),neg_sub]; linarith
    have large (m) (hm : u ≤ z.x (j m)) : r ≤ |z.y (j m)-z.y 4| :=
      z.diff _ _ (lt_of_le_of_lt (hj m) (by decide)) (by linarith) hr
    have aux : u ≤ z.x (j i) ∨ u ≤ z.x (j k) := by
      rw [le_abs] at off
      rcases off with h'|h'
      · exact .inl (by linarith [(z.hx (j k)).1])
      · exact .inr (by linarith [(z.hx (j i)).1])
    rcases aux with h'|h'
    · have s₁ := large i h'
      have s₂ := away k
      rw [abs_of_nonpos (sub_nonpos.mpr l)] at s₁
      rw [abs_of_nonneg (sub_nonneg.mpr h)] at s₂
      linarith only [s₁,s₂,hb,hi,g]
    · have s₁ := away i
      have s₂ := large k h'
      rw [abs_of_nonpos (sub_nonpos.mpr l)] at s₁
      rw [abs_of_nonneg (sub_nonneg.mpr h)] at s₂
      linarith only [s₁,s₂,hb,hi,g]
  rcases le_total (z.y 4) (z.y (j 0)) with e₀|e₀
  · have h := away 0
    rw [abs_of_nonneg (sub_nonneg.mpr e₀)] at h
    linarith only [h,h₁,h₂,h₃,up,(z.hy 4).1,hb,he]
  rcases le_total (z.y 4) (z.y (j 1)) with e₁|e₁
  · exact between 0 1 (by decide) (by linarith) e₀ e₁
  rcases le_total (z.y 4) (z.y (j 2)) with e₂|e₂
  · exact between 1 2 (by decide) (by linarith) e₁ e₂
  rcases le_total (z.y 4) (z.y (j 3)) with e₃|e₃
  · exact between 2 3 (by decide) (by linarith) e₂ e₃
  have h := away 3
  rw [abs_of_nonpos (sub_nonpos.mpr e₃)] at h
  linarith only [h,h₁,h₂,h₃,lo,(z.hy 4).2,hb,he]

/-- In vertical order among the rightmost six, one of three disjoint
consecutive pairs consists of two of the rightmost four. -/
theorem sixth {f t d e : ℝ} (hf : f ≤ z.x 4) (ht : t ≤ z.x 6)
    (hd : (a-f)^2+d^2 ≤ 1) (he : (a-t)^2+e^2 ≤ 1) : 4*d+e ≤ b := by
  let v : Fin 6 → Fin 10 := fun i => ⟨4+i.val,by omega⟩
  let s := Tuple.sort (z.y ∘ v)
  let j := v ∘ s
  have js : Monotone (z.y ∘ j) := Tuple.monotone_sort (z.y ∘ v)
  have ji : Function.Injective j := by
    have hv : Function.Injective v := by
      intro i k h
      apply Fin.ext
      exact Nat.add_left_cancel (congrArg (fun x : Fin 10 => x.val) h)
    exact hv.comp s.injective
  have hj (i) : 4 ≤ j i := by change 4 ≤ 4 + (s i).val; omega
  have step (i k) (c : i < k) {u r : ℝ} (h : (a-u)^2+r^2 ≤ 1)
      (hi : u ≤ z.x (j i)) (hk : u ≤ z.x (j k)) : r ≤ z.y (j k)-z.y (j i) := by
    have hh := gap (z.sep _ _ (ji.ne c.ne)) (show |z.x (j i)-z.x (j k)| ≤ a-u by
      rw [abs_le]; constructor <;>
        linarith only [hi,hk,(z.hx (j i)).2,(z.hx (j k)).2]) h
    rwa [abs_of_nonpos (sub_nonpos.mpr
      (show z.y (j i) ≤ z.y (j k) from js c.le)), neg_sub] at hh
  have each (i k) (c : i < k) := step i k c hd
    (hf.trans (z.inc (hj i))) (hf.trans (z.inc (hj k)))
  have either (i k) (c : i < k) : e ≤ z.y (j k)-z.y (j i) ∨
      ∃ m, (m = i ∨ m = k) ∧ j m < 6 := by
    by_cases hi : 6 ≤ j i
    · by_cases hk : 6 ≤ j k
      · exact .inl (step i k c he (ht.trans (z.inc hi)) (ht.trans (z.inc hk)))
      · exact .inr ⟨k,.inr rfl,lt_of_not_ge hk⟩
    · exact .inr ⟨i,.inl rfl,lt_of_not_ge hi⟩
  have h₀ := (z.hy (j 0)).1
  have h₁ := each 0 1 (by decide)
  have h₂ := each 1 2 (by decide)
  have h₃ := each 2 3 (by decide)
  have h₄ := each 3 4 (by decide)
  have h₅ := each 4 5 (by decide)
  have h₆ := (z.hy (j 5)).2
  rcases either 0 1 (by decide) with h|⟨i,hi,hi'⟩
  · linarith only [h₀,h,h₂,h₃,h₄,h₅,h₆]
  rcases either 2 3 (by decide) with h|⟨k,hk,hk'⟩
  · linarith only [h₀,h₁,h₂,h,h₄,h₅,h₆]
  rcases either 4 5 (by decide) with h|⟨l,hl,hl'⟩
  · linarith only [h₀,h₁,h₂,h₃,h₄,h,h₆]
  have := ji.ne (show i ≠ k by omega)
  have := ji.ne (show i ≠ l by omega)
  have := ji.ne (show k ≠ l by omega)
  have := hj i
  have := hj k
  have := hj l
  omega

/-- The three vertical gaps include a distinct pair avoiding each of
the two extreme abscissae. -/
theorem fourGaps {i j k l p q r : ℝ}
    (hi : 0 ≤ i ∧ i ≤ b) (hj : 0 ≤ j ∧ j ≤ b)
    (hk : 0 ≤ k ∧ k ≤ b) (hl : 0 ≤ l ∧ l ≤ b)
    (hpq : p ≤ q) (hpr : p ≤ r)
    (hil : p ≤ |i-l|) (hij : q ≤ |i-j|) (hik : q ≤ |i-k|)
    (hjl : r ≤ |j-l|) (hkl : r ≤ |k-l|)
    (hjk : q ≤ |j-k|) (hjk' : r ≤ |j-k|) :
    p+q+r ≤ b := by
  simp only [le_abs] at *
  grind only

theorem central {s f t g p q r : ℝ}
    (hs : s ≤ z.x 3) (hf : f ≤ z.x 4) (ht : t ≤ a-z.x 6) (hg : g ≤ a-z.x 5)
    (hp : (a-s-t)^2+p^2 ≤ 1) (hq : (a-s-g)^2+q^2 ≤ 1)
    (hr : (a-f-t)^2+r^2 ≤ 1) (hpq : p ≤ q) (hpr : p ≤ r) :
    p+q+r ≤ b := by
  have h₁ := z.inc (show 3 ≤ (4 : Fin 10) by decide)
  have h₂ := z.inc (show 4 ≤ (5 : Fin 10) by decide)
  have h₃ := z.inc (show 5 ≤ (6 : Fin 10) by decide)
  exact fourGaps (z.hy 3) (z.hy 4) (z.hy 5) (z.hy 6) hpq hpr
    (z.diff _ _ (by decide) (by linarith) hp)
    (z.diff _ _ (by decide) (by linarith) hq)
    (z.diff _ _ (by decide) (by linarith) hq)
    (z.diff _ _ (by decide) (by linarith) hr)
    (z.diff _ _ (by decide) (by linarith) hr)
    (z.diff _ _ (by decide) (by linarith) hq)
    (z.diff _ _ (by decide) (by linarith) hr)

end Ordered
end Rectangle
