import Rectangle.Reduction
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Max

namespace Rectangle
variable {a b w h : ℝ} {n m k : ℕ}

/-- Endpoints on cell boundaries can go in either cell. -/
theorem slot (hm : 0 < m) (_hw : 0 ≤ w) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ m*w) :
    ∃ i : Fin m, (i.val : ℝ)*w ≤ x ∧ x ≤ (i.val+1 : ℝ)*w := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [Nat.cast_succ] at hx'
    rcases le_or_gt ((m : ℝ)*w) x with h1|h1
    · exact ⟨Fin.last m, h1, hx'⟩
    have hpos : 0 < m := by
      by_contra! hzero
      rw [Nat.eq_zero_of_le_zero hzero, Nat.cast_zero, zero_mul] at h1
      exact h1.not_ge hx
    obtain ⟨i,hi⟩ := ih hpos h1.le
    exact ⟨i.castSucc,hi⟩

theorem cell_close {x y w : ℝ} {i : ℕ}
    (hx : (i : ℝ)*w ≤ x ∧ x ≤ (i+1 : ℝ)*w)
    (hy : (i : ℝ)*w ≤ y ∧ y ≤ (i+1 : ℝ)*w) : |x-y| ≤ w := by
  rw [abs_le]
  constructor <;> linarith

theorem cell_order {x y w : ℝ} {i j : ℕ} (hw : 0 ≤ w)
    (hx : (i : ℝ)*w ≤ x ∧ x ≤ (i+1 : ℝ)*w)
    (hy : (j : ℝ)*w ≤ y ∧ y ≤ (j+1 : ℝ)*w) (hij : i < j) : x ≤ y := by
  have e : (i+1 : ℝ) ≤ j := by exact_mod_cast Nat.succ_le_of_lt hij
  exact hx.2.trans ((mul_le_mul_of_nonneg_right e hw).trans hy.1)

theorem small_sq {x t : ℝ} (ht : |x| ≤ t) : x^2 ≤ t^2 := by
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) ht 2

theorem gap {x y w d : ℝ} (hs : 1 ≤ x^2 + y^2) (hx : |x| ≤ w)
    (hd : w^2 + d^2 ≤ 1) : d ≤ |y| := by
  by_contra! e
  have := pow_lt_pow_left₀ e (abs_nonneg _) (show 2 ≠ 0 by decide)
  rw [sq_abs] at this
  linarith only [this,hs,hd,small_sq hx]

theorem collision (hm : 0 < m) (hw : 0 ≤ w) (hcard : m < n)
    (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ m*w) :
    ∃ i j, i ≠ j ∧ |f i - f j| ≤ w := by
  choose s hs using fun i => slot hm hw (hf i).1 (hf i).2
  obtain ⟨i,j,hij,e⟩ := Fintype.exists_ne_map_eq_of_card_lt s (by simpa)
  refine ⟨i,j,hij,cell_close (hs i) ?_⟩
  rw [e]
  exact hs j

structure Cells (m k : ℕ) (p : Box n a b) (w h : ℝ) where
  c : Fin n → Fin m
  r : Fin n → Fin k
  xc : ∀ i, (c i).val*w ≤ p.x i ∧ p.x i ≤ ((c i).val+1 : ℝ)*w
  yr : ∀ i, (r i).val*h ≤ p.y i ∧ p.y i ≤ ((r i).val+1 : ℝ)*h
  hw : 0 ≤ w
  hh : 0 ≤ h
  inj : Function.Injective fun i => (c i,r i)

variable {p : Box n a b}

theorem cells (p : Box n a b) (hm : 0 < m) (hk : 0 < k)
    (hw : 0 ≤ w) (hh : 0 ≤ h) (ha : a ≤ m*w) (hb : b ≤ k*h)
    (hd : w^2 + h^2 < 1) : Nonempty (Cells m k p w h) := by
  choose c xc using fun i => slot hm hw (p.hx i).1 ((p.hx i).2.trans ha)
  choose r yr using fun i => slot hk hh (p.hy i).1 ((p.hy i).2.trans hb)
  refine ⟨⟨c,r,xc,yr,hw,hh,?_⟩⟩
  intro i j e
  obtain ⟨ec,er⟩ := Prod.mk.inj e
  by_contra hne
  have dx := cell_close (xc i) (ec.symm ▸ xc j : ((c i).val : ℝ)*w ≤ p.x j ∧
    p.x j ≤ ((c i).val+1 : ℝ)*w)
  have dy := cell_close (yr i) (er.symm ▸ yr j : ((r i).val : ℝ)*h ≤ p.y j ∧
    p.y j ≤ ((r i).val+1 : ℝ)*h)
  linarith only [p.sep i j hne, small_sq dx, small_sq dy, hd]

theorem Cells.noRoom (g : Cells m k p w h) (hn : m*k < n) : False := by
  have t := Fintype.card_le_of_injective _ g.inj
  simp only [Fintype.card_prod, Fintype.card_fin] at t
  exact hn.not_ge t

theorem Cells.full (g : Cells m k p w h) (hn : m*k = n) :
    ∀ c r, ∃ i, g.c i = c ∧ g.r i = r := by
  have t := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨g.inj, by simp only [Fintype.card_prod, Fintype.card_fin, hn]⟩
  intro c r
  obtain ⟨i,hi⟩ := t.2 (c,r)
  exact ⟨i,Prod.mk.inj hi⟩

theorem Cells.oneHole (g : Cells m k p w h) (hn : m*k = n+1) :
    ∃ c₀ r₀, ∀ c r, c ≠ c₀ ∨ r ≠ r₀ → ∃ i, g.c i = c ∧ g.r i = r := by
  obtain ⟨⟨c₀,r₀⟩,_,hu⟩ := Fintype.existsUnique_notMem_image_of_injective_of_card_eq_add_one _
    g.inj (by simp only [Fintype.card_prod,Fintype.card_fin,hn])
  refine ⟨c₀,r₀,?_⟩
  intro c r hne
  by_contra h
  have e := hu (c,r) (by
    intro hmem
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hmem
    exact h ⟨i,Prod.mk.inj hi⟩)
  exact hne.elim (fun z => z (Prod.mk.inj e).1) (fun z => z (Prod.mk.inj e).2)

end Rectangle
