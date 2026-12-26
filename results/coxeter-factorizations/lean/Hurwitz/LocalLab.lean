import Hurwitz.Column
import Hurwitz.Bubble

/-! Near a line with `n` simple roots, all labels are partial products of one tuple. -/

open Metric Set Filter Complex Topology

set_option linter.unusedSectionVars false

namespace CaseFree

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- A neighbourhood `N` of `a₀` in which the `i`th root stays within `δ` of `q i`; the `q i` are
ordered by real part, then by imaginary part, with gaps at least `8 δ`. -/
structure Cfg (S : Inv V) where
  a₀ : Fin S.n → ℂ
  q : Fin S.n → ℂ
  δ : ℝ
  ρ : ℝ
  R : ℝ
  Y : ℝ
  N : Set (Fin S.n → ℂ)
  r : (Fin S.n → ℂ) → Fin S.n → ℂ
  hδ : 0 < δ
  valid : S.Valid ρ R
  hY : R < Y
  convN : Convex ℝ N
  mem : a₀ ∈ N
  hN : ∀ a ∈ N, ‖a‖ ≤ ρ
  bound : ∀ i, |(q i).im| + 8 * δ ≤ Y
  sep : ∀ i j, i < j → (q i).re + 8 * δ ≤ (q j).re ∨
    ((q i).re = (q j).re ∧ (q i).im + 8 * δ ≤ (q j).im)
  hr : ∀ a ∈ N, ∀ i, ‖r a i - q i‖ < δ
  roots : ∀ a ∈ N, ∀ z, ¬ S.Reg (S.pt a z) → ∃ i, z = r a i

namespace Cfg

open CaseFree.Inv

variable {S : Inv V} (K : Cfg S)

lemma re_im {a : Fin S.n → ℂ} (ha : a ∈ K.N) (i : Fin S.n) :
    ((K.q i).re - K.δ < (K.r a i).re ∧ (K.r a i).re < (K.q i).re + K.δ) ∧
      (K.q i).im - K.δ < (K.r a i).im ∧ (K.r a i).im < (K.q i).im + K.δ := by
  have h := K.hr a ha i
  have h1 := abs_lt.1 ((abs_re_le_norm _).trans_lt h)
  have h2 := abs_lt.1 ((abs_im_le_norm _).trans_lt h)
  simp only [sub_re, sub_im] at h1 h2
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma sep' {i j : Fin S.n} (hij : i ≠ j) :
    (K.q i).re + 8 * K.δ ≤ (K.q j).re ∨ (K.q j).re + 8 * K.δ ≤ (K.q i).re ∨
      ((K.q i).re = (K.q j).re ∧
        ((K.q i).im + 8 * K.δ ≤ (K.q j).im ∨ (K.q j).im + 8 * K.δ ≤ (K.q i).im)) := by
  rcases lt_or_gt_of_ne hij with h | h
  · rcases K.sep i j h with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inr ⟨h1, Or.inl h2⟩)
  · rcases K.sep j i h with h1 | ⟨h1, h2⟩
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨h1.symm, Or.inr h2⟩)

lemma clear_of {a : Fin S.n → ℂ} (ha : a ∈ K.N) {C : Set ℂ} (h : ∀ i, K.r a i ∉ C) :
    S.Clear a C := by
  intro z hz
  by_contra hcon
  obtain ⟨i, rfl⟩ := K.roots a ha z hcon
  exact h i hz

/-- The rectangle avoids all roots of all lines in `N`. -/
def Far (C : Set ℂ) : Prop := ∀ a ∈ K.N, S.Clear a C

lemma far_col {x x' : ℝ} (hx : ∀ i, x' ≤ (K.q i).re - K.δ ∨ (K.q i).re + K.δ ≤ x) (y y' : ℝ) :
    K.Far (Rect x x' y y') := by
  refine fun a ha => K.clear_of ha fun i hi => ?_
  obtain ⟨⟨h1, h2⟩, -⟩ := K.re_im ha i
  obtain ⟨⟨h3, h4⟩, -⟩ := hi
  rcases hx i with h | h <;> linarith

/-- Lines through `a` and `a₀` can be exchanged in a far convex set. -/
lemma move {C : Set ℂ} (hc : Convex ℝ C) (hC : K.Far C) {a : Fin S.n → ℂ} (ha : a ∈ K.N)
    {z z' : ℂ} (hz : z ∈ C) (hz' : z' ∈ C) {x x' : V} (hx : S.f x = S.pt K.a₀ z)
    (h : S.tr x (S.pt a z) = x') :
    S.tr (S.tr x (S.pt K.a₀ z')) (S.pt a z') = S.tr x' (S.pt a z') := by
  have hcv : Convex ℝ (K.N ×ˢ C) := K.convN.prod hc
  have hr : ∀ u ∈ K.N ×ˢ C, S.Reg (S.pt u.1 u.2) := fun u hu => hC u.1 hu.1 u.2 hu.2
  have m0 : S.f x ∈ (fun u : (Fin S.n → ℂ) × ℂ => S.pt u.1 u.2) '' (K.N ×ˢ C) :=
    ⟨(K.a₀, z), ⟨K.mem, hz⟩, hx.symm⟩
  rw [← h, Inv.tr_tr (free_of_convex hcv hr ?_), Inv.tr_tr (free_of_convex hcv hr ?_)]
  · rintro p (rfl | rfl | rfl)
    exacts [m0, ⟨(a, z), ⟨ha, hz⟩, rfl⟩, ⟨(a, z'), ⟨ha, hz'⟩, rfl⟩]
  · rintro p (rfl | rfl | rfl)
    exacts [m0, ⟨(K.a₀, z'), ⟨K.mem, hz'⟩, rfl⟩, ⟨(a, z'), ⟨ha, hz'⟩, rfl⟩]

/-- The two vertical lines beside the `j`th root and the two horizontal ones. -/
noncomputable def xL (j : Fin S.n) : ℝ := (K.q j).re - 2 * K.δ
noncomputable def xR (j : Fin S.n) : ℝ := (K.q j).re + 2 * K.δ
noncomputable def yT (j : Fin S.n) : ℝ := (K.q j).im + 2 * K.δ
noncomputable def yB (j : Fin S.n) : ℝ := (K.q j).im - 2 * K.δ

lemma yT_le (j : Fin S.n) : K.yT j ≤ K.Y := by
  have := K.bound j; have := le_abs_self (K.q j).im; have := K.hδ; unfold yT; linarith
lemma le_yB (j : Fin S.n) : -K.Y ≤ K.yB j := by
  have := K.bound j; have := neg_abs_le (K.q j).im; have := K.hδ; unfold yB; linarith

lemma far_xL (j : Fin S.n) (y y' : ℝ) : K.Far (Rect (K.xL j) (K.xL j) y y') := by
  refine K.far_col (fun i => ?_) y y'
  have := K.hδ
  unfold xL
  by_cases hij : i = j
  · subst hij; left; linarith
  · rcases K.sep' hij with h | h | ⟨h, -⟩
    · right; linarith
    · left; linarith
    · left; linarith

lemma far_xR (j : Fin S.n) (y y' : ℝ) : K.Far (Rect (K.xR j) (K.xR j) y y') := by
  refine K.far_col (fun i => ?_) y y'
  have := K.hδ
  unfold xR
  by_cases hij : i = j
  · subst hij; right; linarith
  · rcases K.sep' hij with h | h | ⟨h, -⟩
    · right; linarith
    · left; linarith
    · right; linarith

/-- Other roots stay away from the box around the `j`th root. -/
lemma not_mem_box {a : Fin S.n → ℂ} (ha : a ∈ K.N) {i j : Fin S.n} (hij : i ≠ j) {x x' y y' : ℝ}
    (hx : K.xL j ≤ x) (hx' : x' ≤ K.xR j) (hy : K.yB j ≤ y) (hy' : y' ≤ K.yT j) :
    K.r a i ∉ Rect x x' y y' := by
  rintro ⟨⟨h1, h2⟩, h3, h4⟩
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ := K.re_im ha i
  have := K.hδ
  unfold xL at hx; unfold xR at hx'; unfold yB at hy; unfold yT at hy'
  rcases K.sep' hij with h | h | ⟨h, h | h⟩ <;> linarith

lemma far_row {j : Fin S.n} {y : ℝ} (hy : y = K.yT j ∨ y = K.yB j) :
    K.Far (Rect (K.xL j) (K.xR j) y y) := by
  refine fun a ha => K.clear_of ha fun i hi => ?_
  have hδ := K.hδ
  by_cases hij : i = j
  · subst hij
    obtain ⟨-, h3, h4⟩ := hi
    obtain ⟨-, e3, e4⟩ := K.re_im ha i
    rcases hy with rfl | rfl
    · unfold yT at h3 h4; linarith
    · unfold yB at h3 h4; linarith
  · have hBT : K.yB j ≤ K.yT j := by unfold yB yT; linarith
    refine K.not_mem_box ha hij le_rfl le_rfl ?_ ?_ hi <;>
      rcases hy with rfl | rfl <;> first | exact le_rfl | exact hBT

/-- The element of the group attached to the `j`th root. -/
theorem exists_box (j : Fin S.n) : ∃ t ∈ S.W, ∀ a ∈ K.N,
    S.tr (S.E a K.Y (K.xL j) (K.yB j)) (S.pt a (P (K.xR j) (K.yB j))) =
      t (S.tr (S.tr (S.E a K.Y (K.xL j) (K.yT j)) (S.pt a (P (K.xR j) (K.yT j))))
        (S.pt a (P (K.xR j) (K.yB j)))) := by
  have hδ := K.hδ
  have hLR : K.xL j ≤ K.xR j := by unfold xL xR; linarith
  have hBT : K.yB j ≤ K.yT j := by unfold yB yT; linarith
  have hTY := K.yT_le j
  have hY := K.hY
  -- the sets in which lines are moved
  have cL := K.far_xL j (K.yB j) K.Y
  have cR := K.far_xR j (K.yB j) K.Y
  have cT := K.far_row (j := j) (Or.inl rfl)
  have cB := K.far_row (j := j) (Or.inr rfl)
  have vL := convex_Rect (K.xL j) (K.xL j) (K.yB j) K.Y
  have vR := convex_Rect (K.xR j) (K.xR j) (K.yB j) K.Y
  have vT := convex_Rect (K.xL j) (K.xR j) (K.yT j) (K.yT j)
  have vB := convex_Rect (K.xL j) (K.xR j) (K.yB j) (K.yB j)
  have tL : ∀ y, K.yB j ≤ y → y ≤ K.Y → P (K.xL j) y ∈ Rect (K.xL j) (K.xL j) (K.yB j) K.Y :=
    fun y h1 h2 => mem_vert h1 h2
  have tR : ∀ y, K.yB j ≤ y → y ≤ K.Y → P (K.xR j) y ∈ Rect (K.xR j) (K.xR j) (K.yB j) K.Y :=
    fun y h1 h2 => mem_vert h1 h2
  have rl : ∀ y, P (K.xL j) y ∈ Rect (K.xL j) (K.xR j) y y := fun y => ⟨⟨le_rfl, hLR⟩, le_rfl, le_rfl⟩
  have rr : ∀ y, P (K.xR j) y ∈ Rect (K.xL j) (K.xR j) y y := fun y => ⟨⟨hLR, le_rfl⟩, le_rfl, le_rfl⟩
  have hf0 : ∀ a ∈ K.N, S.f (S.Lam (a, P (K.xL j) K.Y)) = S.pt a (P (K.xL j) K.Y) := fun a ha =>
    K.valid.f (K.hN a ha) (lt_norm_of_im (z := P _ K.Y) hY)
  -- values on the way
  have f1 : ∀ a ∈ K.N, ∀ y, K.yB j ≤ y → y ≤ K.Y →
      S.f (S.E a K.Y (K.xL j) y) = S.pt a (P (K.xL j) y) := fun a ha y h1 h2 =>
    (cL a ha).f_tr vL (hf0 a ha) (tL _ (hBT.trans hTY) le_rfl) (tL y h1 h2)
  have f2 : ∀ a ∈ K.N, S.f (S.tr (S.E a K.Y (K.xL j) (K.yT j)) (S.pt a (P (K.xR j) (K.yT j)))) =
      S.pt a (P (K.xR j) (K.yT j)) := fun a ha =>
    (cT a ha).f_tr vT (f1 a ha _ hBT hTY) (rl _) (rr _)
  have f3 : ∀ a ∈ K.N, S.f (S.tr (S.tr (S.E a K.Y (K.xL j) (K.yT j)) (S.pt a (P (K.xR j) (K.yT j))))
        (S.pt a (P (K.xR j) (K.yB j)))) = S.pt a (P (K.xR j) (K.yB j)) := fun a ha =>
    (cR a ha).f_tr vR (f2 a ha) (tR _ hBT hTY) (tR _ le_rfl (hBT.trans hTY))
  have f4 : ∀ a ∈ K.N, S.f (S.tr (S.E a K.Y (K.xL j) (K.yB j)) (S.pt a (P (K.xR j) (K.yB j)))) =
      S.pt a (P (K.xR j) (K.yB j)) := fun a ha =>
    (cB a ha).f_tr vB (f1 a ha _ le_rfl (hBT.trans hTY)) (rl _) (rr _)
  obtain ⟨t, ht, h0⟩ := S.orb _ _ ((f3 _ K.mem).trans (f4 _ K.mem).symm)
  refine ⟨t, ht, fun a ha => ?_⟩
  -- move from `a₀` to `a`
  have g0 : S.tr (S.Lam (K.a₀, P (K.xL j) K.Y)) (S.pt a (P (K.xL j) K.Y)) =
      S.Lam (a, P (K.xL j) K.Y) := K.valid.tr_up (K.hN _ K.mem) (K.hN a ha) hY hY
  have g1 : ∀ y, K.yB j ≤ y → y ≤ K.Y → S.tr (S.E K.a₀ K.Y (K.xL j) y) (S.pt a (P (K.xL j) y)) =
      S.E a K.Y (K.xL j) y := fun y h1 h2 =>
    K.move vL cL ha (tL _ (hBT.trans hTY) le_rfl) (tL y h1 h2) (hf0 _ K.mem) g0
  have g2 := K.move vT cT ha (rl _) (rr _) (f1 _ K.mem _ hBT hTY) (g1 _ hBT hTY)
  have g3 := K.move vR cR ha (tR _ hBT hTY) (tR _ le_rfl (hBT.trans hTY)) (f2 _ K.mem) g2
  have g4 := K.move vB cB ha (rl _) (rr _) (f1 _ K.mem _ le_rfl (hBT.trans hTY))
    (g1 _ le_rfl (hBT.trans hTY))
  rw [← g3, ← g4, ← h0]
  refine Inv.tr_smul ?_ ht
  rw [f3 _ K.mem]
  refine free_of_convex (K.convN.prod vB) (fun u hu => cB u.1 hu.1 u.2 hu.2) ?_
  rintro p (rfl | rfl)
  exacts [⟨(K.a₀, _), ⟨K.mem, rr _⟩, rfl⟩, ⟨(a, _), ⟨ha, rr _⟩, rfl⟩]

/-- The chosen elements. -/
noncomputable def t (j : Fin S.n) : V ≃ₗᵢ[ℂ] V := (K.exists_box j).choose
lemma t_mem (j : Fin S.n) : K.t j ∈ S.W := (K.exists_box j).choose_spec.1

/-- Passing the box of the `j`th root. -/
theorem cmp_box {a : Fin S.n → ℂ} (ha : a ∈ K.N) (j : Fin S.n) {x : ℝ} (hx : K.xL j ≤ x)
    (hx' : x ≤ K.xR j) (hgen : ∀ i, (K.r a i).re ≠ x) {w : V ≃ₗᵢ[ℂ] V} (hw : w ∈ S.W)
    (h : S.Cmp a K.Y (K.xL j) x (K.yT j) w) :
    S.Cmp a K.Y (K.xL j) x (K.yB j) (if (K.r a j).re < x then K.t j * w else w) := by
  have hδ := K.hδ
  have hBT : K.yB j ≤ K.yT j := by unfold yB yT; linarith
  have hTY := K.yT_le j
  have hY := K.hY
  have hLR : K.xL j ≤ K.xR j := hx.trans hx'
  have hρ := K.hN a ha
  have hvx : ∀ y y', S.Clear a (Rect x x y y') := fun y y' => K.clear_of ha fun i hi =>
    hgen i (le_antisymm hi.1.2 hi.1.1)
  have hvL : ∀ y y', S.Clear a (Rect (K.xL j) (K.xL j) y y') := fun y y' => K.far_xL j y y' a ha
  split_ifs with hrx
  · -- the root is to the left of the line
    have hbox := (K.exists_box j).choose_spec.2 a ha
    change _ = K.t j _ at hbox
    have hr : S.Clear a (Rect x (K.xR j) (K.yB j) (K.yT j)) := K.clear_of ha fun i hi => by
      by_cases hij : i = j
      · subst hij; exact absurd hi.1.1 (not_le.2 hrx)
      · exact K.not_mem_box ha hij hx le_rfl le_rfl le_rfl hi
    have cr := convex_Rect x (K.xR j) (K.yB j) (K.yT j)
    have cT := K.far_row (j := j) (Or.inl rfl) a ha
    have cB := K.far_row (j := j) (Or.inr rfl) a ha
    have vT := convex_Rect (K.xL j) (K.xR j) (K.yT j) (K.yT j)
    have vB := convex_Rect (K.xL j) (K.xR j) (K.yB j) (K.yB j)
    have rl : ∀ y, P (K.xL j) y ∈ Rect (K.xL j) (K.xR j) y y :=
      fun y => ⟨⟨le_rfl, hLR⟩, le_rfl, le_rfl⟩
    have rr : ∀ y, P (K.xR j) y ∈ Rect (K.xL j) (K.xR j) y y :=
      fun y => ⟨⟨hLR, le_rfl⟩, le_rfl, le_rfl⟩
    have rx : ∀ y, P x y ∈ Rect (K.xL j) (K.xR j) y y := fun y => ⟨⟨hx, hx'⟩, le_rfl, le_rfl⟩
    have s1 : P x (K.yT j) ∈ Rect x (K.xR j) (K.yB j) (K.yT j) := ⟨⟨le_rfl, hx'⟩, hBT, le_rfl⟩
    have s2 : P x (K.yB j) ∈ Rect x (K.xR j) (K.yB j) (K.yT j) := ⟨⟨le_rfl, hx'⟩, le_rfl, hBT⟩
    have s3 : P (K.xR j) (K.yT j) ∈ Rect x (K.xR j) (K.yB j) (K.yT j) := ⟨⟨hx', le_rfl⟩, hBT, le_rfl⟩
    have s4 : P (K.xR j) (K.yB j) ∈ Rect x (K.xR j) (K.yB j) (K.yT j) := ⟨⟨hx', le_rfl⟩, le_rfl, hBT⟩
    have fB := E_f K.valid hρ hY (hBT.trans hTY) (hvL (K.yB j) K.Y)
    have fT := E_f K.valid hρ hY hTY (hvL (K.yT j) K.Y)
    have fx := E_f K.valid hρ hY hTY (hvx (K.yT j) K.Y)
    have fTR := cT.f_tr vT fT (rl _) (rr _)
    have fTx := cT.f_tr vT fT (rl _) (rx _)
    have fRB := hr.f_tr cr fTR s3 s4
    rw [Cmp] at h ⊢
    rw [← cB.tr_tr vB fB (rl _) (rr _) (rx _), hbox, hr.tr_smul cr fRB s4 s2 (K.t_mem j),
      hr.tr_tr cr fTR s3 s4 s2, ← cT.tr_tr vT fT (rl _) (rx _) (rr _), hr.tr_tr cr fTx s1 s3 s2, h,
      hr.tr_smul cr fx s1 s2 hw, E_down K.valid hρ hY hTY hBT (hvx _ _)]
    rfl
  · refine cmp_rect K.valid hρ hY hx hTY hBT (hvL _ _) (hvx _ _) (K.clear_of ha fun i hi => ?_) hw h
    by_cases hij : i = j
    · subst hij; exact hgen i (le_antisymm hi.1.2 (not_lt.1 hrx))
    · exact K.not_mem_box ha hij le_rfl hx' le_rfl le_rfl hi

end Cfg

/-! ### Products over sets of indices -/

section pp

open Classical in
/-- The product, in increasing order, of `t i` over the `i` with `A i`. -/
noncomputable def pp {G : Type*} [Group G] {n : ℕ} (t : Fin n → G) (A : Fin n → Prop) : G :=
  (((List.finRange n).filter fun i => A i).map t).prod

variable {G : Type*} [Group G] {n : ℕ} (t : Fin n → G)

lemma pp_congr {A B : Fin n → Prop} (h : ∀ i, A i ↔ B i) : pp t A = pp t B := by
  have : A = B := funext fun i => propext (h i)
  rw [this]

lemma pp_empty {A : Fin n → Prop} (h : ∀ i, ¬ A i) : pp t A = 1 := by
  simp [pp, h]

lemma pp_split {A B C : Fin n → Prop} (h : ∀ i, C i ↔ A i ∨ B i) (hlt : ∀ i j, A i → B j → i < j) :
    pp t C = pp t A * pp t B := by
  classical
  have key : ∀ l : List (Fin n), l.Pairwise (· < ·) →
      ((l.filter fun i => C i).map t).prod =
        ((l.filter fun i => A i).map t).prod * ((l.filter fun i => B i).map t).prod := by
    intro l hl
    induction l with
    | nil => simp
    | cons i l ih =>
      obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hl
      have ih := ih h2
      by_cases hA : A i
      · have hB : ¬ B i := fun hB => lt_irrefl _ (hlt i i hA hB)
        simp [hA, hB, (h i).2 (Or.inl hA), ih, mul_assoc]
      · by_cases hB : B i
        · have hno : l.filter (fun i => A i) = [] := by
            rw [List.filter_eq_nil_iff]
            intro k hk hAk
            exact lt_asymm (h1 k hk) (hlt k i (by simpa using hAk) hB)
          simp only [hno, List.map_nil, List.prod_nil, one_mul] at ih
          simp [hA, hB, (h i).2 (Or.inr hB), ih, hno]
        · have hC : ¬ C i := fun hC => ((h i).1 hC).elim hA hB
          simp [hA, hB, hC, ih]
  have := key (List.finRange n) (List.pairwise_lt_finRange n)
  unfold pp; convert this

lemma pp_single {A : Fin n → Prop} (j : Fin n) (h : ∀ i, A i ↔ i = j) : pp t A = t j := by
  classical
  have h1 : pp t A = pp t fun i => i = j := pp_congr t h
  have key : ∀ l : List (Fin n), l.Nodup →
      ((l.filter fun i => i = j).map t).prod = if j ∈ l then t j else 1 := by
    intro l hl
    induction l with
    | nil => simp
    | cons i l ih =>
      obtain ⟨h3, h4⟩ := List.nodup_cons.1 hl
      by_cases hij : i = j
      · subst hij; simp [ih h4, h3]
      · simp [hij, ih h4, Ne.symm hij]
  have h3 := key _ (List.nodup_finRange n)
  rw [ite_eq_left (List.mem_finRange j)] at h3
  rw [h1, ← h3]; unfold pp; congr!

lemma pp_mem {H : Subgroup G} (ht : ∀ i, t i ∈ H) (A : Fin n → Prop) : pp t A ∈ H := by
  classical
  refine H.list_prod_mem fun x hx => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  exact ht i

end pp

namespace Cfg

open CaseFree.Inv

variable {S : Inv V} (K : Cfg S)

/-- The comparison across a column of roots. -/
theorem cmp_col {a : Fin S.n → ℂ} (ha : a ∈ K.N) (k : Fin S.n) {x : ℝ} (hx : K.xL k ≤ x)
    (hx' : x ≤ K.xR k) (hgen : ∀ i, (K.r a i).re ≠ x) (m : ℕ) :
    ∀ y, -K.Y ≤ y → y ≤ K.Y → (∀ i, (K.q i).re = (K.q k).re → 2 * K.δ ≤ |y - (K.q i).im|) →
      (Finset.univ.filter fun i => (K.q i).re = (K.q k).re ∧ y < (K.q i).im).card = m →
      S.Cmp a K.Y (K.xL k) x y
        (pp K.t fun i => (K.q i).re = (K.q k).re ∧ (K.r a i).re < x ∧ y < (K.q i).im) := by
  have hδ := K.hδ
  have hY := K.hY
  have hρ := K.hN a ha
  have hvx : ∀ y y', S.Clear a (Rect x x y y') := fun y y' => K.clear_of ha fun i hi =>
    hgen i (le_antisymm hi.1.2 hi.1.1)
  have hvL : ∀ y y', S.Clear a (Rect (K.xL k) (K.xL k) y y') := fun y y' => K.far_xL k y y' a ha
  -- roots in the strip belong to the column
  have hcol : ∀ i, K.xL k ≤ (K.r a i).re → (K.r a i).re ≤ K.xR k → (K.q i).re = (K.q k).re := by
    intro i h1 h2
    by_contra hne
    have hik : i ≠ k := fun h => hne (by rw [h])
    obtain ⟨⟨e1, e2⟩, -⟩ := K.re_im ha i
    unfold xL at h1; unfold xR at h2
    rcases K.sep' hik with h | h | ⟨h, -⟩
    · linarith
    · linarith
    · exact hne h
  induction m with
  | zero =>
    intro y hy1 hy2 hfree hcard
    have hno : ∀ i, (K.q i).re = (K.q k).re → (K.q i).im ≤ y := by
      intro i hi
      by_contra hcon
      have : i ∈ Finset.univ.filter fun i => (K.q i).re = (K.q k).re ∧ y < (K.q i).im := by
        simp [hi, not_le.1 hcon]
      rw [Finset.card_eq_zero.1 hcard] at this; simp at this
    rw [pp_empty _ fun i hi => absurd hi.2.2 (not_lt.2 (hno i hi.1))]
    refine cmp_rect K.valid hρ hY hx le_rfl hy2 (hvL _ _) (hvx _ _) (K.clear_of ha fun i hi => ?_)
      S.W.one_mem (cmp_top K.valid hρ hY _ _)
    have h1 := hcol i hi.1.1 (hi.1.2.trans hx')
    have h2 := hno i h1
    have h3 := hfree i h1
    rw [abs_of_nonneg (by linarith)] at h3
    linarith [(K.re_im ha i).2.2, hi.2.1]
  | succ m ih =>
    intro y hy1 hy2 hfree hcard
    -- the lowest root of the column above `y`
    set A := Finset.univ.filter fun i => (K.q i).re = (K.q k).re ∧ y < (K.q i).im with hA
    have hne : A.Nonempty := by rw [← Finset.card_pos, hcard]; omega
    obtain ⟨j, hjA, hjmin⟩ := A.exists_min_image (fun i => (K.q i).im) hne
    obtain ⟨hjk, hjy⟩ := (Finset.mem_filter.1 hjA).2
    have hxLj : K.xL j = K.xL k := by unfold xL; rw [hjk]
    have hxRj : K.xR j = K.xR k := by unfold xR; rw [hjk]
    have hgap : ∀ i, (K.q i).re = (K.q k).re → i ≠ j → y < (K.q i).im →
        (K.q j).im + 8 * K.δ ≤ (K.q i).im := by
      intro i hi hij hiy
      have h1 := hjmin i (by simp [hA, hi, hiy])
      rcases K.sep' hij with h | h | ⟨-, h | h⟩
      · rw [hi, hjk] at h; linarith
      · rw [hi, hjk] at h; linarith
      · linarith
      · exact h
    have hyB : y ≤ K.yB j := by
      have := hfree j hjk
      rw [abs_sub_comm, abs_of_pos (by linarith)] at this
      unfold yB; linarith
    have hbelow : ∀ i, (K.q i).re = (K.q k).re → ¬ y < (K.q i).im → (K.q i).im + 2 * K.δ ≤ y := by
      intro i hi h
      have := hfree i hi
      rw [abs_of_nonneg (by linarith [not_lt.1 h])] at this; linarith
    have hBT : K.yB j ≤ K.yT j := by unfold yB yT; linarith
    have hyT : y ≤ K.yT j := hyB.trans hBT
    -- above the box
    have hset : ∀ i, ((K.q i).re = (K.q k).re ∧ K.yT j < (K.q i).im) ↔
        ((K.q i).re = (K.q k).re ∧ y < (K.q i).im) ∧ i ≠ j := by
      intro i
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h1, hyT.trans_lt h2⟩, ?_⟩
        rintro rfl; unfold yT at h2; linarith
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, ?_⟩
        have := hgap i h1 h3 h2; unfold yT; linarith
    have h1 := ih (K.yT j) (by linarith) (K.yT_le j) (fun i hi => by
        by_cases hij : i = j
        · subst hij; unfold yT; rw [add_sub_cancel_left, abs_of_pos (by linarith)]
        · by_cases hiy : y < (K.q i).im
          · have := hgap i hi hij hiy
            unfold yT; rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
          · have := hbelow i hi hiy
            unfold yT; rw [abs_of_nonneg (by linarith)]; linarith) (by
        have : (Finset.univ.filter fun i => (K.q i).re = (K.q k).re ∧ K.yT j < (K.q i).im) =
            A.erase j := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hA, hset]
          tauto
        rw [this, Finset.card_erase_of_mem hjA, hcard]; rfl)
    rw [← hxLj] at h1 hx ⊢
    rw [← hxRj] at hx'
    have h2 := K.cmp_box ha j hx hx' hgen (pp_mem _ K.t_mem _) h1
    -- below the box
    have h3 := cmp_rect K.valid hρ hY hx (hBT.trans (K.yT_le j))
      hyB (K.far_xL j _ _ a ha) (hvx _ _) (K.clear_of ha fun i hi => by
        have hc := hcol i (by rw [← hxLj]; exact hi.1.1) (by rw [← hxRj]; exact hi.1.2.trans hx')
        have e := (K.re_im ha i).2
        by_cases hij : i = j
        · subst hij; have := hi.2.2; unfold yB at this; linarith
        · by_cases hiy : y < (K.q i).im
          · have := hgap i hc hij hiy; have := hi.2.2; unfold yB at this; linarith
          · have := hbelow i hc hiy; have := hi.2.1; linarith) (by
        split_ifs
        · exact S.W.mul_mem (K.t_mem j) (pp_mem _ K.t_mem _)
        · exact pp_mem _ K.t_mem _) h2
    convert h3 using 1
    split_ifs with hrx
    · rw [← pp_single K.t (A := fun i => i = j) j fun i => Iff.rfl]
      refine pp_split _ (fun i => ?_) fun i i' hi hi' => ?_
      · constructor
        · rintro ⟨h4, h5, h6⟩
          by_cases hij : i = j
          · exact Or.inl hij
          · exact Or.inr ⟨h4, h5, ((hset i).2 ⟨⟨h4, h6⟩, hij⟩).2⟩
        · rintro (rfl | ⟨h4, h5, h6⟩)
          · exact ⟨hjk, hrx, hjy⟩
          · exact ⟨h4, h5, ((hset i).1 ⟨h4, h6⟩).1.2⟩
      · obtain ⟨h4, -, h6⟩ := hi'
        subst hi
        rcases lt_trichotomy i i' with h | h | h
        · exact h
        · subst h; unfold yT at h6; linarith
        · rcases K.sep i' i h with h7 | ⟨-, h7⟩
          · rw [h4, hjk] at h7; linarith
          · unfold yT at h6; linarith
    · refine pp_congr _ fun i => ?_
      constructor
      · rintro ⟨h4, h5, h6⟩
        have hij : i ≠ j := by rintro rfl; exact hrx h5
        exact ⟨h4, h5, ((hset i).2 ⟨⟨h4, h6⟩, hij⟩).2⟩
      · rintro ⟨h4, h5, h6⟩
        exact ⟨h4, h5, ((hset i).1 ⟨h4, h6⟩).1.2⟩

/-- **Labels near `a₀`.** For every line in `N` the label of a vertical line is the product, in the
fixed order, of the elements attached to the roots on its left. -/
theorem lab_all {a : Fin S.n → ℂ} (ha : a ∈ K.N) (m : ℕ) :
    ∀ x, (∀ i, (K.r a i).re ≠ x) → (Finset.univ.filter fun i => (K.r a i).re < x).card = m →
      S.Lab a K.Y x (pp K.t fun i => (K.r a i).re < x) := by
  have hδ := K.hδ
  have hY := K.hY
  have hY0 : 0 < K.Y := K.valid.1.trans hY
  have hρ := K.hN a ha
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x hgen hcard
    set A := Finset.univ.filter fun i => (K.r a i).re < x with hA
    by_cases hne : A.Nonempty
    · -- the last column with a root on the left
      obtain ⟨k, hkA, hkmax⟩ := A.exists_max_image (fun i => (K.q i).re) hne
      have hkx : (K.r a k).re < x := (Finset.mem_filter.1 hkA).2
      have hmax : ∀ i, (K.r a i).re < x → (K.q i).re ≤ (K.q k).re := fun i hi =>
        hkmax i (by simp [hA, hi])
      have ek := (K.re_im ha k).1
      -- the line before the column
      have hL : ∀ i, (K.r a i).re < K.xL k ↔ (K.q i).re < (K.q k).re := by
        intro i
        have ei := (K.re_im ha i).1
        unfold xL
        constructor
        · intro h
          by_contra hcon
          linarith [not_lt.1 hcon]
        · intro h
          rcases K.sep' (i := i) (j := k) (fun h0 => by rw [h0] at h; exact lt_irrefl _ h) with
            h1 | h1 | ⟨h1, -⟩ <;> linarith
      have hgenL : ∀ i, (K.r a i).re ≠ K.xL k := by
        intro i h
        by_cases h1 : (K.q i).re < (K.q k).re
        · exact absurd h (ne_of_lt ((hL i).2 h1))
        · have ei := (K.re_im ha i).1
          unfold xL at h; linarith [not_lt.1 h1]
      have hxLx : K.xL k < x := by unfold xL; linarith [ek.1]
      have hlt : (Finset.univ.filter fun i => (K.r a i).re < K.xL k).card < m := by
        rw [← hcard]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun i hi => ?_, fun h => ?_⟩)
        · have := (Finset.mem_filter.1 hi).2
          simp [hA, this.trans hxLx]
        · rw [← h] at hkA
          exact lt_irrefl _ ((hL k).1 (Finset.mem_filter.1 hkA).2)
      have h0 := ih _ hlt (K.xL k) hgenL rfl
      -- the line after the column, or inside it
      set x₁ := min x (K.xR k) with hx₁
      have hx1 : K.xL k ≤ x₁ := le_min hxLx.le (by unfold xL xR; linarith)
      have hiff : ∀ i, (K.r a i).re < x ↔ (K.r a i).re < x₁ := by
        intro i
        constructor
        · intro h
          refine lt_min h ?_
          have := hmax i h; have ei := (K.re_im ha i).1
          unfold xR; linarith
        · exact fun h => h.trans_le (min_le_left _ _)
      have hgen1 : ∀ i, (K.r a i).re ≠ x₁ := by
        intro i h
        rcases min_choice x (K.xR k) with h1 | h1
        · exact hgen i (by rw [h, hx₁, h1])
        · rw [hx₁, h1] at h
          have h2 : x₁ = K.xR k := h1
          rcases lt_or_ge (K.r a i).re x with h3 | h3
          · have := (hiff i).1 h3; rw [h2, h] at this; exact lt_irrefl _ this
          · have ei := (K.re_im ha i).1
            unfold xR at h
            by_cases hik : i = k
            · subst hik; linarith
            · rcases K.sep' hik with h4 | h4 | ⟨h4, -⟩ <;> linarith
      have h1 := K.cmp_col ha k hx1 (min_le_right _ _) hgen1 _ (-K.Y) le_rfl (by linarith)
        (fun i _ => by
          have := K.bound i; have := neg_abs_le (K.q i).im
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith) rfl
      have h2 := lab_of_cmp K.valid hρ hY (K.far_xL k _ _ a ha) (pp_mem _ K.t_mem _) h1 h0
      have h3 : (pp K.t fun i => (K.r a i).re < K.xL k) *
          (pp K.t fun i => (K.q i).re = (K.q k).re ∧ (K.r a i).re < x₁ ∧ -K.Y < (K.q i).im) =
          pp K.t fun i => (K.r a i).re < x := by
        refine (pp_split _ (fun i => ?_) fun i j hi hj => ?_).symm
        · have hb : -K.Y < (K.q i).im := by
            have := K.bound i; have := neg_abs_le (K.q i).im; linarith
          constructor
          · intro h
            rcases (hmax i h).lt_or_eq with h4 | h4
            · exact Or.inl ((hL i).2 h4)
            · exact Or.inr ⟨h4, (hiff i).1 h, hb⟩
          · rintro (h | ⟨-, h, -⟩)
            · exact h.trans hxLx
            · exact (hiff i).2 h
        · have h4 := (hL i).1 hi
          rw [← hj.1] at h4
          rcases lt_trichotomy i j with h | h | h
          · exact h
          · subst h; exact absurd h4 (lt_irrefl _)
          · rcases K.sep j i h with h5 | ⟨h5, -⟩ <;> linarith
      rw [h3] at h2
      -- the clear strip from `x₁` to `x`
      have hcv : ∀ x', (∀ i, (K.r a i).re ≠ x') → ∀ y y', S.Clear a (Rect x' x' y y') :=
        fun x' hg y y' => K.clear_of ha fun i hi => hg i (le_antisymm hi.1.2 hi.1.1)
      have h4 := cmp_rect K.valid hρ hY (min_le_left x (K.xR k)) le_rfl (by linarith : -K.Y ≤ K.Y)
        (hcv _ hgen1 _ _) (hcv _ hgen _ _) (K.clear_of ha fun i hi => by
          have h5 : (K.r a i).re < x := lt_of_le_of_ne hi.1.2 (hgen i)
          exact absurd ((hiff i).1 h5) (not_lt.2 hi.1.1)) S.W.one_mem
        (cmp_top K.valid hρ hY _ _)
      have h5 := lab_of_cmp K.valid hρ hY (hcv _ hgen1 _ _) (pp_mem _ K.t_mem _) h4 h2
      rwa [mul_one] at h5
    · have hno : ∀ i, ¬ (K.r a i).re < x := fun i hi => hne ⟨i, by simp [hA, hi]⟩
      rw [pp_empty _ hno]
      refine lab_left K.valid hρ hY (K.clear_of ha fun i hi => ?_)
      exact hno i (lt_of_le_of_ne hi (hgen i))

end Cfg

end CaseFree
