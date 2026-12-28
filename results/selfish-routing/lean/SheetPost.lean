import SheetGrid
import ActiveTransfer

/-! Logarithmic transfer on a pinned sheet. The two endpoint terms are
clipped separately so that the bound also covers a negative net charge. -/
namespace Traffic.V2
noncomputable section
open Finset Transfer

namespace Transfer.Sheet
variable {g : Grid} (S : Sheet g) {F : Profile g.m → Profile g.m}

theorem cross_nonneg (hp : Charges g F) {a b : ℕ} (ha : a < S.L) (hb : b < S.V) :
    0 ≤ S.cross F a b :=
  add_nonneg (mul_nonneg (div_nonneg (S.q_pos hb.le).le (S.p_pos ha).le)
    (S.signs hp ha hb.le)) (S.rev_sign hp ha.le hb)

/-- Enlarge both ranges, keeping the weight of every included row. -/
theorem sum_rect_mono {A B A' B' : ℕ} (hA : A ≤ A') (hB : B ≤ B')
    {k : ℕ → ℝ} (hk : ∀ b < B', 0 ≤ k b)
    {f : ℕ → ℕ → ℝ} (hf : ∀ a < A', ∀ b < B', 0 ≤ f a b) :
    (∑ b ∈ range B, k b * ∑ a ∈ range A, f a b) ≤
      ∑ b ∈ range B', k b * ∑ a ∈ range A', f a b := by
  calc
    _ ≤ ∑ b ∈ range B, k b * ∑ a ∈ range A', f a b := by
      apply sum_le_sum
      intro b hb
      have h := (mem_range.mp hb).trans_le hB
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
        (range_mono hA) fun a ha _ => hf a (mem_range.mp ha) b h) (hk b h)
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono hB)
      intro b hb _
      have h := mem_range.mp hb
      exact mul_nonneg (hk b h) (sum_nonneg fun a ha => hf a (mem_range.mp ha) b h)

theorem forward_rect_mono (hp : Charges g F) {A B A' B' : ℕ}
    (hA : A ≤ A') (hB : B ≤ B') (hL : A' ≤ S.L) (hV : B' ≤ S.V)
    {k : ℕ → ℝ} (hk : ∀ b < B', 0 ≤ k b) :
    (∑ b ∈ range B, k b * ∑ a ∈ range A, S.forward F a (b+1)) ≤
      ∑ b ∈ range B', k b * ∑ a ∈ range A', S.forward F a (b+1) :=
  sum_rect_mono (f := fun a b => S.forward F a (b+1)) hA hB hk
    fun _ ha _ hb => S.signs hp (ha.trans_le hL) (hb.trans_le hV)

theorem cross_rect_mono (hp : Charges g F) {A B A' B' : ℕ}
    (hA : A ≤ A') (hB : B ≤ B') (hL : A' ≤ S.L) (hV : B' ≤ S.V)
    {k : ℕ → ℝ} (hk : ∀ b < B', 0 ≤ k b) :
    (∑ b ∈ range B, k b * ∑ a ∈ range A, S.cross F a b) ≤
      ∑ b ∈ range B', k b * ∑ a ∈ range A', S.cross F a b :=
  sum_rect_mono (f := S.cross F) hA hB hk
    fun _ ha _ hb => S.cross_nonneg hp (ha.trans_le hL) (hb.trans_le hV)

end Transfer.Sheet

namespace Ticks
variable (T : Ticks) {n : ℕ} {x : Profile (T.grid n).m}
  {i j : Fin (T.grid n).m} {P Q L V : ℕ}
  (hx : (T.grid n).has x) (hij : i.val + 1 = j.val)
  (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hL : P + L ≤ T.L) (hV : Q + V ≤ T.L)
  {F : Profile (T.grid n).m → Profile (T.grid n).m}

local notation "S" => T.sheet hx hij hP hQ hL hV

theorem sheet_tau_le_q (b : ℕ) : T.τ ≤ (S).q b := by
  rw [sheet_q]
  have h : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  exact le_mul_of_one_le_left T.step_pos.le (h.trans (le_add_of_nonneg_right (by positivity)))

/-- The exact post-step coefficient can be retained on the clipped endpoints. -/
theorem sheet_post_exact (hp : Charges (T.grid n) F) {w d : ℕ → ℝ}
    (hw : ∀ b < V, w b = ((S).q b + T.τ) * d b) (hn : w V = 0)
    (hd : ∀ b < V, 0 ≤ d b) {N : ℕ} (hN : N ≤ L) {δ r : ℝ} (hδ : 0 < δ)
    (hpin : (P : ℝ) * T.τ ≤ 3*r/2) (hstep : T.τ ≤ r/2)
    (hend : δ/4 ≤ ((P : ℝ) + N + 1) * T.τ) (hrδ : 8*r ≤ δ) :
    Real.log (δ / (8*r)) * ((S).charge F w L - (S).dropCost F w) ≤
      ∑ b ∈ range V, (T.τ * (w b / (S).q b) *
        (max ((S).I F N b) 0 + max (-((S).I F 0 b)) 0) +
        2 * (T.τ * d b) * ∑ a ∈ range N, (S).cross F a b) := by
  have hq := T.sheet_tau_le_q hx hij hP hQ hL hV
  have hc (b : ℕ) (hb : b < V) : 0 ≤ T.τ * (w b / (S).q b) := by
    have h := (T.step_pos.trans_le (hq b)).le
    rw [hw b hb]
    exact mul_nonneg T.step_pos.le (div_nonneg
      (mul_nonneg (add_nonneg h T.step_pos.le) (hd b hb)) h)
  rcases le_total 0 ((S).charge F w L - (S).dropCost F w) with hnet | hnet
  · have hlog := T.sheet_log_pin hx hij hP hQ hL hV hN hδ hpin hstep hend
    refine (mul_le_mul_of_nonneg_right hlog hnet).trans ?_
    refine ((S).transfer_post hp hw hn hd (fun b _ => hq b) hN).trans ?_
    apply sum_le_sum
    intro b hb
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (hc b (mem_range.mp hb))) le_rfl
    rw [sub_eq_add_neg]
    exact add_le_add (le_max_left _ _) (le_max_left _ _)
  · have ht := T.step_pos
    have hr : 0 < r := by linarith
    have hlog := Real.log_nonneg ((one_le_div (by positivity : 0 < 8*r)).mpr hrδ)
    refine (mul_nonpos_of_nonneg_of_nonpos hlog hnet).trans ?_
    apply sum_nonneg
    intro b hb
    have h := mem_range.mp hb
    refine add_nonneg (mul_nonneg (hc b h)
      (add_nonneg (le_max_right _ _) (le_max_right _ _))) ?_
    exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg ht.le (hd b h)))
      (sum_nonneg fun _ ha => (S).cross_nonneg hp ((mem_range.mp ha).trans_le hN) h)

/-- A single coefficient bounds both the endpoint and crossing contributions. -/
theorem sheet_post (hp : Charges (T.grid n) F) {w d : ℕ → ℝ}
    (hw : ∀ b < V, w b = ((S).q b + T.τ) * d b) (hn : w V = 0)
    (hd : ∀ b < V, 0 ≤ d b) {N : ℕ} (hN : N ≤ L) {δ r : ℝ} (hδ : 0 < δ)
    (hpin : (P : ℝ) * T.τ ≤ 3*r/2) (hstep : T.τ ≤ r/2)
    (hend : δ/4 ≤ ((P : ℝ) + N + 1) * T.τ) (hrδ : 8*r ≤ δ) :
    Real.log (δ / (8*r)) * ((S).charge F w L - (S).dropCost F w) ≤
      ∑ b ∈ range V, (2 * (T.τ * d b) *
        (max ((S).I F N b) 0 + max (-((S).I F 0 b)) 0) +
        2 * (T.τ * d b) * ∑ a ∈ range N, (S).cross F a b) := by
  refine (T.sheet_post_exact hx hij hP hQ hL hV hp hw hn hd hN hδ hpin hstep hend hrδ).trans ?_
  apply sum_le_sum
  intro b hb
  have h := mem_range.mp hb
  refine add_le_add (mul_le_mul_of_nonneg_right ?_
    (add_nonneg (le_max_right _ _) (le_max_right _ _))) le_rfl
  rw [hw b h]
  exact (S).factor h (T.sheet_tau_le_q hx hij hP hQ hL hV b) (hd b h)

end Ticks
end
end Traffic.V2

#print axioms Traffic.V2.Transfer.Sheet.cross_nonneg
#print axioms Traffic.V2.Transfer.Sheet.sum_rect_mono
#print axioms Traffic.V2.Transfer.Sheet.forward_rect_mono
#print axioms Traffic.V2.Transfer.Sheet.cross_rect_mono
#print axioms Traffic.V2.Ticks.sheet_tau_le_q
#print axioms Traffic.V2.Ticks.sheet_post_exact
#print axioms Traffic.V2.Ticks.sheet_post
