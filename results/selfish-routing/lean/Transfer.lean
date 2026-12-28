import Events

/-! Move a charge at a site to its immediate predecessor. The price
difference at that site is signed. There is no need to replace the
post-step factor by its pre-step value. -/
namespace Traffic.V2.Transfer
noncomputable section
open Finset Curl

variable {g : Grid} {P : Profile g.m → Profile g.m}

-- The gap is zero except at the knot between the two positions.
theorem adjacent {x : Profile g.m} {i j : Fin g.m} {τ : ℝ}
    (hp : Charges g P) (hτ : 0 ≤ τ) (hij : i.val + 1 = j.val)
    (hi : g.has (x + bump i τ)) (hj : g.has (x + bump j τ)) :
    x j * (P (x + bump j τ) j - P x j) ≤
      (x i + τ) * (P (x + bump i τ) i - P x i) +
      x j * (P (x + bump i τ) j - P x j) +
      (x i + τ) * (P x i - P (x + bump j τ) i) := by
  let u := x + bump i τ
  let v := x + bump j τ
  have neq : i ≠ j := Fin.ne_of_val_ne (by omega)
  have knot (k : ℕ) : stamp u k - stamp v k = if k = j.val then τ / g.m else 0 := by
    dsimp [u, v]
    rw [stamp_bump, stamp_bump]
    split_ifs <;> first | omega | ring
  have nn (k : ℕ) : 0 ≤ stamp u k - stamp v k := by
    rw [knot]
    split
    · exact div_nonneg hτ (Nat.cast_nonneg _)
    · exact le_rfl
  have hc : compatible v u 0 (bump i (x i + τ) + bump j (x j)) := by
    intro a
    by_cases hi' : a = i
    · subst a
      exact Or.inr ⟨by simpa using nn _, by simpa using nn _, by simp [u, bump, neq]⟩
    by_cases hj' : a = j
    · subst a
      exact Or.inr ⟨by simpa using nn _, by simpa using nn _, by simp [u, bump, neq.symm]⟩
    have he : a.val + 1 ≠ j.val := by
      rw [← hij]
      exact Nat.succ_ne_succ_iff.mpr (Fin.val_ne_of_ne hi')
    left
    simp [knot, Fin.val_ne_of_ne hj', he, bump, hi', hj']
  have hr : 0 ≤ pay ⟨fun _ => 0, P⟩ v u (bump i (x i + τ) + bump j (x j)) :=
    hp.2.2 _ _ hj hi _ le_rfl ⟨0, Nat.zero_le _, by simp [stamp]⟩ _ hc
  rw [pay_raise, pay_bump] at hr
  dsimp [v, u] at hr
  linarith

/-- The starting price gap is nonnegative and the final weight is zero.
Only a one-sided bound on the decrease of w is needed. -/
lemma signed_sum (G w : ℕ → ℝ) (n : ℕ) (K : ℝ)
    (hg : ∀ b ≤ n, 0 ≤ G b) (h₀ : 0 ≤ w 0) (hn : w n = 0)
    (hd : ∀ b < n, w b - w (b+1) ≤ K) :
    ∑ b ∈ range n, w b * (G (b+1) - G b) ≤
      ∑ b ∈ range n, K * G (b+1) := by
  have ht := sum_range_sub (fun b => w b * G b) n
  rw [hn, zero_mul, zero_sub] at ht
  calc
    _ ≤ ∑ b ∈ range n, (K * G (b+1) + (w (b+1) * G (b+1) - w b * G b)) := by
      apply sum_le_sum
      intro b hb
      have h := mem_range.mp hb
      have hs := mul_le_mul_of_nonneg_right (hd b h) (hg (b+1) h)
      linarith
    _ ≤ _ := by
      rw [sum_add_distrib, ht]
      exact add_le_of_nonpos_right (neg_nonpos.mpr (mul_nonneg h₀ (hg 0 (Nat.zero_le _))))

/-- V increments at the charged site j, L at the predecessor i, starting
at the pin. The donor average will stop after N ≤ L of those increments. -/
structure Sheet (g : Grid) where
  i : Fin g.m
  j : Fin g.m
  adj : i.val + 1 = j.val
  τ : ℝ
  ht : 0 < τ
  L : ℕ
  V : ℕ
  X : ℕ → ℕ → Profile g.m
  up : ∀ a b, X (a+1) b = X a b + bump i τ
  across : ∀ a b, X a (b+1) = X a b + bump j τ
  on_grid : ∀ a ≤ L, ∀ b ≤ V, g.has (X a b)

namespace Sheet
variable (S : Sheet g)

def p (a : ℕ) := S.X a 0 S.i
def q (b : ℕ) := S.X 0 b S.j
lemma ne : S.i ≠ S.j := by
  have := S.adj
  exact Fin.ne_of_val_ne (by omega)

lemma first (a b : ℕ) : S.X a b S.i = S.p a := by
  induction b with
  | zero => rfl
  | succ b ih => simp [S.across, bump, S.ne, ih]

lemma second (a b : ℕ) : S.X a b S.j = S.q b := by
  induction a with
  | zero => rfl
  | succ a ih => simp [S.up, bump, S.ne.symm, ih]

lemma next (a : ℕ) : S.p (a+1) = S.p a + S.τ := by
  simp [p, S.up, bump]

lemma p_pos {a : ℕ} (ha : a ≤ S.L) : 0 < S.p a :=
  g.pos.trans_le (g.least _ (S.on_grid a ha 0 (Nat.zero_le _) S.i))

lemma q_pos {b : ℕ} (hb : b ≤ S.V) : 0 < S.q b :=
  g.pos.trans_le (g.least _ (S.on_grid 0 (Nat.zero_le _) b hb S.j))

variable (P : Profile g.m → Profile g.m)

def I (a b : ℕ) := P (S.X a b) S.i
def J (a b : ℕ) := P (S.X a b) S.j
def forward (a b : ℕ) := S.J P (a+1) b - S.J P a b
def reverse (a b : ℕ) := S.I P a b - S.I P a (b+1)
def cross (a b : ℕ) := (S.q b / S.p (a+1)) * S.forward P a b + S.reverse P a b
def charge (w : ℕ → ℝ) (a : ℕ) :=
  ∑ b ∈ range S.V, w b * (S.J P a (b+1) - S.J P a b)
def changes := ∑ b ∈ range S.V, ∑ a ∈ range S.L, S.forward P a (b+1)
def H (N : ℕ) := ∑ a ∈ range N, S.τ / S.p (a+1)

variable {P}

theorem signs (hp : Charges g P) {a b : ℕ} (ha : a < S.L) (hb : b ≤ S.V) :
    0 ≤ S.forward P a b := by
  have h := S.on_grid (a+1) ha b hb
  rw [S.up] at h
  have hij : S.i < S.j := Fin.lt_def.mpr (Nat.lt_of_succ_le S.adj.le)
  unfold forward J
  rw [S.up]
  exact sub_nonneg.mpr (forward_tie hp.toTests (S.on_grid a ha.le b hb) h S.ht.le hij)

theorem rev_sign (hp : Charges g P) {a b : ℕ} (ha : a ≤ S.L) (hb : b < S.V) :
    0 ≤ S.reverse P a b := by
  have h := S.on_grid a ha (b+1) hb
  rw [S.across] at h
  have hij : S.i < S.j := Fin.lt_def.mpr (Nat.lt_of_succ_le S.adj.le)
  unfold reverse I
  rw [S.across]
  exact sub_nonneg.mpr (reverse_tie hp.toTests (S.on_grid a ha b hb.le) h S.ht.le hij)

theorem road (hp : Charges g P) {a b : ℕ} (ha : a < S.L) (hb : b < S.V) :
    S.q b * (S.J P a (b+1) - S.J P a b) ≤
      S.p (a+1) * (S.I P (a+1) b - S.I P a b) +
      S.q b * S.forward P a b + S.p (a+1) * S.reverse P a b := by
  have hi := S.on_grid (a+1) ha b hb.le
  have hj := S.on_grid a ha.le (b+1) hb
  rw [S.up] at hi
  rw [S.across] at hj
  simpa only [forward, reverse, I, J, S.next, S.up, S.across, S.first, S.second] using
    adjacent hp S.ht.le S.adj hi hj

theorem gap (hp : Charges g P) {a b : ℕ} (ha : a ≤ S.L) (hb : b ≤ S.V) :
    0 ≤ S.J P S.L b - S.J P a b ∧
    S.J P S.L b - S.J P a b ≤ ∑ t ∈ range S.L, S.forward P t b := by
  have he (k : ℕ) :
      ∑ t ∈ range k, S.forward P t b = S.J P k b - S.J P 0 b :=
    sum_range_sub (fun t => S.J P t b) _
  have hn : 0 ≤ ∑ t ∈ range a, S.forward P t b :=
    sum_nonneg (fun t ht => S.signs hp ((mem_range.mp ht).trans_le ha) hb)
  have hl : ∑ t ∈ range a, S.forward P t b ≤ ∑ t ∈ range S.L, S.forward P t b :=
    sum_le_sum_of_subset_of_nonneg (range_mono ha)
      (fun t ht _ => S.signs hp (mem_range.mp ht) hb)
  rw [he] at hn
  rw [he, he] at hl
  rw [he]
  constructor <;> linarith

theorem replace_cost (hp : Charges g P) {w : ℕ → ℝ} {K : ℝ}
    (hk : 0 ≤ K) (h₀ : 0 ≤ w 0) (hn : w S.V = 0)
    (hd : ∀ b < S.V, w b - w (b+1) ≤ K) {a : ℕ} (ha : a ≤ S.L) :
    S.charge P w S.L ≤ S.charge P w a + K * S.changes P := by
  let G b := S.J P S.L b - S.J P a b
  have he : S.charge P w S.L - S.charge P w a =
      ∑ b ∈ range S.V, w b * (G (b+1) - G b) := by
    rw [charge, charge, ← sum_sub_distrib]
    apply sum_congr rfl
    intro b _
    dsimp [G]
    ring
  apply sub_le_iff_le_add'.mp
  rw [he]
  refine (signed_sum G w S.V K (fun _ hb => (S.gap hp ha hb).1) h₀ hn hd).trans ?_
  rw [changes, mul_sum]
  apply sum_le_sum
  intro b hb
  exact mul_le_mul_of_nonneg_left (S.gap hp ha (show b+1 ≤ S.V from mem_range.mp hb)).2 hk

theorem scaled (hp : Charges g P) {a b : ℕ} (ha : a < S.L) (hb : b < S.V)
    {w : ℝ} (hw : 0 ≤ w) :
    S.τ / S.p (a+1) * (w * (S.J P a (b+1) - S.J P a b)) ≤
    S.τ * (w / S.q b) * ((S.I P (a+1) b - S.I P a b) + S.cross P a b) := by
  have hu : 0 < S.p (a+1) := S.p_pos ha
  have hv := S.q_pos hb.le
  have hc := mul_le_mul_of_nonneg_left (S.road hp ha hb)
    (mul_nonneg (div_nonneg S.ht.le hu.le) (div_nonneg hw hv.le))
  unfold cross
  convert hc using 1 <;> field_simp
  ring

def boundary (P : Profile g.m → Profile g.m) (N b : ℕ) :=
  S.I P N b - S.I P 0 b + ∑ a ∈ range N, S.cross P a b

theorem average (hp : Charges g P) {w : ℕ → ℝ} (hw : ∀ b < S.V, 0 ≤ w b)
    {N : ℕ} (hN : N ≤ S.L) :
    ∑ a ∈ range N, S.τ / S.p (a+1) * S.charge P w a ≤
      ∑ b ∈ range S.V, S.τ * (w b / S.q b) * S.boundary P N b := by
  simp only [charge, mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro b hb
  have h := mem_range.mp hb
  have he := sum_range_sub (fun a => S.I P a b) N
  rw [boundary, ← he, ← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro a ha
  exact S.scaled hp ((mem_range.mp ha).trans_le hN) h (hw b h)

theorem transfer (hp : Charges g P) {w : ℕ → ℝ} {K : ℝ}
    (hk : 0 ≤ K) (hw : ∀ b ≤ S.V, 0 ≤ w b) (hn : w S.V = 0)
    (hd : ∀ b < S.V, w b - w (b+1) ≤ K) {N : ℕ} (hN : N ≤ S.L) :
    S.H N * (S.charge P w S.L - K * S.changes P) ≤
      ∑ b ∈ range S.V, S.τ * (w b / S.q b) * S.boundary P N b := by
  refine le_trans ?_ (S.average hp (fun b hb => hw b hb.le) hN)
  rw [H, sum_mul]
  apply sum_le_sum
  intro a ha
  have hi := (mem_range.mp ha).trans_le hN
  apply mul_le_mul_of_nonneg_left _ (div_nonneg S.ht.le (S.p_pos hi).le)
  exact sub_le_iff_le_add.mpr
    (S.replace_cost hp hk (hw 0 (Nat.zero_le _)) hn hd hi.le)

theorem log_lower {N : ℕ} (hN : N ≤ S.L) :
    Real.log (S.p N + S.τ) - Real.log (S.p 0 + S.τ) ≤ S.H N := by
  rw [← sum_range_sub (fun a => Real.log (S.p a + S.τ)), H]
  apply sum_le_sum
  intro a ha
  have hi := (mem_range.mp ha).trans_le hN
  have hp : 0 < S.p (a+1) := S.p_pos hi
  have hq : 0 < S.p (a+1) + S.τ := add_pos hp S.ht
  rw [← S.next a, ← Real.log_div hq.ne' hp.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos hq hp)).trans
  rw [add_div, div_self hp.ne']
  linarith

theorem H_pos {N : ℕ} (hN : N ≤ S.L) (hn : 0 < N) : 0 < S.H N := by
  apply sum_pos
  · intro a ha
    exact div_pos S.ht (S.p_pos ((mem_range.mp ha).trans_le hN))
  · exact ⟨0, mem_range.mpr hn⟩

theorem factor {b : ℕ} (hb : b < S.V) (hq : S.τ ≤ S.q b)
    {d : ℝ} (hd : 0 ≤ d) :
    S.τ * (((S.q b + S.τ) * d) / S.q b) ≤ 2 * (S.τ * d) := by
  have hv := S.q_pos hb.le
  rw [← mul_div_assoc, div_le_iff₀ hv]
  have h := mul_le_mul_of_nonneg_right hq (mul_nonneg S.ht.le hd)
  linarith

end Sheet
end
end Traffic.V2.Transfer

#print axioms Traffic.V2.Transfer.adjacent
#print axioms Traffic.V2.Transfer.signed_sum
#print axioms Traffic.V2.Transfer.Sheet.road
#print axioms Traffic.V2.Transfer.Sheet.replace_cost
#print axioms Traffic.V2.Transfer.Sheet.average
#print axioms Traffic.V2.Transfer.Sheet.transfer
#print axioms Traffic.V2.Transfer.Sheet.log_lower
#print axioms Traffic.V2.Transfer.Sheet.factor
