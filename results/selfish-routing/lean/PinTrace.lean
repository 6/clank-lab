import PinDistant
import EventList

/-! Price at a fixed coordinate along the actual walk.
One road suffices for the comparison at entry. -/
namespace Traffic.V2
noncomputable section
open Finset Function Curl Schedule DyadLaw Real
open scoped Classical

theorem price_peak {g : Grid} {Y : Prices g.m} (ht : Tests g Y) {p q : Profile g.m}
    (hp : g.has p) (hq : g.has q) {i : Fin g.m}
    (hl : ∀ j < i, p j ≤ q j) (hi : p i = q i) (hr : ∀ j > i, q j ≤ p j) :
    Y.price p i ≤ Y.price q i := by
  have h (n : ℕ) : stamp q n - stamp p n ≤ stamp q i.val - stamp p i.val := by
    simp only [stamp, ← sub_div, ← sum_sub_distrib]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine sum_le_sum fun j _ => ?_
    by_cases hj : j.val < i.val
    · have he := hl j hj
      simp only [hj,↓reduceIte]
      split <;> linarith
    · simp only [hj,↓reduceIte]
      have he : q j ≤ p j := by
        rcases (show i ≤ j from Nat.le_of_not_lt hj).eq_or_lt with e|e
        · exact e ▸ hi.ge
        exact hr j e
      split <;> linarith
  apply tie ht hp hq (by simpa [stamp] using h 0 : 0 ≤ stamp q i.val - stamp p i.val) h rfl
  simp only [stamp, ← sub_div, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy j i with e|e|e
  · simp [show j.val < i.val from e, Nat.lt_succ_of_lt (show j.val < i.val from e)]
  · subst j; simp [hi]
  · simp [not_lt.mpr (show i.val + 1 ≤ j.val from e), not_lt.mpr (show i.val ≤ j.val from e.le)]

theorem fixed_has {g : Grid} {p : Profile g.m} (hp : g.has p)
    (i : Fin g.m) {u : ℝ} (hu : u ∈ g.S) : g.has (update p i u) := by
  intro j
  by_cases he : j = i
  · subst j; simpa
  rw [update_of_ne he]
  exact hp j

theorem fixed_move {m : ℕ} {i j : Fin m} (p : Profile m) (u v : ℝ) (h : i ≠ j) :
    update (p + bump j v) i u = update p i u + bump j v := by
  funext l
  by_cases e : l = i
  · subst l; simp [bump,h]
  simp only [update_of_ne e,Pi.add_apply]


namespace Dyadic.Data
variable (d : Data) (Y : Prices d.g.m) (w : DyadLaw.Sample) (x : Fin d.g.m → ℕ)
    (i : Fin d.g.m) (l : ℕ) (r : ℝ)

def pathLabel (n : ℕ) := Stairs.label d.g (steps d.C (d.B w) x) n
def atPin (j : ℕ) :=
  Y.price (update ((path d.C (d.B w) x).row j) i (l*d.C.τ)) i
def dropAt (e : Keys.Label d.g.m) :=
  if d.during w x i e r ∧ i < e.1 then d.back Y w x e (i,l) else 0

theorem drop_nn (e : Keys.Label d.g.m) : 0 ≤ d.dropAt Y w x i l r e := by
  unfold dropAt
  split
  · exact le_max_right _ _
  exact le_rfl

variable {Y w x i l r} {j n : ℕ}

theorem pathLabel_mem (hj : j < (steps d.C (d.B w) x).length) :
    d.pathLabel w x j ∈ E d.C x := by
  unfold pathLabel
  rw [Stairs.label_eq _ _ hj, ← Keys.listed (E d.C x) d.C.D (d.B w).k (y d.C x) (d.B w).v,
    List.mem_toFinset]
  exact List.getElem_mem hj

theorem pinned_step (ht : Tests d.g Y) (hw : w ∈ d.Q.S)
    (hl : l*d.C.τ ∈ d.g.S) (hj : j < (steps d.C (d.B w) x).length)
    (hd : d.during w x i (d.pathLabel w x j) r) :
    d.atPin Y w x i l j - d.atPin Y w x i l (j+1) ≤
      d.dropAt Y w x i l r (d.pathLabel w x j) := by
  let W := path d.C (d.B w) x
  let a := d.pathLabel w x j
  let p := update (W.row j) i (l*d.C.τ)
  let q := update (W.row (j+1)) i (l*d.C.τ)
  have hg := Schedule.valid d.C (d.B w) x d.sizes.toRegular (d.prefix_mem w hw)
  have hp : d.g.has p := fixed_has (hg.grid j hj.le) i hl
  have hq : d.g.has q := fixed_has (hg.grid _ hj) i hl
  have hq' : q = update (W.row j + bump a.1 d.C.τ) i (l*d.C.τ) := by
    unfold q
    rw [Walk.next]
    rfl
  change Y.price p i - Y.price q i ≤ d.dropAt Y w x i l r a
  by_cases he : i = a.1
  · have h : q = p := by
      rw [hq']
      funext u
      by_cases hu : u = i
      · simp [p,hu]
      simp [p, update_of_ne hu, bump, show u ≠ a.1 by rwa [← he]]
    rw [h,sub_self]
    exact d.drop_nn ..
  rw [fixed_move _ _ _ he] at hq'
  rw [hq'] at hq ⊢
  rcases lt_or_gt_of_ne he with hi|hi
  · have hp' : p = pinRow d.C (d.B w) x a (i,l) := by
      unfold p W pinRow a pathLabel
      rw [row_label _ _ _ hj, Stairs.label_eq _ _ hj]
    change _ ≤ if d.during w x i a r ∧ i < a.1 then d.back Y w x a (i,l) else 0
    rw [ite_eq_left ⟨hd,hi⟩,back,← hp',delta,neg_sub]
    exact le_max_left _ _
  · exact le_trans (sub_nonpos.mpr (forward_tie ht hp hq d.sizes.ht.le hi)) (d.drop_nn ..)

def rowKey (w : DyadLaw.Sample) (x : Fin d.g.m → ℕ) :=
  Keys.key d.C.D (d.B w).k (y d.C x) (d.B w).v

theorem rowKey_lt (hn : n < (steps d.C (d.B w) x).length) (hj : j < n) :
    d.rowKey w x (d.pathLabel w x j) < d.rowKey w x (d.pathLabel w x n) := by
  unfold pathLabel
  rw [Stairs.label_eq _ _ hn,Stairs.label_eq _ _ (hj.trans hn)]
  exact (List.pairwise_iff_getElem.mp (Keys.ordered ..)) j n (hj.trans hn) hn hj

theorem earlier_clock {a b : Keys.Label d.g.m}
    (h : d.rowKey w x a < d.rowKey w x b) (i : Fin d.g.m) :
    Margins.block d.C.D (k d.N w.1) a.1 < Margins.block d.C.D (k d.N w.1) b.1 ∨
    Margins.block d.C.D (k d.N w.1) a.1 = Margins.block d.C.D (k d.N w.1) b.1 ∧
      d.localTime x (d.speedIndex w) i a ≤ d.localTime x (d.speedIndex w) i b := by
  rcases (Keys.before ..).mp h with he|⟨he,hv⟩
  · exact Or.inl he
  exact Or.inr ⟨he,sub_le_sub_right (hv.elim (fun h => h.le) (fun h => h.1.le)) _⟩

theorem during_between {a b c : Keys.Label d.g.m}
    (ha : d.during w x i a r) (hc : d.during w x i c r)
    (h : d.rowKey w x a < d.rowKey w x b) (h' : d.rowKey w x b < d.rowKey w x c) :
    d.during w x i b r := by
  have h₁ := d.earlier_clock h i
  have h₂ := d.earlier_clock h' i
  rw [ha.2.1] at h₁
  rw [hc.2.1] at h₂
  rcases h₁ with h₁|⟨h₁,hb⟩ <;> rcases h₂ with h₂|⟨h₂,hd⟩
  · exact (lt_asymm h₁ h₂).elim
  · exact (h₁.ne h₂.symm).elim
  · exact (h₂.ne h₁.symm).elim
  · exact ⟨ha.1,h₂,ha.2.2.1.trans hb,hd.trans hc.2.2.2⟩

def enters (w : DyadLaw.Sample) (x : Fin d.g.m → ℕ) (i : Fin d.g.m) (r : ℝ)
    (a : Keys.Label d.g.m) :=
  d.during w x i a r ∧
  ∀ b ∈ E d.C x, d.rowKey w x b < d.rowKey w x a → ¬d.during w x i b r

theorem pathLabel_all {e : Keys.Label d.g.m} (he : e ∈ E d.C x) (w : DyadLaw.Sample) :
    ∃ j, j < (steps d.C (d.B w) x).length ∧ d.pathLabel w x j = e := by
  have hm : e ∈ steps d.C (d.B w) x := by
    rw [← List.mem_toFinset,steps,Keys.listed]
    exact he
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hm
  exact ⟨j,hj,Stairs.label_eq _ _ hj⟩

theorem atPin_label (Y : Prices d.g.m) (i : Fin d.g.m) (l : ℕ)
    (hj : j < (steps d.C (d.B w) x).length) :
    d.atPin Y w x i l j =
      Y.price (pinRow d.C (d.B w) x (d.pathLabel w x j) (i,l)) i := by
  unfold atPin pinRow pathLabel
  rw [row_label _ _ _ hj, Stairs.label_eq _ _ hj]

theorem trace_prefix (ht : Tests d.g Y) (hw : w ∈ d.Q.S)
    (hl : l*d.C.τ ∈ d.g.S) {H : ℝ}
    (hen : ∀ e ∈ E d.C x, d.enters w x i r e →
      H ≤ Y.price (pinRow d.C (d.B w) x e (i,l)) i)
    (hn : n < (steps d.C (d.B w) x).length) (hd : d.during w x i (d.pathLabel w x n) r) :
    H ≤ d.atPin Y w x i l n + ∑ j ∈ range n, d.dropAt Y w x i l r (d.pathLabel w x j) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : d.enters w x i r (d.pathLabel w x n)
    · rw [d.atPin_label Y i l hn]
      exact le_add_of_le_of_nonneg (hen _ (d.pathLabel_mem hn) he)
        (sum_nonneg fun _ _ => d.drop_nn ..)
    have hx : ∃ b ∈ E d.C x, d.rowKey w x b < d.rowKey w x (d.pathLabel w x n) ∧
        d.during w x i b r := by
      by_contra! h
      exact he ⟨hd,h⟩
    obtain ⟨b,hb,hk,hb'⟩ := hx
    obtain ⟨j,hj,rfl⟩ := d.pathLabel_all hb w
    have h : j < n := by
      rcases lt_trichotomy j n with e|e|e
      · exact e
      · subst j; exact (lt_irrefl _ hk).elim
      · exact (lt_asymm hk (d.rowKey_lt hj e)).elim
    obtain _|n := n
    · omega
    have hu : d.during w x i (d.pathLabel w x n) r := by
      rcases Nat.lt_succ_iff.mp h |>.eq_or_lt with e|e
      · exact e ▸ hb'
      exact d.during_between hb' hd (d.rowKey_lt (by omega) e)
        (d.rowKey_lt hn (Nat.lt_succ_self _))
    have h₁ := ih n (by omega) (by omega) hu
    have h₂ := d.pinned_step ht hw hl (by omega) hu
    rw [sum_range_succ]
    linarith

theorem trace_bound (ht : Tests d.g Y) (hw : w ∈ d.Q.S)
    (hl : l*d.C.τ ∈ d.g.S) {H : ℝ}
    (hen : ∀ e ∈ E d.C x, d.enters w x i r e →
      H ≤ Y.price (pinRow d.C (d.B w) x e (i,l)) i)
    {e : Keys.Label d.g.m} (he : e ∈ E d.C x) (hd : d.during w x i e r) :
    H ≤ Y.price (pinRow d.C (d.B w) x e (i,l)) i +
      ∑ a ∈ E d.C x, d.dropAt Y w x i l r a := by
  obtain ⟨j,hj,rfl⟩ := d.pathLabel_all he w
  have h := d.trace_prefix ht hw hl hen hj hd
  rw [d.atPin_label Y i l hj] at h
  refine h.trans (add_le_add_right ?_ _)
  have heq := sum_rows d.C (d.B w) x (fun a _ => d.dropAt Y w x i l r a)
  rw [← heq]
  exact sum_le_sum_of_subset_of_nonneg (range_mono hj.le) fun _ _ _ => d.drop_nn ..

end Dyadic.Data
end
end Traffic.V2

#print axioms Traffic.V2.price_peak
#print axioms Traffic.V2.Dyadic.Data.pinned_step
#print axioms Traffic.V2.Dyadic.Data.during_between
#print axioms Traffic.V2.Dyadic.Data.trace_bound
