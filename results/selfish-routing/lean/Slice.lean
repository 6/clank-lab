import TablePrice
import Bsplit

/-! A contiguous part of the time block, in its original site order. -/
namespace Traffic.V2.LevelWeights.Params
noncomputable section
open Finset CutSum Curl TripleLaw

variable {g : Grid} {Y : Prices g.m} (s : Params)
variable {e : ℕ → Fin g.m} {n D : ℕ} {z : ℝ} {i j k : ℕ}

structure Slice (s : Params) (P : Fin g.m → Law ℕ) (e : ℕ → Fin g.m)
    (D n : ℕ) (z : ℝ) : Prop where
  levels : s.Levels g
  has : ∀ x, (prod P).live x → g.has (s.row D z x)
  start : ∀ i < n, D ≤ (e i).val
  sorted : ∀ i j, i < j → j < n → e i < e j
  box : ∀ i < n, Box s (P (e i))

def price (Y : Prices g.m) (e : ℕ → Fin g.m) (D : ℕ) (z : ℝ) (x : Fin g.m → ℕ)
    (i j k : ℕ) :=
  s.gap (x ∘ e) i j k * s.read Y (s.row D z x) x (e i) (e j) (e k)

def payments (Y : Prices g.m) (e : ℕ → Fin g.m) (D : ℕ) (z : ℝ) (x : Fin g.m → ℕ)
    (i : ℕ) :=
  T Y (s.row D z x) (e i) s.τ

def prices (Y : Prices g.m) (e : ℕ → Fin g.m) (n : ℕ) (x : Fin g.m → ℕ)
    (p : Profile g.m) :=
  ∑ j ∈ range n, s.b (x (e j)) *
    Bsplit.B (s.r ∘ x ∘ e) (fun i => s.change Y p (e i) (e j)) 0 j n

theorem read_prices (Y : Prices g.m) (e : ℕ → Fin g.m) (n D : ℕ) (z : ℝ)
    (x : Fin g.m → ℕ) :
    triples n (s.price Y e D z x) = s.prices Y e n x (s.row D z x) := by
  unfold triples prices
  rw [sum_Ico_Ico_comm' 0 n (fun i j => ∑ k ∈ Ico (j+1) n, s.price Y e D z x i j k),
    Nat.Ico_zero_eq_range]
  refine sum_congr rfl fun j _ => ?_
  simp only [Bsplit.B, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  unfold price read gap force
  simp only [Function.comp_apply]
  ring

variable {s} {P : Fin g.m → Law ℕ} (d : Slice s P e D n z)
include d

theorem Slice.gap_fixed (x : Fin g.m → ℕ) (hij : i < j) (hjk : j < k) (hk : k < n)
    (a b c : ℕ) :
    s.gap (replace (e i) (e j) (e k) x a b c ∘ e) i j k = s.gap (x ∘ e) i j k := by
  apply gap_congr _ _ hij hjk
  intro u hui huk huj
  apply replace_other
  · exact (d.sorted i u hui (huk.trans hk)).ne'
  · rcases lt_or_gt_of_ne huj with h | h
    · exact (d.sorted u j h (hjk.trans hk)).ne
    exact (d.sorted j u h (huk.trans hk)).ne'
  exact (d.sorted u k huk hk).ne

theorem Slice.compare (ht : Tests g Y)
    (small outside large light : (Fin g.m → ℕ) → Prop)
    (hij : i < j) (hjk : j < k) (hk : k < n)
    (hs : ∀ x, (prod P).live x → small x → outside x)
    (hl : ∀ x, (prod P).live x → outside x → large x)
    (hfix : ∀ x, (prod P).live x → ∀ a b c,
      outside (replace (e i) (e j) (e k) x a b c) ↔ outside x)
    (hL : ∀ x, light x → s.p (x (e j)) ≤ s.U / 2) :
    (prod P).avg (fun x => Law.flag (small x) * s.price Y e D z x i j k) ≤
    (prod P).avg (fun x => Law.flag (large x) *
      s.cost (x ∘ e) (light x) (s.payments Y e D z x) i j k) := by
  have hj := hjk.trans hk
  have hi := hij.trans hj
  have huv := d.sorted i j hij hj
  have hvw := d.sorted j k hjk hk
  refine (prod P).resample (P (e i)) (P (e j)) (P (e k)) (replace (e i) (e j) (e k))
    (fun x => s.read Y (s.row D z x) x (e i) (e j) (e k))
    (fun x => s.fee Y (s.row D z x) x (e i) (e j) (e k) (light x))
    (fun x => s.gap (x ∘ e) i j k) small outside large
    (refresh_three P (e i) (e j) (e k))
    (fun x _ => (s.gap_bounds (x ∘ e) i j k).1) ?_ (fun _ _ => s.bill_nn ..)
    hs hl (fun x hx a b c => ⟨d.gap_fixed x hij hjk hk a b c, hfix x hx a b c⟩) ?_
  · intro x hx
    exact force_nn ht d.levels (d.has x hx) (by simp [row, not_lt.mpr (d.start i hi)])
      (by simp [row, not_lt.mpr (d.start k hk)]) huv hvw _
  · intro x hx _
    exact s.read_fee ht d.levels (d.start i hi) huv hvw (d.box i hi)
      (d.box j hj) (d.box k hk) x (d.has x hx) light hL

end
end Traffic.V2.LevelWeights.Params

#print axioms Traffic.V2.LevelWeights.Params.read_prices
#print axioms Traffic.V2.LevelWeights.Params.Slice.compare
