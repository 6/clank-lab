import MeanBudget
import Strips

/-! A high step at any time requires a left-tail offset. Mark the
following K positions too, for all stages and prefix choices at once. -/
namespace Traffic.V2
open Finset Real
noncomputable section

namespace Schedule
variable {g : Grid} {α : Type} (C : Config g α) (b : Stage) (x : Fin g.m → α)
local notation "T" => (path C b x)

theorem row_bounds (r : Regular C) {j : ℕ} (hj : j ≤ (T).count) (i : Fin g.m) :
    start C b i ≤ (T).row j i ∧ (T).row j i ≤ (T).row (T).count i := by
  have nd : (steps C b x).Nodup := Keys.nodup ..
  rw [path, Stairs.row_final _ _ _ _ _ nd, Stairs.row_prefix _ _ _ _ _ nd hj]
  exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) r.ht.le),
    add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (Stairs.hits_take_le _ _ _)) r.ht.le) _⟩

theorem prefix_row (r : Regular C) {j : ℕ} (hj : j ≤ (T).count) (i : Fin g.m)
    (hi : i.val < C.D) : (T).row j i = b.z := by
  have he := Stairs.hits_le_of_levels (cap C b x) i
  rw [count, ite_eq_left hi] at he
  have h := row_bounds C b x r hj i
  have nd : (steps C b x).Nodup := Keys.nodup ..
  rw [path, Stairs.row_final _ _ _ _ _ nd, Nat.eq_zero_of_le_zero he,
    Nat.cast_zero, zero_mul, add_zero, start, ite_eq_left hi] at h
  exact le_antisymm h.2 h.1

theorem row_cutoff (r : Sizes C) {j : ℕ} (hj : j ≤ (T).count) (i : Fin g.m) {c : ℝ}
    (hz : b.z ≤ c) (hc : C.τ ≤ c) (hx : h C - log c ≤ C.X (x i)) :
    (T).row j i ≤ c := by
  by_cases hi : i.val < C.D
  · rw [prefix_row C b x r.toRegular hj i hi]
    exact hz
  refine (row_bounds C b x r.toRegular hj i).2.trans ?_
  have nd : (steps C b x).Nodup := Keys.nodup ..
  rw [path, Stairs.row_final _ _ _ _ _ nd, start, ite_eq_right hi]
  by_cases hh : Stairs.hits (steps C b x) i = 0
  · simpa only [hh, Nat.cast_zero, zero_mul, add_zero] using hc
  obtain ⟨a, ha, he, hw⟩ := witness _ _ (fun a ha => (cap C b x a ha).1) hh
  obtain ⟨⟨_,hl,_⟩, ht⟩ := (admitted C b x a).mp ha
  unfold y at ht
  rw [he] at ht
  have hp : 0 < (a.2:ℝ)*C.τ :=
    mul_pos (by exact_mod_cast (show 0 < a.2 by omega)) r.ht
  have hb := (Band.roundedLog_bounds r.hν ((a.2:ℝ)*C.τ)).1
  rw [show C.τ + (Stairs.hits (steps C b x) i : ℝ)*C.τ =
        ((Stairs.hits (steps C b x) i + 1 : ℕ) : ℝ)*C.τ by push_cast; ring]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hw) r.ht.le).trans
    ((log_le_log_iff hp (r.ht.trans_le hc)).mp (by linarith))

end Schedule

namespace Dyadic.Data
open Law ExRoads Schedule
open scoped Classical
variable (d : Data) (K : ℕ)

def b := 1 - d.δ
def hot (v : ℕ) := d.C.X v < h d.C - log d.b
def history (i : Fin d.g.m) := strip d.g.m (i.val - K) (i.val + 1)
def charged (x : Fin d.g.m → ℕ) :=
  univ.filter (fun i : Fin d.g.m => ∃ j ∈ d.history K i, d.hot (x j))

theorem limits : 1/2 ≤ d.b ∧ d.T.τ ≤ 1/4 ∧ d.b ≤ 1 := by
  unfold b
  have hs := d.hs
  have hd := d.hd
  exact ⟨by linarith, d.fine.trans (by nlinarith), by linarith⟩

theorem mem_history {i j : Fin d.g.m} :
    j ∈ d.history K i ↔ j ≤ i ∧ i.val ≤ j.val + K := by
  simp only [history, strip, mem_filter, mem_univ, true_and, Fin.le_def]
  omega

theorem marked {x : Fin d.g.m → ℕ} {i j : Fin d.g.m}
    (hji : j ≤ i) (hij : i.val ≤ j.val + K) (hh : d.hot (x j)) :
    i ∈ d.charged K x :=
  mem_filter.mpr ⟨mem_univ _, j, (d.mem_history K).mpr ⟨hji,hij⟩, hh⟩

def risk := ((K:ℝ)+1) * exp (-d.κ * d.δ * 3 / 4)

theorem chance_charged (i : Fin d.g.m) :
    d.offsets.chance (fun x => i ∈ d.charged K x) ≤ d.risk K := by
  refine (d.offsets.sub (p := fun x => i ∈ d.charged K x) (q := fun x => ∃ j ∈ d.history K i, d.hot (x j))
    (fun _ _ hi => (mem_filter.mp hi).2)).trans ?_
  refine (d.offsets.union (d.history K i) (fun j x => d.hot (x j))).trans ?_
  have one (j : Fin d.g.m) : d.offsets.chance (fun x => d.hot (x j)) ≤
      exp (-d.κ * d.δ * 3 / 4) := by
    unfold offsets chance
    rw [d.P.marginal j (fun a => flag (d.hot a))]
    exact Offsets.chance_exception d.hd d.hκ d.sizes.hν d.hs d.sizes.mesh
  apply (sum_le_card_nsmul _ _ _ fun j _ => one j).trans
  rw [nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  rw [history, card_strip i.isLt]
  exact_mod_cast show i.val+1-(i.val-K) ≤ K+1 by omega

variable (x : Fin d.g.m → ℕ) (B : Stage)
local notation "T₀" => (path d.C B x)

theorem high_event {j : ℕ} (hj : j ≤ (T₀).count) (hz : B.z ≤ 1/2) (i : Fin d.g.m)
    (hi : d.b < (T₀).row j i) : d.hot (x i) := by
  by_contra h
  have hl := d.limits
  exact hi.not_ge (row_cutoff d.C B x d.sizes hj i (hz.trans hl.1)
    (hl.2.1.trans ((by norm_num : (1:ℝ)/4 ≤ 1/2).trans hl.1)) (not_lt.mp h))

theorem split_cap {j : ℕ} (hj : j ≤ (T₀).count) (hz : B.z ≤ 1/2) (i : Fin d.g.m) :
    (T₀).row j i ≤ if i ∈ d.charged K x then (d.T.U:ℝ) else d.b := by
  split
  · refine (row_bounds d.C B x d.sizes.toRegular hj i).2.trans ?_
    rw [← d.T.cap]
    exact (high d.C B x d.sizes (hz.trans (by norm_num)) i).1
  next hn =>
    exact le_of_not_gt (fun h => hn (d.marked K le_rfl (Nat.le_add_right _ _)
      (d.high_event x B hj hz i h)))

end Dyadic.Data
end
end Traffic.V2

#print axioms Traffic.V2.Schedule.row_bounds
#print axioms Traffic.V2.Schedule.prefix_row
#print axioms Traffic.V2.Schedule.row_cutoff
#print axioms Traffic.V2.Dyadic.Data.chance_charged
#print axioms Traffic.V2.Dyadic.Data.split_cap
