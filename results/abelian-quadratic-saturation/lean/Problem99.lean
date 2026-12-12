import Stage
import Energy

namespace Saturation

private def scale : Nat → Nat
  | 0 => 2^64
  | j+1 => (scale j)^4

private theorem scale_large (j : Nat) : 2048 ≤ scale j := by
  induction j with
  | zero => norm_num [scale]
  | succ j ih => exact ih.trans (Nat.le_pow (by omega))

private theorem scale_divisible (j : Nat) : 2048 ∣ scale j := by
  induction j with
  | zero =>
    exact ⟨2^53, by norm_num [scale]⟩
  | succ j ih =>
    rw [scale]
    exact ih.trans (by simpa only [pow_one] using Nat.pow_dvd_pow (scale j) (by omega : 1 ≤ 4))

private theorem scale_grows (j : Nat) : scale j < scale (j+1) := by
  rw [scale]
  have h : 1 < scale j := (by decide : 1 < 2048).trans_le (scale_large j)
  have hh := Nat.pow_lt_pow_right h (show 1 < 4 by decide)
  simpa using hh

private theorem scale_unbounded (j : Nat) : j < scale j := by
  induction j with
  | zero => norm_num [scale]
  | succ j ih =>
    have hi := scale_grows j
    omega

private def StageData (j : Nat) := {v : Word // ModPeriodic v (4*(scale j)^64)}

private theorem extension (j : Nat) (v : StageData j) :
    ∃ w : Word, ModPeriodic w (4*(scale (j+1))^64) ∧
      (∀ t, ¬(scale j)^12 ∣ t → w t = v.1 t) ∧
      ∀ f : Word, (∀ t, ¬(scale (j+1))^12 ∣ t → f t = w t) →
        ∀ a d k, (scale j)^16 ≤ d → d < (scale (j+1))^16 → d ≤ k → k ≤ d^4 →
          inventory f a d ≠ inventory f (a+k) d :=
  extend_scale v.1 (scale j) (scale_large j) (scale_divisible j) v.2

private noncomputable def approximant (j : Nat) : StageData j :=
  Nat.rec (motive := StageData) ⟨fun _ => 0, by intro _; rfl⟩
    (fun j v => ⟨Classical.choose (extension j v), (Classical.choose_spec (extension j v)).1⟩) j

private theorem keeps_sites (j t : Nat) (h : ¬(scale j)^12 ∣ t) :
    (approximant (j+1)).1 t = (approximant j).1 t :=
  (Classical.choose_spec (extension j (approximant j))).2.1 t h

private theorem extension_agrees (j : Nat) (w : Word)
    (hw : ∀ t, ¬(scale (j+1))^12 ∣ t → w t = (approximant (j+1)).1 t)
    (a d k : Nat) (hd : (scale j)^16 ≤ d) (hdu : d < (scale (j+1))^16)
    (hk : d ≤ k) (hku : k ≤ d^4) :
    inventory w a d ≠ inventory w (a+k) d :=
  (Classical.choose_spec (extension j (approximant j))).2.2 w hw a d k hd hdu hk hku

private theorem holes_dvd (j : Nat) : (scale j)^12 ∣ (scale (j+1))^12 := by
  rw [scale, ← pow_mul]
  exact Nat.pow_dvd_pow _ (by omega)

private theorem approximant_stable (j m t : Nat) (h : ¬(scale j)^12 ∣ t) :
    (approximant (j+m)).1 t = (approximant j).1 t := by
  have aux (m : Nat) : ¬(scale (j+m))^12 ∣ t := by
    induction m with
    | zero => exact h
    | succ m ih => exact fun hd => ih ((holes_dvd (j+m)).trans hd)
  induction m with
  | zero => rfl
  | succ m ih => exact (keeps_sites (j+m) t (aux m)).trans ih

private noncomputable def limitWord : Word := fun t => (approximant t).1 t

private theorem limit_agrees (j t : Nat) (h : ¬(scale j)^12 ∣ t) :
    limitWord t = (approximant j).1 t := by
  have ht : 0 < t := by
    by_contra! hn
    have he : t = 0 := by omega
    simp [he] at h
  by_cases htj : t ≤ j
  · have hjt : t < (scale t)^12 :=
      (scale_unbounded t).trans_le (Nat.le_pow (by omega))
    have hn : ¬(scale t)^12 ∣ t := fun hd => (not_le_of_gt hjt) (Nat.le_of_dvd ht hd)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le htj
    change (approximant t).1 t = (approximant j).1 t
    exact (approximant_stable t m t hn).symm.trans
      (congrArg (fun k => (approximant k).1 t) hm.symm)
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show j ≤ t by omega)
    change (approximant t).1 t = (approximant j).1 t
    exact (congrArg (fun k => (approximant k).1 t) hm).trans
      (approximant_stable j m t h)

private theorem scale_covers (d : Nat) (hd : (scale 0)^16 ≤ d) :
    ∃ j, (scale j)^16 ≤ d ∧ d < (scale (j+1))^16 := by
  have he : ∃ j, d < (scale j)^16 :=
    ⟨d, (scale_unbounded d).trans_le (Nat.le_pow (by omega))⟩
  have hz : Nat.find he ≠ 0 := by
    intro h
    have ht := Nat.find_spec he
    rw [h] at ht
    omega
  let j := Nat.find he - 1
  have hj : j+1 = Nat.find he := by dsimp [j]; omega
  exact ⟨j, not_lt.mp (Nat.find_min he (by omega)), by rw [hj]; exact Nat.find_spec he⟩

theorem construct_separated : ∃ w : Word, separated w ((2^64)^16) := by
  let w : Word := fun n => limitWord (n+1)
  refine ⟨w, ?_⟩
  intro a d k hd hk hu
  obtain ⟨j, hj, hju⟩ := scale_covers d hd
  have he (a : Nat) : inventory w a d = inventory limitWord (a+1) d := by
    funext c
    rw [inventory_sum, inventory_sum]
    apply Finset.sum_congr rfl
    intro i _
    have e : a+(i : Nat)+1 = a+1+i := by omega
    simp [w, e]
  rw [he a, he (a+k), show a+k+1 = a+1+k by omega]
  exact extension_agrees j limitWord (limit_agrees (j+1)) (a+1) d k hj hju hk hu

noncomputable local instance : DecidableEq (Alphabet → Nat) := Classical.decEq _

set_option exponentiation.threshold 1024 in
/-- One word over 1,025 letters has an explicit quadratic lower bound in
all finite windows, counting all positive factor lengths. -/
theorem problem_99_bound :
    ∃ w : Nat → Fin 1025, ∀ a n : Nat,
      (n : Int)*n ≤ (16*(2 : Int)^1024+68)*((inventories w a n).eraseDups.length : Int) := by
  let D : Nat := (2^64)^16
  obtain ⟨w, hw⟩ := construct_separated
  refine ⟨w, fun a n => ?_⟩
  have he := global_collision_energy w (D := D) (by dsimp [D]; positivity) hw a n
  have h := support_bound (multiplicities w a n) (4*(D : Int)+17) n
    (by omega) (interval_mass w a n) he
  have hD : (D : Int) = (2 : Int)^1024 := by
    change (↑(((2 : Nat)^64)^16) : Int) = _
    rw [Nat.cast_pow, Nat.cast_pow, ← pow_mul]
    rfl
  rw [hD] at h
  rw [show (4 : Int)*(4*2^1024+17) = 16*2^1024+68 by ring] at h
  simpa only [multiplicities, List.length_map] using h

/-- Fixed-finite-alphabet form of Fici–Puzynina Problem 99. -/
theorem problem_99 :
    ∃ w : Nat → Fin 1025, ∃ C : Nat, 0 < C ∧ ∀ a n : Nat,
      (n : Int)*n ≤ C*((inventories w a n).eraseDups.length : Int) := by
  obtain ⟨w, hw⟩ := problem_99_bound
  refine ⟨w, 16*2^1024+68, by positivity, fun a n => ?_⟩
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hw a n

/-- info: 'Saturation.problem_99_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms problem_99_bound

/-- info: 'Saturation.problem_99' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms problem_99

end Saturation
