import Schedule

/-! Deterministic contribution of each site, then the coverage bound
for this very draw. -/
namespace Traffic.V2.Schedule
open Finset Real Law
open scoped Classical
noncomputable section

variable {g : Grid} {α β : Type} (C : Config g α)

def left (a : α) := C.X a < -C.δ/4
def bad (a : α) := C.X a ∉ Set.Icc (-C.δ/4 + 2*C.δ^3) (C.δ/8)

structure Sizes : Prop extends Regular C where
  hd : 0 < C.δ
  hs : C.δ ≤ 1/100
  hν : 0 < C.ν
  mesh : C.ν ≤ C.δ^2
  fine : C.τ ≤ C.δ^2
  big : 1 ≤ (C.L : ℝ)*C.τ
  core : ∀ a, ¬bad C a → C.χ a = 1

variable (b : Stage) (x : Fin g.m → α)

def width (i : Fin g.m) : ℝ :=
  ∑ a ∈ E C x with a.1 = i, keep C b x a * C.τ

theorem width_nn (r : Regular C) (i : Fin g.m) : 0 ≤ width C b x i :=
  sum_nonneg fun a _ => mul_nonneg (bounded C b x r a).1 r.ht.le

theorem total : ∑ i, width C b x i = (path C b x).kept := by
  rw [Walk.kept, path, steps, Stairs.sum_keep_mul_step _ _ _ _ _ (Keys.nodup ..), Keys.listed]
  exact sum_fiberwise (E C x) Prod.fst (fun a => keep C b x a * C.τ)

theorem retained (r : Sizes C) (i : Fin g.m) (hi : ¬skip C b i)
    (hx : ¬bad C (x i)) (hp : ¬bad C (x (pred i))) (ho : C.R.ok {i, pred i} 4 x) :
    1 - (6*C.δ + C.τ) ≤ width C b x i := by
  let A := Band.levels C.L C.τ C.δ
  let f : ℕ → Keys.Label g.m := fun l => (i,l)
  have hD : C.D ≤ i.val := le_of_not_gt fun h => hi (Or.inl h)
  have good : ∀ l ∈ A, f l ∈ E C x ∧ keep C b x (f l) = 1 := by
    intro l hl
    obtain ⟨hL, hl⟩ := mem_filter.mp hl
    obtain ⟨hc, hC⟩ := Band.roundedLog_bounds r.hν ((l : ℝ) * C.τ)
    have he : y C x (f l) ∈ Set.Icc (log C.δ) (h C - 2*C.δ^2) :=
      Band.in_band r.hd r.hs r.mesh (not_not.mp hx) hl hc hC
    constructor
    · exact (memE C x (f l)).mpr ⟨⟨hD, mem_Icc.mp hL⟩, he.2.trans
        (sub_le_self _ (by positivity))⟩
    · rw [keep, ite_eq_left ⟨hi, he, ho⟩]
      change C.χ (x i) * C.χ (x (pred i)) = 1
      rw [r.core _ hx, r.core _ hp, mul_one]
  have sub : A.image f ⊆ (E C x).filter (fun a => a.1 = i) := by
    intro a ha
    obtain ⟨l, hl, rfl⟩ := mem_image.mp ha
    exact mem_filter.mpr ⟨(good l hl).1, rfl⟩
  calc
    _ = 1 - 6*C.δ - C.τ := by ring
    _ ≤ (A.card : ℝ)*C.τ := Band.count_levels _ r.hd r.hs r.ht r.fine r.big
    _ = ∑ a ∈ A.image f, keep C b x a * C.τ := by
      rw [sum_image (show Set.InjOn f ↑A from fun _ _ _ _ hab => congrArg Prod.snd hab)]
      have eq : (∑ l ∈ A, keep C b x (f l) * C.τ) = ∑ _ ∈ A, C.τ :=
        sum_congr rfl fun l hl => by rw [(good l hl).2, one_mul]
      rw [eq, sum_const, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun a _ _ =>
      mul_nonneg (bounded C b x r.toRegular a).1 r.ht.le

/-- In the presence of holes in a site's labels, the final level
is still bounded by some admitted level (or the start). -/
theorem witness {m : ℕ} (ys : List (Fin m × ℕ)) (i : Fin m)
    (lo : ∀ a ∈ ys, 2 ≤ a.2) (hh : Stairs.hits ys i ≠ 0) :
    ∃ a ∈ ys, a.1 = i ∧ Stairs.hits ys i + 1 ≤ a.2 := by
  by_contra! h
  have sub : ys.toFinset.filter (fun a => a.1 = i) ⊆
      Stairs.levels i (Stairs.hits ys i - 1) := by
    rintro ⟨j, l⟩ ha
    obtain ⟨hm, hj⟩ := mem_filter.mp ha
    have hmem := List.mem_toFinset.mp hm
    apply Stairs.mem_levels.mpr
    refine ⟨hj, lo _ hmem, ?_⟩
    have hl : l < Stairs.hits ys i + 1 := h _ hmem hj
    omega
  have hcard : Stairs.hits ys i ≤ Stairs.hits ys i - 1 := by
    simpa only [Stairs.levels, card_map, card_range, Stairs.hits] using card_le_card sub
  omega

theorem high (r : Sizes C) (hz : b.z ≤ 1) (i : Fin g.m) :
    let T := path C b x
    T.row T.count i ≤ (C.L : ℝ)*C.τ ∧ (¬left C (x i) → T.row T.count i ≤ 1) := by
  dsimp only
  have nd : (steps C b x).Nodup := Keys.nodup ..
  rw [path, Stairs.row_final _ _ _ _ _ nd, start]
  have he := Stairs.hits_le_of_levels (cap C b x) i
  unfold count at he
  split
  next hi =>
    rw [ite_eq_left hi] at he
    rw [Nat.eq_zero_of_le_zero he, Nat.cast_zero, zero_mul, add_zero]
    exact ⟨hz.trans r.big, fun _ => hz⟩
  next hi =>
    rw [ite_eq_right hi] at he
    have hL := r.levels
    rw [show C.τ + (Stairs.hits (steps C b x) i : ℝ)*C.τ =
        ((Stairs.hits (steps C b x) i + 1 : ℕ) : ℝ)*C.τ by push_cast; ring]
    constructor
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show
        Stairs.hits (steps C b x) i + 1 ≤ C.L by omega)) r.ht.le
    intro hn
    by_cases hh : Stairs.hits (steps C b x) i = 0
    · rw [hh, zero_add, Nat.cast_one, one_mul]
      nlinarith [r.fine, r.hd, r.hs]
    obtain ⟨a, ha, hi, hw⟩ := witness _ _ (fun a ha => (cap C b x a ha).1) hh
    obtain ⟨⟨_,hl,_⟩, ht⟩ := (admitted C b x a).mp ha
    unfold y at ht
    rw [hi] at ht
    have hp : 0 < (a.2 : ℝ) * C.τ :=
      mul_pos (by exact_mod_cast (show 0 < a.2 by omega)) r.ht
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hw) r.ht.le).trans
      (Band.level_le_one r.hd r.hs (le_of_not_gt hn) hp (Band.roundedLog_bounds r.hν _).1 ht)

theorem covers (r : Sizes C) (B : β → Stage) (Q : Law β) (P : Law α)
    (hz : ∀ j ∈ Q.S, (B j).z ∈ g.S) (hz' : ∀ j ∈ Q.S, (B j).z ≤ 1)
    {ρ u η t : ℝ} (ht : 1 ≤ t)
    (hd : (C.D : ℝ) ≤ ρ*g.m) (hu : 0 ≤ u) (hη : 0 ≤ η)
    (blocks : ∀ j ∈ Q.S, let b := B j
      0 < b.k ∧ (∃ d : ℕ, g.m = C.D + d*b.k) ∧
      2*(C.M : ℝ) + 2 ≤ u*b.k ∧ b.q = ⌈η*b.k⌉₊) :
    (draw C r.toRegular B Q P hz).mix.sample.Covers
      (ρ + u + η + (6*C.δ + C.τ) + (C.L*C.τ*P.chance (left C) + P.chance (bad C) +
        P.chance (bad C) + C.R.bound P t)) := by
  refine Draw.coverage _ C.R (left C) (bad C) id pred (fun j => skip C (B j))
    (fun j => width C (B j)) (zero_le_one.trans r.big)
    (add_nonneg (mul_nonneg (by norm_num) r.hd.le) r.ht.le) ht ?_ ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨hk, ⟨d,hm⟩, hr, hq⟩ := blocks _ hj
    unfold skip
    rw [hq]
    exact Margins.fraction hk hm hd hr hu hη
  · exact fun _ _ _ _ => width_nn _ _ _ r.toRegular
  · exact fun _ _ _ _ => (total _ _ _).le
  · exact fun j hj _ _ => high _ _ _ r (hz' j hj)
  · exact fun _ _ _ _ => retained _ _ _ r

end
end Traffic.V2.Schedule

#print axioms Traffic.V2.Schedule.total
#print axioms Traffic.V2.Schedule.retained
#print axioms Traffic.V2.Schedule.high
#print axioms Traffic.V2.Schedule.covers
