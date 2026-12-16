import FlowBatch
import FlowCount
import MoveDefs

namespace Potts.FlowTest
open Cut Network SliceFinite

variable {d : Nat}

-- The first p axes have doubled, with one shift of size s per processed axis.
private structure GrowGrid (s p : Nat) (xs : List (V d)) : Prop where
  nodup : xs.Nodup
  length_eq : xs.length = 2^p * s^6
  bounds : ∀ x ∈ xs, ∀ j : Fin d, 0 ≤ x j ∧ x j < (if j.val < p then 2 * (s : Int) else s)
  support : ∀ x ∈ xs, ∀ j : Fin d, 6 ≤ j.val → x j = 0
  radius : ∀ x ∈ xs, dist (zero d) x ≤ (6+p)*s

private theorem growGrid_double {s p : Nat} {xs : List (V d)}
    (hs : 0 < s) (h : GrowGrid s p xs) (i : Fin d) (hi : i.val = p) (hp : p < 6) :
    GrowGrid s (p+1) (xs ++ xs.map (fun x => step x i s)) := by
  have oldAxis (x : V d) (hx : x ∈ xs) : 0 ≤ x i ∧ x i < (s : Int) := by
    simpa [hi] using h.bounds x hx i
  have hsInt : (0 : Int) < s := Int.ofNat_lt.mpr hs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply List.nodup_append.mpr
    refine ⟨h.nodup, ?_, ?_⟩
    · refine List.Pairwise.map _ ?_ h.nodup
      intro x y hxy heq
      apply hxy
      funext j
      have hj := congrFun heq j
      by_cases hij : i = j <;> simp [step, hij] at hj <;> omega
    · -- The old and shifted halves lie on opposite sides of s at axis i.
      intro x hx y hy heq
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      have hj : x i = z i + (s : Int) := by simpa [step] using congrFun heq i
      have hx' := oldAxis x hx
      have hz' := oldAxis z hz
      omega
  · simp only [List.length_append, List.length_map, h.length_eq, Nat.pow_succ]
    rw [Nat.mul_right_comm (2^p) 2, Nat.mul_two]
  · intro x hx j
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨hj₀, hj₁⟩ := h.bounds x hx j
      refine ⟨hj₀, ?_⟩
      split at hj₁ <;> split <;> omega
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      by_cases hij : i = j
      · subst j
        have hj := oldAxis y hy
        simp [step, hi]
        omega
      · have hval : i.val ≠ j.val := fun e => hij (Fin.ext e)
        obtain ⟨hj₀, hj₁⟩ := h.bounds y hy j
        simp only [step, ite_eq_right hij]
        refine ⟨hj₀, ?_⟩
        split at hj₁ <;> split <;> omega
  · intro x hx j hj
    rcases List.mem_append.mp hx with hx | hx
    · exact h.support x hx j hj
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have hij : i ≠ j := by
        intro e
        subst j
        omega
      simpa only [step, ite_eq_right hij] using h.support y hy j hj
  · intro x hx
    rw [show 6 + (p+1) = (6+p)+1 by omega, Nat.add_mul, Nat.one_mul]
    rcases List.mem_append.mp hx with hx | hx
    · exact Nat.le_trans (h.radius x hx) (Nat.le_add_right _ _)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have hstep := geometry_dist_step (zero d) y i (s : Int)
      exact Nat.le_trans hstep (Nat.add_le_add_right (h.radius y hy) s)

private theorem growGrid_finish (hd : 6 ≤ d) (s : Nat) (hs : 0 < s) (k : Nat)
    {p : Nat} {xs : List (V d)} (hpk : p+k = 6) (h : GrowGrid s p xs) :
    ∃ vs, Grow s k xs vs ∧ gridOK (2*s) vs := by
  induction k generalizing p xs with
  | zero =>
    have hp : p = 6 := by omega
    subst p
    refine ⟨xs, .stay xs, h.nodup, ?_, ?_⟩
    · rw [h.length_eq, Nat.mul_pow]
    · intro x hx
      refine ⟨?_, h.support x hx, ?_⟩
      · intro j
        obtain ⟨hj₀, hj₁⟩ := h.bounds x hx j
        refine ⟨hj₀, ?_⟩
        simp only [Int.natCast_mul]
        split at hj₁ <;> omega
      · simpa only [← Nat.mul_assoc] using h.radius x hx
  | succ k ih =>
    have hp : p < 6 := by omega
    let i : Fin d := ⟨p, by omega⟩
    obtain ⟨vs, hg, hv⟩ := ih (p := p+1) (by omega) (growGrid_double hs h i rfl hp)
    refine ⟨vs, .more i hp h.nodup ?_ ?_ hg, hv⟩
    · rw [h.length_eq]
      exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    · intro x hx
      refine ⟨h.support x hx, Nat.le_trans (h.radius x hx) ?_⟩
      exact Nat.mul_le_mul_right _ (by omega)

theorem grid_grow {s : Nat} {us : List (V d)} (hd : 1000000000 ≤ d) (hs : 0 < s)
    (hu : gridOK s us) : ∃ vs, Grow s 6 us vs ∧ gridOK (2*s) vs := by
  obtain ⟨hn, hl, hb⟩ := hu
  apply growGrid_finish (p := 0) (by omega) s hs 6 rfl
  refine ⟨hn, by simpa using hl, ?_, ?_, ?_⟩
  · intro x hx j
    simpa using (hb x hx).1 j
  · exact fun x hx => (hb x hx).2.1
  · exact fun x hx => (hb x hx).2.2

theorem grid_sep {s n N : Nat} {o : V d} {us : List (V d)} (hu : gridOK s us)
    (h : ∀ i, -(N : Int) + n + 1 ≤ o i ∧ o i + (↑(2*n+3 : Nat) : Int)*s + n + 1 ≤ N) :
    Potts.Separated n N (us.map (place o (2*n+3))) := by
  let c := 2*n+3
  have hc : 0 ≤ (c : Int) := Int.natCast_nonneg c
  obtain ⟨hn, _, hb⟩ := hu
  have margin (u : V d) (hu : u ∈ us) (j : Fin d) :
      -(N : Int) + n + 1 ≤ place o c u j ∧ place o c u j + n + 1 ≤ N := by
    obtain ⟨h₀, h₁⟩ := (hb u hu).1 j
    have hlo := Int.mul_nonneg hc h₀
    have hhi := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt h₁) hc
    obtain ⟨hleft, hright⟩ := h j
    change o j + (c : Int) * s + n + 1 ≤ N at hright
    unfold place
    omega
  intro i hi
  change i < (us.map (place o c)).length at hi
  have hi' : i < us.length := by simpa only [List.length_map] using hi
  let u := us[i]'hi'
  have hu' : u ∈ us := List.getElem_mem hi'
  simp only [List.getElem_map]
  change Transfer.boxFits n N (place o c u) ∧
    ∀ x ∈ (us.map (place o c)).take i, ¬ Transfer.interior n (Transfer.unshift (place o c u) (wrap N x))
  constructor
  · intro z hz j
    have hm := margin u hu' j
    have hzj := Transfer.cubeBounds.mp hz j
    change (place o c u j + z j).natAbs < N
    omega
  · intro x hx
    rw [← List.map_take] at hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    have hv' := List.mem_of_mem_take hv
    have hvCube : place o c v ∈ cube d N := by
      apply Transfer.cubeBounds.mpr
      intro j
      have hm := margin v hv' j
      omega
    rw [wrapCube hvCube]
    have hvu : v ≠ u := by
      obtain ⟨j, hj, hjv⟩ := List.mem_iff_getElem.mp hv
      have hj' : j < us.length := Nat.lt_of_lt_of_le hj (List.length_take_le' _ _)
      have hji : j < i := Nat.lt_of_lt_of_le hj (List.length_take_le _ _)
      rw [List.getElem_take] at hjv
      intro e
      have he : us[j]'hj' = us[i]'hi' := hjv.trans e
      have := hn.eq_of_getElem_eq hj' hi' he
      omega
    -- A differing coordinate contributes at least one full stride.
    obtain ⟨j, hj⟩ := Classical.not_forall.mp (fun eq => hvu (funext eq))
    intro hinterior
    have hnear := hinterior j
    change (-(o j + (c : Int)*u j) + (o j + (c : Int)*v j)).natAbs < n at hnear
    have hdifference :
        -(o j + (c : Int)*u j) + (o j + (c : Int)*v j) = (c : Int) * (v j - u j) := by
      rw [Int.mul_sub]
      omega
    rw [hdifference, Int.natAbs_mul, Int.natAbs_natCast] at hnear
    have hpos : 1 ≤ (v j - u j).natAbs := by omega
    have hgap := Nat.mul_le_mul_left c hpos
    simp only [Nat.mul_one] at hgap
    have hnc : n ≤ c := by dsimp [c]; omega
    exact Nat.not_lt_of_ge (Nat.le_trans hnc hgap) hnear

end Potts.FlowTest
