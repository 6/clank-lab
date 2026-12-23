import Hks.Words

/-! The subshift of a primitive rule as a set of limits of translates of a fixed word. -/

namespace HKS.Proof
open HKS Filter

theorem prim_ne {f : Rule} (hf : prim f) : ∀ l, f l ≠ [] := by
  obtain ⟨n, hn, h⟩ := hf
  intro l hl
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have := h l .z
  simp [it, hl] at this

/-- From some power on, every letter occurs in every image. -/
theorem prim_all {f : Rule} (hf : prim f) : ∃ p, ∀ m, p ≤ m → ∀ l t, t ∈ it f m l := by
  have ne := prim_ne hf
  obtain ⟨p, -, h⟩ := hf
  refine ⟨p, fun m hm => ?_⟩
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    intro l t
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ (ne l)
    exact List.mem_flatMap.2 ⟨b, hb, ih b t⟩

theorem prim_grow {f : Rule} (hf : prim f) (n : ℕ) :
    ∃ m0, ∀ m, m0 ≤ m → ∀ l, n ≤ (it f m l).length := by
  have ne := prim_ne hf
  obtain ⟨p, hp⟩ := prim_all hf
  induction n with
  | zero => exact ⟨0, fun _ _ _ => Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨m0, h0⟩ := ih
    refine ⟨p + m0, fun m hm l => ?_⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = p + m' := ⟨m - p, by omega⟩
    rw [it_split_g]
    have two : 2 ≤ (it f p l).length := by
      have hz := hp p le_rfl l .z
      have ho := hp p le_rfl l .o
      match h : it f p l with
      | [] => simp [h] at hz
      | [a] => rw [h] at hz ho; simp at hz ho; rw [← hz] at ho; cases ho
      | a :: b :: t => simp
    have M : ∀ l, max n 1 ≤ (it f m' l).length := fun l =>
      max_le (h0 m' (by omega) l) (List.length_pos_iff.2 (it_ne_g ne m' l))
    have := flatMap_len_ge M (it f p l)
    have h1 : n ≤ max n 1 := le_max_left _ _
    have h2 : 1 ≤ max n 1 := le_max_right _ _
    nlinarith

theorem fixes_pow {f : Rule} {k : ℕ} {u : ℕ → X} (H : Fixes (it f k) u) (q : ℕ) :
    Fixes (it f (k * q)) u := by
  induction q with
  | zero => intro n; simp [it, pre]
  | succ q ih =>
    intro n
    have e : (pre u n).flatMap (it f (k * (q + 1))) =
        ((pre u n).flatMap (it f (k * q))).flatMap (it f k) := by
      rw [List.flatMap_assoc]; congr 1; funext l; rw [Nat.mul_succ, it_split_g]
    rw [e, ih n]
    exact H _

theorem pre_add (u : ℕ → X) (N n : ℕ) :
    pre u (N + n) = pre u N ++ (List.range n).map fun j => u (N + j) := by
  simp [pre, List.range_add, Function.comp_def]

theorem legal_window {f : Rule} (hf : prim f) {k : ℕ} (hk : 0 < k) {u : ℕ → X}
    (H : Fixes (it f k) u) (N n : ℕ) : legal f ((List.range n).map fun j => u (N + j)) := by
  obtain ⟨m0, h0⟩ := prim_grow hf (N + n)
  have hL := h0 (k * m0) (Nat.le_mul_of_pos_left _ hk) (u 0)
  have e := fixes_pow H m0 1
  have e1 : (pre u 1).flatMap (it f (k * m0)) = it f (k * m0) (u 0) := by simp [pre]
  rw [e1] at e
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hL
  refine ⟨k * m0, u 0, pre u N, (List.range r).map fun j => u (N + n + j), ?_⟩
  rw [← pre_add, ← pre_add, ← hr]; exact e

/-- Every legal word occurs in the fixed word arbitrarily far out. -/
theorem occurs_far {f : Rule} (hf : prim f) {k : ℕ} (hk : 0 < k) {u : ℕ → X}
    (H : Fixes (it f k) u) {w : W} (hw : legal f w) (N : ℕ) :
    ∃ M, N ≤ M ∧ ∀ j (hj : j < w.length), u (M + j) = w[j] := by
  have ne := prim_ne hf
  obtain ⟨p, hp⟩ := prim_all hf
  obtain ⟨n, a, r, t, e⟩ := hw
  have hq : p + n ≤ k * (p + n) := Nat.le_mul_of_pos_left _ hk
  obtain ⟨g, hg⟩ : ∃ g, k * (p + n) = g + n := ⟨k * (p + n) - n, by omega⟩
  obtain ⟨r', t', e'⟩ := List.append_of_mem (hp g (by omega) (u N) a)
  have F := fixes_pow H (p + n) (N + 1)
  have e1 : pre u (N + 1) = pre u N ++ [u N] := by rw [pre_add]; simp
  have e2 : (pre u (N + 1)).flatMap (it f (k * (p + n))) =
      ((pre u N).flatMap (it f (k * (p + n))) ++ r'.flatMap (it f n) ++ r) ++ w ++
        (t ++ t'.flatMap (it f n)) := by
    rw [e1, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [show it f (k * (p + n)) (u N) = (it f g (u N)).flatMap (it f n) by
      rw [hg, it_split_g], e', List.flatMap_append, List.flatMap_cons, e]
    simp
  set A := (pre u N).flatMap (it f (k * (p + n))) ++ r'.flatMap (it f n) ++ r with hA
  refine ⟨A.length, ?_, fun j hj => ?_⟩
  · have := flatMap_len_ge (M := 1)
      (fun l => List.length_pos_iff.2 (it_ne_g ne (k * (p + n)) l)) (pre u N)
    have hN : (pre u N).length = N := by simp [pre]
    rw [hN, one_mul] at this
    simp only [hA, List.length_append]; omega
  · rw [e2] at F
    have hl : A.length + j < (A ++ w ++ (t ++ t'.flatMap (it f n))).length := by
      simp only [List.length_append]; omega
    have h1 := List.getElem_of_eq F hl
    rw [List.getElem_append_left (by simp only [List.length_append]; omega),
      List.getElem_append_right (by omega)] at h1
    simp only [pre, List.getElem_map, List.getElem_range, Nat.add_sub_cancel_left] at h1
    exact h1.symm

/-- The limits of translates of a two-sided word whose right half is fixed by a power of a
primitive rule are the points of the subshift. -/
theorem limits_iff {f : Rule} (hf : prim f) {k : ℕ} (hk : 0 < k) {z : ℤ → X}
    (H : Fixes (it f k) fun n : ℕ => z n) (x : ℤ → X) :
    (∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧ ∀ c : ℤ, ∀ᶠ i in atTop, z (c + n i) = x c) ↔
      Pt f x := by
  constructor
  · rintro ⟨n, hn, h⟩ c m
    have h1 : ∀ᶠ i in atTop, ∀ j ∈ Finset.range m, z (c + (j : ℕ) + n i) = x (c + (j : ℕ)) :=
      (Filter.eventually_all_finset _).2 fun j _ => h _
    obtain ⟨i, hi, hc⟩ := (h1.and (hn.eventually_ge_atTop c.natAbs)).exists
    have := legal_window hf hk H (c + n i).toNat m
    have e : seg x c m = (List.range m).map fun j => z (((c + n i).toNat + j : ℕ) : ℤ) := by
      apply List.map_congr_left
      intro j hj
      rw [← hi j (Finset.mem_range.2 (List.mem_range.1 hj))]
      congr 1; push_cast; omega
    rw [e]; exact this
  · intro hx
    have occ := fun i : ℕ => occurs_far hf hk H (hx (-(i : ℤ)) (2 * i + 1)) i
    choose M hM hu using occ
    refine ⟨fun i => M i + i, tendsto_atTop_mono (fun i => Nat.le_add_left i (M i)) tendsto_id,
      fun c => ?_⟩
    filter_upwards [eventually_ge_atTop c.natAbs] with i hi
    have hj : (c + i).toNat < (seg x (-(i : ℤ)) (2 * i + 1)).length := by simp [seg]; omega
    have := hu i (c + i).toNat hj
    simp only [seg, List.getElem_map, List.getElem_range] at this
    have a1 : c + ((M i + i : ℕ) : ℤ) = ((M i + (c + i).toNat : ℕ) : ℤ) := by
      push_cast; omega
    have a2 : -(i : ℤ) + ((c + i).toNat : ℤ) = c := by omega
    rw [a1, this, a2]

end HKS.Proof
