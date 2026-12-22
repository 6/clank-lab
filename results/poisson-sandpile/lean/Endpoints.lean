import Std
import Tents

/-!
One coordinate of a repair. The input is a finite list of original lattice
coordinates from the entire projected blocks. Repeated entries are harmless.
All searches run in a fixed order, including when the projection is empty.
-/

namespace Sandpile.Endpoints

open Sandpile.Tents

/-- The colour used by this pass. -/
def colour (Q x : Int) : Prop := x % Q = Q / 2

/-- Maximum distance in original sites. -/
def reach (M : Nat) (Q : Int) : Int := ((3 * M + 2 : Nat) : Int) * Q

private def first (lo Q : Int) : Int := lo + (Q / 2 - lo) % Q

private theorem first_spec (lo Q : Int) (hQ : 0 < Q) :
    lo ≤ first lo Q ∧ first lo Q < lo + Q ∧ colour Q (first lo Q) := by
  unfold first colour
  have hn := Int.emod_nonneg (Q / 2 - lo) (by omega : Q ≠ 0)
  have hl := Int.emod_lt_of_pos (Q / 2 - lo) hQ
  refine ⟨by omega, by omega, ?_⟩
  have e : lo + (Q / 2 - lo) % Q = Q / 2 - ((Q / 2 - lo) / Q) * Q := by
    rw [Int.emod_def, Int.mul_comm Q]
    omega
  rw [e, Int.sub_mul_emod_self_right]
  exact Int.emod_eq_of_lt (by omega) (by omega)

private def choices (lo Q : Int) (L : Nat) : List Int :=
  (List.range L).map fun (i : Nat) => first lo Q + (i : Int) * Q

private theorem choices_nodup (lo Q : Int) (L : Nat) (hQ : 0 < Q) :
    (choices lo Q L).Nodup := by
  unfold choices List.Nodup
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ (List.nodup_range (n := L))
  intro i j hij
  change first lo Q + (i : Int) * Q ≠ first lo Q + (j : Int) * Q
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · have := Int.mul_lt_mul_of_pos_right (by omega : (i : Int) < j) hQ
    omega
  · have := Int.mul_lt_mul_of_pos_right (by omega : (j : Int) < i) hQ
    omega

private theorem choice_spec {x lo Q : Int} {L : Nat} (hQ : 0 < Q)
    (hx : x ∈ choices lo Q L) :
    lo ≤ x ∧ x < lo + (L : Int) * Q ∧ colour Q x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  have hi' := List.mem_range.mp hi
  obtain ⟨ha, hb, hc⟩ := first_spec lo Q hQ
  have hn := Int.mul_nonneg (by omega : (0 : Int) ≤ i) (by omega : 0 ≤ Q)
  have hu := Int.mul_le_mul_of_nonneg_right (by omega : (i : Int) + 1 ≤ L)
    (by omega : 0 ≤ Q)
  rw [Int.add_mul, Int.one_mul] at hu
  refine ⟨by omega, by omega, ?_⟩
  unfold colour
  rw [Int.add_mul_emod_self_right]
  exact hc

private def fresh (lo Q : Int) (L : Nat) (ban : List Int) : Int :=
  ((choices lo Q L).find? fun x => decide (x ∉ ban)).getD lo

/-- Every half-open interval of length LQ has L distinct candidates.
The default branch of the search is therefore unreachable. -/
private theorem fresh_spec (lo Q : Int) (L : Nat) (ban : List Int)
    (hQ : 0 < Q) (h : ban.length < L) :
    let x := fresh lo Q L ban
    lo ≤ x ∧ x < lo + (L : Int) * Q ∧ colour Q x ∧ x ∉ ban := by
  unfold fresh
  cases he : (choices lo Q L).find? (fun x => decide (x ∉ ban)) with
  | none =>
    have sub : choices lo Q L ⊆ ban := by
      intro x hx
      simpa using List.find?_eq_none.mp he x hx
    have bad := (choices_nodup lo Q L hQ).length_le_of_subset sub
    simp [choices] at bad
    omega
  | some x =>
    obtain ⟨ha, hb, hc⟩ := choice_spec hQ (List.mem_of_find?_eq_some he)
    have hx := List.find?_some he
    exact ⟨ha, hb, hc, of_decide_eq_true hx⟩

/-- The interval constraints for one tent in original sites. -/
def Within (M : Nat) (Q : Int) (r : Request) : Prop :=
  r.z - reach M Q ≤ r.a ∧ r.a < r.z ∧ r.z < r.b ∧ r.b ≤ r.z + reach M Q

private theorem endpoints_length (rs : List Request) :
    (endpoints rs).length = 2 * rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change (r.a :: r.b :: endpoints rs).length = _
    simp only [List.length_cons, ih]
    omega

/-- The reserved set stays fixed while requests are processed from the tail.
In particular it also protects centres not yet processed. -/
private structure Layout (P todo : List Int) (M : Nat) (Q : Int)
    (rs : List Request) : Prop where
  order : centers rs = todo
  distinct : (endpoints rs).Nodup
  avoids : ∀ u, u ∈ P → u ∉ endpoints rs
  coloured : ∀ u, u ∈ endpoints rs → colour Q u
  bounds : ∀ r, r ∈ rs → Within M Q r

private def allocate (P todo : List Int) (M : Nat) (Q : Int)
    (hp : P.length ≤ M) (ht : todo.length ≤ M) (hQ : 0 < Q) :
    {rs : List Request // Layout P todo M Q rs} := by
  match todo with
  | [] =>
    exact ⟨[], rfl, by simp [endpoints], by simp [endpoints], by simp [endpoints], by simp⟩
  | z :: zs =>
    simp only [List.length_cons] at ht
    let tail := allocate P zs M Q hp (by omega) hQ
    let rs := tail.val
    have old : Layout P zs M Q rs := tail.property
    let ban := P ++ endpoints rs
    have hlen : rs.length = zs.length := by
      simpa [centers] using congrArg List.length old.order
    have small : ban.length < 3 * M := by
      unfold ban
      rw [List.length_append, endpoints_length, hlen]
      omega
    let a := fresh (z - reach M Q) Q (3 * M + 2) ban
    let b := fresh (z + 1) Q (3 * M + 2) ban
    have left : z - reach M Q ≤ a ∧ a < z ∧ colour Q a ∧ a ∉ ban := by
      simpa only [a, reach, Int.sub_add_cancel] using
        fresh_spec (z - reach M Q) Q (3 * M + 2) ban hQ (by omega)
    have right : z + 1 ≤ b ∧ b < z + 1 + reach M Q ∧ colour Q b ∧ b ∉ ban :=
      fresh_spec (z + 1) Q (3 * M + 2) ban hQ (by omega)
    have ha := left.2.2.2
    have hb := right.2.2.2
    simp only [ban, List.mem_append, not_or] at ha hb
    let req : Request := ⟨a, z, b, by omega, by omega⟩
    refine ⟨req :: rs, ?_, ?_, ?_, ?_, ?_⟩
    · change z :: centers rs = _
      rw [old.order]
    · change (a :: b :: endpoints rs).Nodup
      have ab : a ≠ b := by omega
      simp [ab, ha.2, hb.2, old.distinct]
    · intro u hu
      change u ∉ a :: b :: endpoints rs
      have ua : u ≠ a := fun e => ha.1 (e ▸ hu)
      have ub : u ≠ b := fun e => hb.1 (e ▸ hu)
      simp [ua, ub, old.avoids u hu]
    · intro u hu
      change u ∈ a :: b :: endpoints rs at hu
      simp only [List.mem_cons] at hu
      rcases hu with rfl | rfl | hu
      · exact left.2.2.1
      · exact right.2.2.1
      · exact old.coloured _ hu
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | h
      · change z - reach M Q ≤ a ∧ a < z ∧ z < b ∧ b ≤ z + reach M Q
        omega
      · exact old.bounds r h

/-- Keep the last occurrence of each coordinate, preserving their order. -/
def unique : List Int → List Int
  | [] => []
  | z :: zs => if z ∈ zs then unique zs else z :: unique zs

theorem mem_unique {x : Int} {P : List Int} : x ∈ unique P ↔ x ∈ P := by
  induction P with
  | nil => simp [unique]
  | cons z zs ih =>
    by_cases h : z ∈ zs
    · simp only [unique, h, ite_true, ih, List.mem_cons]
      exact ⟨Or.inr, fun he => he.elim (fun e => e.symm ▸ h) id⟩
    · simp [unique, h, ih]

theorem unique_nodup (P : List Int) : (unique P).Nodup := by
  induction P with
  | nil => simp [unique]
  | cons z zs ih =>
    by_cases h : z ∈ zs <;> simp [unique, h, ih, mem_unique]

theorem unique_length (P : List Int) : (unique P).length ≤ P.length :=
  (unique_nodup P).length_le_of_subset (fun _ h => mem_unique.mp h)

private def schedule (k : Nat) (P : List Int) : List Int :=
  P.flatMap (List.replicate k)

private theorem schedule_length (k : Nat) (P : List Int) :
    (schedule k P).length = k * P.length := by
  induction P with
  | nil => simp [schedule]
  | cons z zs ih =>
    change (List.replicate k z ++ schedule k zs).length = _
    rw [List.length_append, List.length_replicate, ih, List.length_cons, Nat.mul_succ,
      Nat.add_comm]

private theorem schedule_count (k : Nat) (P : List Int) (hp : P.Nodup) (u : Int) :
    (schedule k P).count u = if u ∈ P then k else 0 := by
  induction P with
  | nil => simp [schedule]
  | cons z zs ih =>
    obtain ⟨hn, hd⟩ := List.nodup_cons.mp hp
    change (List.replicate k z ++ schedule k zs).count u = _
    rw [List.count_append, List.count_replicate, ih hd]
    by_cases hu : u = z
    · subst u
      simp [hn]
    · simp [hu, Ne.symm hu]

/-- All the one-coordinate conditions, with exact counts even off the projection. -/
structure Spec (P : List Int) (k M : Nat) (Q : Int) (rs : List Request) : Prop where
  length : rs.length = k * (unique P).length
  distinct : (endpoints rs).Nodup
  avoids : ∀ u, u ∈ P → u ∉ endpoints rs
  coloured : ∀ u, u ∈ endpoints rs → colour Q u
  bounds : ∀ r, r ∈ rs → Within M Q r
  projected : ∀ r, r ∈ rs → r.z ∈ P
  counts : ∀ u, (centers rs).count u = if u ∈ P then k else 0

/-- Deterministic construction for any positive multiplicity and sufficient budget. -/
def construct (P : List Int) (k M : Nat) (Q : Int) (hk : 0 < k)
    (hM : k * (unique P).length ≤ M) (hQ : 0 < Q) :
    {rs : List Request // Spec P k M Q rs} := by
  have hp := Nat.le_trans (Nat.le_mul_of_pos_left _ hk) hM
  have ht : (schedule k (unique P)).length ≤ M := by
    rw [schedule_length]
    exact hM
  let result := allocate (unique P) (schedule k (unique P)) M Q hp ht hQ
  let rs := result.val
  have hl : Layout (unique P) (schedule k (unique P)) M Q rs := result.property
  refine ⟨rs, ?_, hl.distinct, ?_, hl.coloured, hl.bounds, ?_, ?_⟩
  · simpa [centers, schedule_length] using congrArg List.length hl.order
  · exact fun u hu => hl.avoids u (mem_unique.mpr hu)
  · intro r hr
    have hz : r.z ∈ centers rs := List.mem_map.mpr ⟨r, hr, rfl⟩
    rw [hl.order] at hz
    obtain ⟨z, hz', he⟩ := List.mem_flatMap.mp hz
    rw [(List.mem_replicate.mp he).2]
    exact mem_unique.mp hz'
  · intro u
    simp only [hl.order, schedule_count k _ (unique_nodup P), mem_unique]

/-- The budget in the repair pass, with n the block side length. -/
def budget (d D N n : Nat) : Nat := 10 * d * (20 * D + 1) * N * n

theorem exists_requests (P : List Int) (d D N n : Nat) (Q : Int)
    (hd : 0 < d) (hQ : 0 < Q) (hp : (unique P).length ≤ (20 * D + 1) * N * n) :
    ∃ rs : List Request, Spec P (10 * d) (budget d D N n) Q rs := by
  have hm : 10 * d * (unique P).length ≤ budget d D N n := by
    simpa only [budget, Nat.mul_assoc] using Nat.mul_le_mul_left (10 * d) hp
  let result := construct P _ _ Q (by omega) hm hQ
  exact ⟨result.val, result.property⟩

theorem exists_requests_of_length (P : List Int) (d D N n : Nat) (Q : Int)
    (hd : 0 < d) (hQ : 0 < Q) (hp : P.length ≤ (20 * D + 1) * N * n) :
    ∃ rs : List Request, Spec P (10 * d) (budget d D N n) Q rs :=
  exists_requests P d D N n Q hd hQ (Nat.le_trans (unique_length P) hp)

/-- Exact support, including the vanishing at the two endpoints of each tent. -/
theorem g_ne_zero_iff (rs : List Request) (u : Int) :
    g rs u ≠ 0 ↔ ∃ r ∈ rs, r.a < u ∧ u < r.b ∧ r.a < r.z ∧ r.z < r.b := by
  induction rs with
  | nil => simp [g]
  | cons r rs ih =>
    have hn := tent_nonneg r.a r.z r.b u
    have hg := g_nonneg rs u
    have ht : tent r.a r.z r.b u ≠ 0 ↔
        r.a < u ∧ u < r.b ∧ r.a < r.z ∧ r.z < r.b := by
      unfold tent
      omega
    have hsum : g (r :: rs) u = tent r.a r.z r.b u + g rs u := by
      simp [g]
    rw [hsum, show tent r.a r.z r.b u + g rs u ≠ 0 ↔
      tent r.a r.z r.b u ≠ 0 ∨ g rs u ≠ 0 by omega, ht, ih]
    simp

namespace Spec

variable {P : List Int} {k M : Nat} {Q : Int} {rs : List Request}

theorem multiplicity (s : Spec P k M Q rs) (u : Int) (hu : u ∈ P) :
    (centers rs).count u = k := by
  simp [s.counts, hu]

theorem second_le_neg (s : Spec P k M Q rs) (u : Int) (hu : u ∈ P) :
    second (g rs) u ≤ -(k : Int) := by
  rw [second_g]
  exact charge_le_neg (s.avoids u hu) (Nat.le_of_eq (s.multiplicity u hu).symm)

theorem on_projection (s : Spec P k M Q rs) (hk : 0 < k) (u : Int) (hu : u ∈ P) :
    0 < g rs u := by
  have hc : 0 < (centers rs).count u := by
    rw [s.multiplicity u hu]
    exact hk
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.count_pos_iff.mp hc)
  obtain ⟨_, ha, hb, _⟩ := s.bounds r hr
  have hn := (g_ne_zero_iff rs r.z).mpr ⟨r, hr, ha, hb, ha, hb⟩
  have := g_nonneg rs r.z
  omega

/-- Nonzero values are strictly within reach of an actual projected integer. -/
theorem support (s : Spec P k M Q rs) {u : Int} (hu : g rs u ≠ 0) :
    ∃ z ∈ P, z - reach M Q < u ∧ u < z + reach M Q := by
  obtain ⟨r, hr, ha, hb, _⟩ := (g_ne_zero_iff rs u).mp hu
  obtain ⟨hl, _, _, hh⟩ := s.bounds r hr
  exact ⟨r.z, s.projected r hr, by omega, by omega⟩

/-- The same closed reach covers the support and its nearest neighbours. -/
theorem near_support (s : Spec P k M Q rs) {u v : Int} (hu : g rs u ≠ 0)
    (hv : u - 1 ≤ v ∧ v ≤ u + 1) :
    ∃ z ∈ P, z - reach M Q ≤ v ∧ v ≤ z + reach M Q := by
  obtain ⟨z, hz, ha, hb⟩ := s.support hu
  exact ⟨z, hz, by omega, by omega⟩

/-- Convert to block indices, for any block padding large enough in sites. -/
theorem near_support_blocks (s : Spec P k M Q rs) {u v n pad : Int}
    (hu : g rs u ≠ 0) (hv : u - 1 ≤ v ∧ v ≤ u + 1)
    (hn : 0 < n) (hpad : reach M Q ≤ pad * n) :
    ∃ z ∈ P, z / n - pad ≤ v / n ∧ v / n ≤ z / n + pad := by
  obtain ⟨z, hz, ha, hb⟩ := s.near_support hu hv
  have h₁ := (Int.le_ediv_iff_mul_le hn).mp (Int.le_refl (z / n))
  have h₂ := (Int.ediv_lt_iff_lt_mul hn).mp (by omega : z / n < z / n + 1)
  rw [Int.add_mul, Int.one_mul] at h₂
  refine ⟨z, hz, (Int.le_ediv_iff_mul_le hn).mpr ?_, ?_⟩
  · rw [Int.sub_mul]
    omega
  · have hl : v / n < z / n + pad + 1 := by
      apply (Int.ediv_lt_iff_lt_mul hn).mpr
      rw [Int.add_mul, Int.add_mul, Int.one_mul]
      omega
    omega

end Spec

end Sandpile.Endpoints
