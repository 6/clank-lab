import Reduction

/-! The overlap of the two prescribed ends. -/
namespace HJ.Overlap

private theorem odd_degree {n : ℕ} (hb : bad n) : n % 2 = 1 := by
  simp [bad] at hb
  omega

/- Each period divides 120. The representative 120 + t keeps every test
   index and its reflection past both initial strings. -/
private def residues := (List.range 120).filter fun t =>
  decide (t % 30 ∈ ([1,7,15,21,25,27] : List ℕ))

private def survives (r : Row) (t : ℕ) : Bool :=
  (List.range 8).all fun k =>
    decide (periodic r.a r.x (16+k) = periodic r.b r.y (120+t-(16+k)))

private def lastRow : Row := ⟨[1], [1,0], [1], [0,1]⟩

set_option maxHeartbeats 2000000 in
private theorem plain_table :
    ∀ r ∈ rows, r.b.length ≤ 4 ∧ r.y.length ∣ 120 ∧
      (∀ t ∈ residues, survives r t = true →
        r.a = [1] ∧ r.x = [1,0] ∧ r.b = [1] ∧ r.y = [0,1]) := by
  decide +kernel

private theorem plain_unique {n : ℕ} {a : Word} {r : Row} (hn : 71 ≤ n) (hb : bad n)
    (hr : r ∈ rows) (h : agrees (n-15) a (rev n a) r 0) : r = lastRow := by
  obtain ⟨hlen, hdvd, check⟩ := plain_table r hr
  have ht : n % 120 ∈ residues := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (Nat.mod_lt _ (by decide)), decide_eq_true ?_⟩
    rw [Nat.mod_mod_of_dvd n (by decide : 30 ∣ 120)]
    exact hb
  have hs : survives r (n % 120) = true := by
    apply List.all_eq_true.mpr
    intro k hk
    apply decide_eq_true
    have hk' := List.mem_range.mp hk
    let i := 16+k
    let s := 120+n%120
    have hi : i ≤ 23 := by unfold i; omega
    have hs : 120 ≤ s := by unfold s; omega
    have hm : n ≡ s [MOD 120] := by unfold Nat.ModEq s; omega
    have he : (n-i-r.b.length) % r.y.length = (s-i-r.b.length) % r.y.length :=
      ((hm.sub (by omega) (by omega) (Nat.ModEq.refl i)).sub
        (by omega) (by omega) (Nat.ModEq.refl r.b.length)).of_dvd hdvd
    have ha := (h i (by omega)).1
    have hb' := (h (n-i) (by unfold i; omega)).2
    simp only [delayed, rev, Nat.sub_sub_self (show i ≤ n by omega),
      lt_self_iff_false, false_and, ite_false, add_zero] at ha hb'
    change periodic r.a r.x i = periodic r.b r.y (s-i)
    rw [← ha, hb']
    simp only [periodic, show ¬ n-i < r.b.length by omega,
      show ¬ s-i < r.b.length by omega, ite_false, he]
  obtain ⟨ha,hx,hb',hy⟩ := check _ ht hs
  cases r
  simp_all only [lastRow]

/-- Match every even coefficient equal to one with a later odd one. -/
private theorem paired {n d : ℕ} {a : Word} (ha : binary (n+1) a) (hd : d%2 = 1)
    (pair : ∀ i ≤ n, i%2 = 0 → a i = 1 → i+d ≤ n ∧ a (i+d) = 1) : alt n a ≤ 0 := by
  let ones (p : ℕ) := (Finset.range (n+1)).filter fun i => i%2 = p ∧ a i = 1
  have le : (ones 0).card ≤ (ones 1).card := by
    apply Finset.card_le_card_of_injOn (fun i => i+d)
    · intro i hi
      obtain ⟨hi, he, h1⟩ := Finset.mem_filter.mp hi
      obtain ⟨hs, hs'⟩ := pair i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) he h1
      change i+d ∈ ones 1
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hs'⟩
    · intro i _ j _ hij
      exact Nat.add_right_cancel hij
  have eq : alt n a = ((ones 0).card : ℤ) - (ones 1).card := by
    have count (p : ℕ) : ((ones p).card : ℤ) =
        ∑ i ∈ Finset.range (n+1), if i%2 = p ∧ a i = 1 then (1 : ℤ) else 0 := by
      rw [← Finset.sum_filter]
      simp [ones]
    rw [count, count, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hbit := ha.2 i (Finset.mem_range.mp hi)
    rcases (show i%2 = 0 ∨ i%2 = 1 by omega) with he | ho
    · rw [(Nat.even_iff.mpr he).neg_one_pow]
      rcases hbit with h | h <;> simp [he, h]
    · rw [(Nat.odd_iff.mpr ho).neg_one_pow]
      rcases hbit with h | h <;> simp [ho, h]
  rw [eq]
  omega

private theorem plain {n : ℕ} {a : Word} (hn : 71 ≤ n) (hb : bad n)
    (ha : binary (n+1) a) (h : agrees (n-15) a (rev n a) lastRow 0) :
    alt n a ≤ 0 := by
  have ho := odd_degree hb
  apply paired (d := 1) ha (by decide)
  intro i hi he h1
  by_cases hz : i = 0
  · subst i
    have hfirst := (h 1 (by omega)).1
    exact ⟨by omega, hfirst⟩
  by_cases hlow : i < n-15
  · have hu := (h i hlow).1
    have hm : (i-1)%2 = 1 := by omega
    simp [lastRow, delayed, periodic, show ¬ i < 1 by omega, hm] at hu
    omega
  · have hv := (h (n-i) (by omega)).2
    have hm : (n-i-1)%2 = 0 := by omega
    simp [lastRow, delayed, periodic, show ¬ n-i < 1 by omega, hm, rev,
      Nat.sub_sub_self hi] at hv
    omega

private def first : Word := periodic [1] [0,1,0,0]

private theorem first_two {i : ℕ} (hi : i%4 = 2) : first i = 1 := by
  have hm : (i-1)%4 = 1 := by omega
  simp [first, periodic, show ¬ i < 1 by omega, hm]

private theorem first_odd {i : ℕ} (hi : i%2 = 1) : first i = 0 := by
  have hm : (i-1)%4 = 0 ∨ (i-1)%4 = 2 := by omega
  rcases hm with hm | hm <;> simp [first, periodic, show ¬ i < 1 by omega, hm]

private theorem second_odd {x : ℤ} {i : ℕ} (hi : i%2 = 1) :
    periodic [1] [0,0,0,x] i = 0 := by
  have hm : (i-1)%4 = 0 ∨ (i-1)%4 = 2 := by omega
  rcases hm with hm | hm <;> simp [periodic, show ¬ i < 1 by omega, hm]

/- With an odd delay, the even indices see just the original word,
   and each odd one must come from an earlier even one. -/
private theorem even_part {u : Word} (hu : ∀ {j}, j%2 = 1 → u j = 0)
    {d i : ℕ} (hd : d%2 = 1) (hi : i%2 = 0) : delayed d u i = u i := by
  unfold delayed
  split
  · rw [hu (show (i-d)%2 = 1 by omega), add_zero]
  · rw [add_zero]

private theorem odd_part {u : Word} (hu : ∀ {j}, j%2 = 1 → u j = 0)
    {d i : ℕ} (hd : d%2 = 1) (hi : i%2 = 1) :
    delayed d u i = 1 ↔ d ≤ i ∧ u (i-d) = 1 := by
  unfold delayed
  rw [hu hi, zero_add]
  split <;> simp_all
  omega

private theorem shifted {n d : ℕ} {a : Word} {x : ℤ} (hn : 71 ≤ n) (hb : bad n)
    (ha : binary (n+1) a) (hd : d%2 = 1)
    (h : agrees (n-15) a (rev n a) ⟨[1], [0,1,0,0], [1], [0,0,0,x]⟩ d) :
    alt n a ≤ 0 := by
  have ho := odd_degree hb
  let v := periodic [1] [0,0,0,x]
  have hv : ∀ {j}, j%2 = 1 → v j = 0 := fun hj => second_odd hj
  have front (i : ℕ) (hi : i < n-15) : a i = delayed d first i := (h i hi).1
  have back (i : ℕ) (hi : i < n-15) : a (n-i) = delayed d v i := (h i hi).2
  have bound : d ≤ 19 := by
    obtain ⟨j, hl, hu, hj, hm⟩ :
        ∃ j : ℕ, 17 ≤ j ∧ j ≤ 19 ∧ j%2 = 1 ∧ (n-j)%4 = 2 := by
      by_cases hc : n%4 = 3
      · exact ⟨17, by decide, by decide, by decide, by omega⟩
      · exact ⟨19, by decide, by decide, by decide, by omega⟩
    have one : delayed d v j = 1 := by
      rw [← back j (by omega), front (n-j) (by omega),
        even_part first_odd hd (by omega), first_two hm]
    exact le_trans ((odd_part hv hd hj).mp one).1 hu
  apply paired ha hd
  intro i hi he h1
  by_cases hs : i < 16
  · rw [front i (by omega), even_part first_odd hd he] at h1
    refine ⟨by omega, ?_⟩
    rw [front (i+d) (by omega), odd_part first_odd hd (by omega), Nat.add_sub_cancel]
    exact ⟨by omega, h1⟩
  · have one : delayed d v (n-i) = 1 := by
      rw [← back (n-i) (by omega), Nat.sub_sub_self hi, h1]
    obtain ⟨hle, hv1⟩ := (odd_part hv hd (by omega)).mp one
    refine ⟨by omega, ?_⟩
    rw [← show n-(n-i-d) = i+d by omega, back (n-i-d) (by omega),
      even_part hv hd (by omega), hv1]

/-- The overlap field of `HJ.Inputs`. -/
theorem overlap : ∀ n a, 71 ≤ n → bad n → binary (n+1) a → a n = 1 →
    good (n-15) a (rev n a) → alt n a ≤ 0 := by
  rintro n a hn hb ha _ ⟨r, hr, d, hd, h⟩
  rcases hd with rfl | ⟨hrow, ho, _⟩
  · rw [plain_unique hn hb hr h] at h
    exact plain hn hb ha h
  · simp only [rows, List.take_succ_cons, List.take_zero, List.mem_cons,
      List.not_mem_nil, or_false] at hrow
    rcases hrow with rfl | rfl <;> exact shifted hn hb ha ho h

end HJ.Overlap
