import Saturation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

open Finset
open scoped BigOperators

namespace Saturation

noncomputable section

noncomputable local instance : DecidableEq (Alphabet → Nat) := Classical.decEq _

private def windows (n : Nat) : Finset (Nat × Nat) :=
  ((range n) ×ˢ (range n)).filter fun p => p.1 + p.2 < n

private def value (w : Word) (a : Nat) (p : Nat × Nat) :=
  inventory w (a + p.1) (p.2 + 1)

private def windowList (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun i => (List.range (n - i)).map fun j => (i, j)

private theorem mem_windows {n : Nat} {p : Nat × Nat} :
    p ∈ windows n ↔ p.1 + p.2 < n := by
  simp [windows, mem_filter, mem_product, mem_range]
  omega

private theorem mem_windowList {n : Nat} {p : Nat × Nat} :
    p ∈ windowList n ↔ p.1 + p.2 < n := by
  rcases p with ⟨i,j⟩
  simp [windowList, List.mem_flatMap, List.mem_map]
  omega

private theorem windowList_nodup (n : Nat) : (windowList n).Nodup := by
  unfold windowList
  apply List.nodup_flatMap.mpr
  constructor
  · intro i hi
    exact (List.nodup_range.map (fun _ _ h => (Prod.mk.inj h).2))
  · apply List.Pairwise.imp _ List.nodup_range
    intro a b hab p hp hpb
    simp only [List.mem_map] at hp hpb
    obtain ⟨i, _, rfl⟩ := hp
    obtain ⟨j, _, hj⟩ := hpb
    exact hab (congrArg Prod.fst hj).symm

private theorem windowList_toFinset (n : Nat) : (windowList n).toFinset = windows n := by
  ext p
  simp [mem_windows, mem_windowList]

private theorem map_windows (w : Word) (a n : Nat) :
    (windowList n).map (value w a) = inventories w a n := by
  simp [windowList, inventories, value, List.map_flatMap, List.map_map, Function.comp_def]

private def collisions (w : Word) (a n : Nat) : Finset ((Nat × Nat) × (Nat × Nat)) :=
  ((windows n) ×ˢ (windows n)).filter fun p => value w a p.1 = value w a p.2

private theorem count_inventory (w : Word) (a n : Nat) (v : Alphabet → Nat) :
    (inventories w a n).count v = ((windows n).filter fun p => value w a p = v).card := by
  rw [← map_windows]
  rw [← windowList_toFinset]
  rw [show ((windowList n).toFinset.filter fun p => value w a p = v) =
      ((windowList n).filter fun p => decide (value w a p = v)).toFinset by ext; simp]
  rw [List.toFinset_card_of_nodup ((windowList_nodup n).filter _)]
  simp only [List.count_eq_length_filter, List.filter_map, List.length_map, Function.comp_def]
  apply congrArg List.length
  apply List.filter_congr
  intro p _
  exact Bool.eq_iff_iff.mpr (by simp)

private theorem nodup_eraseDups [BEq α] [LawfulBEq α] (xs : List α) : xs.eraseDups.Nodup := by
  induction h : xs.length using Nat.strong_induction_on generalizing xs with
  | h n ih =>
    cases xs with
    | nil => simp
    | cons a xs =>
      rw [List.eraseDups_cons, List.nodup_cons, List.mem_eraseDups]
      refine ⟨by simp, ih _ ?_ _ rfl⟩
      have hlen := List.length_filter_le (fun b => !b == a) xs
      simp only [List.length_cons] at h
      omega

set_option maxRecDepth 2500 in
private theorem energy_eq_card (w : Word) (a n : Nat) :
    squareSum (multiplicities w a n) = ((collisions w a n).card : Int) := by
  classical
  let vals := (inventories w a n).eraseDups
  let fiber := fun v => (windows n).filter fun p => value w a p = v
  have hf : ∀ v, (inventories w a n).count v = (fiber v).card := count_inventory w a n
  have hcover : vals.toFinset.biUnion (fun v => (fiber v) ×ˢ (fiber v)) = collisions w a n := by
    ext ⟨p,q⟩
    simp only [vals, fiber, collisions, mem_biUnion, List.mem_toFinset, List.mem_eraseDups,
      mem_product, mem_filter]
    constructor
    · rintro ⟨v, hv, ⟨hp, hpv⟩, hq, hqv⟩
      exact ⟨⟨hp, hq⟩, hpv.trans hqv.symm⟩
    · rintro ⟨⟨hp,hq⟩, he⟩
      refine ⟨value w a p, ?_, ⟨hp,rfl⟩, hq, he.symm⟩
      rw [← map_windows]
      exact List.mem_map.mpr ⟨p, mem_windowList.mpr (mem_windows.mp hp), rfl⟩
  have hd : (vals.toFinset : Set (Alphabet → Nat)).PairwiseDisjoint
      (fun v => (fiber v) ×ˢ (fiber v)) := by
    intro x _ y _ hxy
    apply Finset.disjoint_left.mpr
    intro p hp hq
    simp only [mem_product, fiber, mem_filter] at hp hq
    exact hxy (hp.1.2.symm.trans hq.1.2)
  rw [← hcover, card_biUnion hd]
  simp only [card_product, Nat.cast_sum, Nat.cast_mul]
  simp only [squareSum, multiplicities, List.map_map, Function.comp_def]
  change (vals.map fun v => ((inventories w a n).count v : Int) *
    ((inventories w a n).count v : Int)).sum = _
  simp only [hf]
  exact (List.sum_toFinset (fun v => ((fiber v).card : Int) * ((fiber v).card : Int))
    (nodup_eraseDups (inventories w a n))).symm

private theorem sum_inventory (w : Word) (a d : Nat) :
    (∑ c : Alphabet, inventory w a d c) = d := by
  induction d with
  | zero => simp [inventory]
  | succ d ih =>
    have h (c : Alphabet) : inventory w a (d+1) c =
        inventory w a d c + if c = w (a+d) then 1 else 0 := by
      unfold inventory
      rw [show a+(d+1) = (a+d)+1 by omega, prefixCount]
      have hm := prefix_mono w c a d
      by_cases e : w (a+d) = c
      · simp [e]
        omega
      · simp [e, Ne.symm e]
    simp only [h, sum_add_distrib, ih]
    rw [sum_ite_eq', ite_eq_left (mem_univ _)]

private def charges (w : Word) (a n d i : Nat) : Finset Nat :=
  (range n).filter fun j =>
    i + d ≤ j ∧ inventory w (a+i) d = inventory w (a+j) d

private def chargeSet (w : Word) (a n : Nat) : Finset (Nat × Nat × Nat) :=
  ((range n) ×ˢ ((range n) ×ˢ (range n))).filter fun p => p.2.2 ∈ charges w a n p.1 p.2.1

private theorem card_chargeSet (w : Word) (a n : Nat) :
    (chargeSet w a n).card = ∑ d ∈ range n, ∑ i ∈ range n, (charges w a n d i).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := range n)]
  · apply sum_congr rfl
    intro d hd
    rw [card_eq_sum_card_fiberwise (f := fun p : Nat × Nat × Nat => p.2.1) (t := range n)]
    · apply sum_congr rfl
      intro i hi
      apply card_bij (fun p _ => p.2.2)
      · intro p hp
        simp only [mem_filter, chargeSet, mem_product] at hp
        simpa [hp.1.2, hp.2] using hp.1.1.2
      · intro x hx y hy he
        simp only [mem_filter] at hx hy
        exact Prod.ext (hx.1.2.trans hy.1.2.symm)
          (Prod.ext (hx.2.trans hy.2.symm) he)
      · intro j hj
        refine ⟨(d,i,j), ?_, rfl⟩
        have hjn := (mem_filter.mp hj).1
        simp [chargeSet, hd, hi, hjn, hj]
    · intro p hp
      change p ∈ (chargeSet w a n).filter (fun p => p.1 = d) at hp
      exact ((mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).2 |> mem_product.mp).1
  · intro p hp
    change p ∈ chargeSet w a n at hp
    exact (mem_product.mp (mem_filter.mp hp).1).1

private theorem collision_card_le (w : Word) (a n : Nat) :
    (collisions w a n).card ≤ n*n + 4*(chargeSet w a n).card := by
  classical
  let code : ((Nat × Nat) × (Nat × Nat)) → ((Nat × Nat) ⊕ (Bool × Bool) × (Nat × Nat × Nat)) :=
    fun (p,q) =>
      if p.1 = q.1 then Sum.inl p else
      let i := min p.1 q.1
      let k := max p.1 q.1 - i
      let l := p.2 + 1
      Sum.inr ((p.1 < q.1, k ≤ l), (min k l, i, i + max k l))
  let target := (windows n).disjSum ((univ : Finset (Bool × Bool)) ×ˢ chargeSet w a n)
  have sameLength (p q : Nat × Nat) (h : value w a p = value w a q) : p.2 = q.2 := by
    have hh := congrArg (fun v : Alphabet → Nat => ∑ c, v c) h
    simp only [value, sum_inventory] at hh
    omega
  have hm : ∀ p ∈ collisions w a n, code p ∈ target := by
    rintro ⟨⟨i,l⟩,⟨j,m⟩⟩ hp
    simp only [collisions, mem_filter, mem_product, mem_windows] at hp
    obtain ⟨⟨hi,hj⟩,he⟩ := hp
    have := sameLength _ _ he
    simp at this
    subst m
    simp only [target, code]
    split
    · simpa [mem_windows] using hi
    · rename_i hne
      have transfer (u v l : Nat) (hu : u < v) (hv : v + l < n)
          (h : inventory w (a+u) (l+1) = inventory w (a+v) (l+1)) :
          (min (v-u) (l+1), u, u+max (v-u) (l+1)) ∈ chargeSet w a n := by
        have e : a+u+(v-u)=a+v := by omega
        rw [← e] at h
        rcases le_total (v-u) (l+1) with hkl | hlk
        · rw [min_eq_left hkl, max_eq_right hkl]
          have hs := (swap_length_shift w (a+u) (l+1) (v-u)).mp h
          rw [show a+u+(l+1) = a+(u+(l+1)) by omega] at hs
          simp [chargeSet, charges, hs]
          omega
        · rw [min_eq_right hlk, max_eq_left hlk]
          rw [e] at h
          simp only [chargeSet, charges, mem_filter, mem_product, mem_range]
          have huv : u + (v-u) = v := by omega
          rw [huv]
          exact ⟨⟨by omega, by omega, by omega⟩, by omega, by omega, h⟩
      simp only [mem_disjSum, mem_product, mem_univ, true_and]
      rcases lt_or_gt_of_ne hne with hij | hji
      · simpa [min_eq_left hij.le, max_eq_right hij.le] using transfer i j l hij hj he
      · simpa [min_eq_right hji.le, max_eq_left hji.le] using transfer j i l hji hi he.symm
  let decode : ((Nat × Nat) ⊕ (Bool × Bool) × (Nat × Nat × Nat)) →
      ((Nat × Nat) × (Nat × Nat))
    | .inl p => (p,p)
    | .inr ((forward, shortShift), d, i, j) =>
      let b := j-i
      let k := if shortShift then d else b
      let l := if shortShift then b else d
      if forward then ((i,l-1),(i+k,l-1)) else ((i+k,l-1),(i,l-1))
  have hinv : Set.LeftInvOn decode code (collisions w a n : Set _) := by
    rintro ⟨⟨i,l⟩,⟨j,m⟩⟩ hp
    have he := (mem_filter.mp (show _ ∈ collisions w a n from hp)).2
    have e := sameLength _ _ he
    change l = m at e
    subst m
    rcases lt_trichotomy i j with hij | hij | hij
    · by_cases h : j-i ≤ l+1
      · simp [code, decode, hij, hij.ne, min_eq_left hij.le, max_eq_right hij.le,
          h]
        split <;> omega
      · have h' : l+1 ≤ j-i := by omega
        simp [code, decode, hij, hij.ne, min_eq_left hij.le, max_eq_right hij.le,
          min_eq_right h', max_eq_left h']
        split <;> omega
    · subst j
      simp [code, decode]
    · have hno : ¬i < j := by omega
      by_cases h : i-j ≤ l+1
      · simp [code, decode, hno, hij.ne.symm, min_eq_right hij.le, max_eq_left hij.le,
          h]
        split <;> omega
      · have h' : l+1 ≤ i-j := by omega
        simp [code, decode, hno, hij.ne.symm, min_eq_right hij.le, max_eq_left hij.le,
          min_eq_right h', max_eq_left h']
        split <;> omega

  have h := card_le_card_of_injOn code hm hinv.injOn
  have hw : (windows n).card ≤ n*n := by
    simpa [windows] using (card_filter_le (s := range n ×ˢ range n)
      (p := fun p => p.1 + p.2 < n))
  simp only [target, card_disjSum, card_product, card_univ, Fintype.card_prod,
    Fintype.card_bool, Nat.reduceMul] at h
  omega

private theorem raw_charge_bound (w : Word) (a n d i : Nat) :
    (charges w a n d i).card ≤ n := by
  simpa [charges] using
    (card_filter_le (s := range n) (p := fun j =>
      i + d ≤ j ∧ inventory w (a+i) d = inventory w (a+j) d))

private theorem charge_card_bucket (w : Word) (a n d i D : Nat) (hd : 0 < d)
    (hD : D ≤ d) (hs : separated w D) :
    (charges w a n d i).card ≤ (n / d^4 + 1) * d := by
  classical
  have hp : 0 < d^4 := by positivity
  let f (j : Nat) := (j / d^4, j % d)
  apply le_trans (card_le_card_of_injOn f
    (t := range (n / d^4 + 1) ×ˢ range d) ?_ ?_) (by simp)
  · intro j hj
    have hjn : j < n := by simpa [charges] using (mem_filter.mp hj).1
    simp [f, Nat.mod_lt _ hd, Nat.lt_succ_of_le (Nat.div_le_div_right hjn.le)]
  · intro j hj k hk heq
    have he₁ : j / d^4 = k / d^4 := congrArg Prod.fst heq
    have he₂ : j % d = k % d := congrArg Prod.snd heq
    have within (j k : Nat) (hj : j ∈ charges w a n d i) (hk : k ∈ charges w a n d i)
          (hjle : j ≤ k) (hq : j / d^4 = k / d^4) (hr : j % d = k % d) : j = k := by
      have hwidth : k - j ≤ d^4 := by
        have width (x y M : Nat) (hm : 0 < M) (he : x/M = y/M) : y-x ≤ M := by
          have hx := Nat.mod_add_div x M
          have hy := Nat.mod_add_div y M
          have ht := Nat.mod_lt y hm
          rw [he] at hx
          omega
        exact width j k (d^4) hp hq
      have hsame := (mem_filter.mp hj).2.2.symm.trans (mem_filter.mp hk).2.2
      have hs' := bucket_diameter hs hD (a := a+j) (b := a+k)
        (Nat.add_le_add_left hjle a) (by omega) hsame
      have hnat : k - j < d := by omega
      have hdiv : k / d = j / d := by
        by_contra hne
        have hdle : j / d ≤ k / d := Nat.div_le_div_right hjle
        have hlt : j/d+1 ≤ k/d := by omega
        have hm := Nat.mul_le_mul_right d hlt
        rw [Nat.add_mul, one_mul] at hm
        have he₃ := Nat.mod_add_div j d
        have he₄ := Nat.mod_add_div k d
        rw [hr, Nat.mul_comm d] at he₃
        rw [Nat.mul_comm d] at he₄
        omega
      have he₃ := Nat.mod_add_div j d
      have he₄ := Nat.mod_add_div k d
      rw [hr] at he₃
      rw [hdiv] at he₄
      omega
    rcases le_total j k with h | h
    · exact within j k hj hk h he₁ he₂
    · exact (within k j hk hj h he₁.symm he₂.symm).symm

private theorem charge_card_zero (w : Word) (a n d i D : Nat)
    (hD : D ≤ d) (hs : separated w D) (hn : n ≤ d^4) :
    (charges w a n d i).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro j hj
  simp only [charges, mem_filter, mem_range] at hj
  have ej : a+i+(j-i) = a+j := by omega
  apply hs (a+i) d (j-i) hD (by omega) (by omega)
  rw [ej]
  exact hj.2.2

private theorem reciprocal_sum (n : Nat) :
    (∑ i ∈ range n, (1 : ℚ) / ((i+1 : Nat) : ℚ)^3) ≤ 2 := by
  have h (m : Nat) :
      (∑ i ∈ range (m+1), (1 : ℚ) / ((i+1 : Nat) : ℚ)^3) ≤
        2 - 1 / ((m+1 : Nat) : ℚ) := by
    induction m with
    | zero => norm_num [sum_range_succ]
    | succ m ih =>
      rw [show m.succ+1 = (m+1)+1 by omega, sum_range_succ]
      push_cast at ih ⊢
      apply le_trans (add_le_add ih (le_refl _))
      have ha : (0 : ℚ) < (m : ℚ)+1 := by positivity
      have hb : (0 : ℚ) < (m : ℚ)+1+1 := by positivity
      have hc : (1 : ℚ) / ((m : ℚ)+1+1)^3 ≤ 1/((m : ℚ)+1)-1/((m : ℚ)+1+1) := by
        field_simp
        nlinarith [sq_nonneg (m : ℚ), show (0 : ℚ) ≤ m by positivity]
      linarith
  cases n with
  | zero => simp
  | succ n => exact (h n).trans (sub_le_self _ (by positivity))

private theorem long_charge_bound (w : Word) (a n d i D : Nat) (hd : 0 < d)
    (hD : D ≤ d) (hs : separated w D) :
    ((charges w a n d i).card : ℚ) ≤ 2 * n / (d : ℚ)^3 := by
  rcases le_or_gt n (d^4) with hn | hn
  · rw [charge_card_zero w a n d i D hD hs hn, Nat.cast_zero]
    positivity
  have hb := charge_card_bucket w a n d i D hd hD hs
  have hdq : (0 : ℚ) < d := by positivity
  have hq : ((n / d^4 : Nat) : ℚ) * (d : ℚ)^4 ≤ n := by
    exact_mod_cast Nat.div_mul_le_self n (d^4)
  have hdiv : ((n / d^4 : Nat) : ℚ) ≤ n / (d : ℚ)^4 :=
    (le_div_iff₀ (by positivity)).mpr hq
  have hone : (1 : ℚ) ≤ n / (d : ℚ)^4 := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [one_mul]
    exact_mod_cast hn.le
  have hbc : ((charges w a n d i).card : ℚ) ≤
      (((n / d^4 : Nat) : ℚ) + 1) * d := by exact_mod_cast hb
  apply le_trans hbc
  apply le_trans (mul_le_mul_of_nonneg_right (add_le_add hdiv hone) hdq.le)
  field_simp
  grind

private theorem charge_count (w : Word) (a n D : Nat) (hD : 0 < D) (hs : separated w D) :
    (chargeSet w a n).card ≤ (D+4)*n*n := by
  have perLength (d : Nat) :
      (∑ i ∈ range n, ((charges w a n d i).card : ℚ)) ≤
      (if d < D then (n : ℚ)^2 else 0) +
      (if 0 < d then 2*(n : ℚ)^2 / (d : ℚ)^3 else 0) := by
    by_cases hd : d < D
    · have hn : (∑ i ∈ range n, ((charges w a n d i).card : ℚ)) ≤ (n : ℚ)^2 := by
        calc
          _ ≤ ∑ i ∈ range n, (n : ℚ) := sum_le_sum fun i _ => by
            exact_mod_cast raw_charge_bound w a n d i
          _ = _ := by simp [sum_const, nsmul_eq_mul, pow_two]
      rw [ite_eq_left hd]
      apply hn.trans (le_add_of_nonneg_right _)
      by_cases hh : 0 < d
      · simp [hh]
        positivity
      · simp [hh]
    · have hpos : 0 < d := by omega
      simp only [ite_eq_right hd, ite_eq_left hpos, zero_add]
      apply le_trans (Finset.sum_le_sum fun i _ => long_charge_bound w a n d i D hpos (by omega) hs)
      simp [sum_const, card_range, nsmul_eq_mul]
      ring_nf
      exact le_rfl
  rw [card_chargeSet]
  have h := Finset.sum_le_sum (s := range n) (fun d _ => perLength d)
  rw [sum_add_distrib] at h
  have hshort : (∑ d ∈ range n, if d < D then (n : ℚ)^2 else 0) ≤ D*(n : ℚ)^2 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hc := card_le_card (show (range n).filter (· < D) ⊆ range D by
      intro d hd
      simpa using (mem_filter.mp hd).2)
    rw [card_range] at hc
    exact_mod_cast hc
  have hlong : (∑ d ∈ range n, if 0 < d then 2*(n : ℚ)^2 / (d : ℚ)^3 else 0)
      ≤ 4*(n : ℚ)^2 := by
    cases n with
    | zero => simp
    | succ n =>
      rw [sum_range_succ']
      simp only [Nat.zero_lt_succ, ↓reduceIte, lt_self_iff_false, add_zero]
      have hterm (d : Nat) : 2 * ((n+1 : Nat) : ℚ)^2 / ((d+1 : Nat) : ℚ)^3 =
          (2 * ((n+1 : Nat) : ℚ)^2) * (1 / ((d+1 : Nat) : ℚ)^3) := by ring
      simp only [hterm, ← mul_sum]
      have hh := mul_le_mul_of_nonneg_left (reciprocal_sum n)
        (show 0 ≤ 2 * ((n+1 : Nat) : ℚ)^2 by positivity)
      nlinarith
  have hh := h.trans (add_le_add hshort hlong)
  have hcast : ((∑ d ∈ range n, ∑ i ∈ range n, (charges w a n d i).card : Nat) : ℚ) ≤
      ((D+4)*n*n : Nat) := by push_cast at hh ⊢; nlinarith
  exact_mod_cast hcast

theorem global_collision_energy (w : Word) {D : Nat} (hD : 0 < D) (hs : separated w D)
    (a n : Nat) :
    squareSum (multiplicities w a n) ≤ (4*(D : Int)+17)*((n : Int)*n) := by
  rw [energy_eq_card]
  have hc := collision_card_le w a n
  have ht := charge_count w a n D hD hs
  have ha : ((collisions w a n).card : Int) ≤ (n : Int)*n + 4 * ((chargeSet w a n).card : Int) := by
    exact_mod_cast hc
  have hb : ((chargeSet w a n).card : Int) ≤ (D+4 : Int)*n*n := by exact_mod_cast ht
  nlinarith

end

end Saturation
