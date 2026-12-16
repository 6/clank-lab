import FlowBatch
import FlowCount

namespace Potts.FlowTest
open Cut Network SliceFinite
open scoped List

variable {d k : Nat} {b x : V d}

def choices (b x : V d) : List (Fin d) :=
  ((List.finRange d).filter fun i => 6 ≤ i.val ∧ x i = b i).take (d - 12)

def hist (b : V d) : Nat → List (V d)
  | 0 => (List.finRange d).flatMap fun i => [step b i 1, step b i (-1)]
  | k+1 => (hist b k).flatMap fun x => (choices b x).map fun i => step x i 1

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n

private theorem choices_sublist (b x : V d) : choices b x <+ List.finRange d :=
  (List.take_sublist _ _).trans List.filter_sublist

theorem choices_nodup (b x : V d) : (choices b x).Nodup :=
  (choices_sublist b x).nodup (List.nodup_finRange d)

theorem choices_mem {i : Fin d} (hi : i ∈ choices b x) : 6 ≤ i.val ∧ x i = b i := by
  have h := List.mem_of_mem_take hi
  simpa [choices] using (List.mem_filter.mp h).2

private theorem hist_dist_all (hx : x ∈ hist b k) : dist b x ≤ k+1 := by
  induction k generalizing x with
  | zero =>
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · have h := geometry_dist_step b b i 1
      rwa [geometry_dist_self] at h
    · have h := geometry_dist_step b b i (-1)
      rwa [geometry_dist_self] at h
  | succ k ih =>
    obtain ⟨y, hy, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    have h := geometry_dist_step b y i 1
    have := ih hy
    change dist b (step y i 1) ≤ dist b y + 1 at h
    omega

theorem hist_dist (_hk : k ≤ 6) (hx : x ∈ hist b k) : dist b x ≤ k+1 :=
  hist_dist_all hx

private theorem changed_le_dist (b x : V d) (is : List (Fin d)) :
    is.countP (fun i => x i ≠ b i) ≤ (is.map fun i => (b i - x i).natAbs).sum := by
  induction is with
  | nil => simp
  | cons i is ih =>
    simp only [List.countP_cons, List.map_cons, List.sum_cons, decide_eq_true_eq]
    by_cases h : x i = b i
    · simpa [h] using ih
    · have hp : 1 ≤ (b i - x i).natAbs := by omega
      rw [ite_eq_left h]
      omega

private theorem count_reserved (is : List (Fin d)) (hn : is.Nodup) :
    is.countP (fun i => i.val < 6) ≤ 6 := by
  have hi (i : Fin d) (h : i ∈ is.filter (fun j => j.val < 6)) :
      i.val < 6 := by simpa using (List.mem_filter.mp h).2
  let js := (is.filter fun j => j.val < 6).attach.map
    (fun i => (⟨i.val.val, hi i.val i.property⟩ : Fin 6))
  have hnodup : js.Nodup := by
    unfold js
    unfold List.Nodup
    rw [List.pairwise_map]
    have hp := (List.filter_sublist (p := fun j => decide (j.val < 6))).nodup hn
    unfold List.Nodup at hp
    rw [← List.attach_map_subtype_val (is.filter fun j => j.val < 6), List.pairwise_map] at hp
    exact hp.imp (fun h he => h (Fin.ext (congrArg (fun n : Fin 6 => n.val) he)))
  have hp := hnodup.length_le_of_subset (l₂ := List.finRange 6) (fun i _ => List.mem_finRange i)
  simpa [List.countP_eq_length_filter, js] using hp

theorem choices_length (hd : 1000000000 ≤ d) (hk : k < 6) (hx : x ∈ hist b k) :
    (choices b x).length = d - 12 := by
  have hr := count_reserved (List.finRange d) (List.nodup_finRange d)
  have hdist := hist_dist_all hx
  have hc := changed_le_dist b x (List.finRange d)
  change _ ≤ dist b x at hc
  let is := List.finRange d
  let p (i : Fin d) : Bool := decide (6 ≤ i.val ∧ x i = b i)
  have hbad : is.countP (fun i => !p i) ≤
      is.countP (fun i => i.val < 6) + is.countP (fun i => x i ≠ b i) := by
    induction is with
    | nil => simp
    | cons i is ih =>
      simp only [List.countP_cons]
      have hp : (!p i) = true ↔ i.val < 6 ∨ x i ≠ b i := by
        simp [p, show ¬ 6 ≤ i.val ↔ i.val < 6 by omega]
      simp only [hp]
      by_cases hi : i.val < 6 <;> by_cases he : x i = b i <;>
        simp only [hi, he, decide_eq_true_eq,
          true_or, false_or, ite_true, ite_false] <;> omega
  have hs := List.length_eq_countP_add_countP p (l := is)
  have hlen : is.length = d := List.length_finRange
  rw [hlen] at hs
  have hb : is.countP (fun i => decide (¬p i = true)) = is.countP (fun i => !p i) := by
    apply List.countP_congr
    intro i _
    cases p i <;> decide
  rw [hb] at hs
  change is.countP _ ≤ _ at hr hc
  rw [choices, List.length_take, ← List.countP_eq_length_filter]
  change min (d - 12) (is.countP p) = d - 12
  omega

private def agrees (keep : Fin d → Bool) (x y : V d) : Prop :=
  ∀ i, keep i → x i = y i

private noncomputable def agreesBool (keep : Fin d → Bool) (x y : V d) : Bool :=
  @decide (agrees keep x y) (Classical.propDecidable _)

private theorem agreesBool_true {keep : Fin d → Bool} {x y : V d} :
    agreesBool keep x y = true ↔ agrees keep x y :=
  Iff.of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))

private def changed (keep : Fin d → Bool) (b y : V d) : List (Fin d) :=
  (List.finRange d).filter fun i => keep i && decide (y i ≠ b i)

private theorem changed_mem {keep : Fin d → Bool} {y : V d} {i : Fin d} :
    i ∈ changed keep b y ↔ keep i = true ∧ y i ≠ b i := by
  simp [changed]

private theorem changed_of_agrees {keep : Fin d → Bool} {y : V d}
    (h : agrees keep x y) : changed keep b x = changed keep b y := by
  apply List.filter_congr
  intro i _
  by_cases hi : keep i = true
  · simp [hi, h i hi]
  · simp [Bool.eq_false_iff.mpr hi]

private theorem changed_step (keep : Fin d → Bool) (b x : V d) (i : Fin d)
    (s : Int) (hs : s ≠ 0) (hx : x i = b i) :
    (changed keep b (step x i s)).length =
      (changed keep b x).length + (if keep i then 1 else 0) := by
  have hn := List.nodup_finRange d
  have hm := List.mem_finRange i
  unfold changed
  generalize List.finRange d = is at hn hm ⊢
  have aux : ∀ (js : List (Fin d)), js.Nodup →
      (js.filter fun j => keep j && decide (step x i s j ≠ b j)).length =
      (js.filter fun j => keep j && decide (x j ≠ b j)).length +
        (if i ∈ js ∧ keep i then 1 else 0) := by
    intro js hj
    induction js with
    | nil => simp
    | cons j js ih =>
      obtain ⟨hnot, hj⟩ := List.nodup_cons.mp hj
      specialize ih hj
      by_cases hij : i = j
      · subst j
        have hne : step x i s i ≠ b i := by
          simp only [step, ite_true, hx]
          omega
        by_cases hk : keep i = true <;>
          simp [hne, hx, hk, hnot] at ih ⊢ <;> omega
      · have he : step x i s j = x j := by simp [step, hij]
        simp only [List.filter_cons, he, List.mem_cons, hij, false_or]
        by_cases hk : (keep j && decide (x j ≠ b j)) = true
        · simp only [ite_eq_left hk, List.length_cons]
          omega
        · simpa only [ite_eq_right hk] using ih
  simpa only [hm, true_and] using aux is hn

private def extend (b : V d) (xs : List (V d)) : List (V d) :=
  xs.flatMap fun x => (choices b x).map fun i => step x i 1

private def grow (b : V d) (xs : List (V d)) : Nat → List (V d)
  | 0 => xs
  | k+1 => extend b (grow b xs k)

private theorem hist_eq_grow (b : V d) (k : Nat) : hist b k = grow b (hist b 0) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change extend b (hist b k) = extend b (grow b (hist b 0) k)
    rw [ih]

private theorem grow_perm {xs ys : List (V d)} (h : xs ~ ys) (k : Nat) :
    grow b xs k ~ grow b ys k := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih.flatMap_right _

private theorem grow_append (b : V d) (xs ys : List (V d)) (k : Nat) :
    grow b (xs ++ ys) k = grow b xs k ++ grow b ys k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [grow, ih, extend, List.flatMap_append]

private theorem grow_changes {keep : Fin d → Bool} {xs : List (V d)} {m : Nat}
    (hkeep : ∀ i : Fin d, 6 ≤ i.val → keep i = true)
    (hbase : ∀ y ∈ xs, (changed keep b y).length = m)
    (hx : x ∈ grow b xs k) : (changed keep b x).length = m+k := by
  induction k generalizing x with
  | zero => exact hbase x hx
  | succ k ih =>
    obtain ⟨y, hy, hz⟩ := List.mem_flatMap.mp hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
    obtain ⟨hi, hfix⟩ := choices_mem hi
    rw [changed_step keep b y i 1 (by decide) hfix, ih hy, hkeep i hi]
    rfl

private theorem sum_indicator {α : Type} (xs : List α) (p : α → Bool) :
    (xs.map fun a => if p a then 1 else 0).sum = xs.countP p := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons, List.sum_cons, List.countP_cons, ih, Nat.add_comm]

private theorem sum_le_length_mul {α : Type} (xs : List α) (f : α → Nat) (n : Nat)
    (h : ∀ x ∈ xs, f x ≤ n) : (xs.map f).sum ≤ xs.length * n := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

-- A last step specifies a possible predecessor by undoing that step on the target.
private theorem predecessor {keep : Fin d → Bool} {i : Fin d} {x y : V d}
    (hkeep : keep i = true) (hfix : x i = b i) (h : agrees keep (step x i 1) y) :
    i ∈ changed keep b y ∧ agrees keep x (step y i (-1)) := by
  have hy : y i = b i + 1 := by simpa [step, hfix] using (h i hkeep).symm
  refine ⟨changed_mem.mpr ⟨hkeep, by omega⟩, ?_⟩
  intro j hj
  by_cases he : i = j
  · subst j
    simp only [step, ite_true]
    omega
  · simpa [step, he] using h j hj

private theorem extend_count_le {keep : Fin d → Bool} (b y : V d) (xs : List (V d))
    (hkeep : ∀ i : Fin d, 6 ≤ i.val → keep i = true) :
    (extend b xs).countP (fun x => agreesBool keep x y) ≤
      ((changed keep b y).map fun i =>
        xs.countP (fun x => agreesBool keep x (step y i (-1)))).sum := by
  induction xs with
  | nil => simp [extend, List.map_const', List.sum_replicate_nat]
  | cons x xs ih =>
    let axes := changed keep b y
    let p (i : Fin d) := agreesBool keep (step x i 1) y
    let q (i : Fin d) := agreesBool keep x (step y i (-1))
    have hrow : (choices b x).countP p ≤ axes.countP q := by
      simp only [List.countP_eq_length_filter]
      apply (List.filter_sublist.nodup (choices_nodup b x)).length_le_of_subset
      intro i hi
      obtain ⟨hc, hp⟩ := List.mem_filter.mp hi
      obtain ⟨haxis, hfix⟩ := choices_mem hc
      obtain ⟨ha, hq⟩ := predecessor (hkeep i haxis) hfix (agreesBool_true.mp hp)
      exact List.mem_filter.mpr ⟨ha, agreesBool_true.mpr hq⟩
    change _ ≤ (axes.map _).sum at ih ⊢
    simp only [extend, List.flatMap_cons, List.countP_append, List.countP_map, List.countP_cons]
    change (choices b x).countP p + _ ≤
      (axes.map fun i => xs.countP (fun z => agreesBool keep z (step y i (-1))) +
        (if q i then 1 else 0)).sum
    rw [SliceFinite.sum_add, sum_indicator]
    unfold extend at ih
    omega

private theorem grow_count_le {keep : Fin d → Bool} {xs : List (V d)} {m C : Nat}
    (hkeep : ∀ i : Fin d, 6 ≤ i.val → keep i = true)
    (hbase : ∀ x ∈ xs, (changed keep b x).length = m)
    (hcount : ∀ y, xs.countP (fun x => agreesBool keep x y) ≤ C)
    (y : V d) :
    (grow b xs k).countP (fun x => agreesBool keep x y) ≤ C * fact (m+k) := by
  induction k generalizing y with
  | zero =>
    have hf (n : Nat) : 1 ≤ fact n := by
      induction n with
      | zero => decide
      | succ n ih =>
        change 0 < (n+1) * fact n
        exact Nat.mul_pos (Nat.succ_pos n) ih
    exact Nat.le_trans (hcount y) (by simpa [grow] using Nat.mul_le_mul_left C (hf m))
  | succ k ih =>
    let count := (grow b xs (k+1)).countP (fun x => agreesBool keep x y)
    change count ≤ _
    by_cases hpos : 0 < count
    · obtain ⟨x, hx, hxy⟩ := List.countP_pos_iff.mp hpos
      have hn : (changed keep b y).length = m + (k+1) :=
        (congrArg List.length (changed_of_agrees (b := b) (agreesBool_true.mp hxy))).symm.trans
          (grow_changes hkeep hbase hx)
      calc
        count ≤ _ := extend_count_le b y (grow b xs k) hkeep
        _ ≤ (changed keep b y).length * (C * fact (m+k)) :=
          sum_le_length_mul _ _ _ (fun i _ => ih (step y i (-1)))
        _ = C * fact (m+(k+1)) := by
          rw [hn]
          change (m+k+1) * (C * fact (m+k)) = C * ((m+k+1) * fact (m+k))
          ac_rfl
    · omega

private def seeds (b : V d) (is : List (Fin d)) : List (V d) :=
  is.flatMap fun i => [step b i 1, step b i (-1)]

private theorem seeds_changes {keep : Fin d → Bool} {is : List (Fin d)} {m : Nat}
    (hm : ∀ i ∈ is, (if keep i then 1 else 0) = m) :
    ∀ x ∈ seeds b is, (changed keep b x).length = m := by
  intro x hx
  obtain ⟨i, hi, hs⟩ := List.mem_flatMap.mp hx
  have hz : changed keep b b = [] := by simp [changed]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · rw [changed_step keep b b i 1 (by decide) rfl, hz, List.length_nil, Nat.zero_add, hm i hi]
  · rw [changed_step keep b b i (-1) (by decide) rfl, hz, List.length_nil, Nat.zero_add, hm i hi]

private theorem seeds_length (b : V d) (is : List (Fin d)) :
    (seeds b is).length = 2 * is.length := by
  induction is with
  | nil => simp [seeds]
  | cons i is ih =>
    simp only [seeds, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at *
    omega

theorem hist_length (b : V d) (hd : 1000000000 ≤ d) (hk : k ≤ 6) :
    (hist b k).length = (2*d) * (d-12)^k := by
  induction k with
  | zero =>
    change (seeds b (List.finRange d)).length = _
    simp [seeds_length]
  | succ k ih =>
    have hlen : ((hist b k).map fun x => (choices b x).length) =
        List.replicate (hist b k).length (d-12) := by
      rw [← List.map_const']
      apply List.map_congr_left
      intro x hx
      exact choices_length hd (by omega) hx
    change (extend b (hist b k)).length = _
    simp only [extend, List.length_flatMap, List.length_map, hlen, List.sum_replicate_nat,
      ih (by omega), Nat.pow_succ, Nat.mul_assoc]

private theorem seeds_count_le {keep : Fin d → Bool} {is : List (Fin d)}
    (hn : is.Nodup) (hk : ∀ i ∈ is, keep i = true) (b y : V d) :
    (seeds b is).countP (fun x => agreesBool keep x y) ≤ 1 := by
  induction is with
  | nil => simp [seeds]
  | cons i is ih =>
    obtain ⟨hnot, hn⟩ := List.nodup_cons.mp hn
    have hi := hk i (by simp)
    have ht := ih hn (fun j hj => hk j (List.mem_cons_of_mem i hj))
    have he (h : y i ≠ b i) : (seeds b is).countP (fun x => agreesBool keep x y) = 0 := by
      apply List.countP_eq_zero.mpr
      intro x hx ha
      obtain ⟨j, hj, hs⟩ := List.mem_flatMap.mp hx
      have hji : j ≠ i := fun e => hnot (e ▸ hj)
      have hxy := agreesBool_true.mp ha i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> exact h (by simpa [step, hji] using hxy.symm)
    have hp (h : agreesBool keep (step b i 1) y = true) : y i = b i + 1 := by
      simpa [step] using (agreesBool_true.mp h i hi).symm
    have hm (h : agreesBool keep (step b i (-1)) y = true) : y i = b i - 1 := by
      simpa [step, Int.sub_eq_add_neg] using (agreesBool_true.mp h i hi).symm
    simp only [seeds, List.flatMap_cons, List.cons_append, List.nil_append, List.countP_cons]
    change (seeds b is).countP _ + _ + _ ≤ _
    split <;> split <;> rename_i h₁ h₂
    · have := hp h₂
      have := hm h₁
      omega
    · have hh := hm h₁
      rw [he (by omega)]
      decide
    · have hh := hp h₂
      rw [he (by omega)]
      decide
    · omega

theorem hist_count (b x : V d) (_hk : k ≤ 6) :
    ((hist b k).filter (fun y => @decide (y = x) (Classical.typeDecidableEq _ y x))).length ≤
      fact (k+1) := by
  let keep : Fin d → Bool := fun _ => true
  have hcount := grow_count_le (b := b) (k := k) (keep := keep)
    (xs := seeds b (List.finRange d)) (m := 1) (C := 1)
    (fun _ _ => rfl)
    (seeds_changes (fun _ _ => rfl))
    (seeds_count_le (List.nodup_finRange _) (fun _ _ => rfl) b) x
  rw [← List.countP_eq_length_filter, hist_eq_grow]
  calc
    _ = (grow b (seeds b (List.finRange d)) k).countP (fun y => agreesBool keep y x) := by
      apply List.countP_congr
      intro y _
      simp only [decide_eq_true_eq, agreesBool_true, agrees, keep, forall_const]
      exact ⟨fun h i => congrFun h i, funext⟩
    _ ≤ _ := by simpa [Nat.add_comm 1 k] using hcount

theorem hist_projection_count (b y : V d) :
    ((hist b 6).filter (fun x => @decide (∀ i : Fin d, 6 ≤ i.val → x i = y i)
      (Classical.propDecidable _))).length ≤ 8640 := by
  let reserved (i : Fin d) : Bool := decide (i.val < 6)
  let keep (i : Fin d) : Bool := !reserved i
  let low := (List.finRange d).filter reserved
  let high := (List.finRange d).filter keep
  have hkeep (i : Fin d) (hi : 6 ≤ i.val) : keep i = true := by
    simp [keep, reserved, show ¬ i.val < 6 by omega]
  have hlo (i : Fin d) (hi : i ∈ low) : keep i = false := by
    simp [keep, (List.mem_filter.mp hi).2]
  have hhi (i : Fin d) (hi : i ∈ high) : keep i = true := (List.mem_filter.mp hi).2
  have low_changes := seeds_changes (b := b) (is := low) (keep := keep) (m := 0)
    (fun i hi => by simp [hlo i hi])
  have high_changes := seeds_changes (b := b) (is := high) (keep := keep) (m := 1)
    (fun i hi => by simp [hhi i hi])
  have low_count (z : V d) : (seeds b low).countP (fun x => agreesBool keep x z) ≤ 12 := by
    have hc := List.countP_le_length (p := fun x => agreesBool keep x z) (l := seeds b low)
    rw [seeds_length] at hc
    have hn := count_reserved (List.finRange d) (List.nodup_finRange d)
    rw [List.countP_eq_length_filter] at hn
    change low.length ≤ 6 at hn
    omega
  have high_count := seeds_count_le (List.filter_sublist.nodup (List.nodup_finRange d)) hhi b
  have hlow := grow_count_le (k := 6) hkeep low_changes low_count y
  have hhigh := grow_count_le (k := 6) hkeep high_changes high_count y
  have hp : seeds b (List.finRange d) ~ seeds b low ++ seeds b high := by
    have e := (List.filter_append_perm reserved (List.finRange d)).symm.flatMap_right
      (fun i => [step b i 1, step b i (-1)])
    simpa only [seeds, List.flatMap_append] using e
  have heq : (hist b 6).countP (fun x => agreesBool keep x y) =
      (grow b (seeds b low) 6).countP (fun x => agreesBool keep x y) +
      (grow b (seeds b high) 6).countP (fun x => agreesBool keep x y) := by
    rw [hist_eq_grow]
    change (grow b (seeds b (List.finRange d)) 6).countP _ = _
    rw [(grow_perm (b := b) hp 6).countP_eq, grow_append, List.countP_append]
  rw [← List.countP_eq_length_filter]
  have hform : (hist b 6).countP (fun x => @decide (∀ i : Fin d, 6 ≤ i.val → x i = y i)
      (Classical.propDecidable _)) = (hist b 6).countP (fun x => agreesBool keep x y) := by
    apply List.countP_congr
    intro x _
    simp only [decide_eq_true_eq, agreesBool_true, agrees]
    have hk (i : Fin d) : keep i = true ↔ 6 ≤ i.val := by
      simp [keep, reserved]
    simp only [hk]
  rw [hform, heq]
  -- The two seed classes give different numbers of changed visible coordinates.
  have hzero {is : List (Fin d)} {m : Nat}
      (hc : ∀ x ∈ seeds b is, (changed keep b x).length = m)
      (hm : (changed keep b y).length ≠ m+6) :
      (grow b (seeds b is) 6).countP (fun x => agreesBool keep x y) = 0 := by
    apply List.countP_eq_zero.mpr
    intro x hx ha
    exact hm ((congrArg List.length (changed_of_agrees (b := b) (agreesBool_true.mp ha))).symm.trans
      (grow_changes hkeep hc hx))
  have hlow' : (grow b (seeds b low) 6).countP (fun x => agreesBool keep x y) ≤ 8640 := hlow
  have hhigh' : (grow b (seeds b high) 6).countP (fun x => agreesBool keep x y) ≤ 5040 := hhigh
  by_cases h : (changed keep b y).length = 6
  · rw [hzero high_changes (by omega), Nat.add_zero]
    exact hlow'
  · rw [hzero low_changes h, Nat.zero_add]
    exact Nat.le_trans hhigh' (by decide)

end Potts.FlowTest
