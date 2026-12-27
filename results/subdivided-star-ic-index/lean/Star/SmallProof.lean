import Star.SmallScan

namespace Spider

def Event (t : Nat) (p : Arm) : Prop := p.2 = t ∨ armEnd p = t

theorem stage_stable {t p} (h : ¬ Event t p) : stage (t+1) p = stage t p := by
  unfold Event at h
  have e₁ : (armEnd p < t+1) ↔ armEnd p < t := by omega
  have e₂ : (p.2 < t+1) ↔ p.2 < t := by omega
  simp only [stage,e₁,e₂]

theorem active_cons (t p) (A : List Arm) :
    active t (p::A) = match stage t p with | none => active t A | some q => q::active t A := by
  unfold active
  rw [List.filterMap_cons]
  cases stage t p <;> rfl

theorem active_stable {t A} (h : ∀ p ∈ A, ¬ Event t p) : active (t+1) A = active t A := by
  induction A with
  | nil => rfl
  | cons p A ih =>
    have ep := stage_stable (h p (by simp))
    rw [active_cons,active_cons,ep,ih (fun p hp => h p (List.mem_cons_of_mem _ hp))]

theorem active_append (t : Nat) (A B : List Arm) :
    active t (A++B) = active t A ++ active t B := by
  simp [active]

theorem active_length (t : Nat) (A : List Arm) : (active t A).length ≤ A.length :=
  List.length_filterMap_le _ _

theorem active_length_missing {t A p} (hp : p ∈ A) (h : stage t p = none) :
    (active t A).length < A.length := by
  have pm := (List.perm_cons_erase hp).filterMap (stage t)
  have len := pm.length_eq
  change (active t A).length = (active t (p::A.erase p)).length at len
  rw [active_cons,h] at len
  change (active t A).length = (active t (A.erase p)).length at len
  have l := active_length t (A.erase p)
  have e := (List.perm_cons_erase hp).length_eq
  simp only [List.length_cons] at e
  omega

theorem active_eq {t A} (h : ∀ p ∈ A, armEnd p < t) : active t A = A := by
  induction A with
  | nil => rfl
  | cons p A ih => simp [active_cons,stage,h p (by simp),ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]

theorem completed_eq {t A} (h : (completed t A).length = A.length) : completed t A = A := by
  unfold completed
  exact List.filter_sublist.eq_of_length h

theorem completed_all {t A} (h : (completed t A).length = A.length) : ∀ p ∈ A, armEnd p < t := by
  intro p hp
  have h' : p ∈ completed t A := by rw [completed_eq h]; exact hp
  exact of_decide_eq_true (List.mem_filter.mp h').2

theorem disjoint_perm {A B} (pm : A.Perm B) (h : DisjointDifferences A) :
    DisjointDifferences B := fun p q R t => h p q R (pm.trans t)

theorem split_perm (p : Arm) (F R : List Arm) :
    (F++p::R).Perm (p::(F++R)) := by
  simpa only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using
    (List.perm_append_comm (l₁ := F) (l₂ := [p])).append_right R

theorem split_diff {F R p} (h : DisjointDifferences (F++p::R)) {t} (ht : t ∈ diffs p) :
    ∀ q ∈ F++R, t ∉ diffs q := by
  intro q hq
  exact h p q _ ((split_perm p F R).trans ((List.perm_cons_erase hq).cons p)) t ht

theorem event_diff {t p} (h : Event t p) : t ∈ diffs p := by
  rcases h with h | h
  · exact (by simp [diffs,h])
  · exact (by simp [diffs,armEnd] at h ⊢; omega)

theorem occupied_of_active {t A x} (hx : (occupied (active t A)).testBit x = true) :
    ∃ p ∈ A, x ∈ diffs p ∧
      (armEnd p < t ∨ p.2 < t ∧ x = p.2) := by
  induction A with
  | nil => simp [active,occupied] at hx
  | cons p A ih =>
    rw [active_cons] at hx
    obtain ⟨a,b⟩ := p
    by_cases he : armEnd (a,b) < t
    · simp only [stage,he,↓reduceIte,occupied,Nat.testBit_or,Bool.or_eq_true] at hx
      rcases hx with h | h
      · refine ⟨(a,b),by simp,?_,Or.inl he⟩
        by_cases ha : a = 0
        · simp [ha,Nat.testBit_two_pow] at h
          simp [diffs,h]
        · simp only [ha,ite_false,armBits_spec] at h
          exact h
      · obtain ⟨p,hp,hd,h⟩ := ih h
        exact ⟨p,List.mem_cons_of_mem _ hp,hd,h⟩
    · by_cases hb : b < t
      · simp only [stage,he,hb,↓reduceIte,occupied,Nat.testBit_or,Bool.or_eq_true,
          Nat.testBit_two_pow,decide_eq_true_eq] at hx
        rcases hx with h | h
        · exact ⟨(a,b),by simp,by simp [diffs,h],Or.inr ⟨hb,h.symm⟩⟩
        · obtain ⟨p,hp,hd,h⟩ := ih h
          exact ⟨p,List.mem_cons_of_mem _ hp,hd,h⟩
      · have h' : (occupied (active t A)).testBit x = true := by simpa [stage,he,hb] using hx
        obtain ⟨p,hp,hd,h⟩ := ih h'
        exact ⟨p,List.mem_cons_of_mem _ hp,hd,h⟩

theorem close_choice {t used F R b} (h : t-b = b ∨ (used.testBit (t-b)) = false) :
    F++(t-b,b)::R ∈ closes t used (F++(0,b)::R) := by
  induction F with
  | nil =>
    have hh : (t-b == b || !used.testBit (t-b)) = true := by
      simp
      exact h
    simp [closes,hh]
  | cons p F ih =>
    obtain ⟨a,e⟩ := p
    have hh : (a,e)::(F++(t-b,b)::R) ∈
        (closes t used (F++(0,b)::R)).map ((a,e)::·) := List.mem_map_of_mem ih
    simp only [List.cons_append,closes]
    split
    · exact List.mem_cons_of_mem _ hh
    · exact hh

theorem active_cons_event {t : Nat} {A : List Arm} (pos : ∀ p ∈ A, 0 < p.1 ∧ 0 < p.2)
    (dd : DisjointDifferences A) (sorted : A.Pairwise (fun p q => q.2 ≤ p.2)) :
    (∃ p ∈ A, Event t p) →
    (occupied (active t A)).testBit t = false ∧
    ((active t A).length < A.length ∧ active (t+1) A = (0,t)::active t A ∨
      active (t+1) A ∈ closes t (occupied (active t A)) (active t A)) := by
  rintro ⟨p,hp,hEvent⟩
  obtain ⟨F,R,rfl⟩ := List.append_of_mem hp
  have htd := event_diff hEvent
  have forbidden := split_diff dd htd
  have stable (B : List Arm) (sub : ∀ q ∈ B, q ∈ F++R) :
      active (t+1) B = active t B :=
    active_stable (fun q hq h => forbidden q (sub q hq) (event_diff h))
  have stableF := stable F (fun _ => List.mem_append_left _)
  have stableR := stable R (fun _ => List.mem_append_right _)
  have pp := pos p hp
  have tUnused : (occupied (active t (F++p::R))).testBit t = false := by
    cases e : (occupied (active t (F++p::R))).testBit t
    · rfl
    · obtain ⟨q,hq,hd,hs⟩ := occupied_of_active e
      rcases List.mem_append.mp hq with hq | hq
      · exact False.elim (forbidden q (List.mem_append_left _ hq) hd)
      · rcases List.mem_cons.mp hq with rfl | hq
        · unfold Event at hEvent
          unfold armEnd at hEvent hs
          omega
        · exact False.elim (forbidden q (List.mem_append_right _ hq) hd)
  refine ⟨tUnused,?_⟩
  rcases hEvent with hb | he
  · have s₀ : stage t p = none := by
      have e : ¬ armEnd p < t := by unfold armEnd; omega
      simp [stage,e,hb]
    have s₁ : stage (t+1) p = some (0,t) := by
      have e : ¬ armEnd p < t+1 := by unfold armEnd; omega
      simp [stage,e,hb]
    have hF (q : Arm) (hq : q ∈ F) : stage t q = none := by
      have rel := (List.pairwise_append.mp sorted).2.2 q hq p (by simp)
      have ne : q.2 ≠ t := fun eq => forbidden q (List.mem_append_left _ hq)
        (by simp [diffs,eq])
      have e : ¬ armEnd q < t := by unfold armEnd; omega
      have b : ¬ q.2 < t := by omega
      simp [stage,e,b]
    have empty : active t F = [] := List.filterMap_eq_nil_iff.mpr hF
    refine Or.inl ⟨active_length_missing hp s₀,?_⟩
    rw [active_append,active_append,active_cons,active_cons,stableF,stableR,s₁,s₀,empty]
    rfl
  · have e : p.1 = t-p.2 := by unfold armEnd at he; omega
    have s₀ : stage t p = some (0,p.2) := by
      have l : p.2 < t := by unfold armEnd at he; omega
      simp [stage,he,l]
    have s₁ : stage (t+1) p = some p := by
      have l : armEnd p < t+1 := by omega
      simp [stage,l]
    have use : t-p.2 = p.2 ∨ (occupied (active t (F++p::R))).testBit (t-p.2) = false := by
      by_cases eq : t-p.2 = p.2
      · exact Or.inl eq
      · right
        cases z : (occupied (active t (F++p::R))).testBit (t-p.2)
        · rfl
        · obtain ⟨q,hq,hd,hs⟩ := occupied_of_active z
          have forbid := split_diff dd (t := t-p.2) (by simp [diffs,← e])
          rcases List.mem_append.mp hq with hq | hq
          · exact False.elim (forbid q (List.mem_append_left _ hq) hd)
          · rcases List.mem_cons.mp hq with rfl | hq
            · omega
            · exact False.elim (forbid q (List.mem_append_right _ hq) hd)
    right
    have parts : active t (F++p::R) = active t F ++ (0,p.2)::active t R := by
      rw [active_append,active_cons,s₀]
    have next : active (t+1) (F++p::R) = active t F ++ p::active t R := by
      rw [active_append,active_cons,s₁,stableF,stableR]
    rw [next]
    have ep : p = (t-p.2,p.2) := Prod.ext e rfl
    have h := close_choice (F := active t F) (R := active t R) use
    rw [← ep] at h
    simpa only [parts] using h

theorem known_of_no_event {t A x} (h : ∀ p ∈ A, ¬ Event t p)
    (bound : x ≤ t) (hx : deficits 1 A x) :
    (partialBits (active t A)).testBit x = true := by
  induction A generalizing x with
  | nil => exact (sumBits_spec (A := [])).mpr hx
  | cons p A ih =>
    obtain ⟨a,b⟩ := p
    have hh := h (a,b) (by simp)
    have nn : b ≠ t ∧ a+b ≠ t := by simpa [Event,armEnd,not_or] using hh
    obtain ⟨u,hu,eq⟩ := hx
    have e : x = u ∨ x = u+b ∨ x = u+(a+b) := by
      change x = u ∨ x = u+b ∨ x = u+b+a at eq
      omega
    have bit := ih (x := u) (fun p hp => h p (List.mem_cons_of_mem _ hp)) (by omega) hu
    rw [active_cons]
    by_cases he : armEnd (a,b) < t
    · simp only [stage,he,↓reduceIte,partialBits,addChoices_bit]
      rcases e with rfl | e | e
      · exact Or.inl bit
      · exact Or.inr (Or.inl ⟨u,bit,e⟩)
      · exact Or.inr (Or.inr ⟨u,bit,e⟩)
    · have hs : ¬ a+b < t := he
      by_cases hb : b < t
      · simp only [stage,he,hb,↓reduceIte,partialBits,addChoices_bit]
        rcases e with rfl | e | e
        · exact Or.inl bit
        · exact Or.inr (Or.inl ⟨u,bit,e⟩)
        · omega
      · have eq : x = u := by omega
        simpa only [stage,he,hb,↓reduceIte,eq] using bit

theorem outside_rescue {t c A} (cov : covers 1 c A)
    (nonterminal : (completed t A).length < A.length)
    (ho : outside A (c+weight A-t)) (ht : t ≤ weight A) :
    (completed t A).length+1 = A.length ∧ weight (completed t A) < t := by
  obtain ⟨p,hp,hd⟩ := outside_iff.mp ho
  have perm := List.perm_cons_erase hp
  let R := A.erase p
  have len : A.length = R.length+1 := perm.length_eq
  have W := weight_perm perm
  have e : weight A = armEnd p + weight R := by
    rw [W]
    cases p
    rfl
  have h₁ : c+weight R ≤ t := by
    unfold diffs at hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    unfold armEnd at e
    omega
  have all (q : Arm) (hq : q ∈ R) : armEnd q < t := by
    have hq' := weight_ge hq
    have hc := cov.1
    unfold armEnd
    omega
  have eR : completed t R = R :=
    List.filter_eq_self.mpr (fun q hq => decide_eq_true (all q hq))
  have he := perm.filter (fun p => decide (armEnd p < t))
  change (completed t A).Perm (completed t (p::R)) at he
  have hh : completed t (p::R) = if armEnd p < t then p::R else R := by
    unfold completed
    rw [List.filter_cons]
    change (if decide (armEnd p < t) then p::completed t R else completed t R) = _
    simp [eR]
  rw [hh] at he
  split at he
  · have hh := he.length_eq
    simp only [List.length_cons] at hh
    omega
  · have hh := he.length_eq
    have hw := weight_perm he
    exact ⟨by omega,by have := cov.1; omega⟩

theorem skip_ok {t A c} (bad : Bad 1 c A)
    (nonterminal : (completed t A).length < A.length)
    (noEvent : ∀ p ∈ A, ¬ Event t p) :
    (partialBits (active t A)).testBit t = true ∨
      (completed t A).length+1 = A.length ∧ weight (completed t A) < t := by
  have h := unfinished_weight (t := t) (A := A)
  have hb := Nat.le_mul_of_pos_left t (by omega : 0 < A.length-(completed t A).length)
  have le : t ≤ weight A := by omega
  have hc := bad.1.1
  have cov := bad.1.2.2 (c+weight A-t) (by omega) (by omega)
  rcases cov with h | h | h
  · omega
  · exact Or.inr (outside_rescue bad.1 nonterminal h le)
  · have h' := centered_deficit (k := 1) (A := A) (c := c) (d := t) (by decide)
      (by unfold total; omega) (by simpa [total] using h)
    exact Or.inl (known_of_no_event noEvent (Nat.le_refl t) h')

theorem masks_covered {A c} (h : covers 1 c A) :
    let x := weight A + c
    let mask := outsideBits A ||| (sumBits A <<< c)
    mask % 2^(x+1) = 2^(x+1)-2 := by
  dsimp only
  apply Nat.eq_of_testBit_eq
  intro i
  let x := weight A + c
  have pos : 0 < x := by have := h.1; omega
  have hm : (2^(x+1)-2 : Nat) = (2^x-1) <<< 1 := by
    rw [Nat.shiftLeft_eq, Nat.pow_succ]
    have := Nat.two_pow_pos x
    omega
  change ( _ % 2^(x+1)).testBit i = (2^(x+1)-2).testBit i
  rw [Nat.testBit_mod_two_pow,hm,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
  by_cases h₀ : i = 0
  · subst i
    have ho : ¬ outside A 0 := by
      intro ho
      obtain ⟨p,hp,hd⟩ := outside_iff.mp ho
      have hp := h.2.1 p hp
      simp only [diffs,List.mem_cons,List.not_mem_nil,or_false] at hd
      omega
    have hc := h.1
    have hm : (outsideBits A ||| (sumBits A <<< c)).testBit 0 = false := by
      cases eq : (outsideBits A ||| (sumBits A <<< c)).testBit 0
      · rfl
      · rcases coversBits_spec.mp eq with e | ⟨t,ht,e⟩
        · exact False.elim (ho e)
        · omega
    simp [hm]
  · by_cases hb : i ≤ x
    · have hh := coverBit h (by omega : 0 < i) (by unfold x at hb; omega)
      have h₁ : i < x+1 := by omega
      have h₂ : 1 ≤ i := by omega
      have h₃ : i-1 < x := by omega
      simp [hh,h₁,h₂,h₃]
    · have h₁ : ¬ i < x+1 := by omega
      have h₃ : ¬ i-1 < x := by omega
      simp [h₁,h₃]

theorem leaf_false {base n : Nat} {A c}
    (h : Bad 1 c A) (hn : A.length = n) (hb : base = 3^n) :
    smallLeaf base n A (weight A) = false := by
  have low := (small_limit h).1
  have high := (small_limit h).2
  have hc := h.1.1
  have hC := center_limit h.1
  rw [hn,← hb] at low high
  rw [hn] at hC
  apply Bool.eq_false_iff.mpr
  intro eq
  have is : c ∈ List.range' (max 1 (base+4-weight A))
      (min (3*n+1) (base+3*n-weight A)+1 - max 1 (base+4-weight A)) := by
    apply List.mem_range'_1.mpr
    omega
  have pass := List.all_eq_true.mp eq c is
  dsimp only at pass
  rw [show weight A+c = weight A+c from rfl, masks_covered h.1] at pass
  exact (bne_iff_ne.mp pass) rfl

theorem openFloor_le (t : Nat) (P : List Arm) : openFloor t P ≤ t := by
  induction P with
  | nil => exact Nat.min_le_right _ _
  | cons p P ih =>
    obtain ⟨a,b⟩ := p
    simp only [openFloor]
    split
    · exact Nat.le_trans (Nat.min_le_right _ _) ih
    · exact ih

theorem openFloor_of_mem {t P b} (h : (0,b) ∈ P) : openFloor t P ≤ t-b := by
  induction P with
  | nil => simp at h
  | cons p P ih =>
    obtain ⟨a,q⟩ := p
    rcases List.mem_cons.mp h with eq | h
    · cases eq
      exact Nat.min_le_left _ _
    · simp only [openFloor]
      split
      · exact Nat.le_trans (Nat.min_le_right _ _) (ih h)
      · exact ih h

theorem occupied_contains {P p x} (hp : p ∈ P) (hx : x ∈ diffs p)
    (ho : p.1 = 0 → x = p.2) : (occupied P).testBit x = true := by
  induction P with
  | nil => simp at hp
  | cons q P ih =>
    obtain ⟨a,b⟩ := q
    rw [occupied,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp hp with rfl | hp
    · left
      by_cases ha : a = 0
      · simpa [ha,Nat.testBit_two_pow] using (ho ha).symm
      · simp only [ha,ite_false]
        exact armBits_spec.mpr hx
    · exact Or.inr (ih hp)

theorem offsets_completed_below {r t : Nat} {A : List Arm}
    (large : ∀ p ∈ A, ¬ armEnd p < t → r ≤ p.1)
    {i : Nat} (hi : i < r) (e : offsets 1 A i) : offsets 1 (completed t A) i := by
  induction A generalizing i with
  | nil => exact e
  | cons p A ih =>
    obtain ⟨a,b⟩ := p
    obtain ⟨u,hu,eu⟩ := e
    have le : u ≤ i := by rcases eu with e | e | e <;> omega
    have h := ih (fun p hp => large p (List.mem_cons_of_mem _ hp)) (by omega : u < r) hu
    by_cases endSeen : armEnd (a,b) < t
    · have eq : completed t ((a,b)::A) = (a,b)::completed t A := by
        simp [completed,endSeen]
      rw [eq]
      exact ⟨u,h,eu⟩
    · have lower := large (a,b) (by simp) endSeen
      have eq : completed t ((a,b)::A) = completed t A := by simp [completed,endSeen]
      have ei : i = u := by rcases eu with e | e | e <;> omega
      simpa only [eq,ei] using h

theorem mask_prefix {r m : Nat} (hr : 1 ≤ r)
    (zero : m.testBit 0 = false)
    (present : ∀ i, 0 < i → i < r → m.testBit i = true) :
    m % (1 <<< r) = (1 <<< r)-2 := by
  simp only [Nat.shiftLeft_eq,Nat.one_mul]
  have eq : (2^r-2 : Nat) = (2^(r-1)-1) <<< 1 := by
    have h := Nat.pow_succ 2 (r-1)
    rw [show (r-1).succ = r by omega] at h
    rw [Nat.shiftLeft_eq,h]
    have := Nat.two_pow_pos (r-1)
    omega
  rw [eq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
  by_cases iz : i = 0
  · subst i
    simp [zero]
  · by_cases il : i < r
    · simp [il, show 1 ≤ i by omega, show i-1 < r-1 by omega,
        present i (by omega) il]
    · simp [il, show ¬ i-1 < r-1 by omega]

theorem bottomPossible_true {base n t c A} (bad : Bad 1 c A)
    (hn : A.length = n) (hb : base = 3^n) (nonterminal : (completed t A).length < n) :
    bottomPossible (base+3*n) n t (weight (completed t A)) (n-(completed t A).length)
      (active t A) (completed t A) = true := by
  unfold bottomPossible
  split
  · rfl
  · rename_i all
    let r := openFloor t (active t A)
    change (if r ≤ 1 then true else _) = true
    split
    · rfl
    · rename_i largeR
      have ht : r ≤ t := openFloor_le t (active t A)
      have allStarted (p : Arm) (hp : p ∈ A) : p.2 < t := by
        by_cases yes : p.2 < t
        · exact yes
        have no := yes
        have empty : stage t p = none := by
          have h : ¬ armEnd p < t := by unfold armEnd; omega
          simp [stage,no,h]
        have := active_length_missing hp empty
        omega
      have part (p : Arm) (hp : p ∈ A) (endSeen : ¬ armEnd p < t) :
          (0,p.2) ∈ active t A := by
        exact List.mem_filterMap.mpr ⟨p,hp,by simp [stage,endSeen,allStarted p hp]⟩
      have floor (p : Arm) (hp : p ∈ A) (endSeen : ¬ armEnd p < t) : r ≤ p.1 := by
        have h := openFloor_of_mem (t := t) (part p hp endSeen)
        change r ≤ t-p.2 at h
        unfold armEnd at endSeen
        omega
      have hw := unfinished_weight (A := A) (t := t)
      rw [hn] at hw
      have ct := Nat.le_mul_of_pos_left t
        (by omega : 0 < n-(completed t A).length)
      have hc := bad.1.1
      have high := (small_limit bad).2
      rw [hn,← hb] at high
      have hC := center_limit bad.1
      rw [hn] at hC
      apply List.any_eq_true.mpr
      refine ⟨c,List.mem_range'_1.mpr (by omega),?_⟩
      apply beq_iff_eq.mpr
      apply mask_prefix (by omega)
      · rw [Nat.testBit_or,Nat.testBit_shiftLeft]
        have z : (occupied (active t A)).testBit 0 = false := by
          cases eq : (occupied (active t A)).testBit 0
          · rfl
          · obtain ⟨p,hp,hd,_⟩ := occupied_of_active eq
            have pp := bad.1.2.1 p hp
            simp only [diffs,List.mem_cons,List.not_mem_nil,or_false] at hd
            omega
        simp [Nat.ne_of_gt hc,z]
      · intro i hi hri
        have below : i ≤ c+weight A := by omega
        have cov := bad.1.2.2 i hi (by simpa [total] using below)
        rw [Nat.testBit_or,Bool.or_eq_true]
        rcases cov with h | h | ⟨u,hu,eq⟩
        · omega
        · left
          obtain ⟨p,hp,hd⟩ := outside_iff.mp h
          by_cases endSeen : armEnd p < t
          · have pp := (bad.1.2.1 p hp).1
            exact occupied_contains (List.mem_filterMap.mpr
              ⟨p,hp,by simp [stage,endSeen]⟩) hd (fun e => by omega)
          · have h := floor p hp endSeen
            have e : i = p.2 := by
              simp only [diffs,List.mem_cons,List.not_mem_nil,or_false] at hd
              omega
            exact occupied_contains (part p hp endSeen) (by simp [diffs,e]) (fun _ => e)
        · right
          have e : i = c+u := by omega
          have hu' := offsets_completed_below floor (show u < r by omega) hu
          rw [Nat.testBit_shiftLeft]
          rw [Bool.and_eq_true]
          exact ⟨decide_eq_true (by omega),by rw [show i-c = u by omega]; exact sumBits_spec.mpr hu'⟩

theorem smallChildren_complete {base n t c A} (bad : Bad 1 c A)
    (hn : A.length = n) (hn4 : 4 ≤ n) (hb : base = 3^n) (cap : base+3*n ≤ 260)
    (sorted : A.Pairwise (fun p q => q.2 ≤ p.2))
    (ht : (completed t A).length < n) :
    active (t+1) A ∈ smallChildren base n t (active t A) := by
  have hf := finished_active (t := t) (fun p hp => (bad.1.2.1 p hp).1)
  have high := (small_limit bad).2
  rw [hn,← hb] at high
  have hc := bad.1.1
  have hw := unfinished_weight (t := t) (A := A)
  rw [hn] at hw
  have hfuel : weight (completed t A)+(n-(completed t A).length)*t < base+3*n := by
    omega
  have hloss := small_loss (t := t) bad (by omega)
  rw [hn] at hloss
  have bottom := bottomPossible_true (t := t) bad hn hb ht
  have go : (decide ((completed t A).length = n) ||
        decide (weight (completed t A)+(n-(completed t A).length)*t ≥ base+3*n) ||
        decide (partialCount (active t A)*3^(n-(active t A).length)+4 >
          bitWeight 65 (partialBits (active t A))*3^(n-(active t A).length)+3*n) ||
        !(bottomPossible (base+3*n) n t (weight (completed t A))
          (n-(completed t A).length) (active t A) (completed t A))) =
        false := by
    simp [bottom, show (completed t A).length ≠ n by omega, show ¬ base+3*n ≤
      weight (completed t A)+(n-(completed t A).length)*t by omega,
      show ¬ bitWeight 65 (partialBits (active t A))*3^(n-(active t A).length)+3*n <
        partialCount (active t A)*3^(n-(active t A).length)+4 by omega]
  unfold smallChildren
  dsimp only
  rw [hf]
  simp only [go, Bool.false_eq_true, ↓reduceIte]
  by_cases event : ∃ p ∈ A, Event t p
  · obtain ⟨clear,step⟩ := active_cons_event
      (fun p hp => bad.1.2.1 p hp) (disjoint_of_bad (by omega) bad) sorted event
    rw [clear]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have m : active (t+1) A ∈
        (if (active t A).length < n then [(0,t)::active t A] else []) ++
          closes t (occupied (active t A)) (active t A) := by
      rcases step with ⟨less,eq⟩ | yes
      · rw [hn] at less
        exact List.mem_append_left _ (by simp [less,eq])
      · exact List.mem_append_right _ yes
    split
    · exact List.mem_cons_of_mem _ m
    · exact m
  · have noEvent : ∀ p ∈ A, ¬ Event t p := fun p hp e => event ⟨p,hp,e⟩
    have ok := skip_ok bad (by omega) noEvent
    rw [hn] at ok
    have skip : ((partialBits (active t A)).testBit t ||
        (decide ((completed t A).length+1 = n) && decide (weight (completed t A) < t))) =
        true := by
      rcases ok with e | ⟨e,f⟩
      · simp [e]
      · simp [e,f]
    simp [skip,active_stable noEvent]

theorem smallLast_false {base n t c A b} (bad : Bad 1 c A)
    (hn : A.length = n) (hb : base = 3^n)
    (hout : lastOuter n (active t A) = some b) :
    smallLast base n t b (completed t A) = false := by
  unfold lastOuter at hout
  split at hout
  · rename_i gate
    simp only [Bool.and_eq_true, decide_eq_true_eq] at gate
    obtain ⟨q,find,rfl⟩ := Option.map_eq_some_iff.mp hout
    have qZero : (q.1 == 0) = true := List.find?_some (p := fun p : Arm => p.1 == 0) find
    have qa : q.1 = 0 := beq_iff_eq.mp qZero
    obtain ⟨p,hp,stageEq⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some find)
    have pa := (bad.1.2.1 p hp).1
    have unseen : ¬ armEnd p < t := by
      intro h
      have e : p = q := by simpa only [stage,h,↓reduceIte,Option.some.injEq] using stageEq
      exact (Nat.ne_of_gt pa) (e.symm ▸ qa)
    have inner : q = (0,p.2) := by
      unfold stage at stageEq
      simp only [unseen,↓reduceIte] at stageEq
      split at stageEq
      · exact (Option.some.inj stageEq).symm
      · contradiction
    subst q
    have hf := finished_active (t := t) (fun p hp => (bad.1.2.1 p hp).1)
    have lenD : (completed t A).length+1 = n := by
      rw [← hf]
      exact gate.2
    let R := A.erase p
    have pm : A.Perm (p::R) := List.perm_cons_erase hp
    have fp := pm.filter (fun q => decide (armEnd q < t))
    change (completed t A).Perm (completed t (p::R)) at fp
    have e : completed t (p::R) = completed t R := by simp [completed,unseen]
    rw [e] at fp
    have lenR : (completed t R).length = R.length := by
      have l := pm.length_eq
      have l' := fp.length_eq
      simp only [List.length_cons] at l
      omega
    have full := (List.filter_sublist (p := fun q => decide (armEnd q < t))).eq_of_length lenR
    change (completed t A).Perm ((R.filter fun q => decide (armEnd q < t))) at fp
    rw [full] at fp
    have perm := pm.trans (fp.symm.cons p)
    have ww := weight_perm perm
    have totalWeight : weight A = armEnd p + weight (completed t A) := by
      simpa only [weight,armEnd] using ww
    have hc := bad.1.1
    have hC := center_limit bad.1
    have ⟨low,high⟩ := small_limit bad
    rw [hn,← hb] at low high
    rw [hn] at hC
    apply Bool.eq_false_iff.mpr
    intro eq
    let w := weight (completed t A)
    let lo := max (max t (p.2+1)) (base+4-w-(3*n+1))
    let hi := base+3*n-w-1
    have mem : armEnd p ∈ List.range' lo (hi+1-lo) := by
      apply List.mem_range'_1.mpr
      unfold lo hi w armEnd at *
      omega
    have pass := List.all_eq_true.mp eq (armEnd p) mem
    change smallLeaf base n ((armEnd p-p.2,p.2)::completed t A) (w+armEnd p) = true at pass
    rw [show armEnd p-p.2 = p.1 by unfold armEnd; omega] at pass
    have bad' := (bad_perm perm).mp bad
    have len := perm.length_eq.symm.trans hn
    have hLeaf := leaf_false bad' len hb
    have convert : weight (p::completed t A) = w+armEnd p := by
      simp [w,weight,armEnd,Nat.add_comm]
    rw [convert] at hLeaf
    have eP : (p.1,p.2) = p := by cases p; rfl
    rw [eP,hLeaf] at pass
    contradiction
  · contradiction

theorem smallScan_false {base n c A} (bad : Bad 1 c A) (hn : A.length = n)
    (hn4 : 4 ≤ n) (hb : base = 3^n) (cap : base+3*n ≤ 260)
    (sorted : A.Pairwise (fun p q => q.2 ≤ p.2))
    (fuel t : Nat) (reach : base+3*n ≤ fuel+t) :
    smallScan base n fuel t (active t A) = false := by
  have pos (p : Arm) (hp : p ∈ A) := (bad.1.2.1 p hp).1
  have done (t : Nat) (h : (completed t A).length = n) :
      smallLeaf base n (active t A) (weight (active t A)) = false := by
    rw [active_eq (completed_all (h.trans hn.symm))]
    exact leaf_false bad hn hb
  induction fuel generalizing t with
  | zero =>
    have high := (small_limit bad).2
    rw [hn,← hb] at high
    have hc := bad.1.1
    have h : completed t A = A := List.filter_eq_self.mpr fun p hp =>
      decide_eq_true (by have := weight_ge hp; unfold armEnd; omega)
    simpa only [smallScan,finished_active pos,h,hn,↓reduceIte] using done t (by rw [h,hn])
  | succ fuel ih =>
    have hf := finished_active (t := t) pos
    rw [smallScan,hf]
    by_cases same : (completed t A).length = n
    · simpa only [same,↓reduceIte] using done t same
    · have le : (completed t A).length ≤ A.length := List.filter_sublist.length_le
      simp only [same,↓reduceIte]
      cases he : lastOuter n (active t A) with
      | none =>
        have m := smallChildren_complete bad hn hn4 hb cap sorted (t := t) (by omega)
        exact Bool.eq_false_iff.mpr (fun e => by
          have r := List.all_eq_true.mp e _ m
          rw [ih (t+1) (by omega)] at r
          contradiction)
      | some b =>
        exact smallLast_false bad hn hb he

end Spider
