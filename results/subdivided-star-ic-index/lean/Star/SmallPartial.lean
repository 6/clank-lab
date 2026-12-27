import Star.Bits

namespace Spider

def armEnd (p : Arm) := p.1+p.2

/-- An arm appears after its outer label is seen. Its inner label is still zero
    until the sum of both labels is seen. -/
def stage (t : Nat) (p : Arm) : Option Arm :=
  if armEnd p < t then some p
  else if p.2 < t then some (0,p.2) else none

def active (t : Nat) (A : List Arm) := A.filterMap (stage t)
def finished (P : List Arm) := P.filter fun p => 0 < p.1
def completed (t : Nat) (A : List Arm) := A.filter fun p => armEnd p < t

theorem finished_active {t : Nat} {A : List Arm} (pos : ∀ p ∈ A, 0 < p.1) :
    finished (active t A) = completed t A := by
  induction A with
  | nil => rfl
  | cons p A ih =>
    have hp := pos p (by simp)
    have h := ih (fun q hq => pos q (List.mem_cons_of_mem _ hq))
    by_cases he : armEnd p < t
    · simpa [active, stage, he, finished, hp, completed] using h
    · by_cases hb : p.2 < t
      · simpa [active,stage,he,hb,finished,completed] using h
      · simpa [active,stage,he,hb,finished,completed] using h

theorem unfinished_weight {t A} :
    weight (completed t A) + (A.length-(completed t A).length)*t ≤ weight A := by
  induction A with
  | nil => simp [completed,weight]
  | cons p A ih =>
    have hlen : (completed t A).length ≤ A.length := List.length_filter_le _ _
    obtain ⟨a,b⟩ := p
    by_cases h : armEnd (a,b) < t
    · simp [completed, h, weight, Nat.add_sub_add_right] at ⊢
      simpa [completed, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        Nat.add_le_add_right ih (a+b)
    · simp only [completed, List.filter_cons, decide_eq_false_iff_not.mpr h, Bool.false_eq_true,
        ↓reduceIte, List.length_cons, weight]
      have en : A.length+1-(completed t A).length = (A.length-(completed t A).length)+1 := by omega
      change a+b+weight A ≥ weight (completed t A) + (A.length+1-(completed t A).length)*t
      rw [en,Nat.succ_mul]
      change ¬ a+b < t at h
      omega

def partialChoices (p : Arm) : List Nat :=
  if p.1 = 0 then [0,p.2] else [0,p.2,armEnd p]

def partialSums : List Arm → List Nat
  | [] => [0]
  | p::P => (partialChoices p).flatMap fun b => (partialSums P).map (b + ·)

def partialBits : List Arm → Nat
  | [] => 1
  | (a,b)::P => addChoices (partialBits P) b (a+b)

def partialCount : List Arm → Nat
  | [] => 1
  | p::P => if p.1 = 0 then 2*partialCount P else 3*partialCount P

theorem partialCount_spec (P : List Arm) : partialCount P = (partialSums P).length := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    simp only [partialCount,partialSums,partialChoices,ih]
    split <;> simp [Nat.succ_mul,Nat.add_assoc]

theorem partialBits_spec {P x} : (partialBits P).testBit x = true ↔ x ∈ partialSums P := by
  induction P generalizing x with
  | nil =>
    change (2^0 : Nat).testBit x = true ↔ x ∈ [0]
    simp only [Nat.testBit_two_pow, decide_eq_true_eq, List.mem_singleton]
    exact eq_comm
  | cons p P ih =>
    obtain ⟨a,b⟩ := p
    simp only [partialBits,addChoices_bit,ih,partialSums,List.mem_flatMap,List.mem_map]
    simp only [partialChoices,armEnd]
    split
    · rename_i h
      subst a
      simp only [Nat.zero_add,List.mem_cons,List.not_mem_nil,or_false]
      constructor
      · rintro (h | ⟨y,hy,e⟩ | ⟨y,hy,e⟩)
        · exact ⟨0,Or.inl rfl,x,h,by omega⟩
        · exact ⟨b,Or.inr rfl,y,hy,by omega⟩
        · exact ⟨b,Or.inr rfl,y,hy,by omega⟩
      · rintro ⟨d,rfl | rfl,y,hy,e⟩
        · exact Or.inl (by simpa [← e] using hy)
        · exact Or.inr (Or.inl ⟨y,hy,by omega⟩)
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      constructor
      · rintro (h | ⟨y,hy,e⟩ | ⟨y,hy,e⟩)
        · exact ⟨0,Or.inl rfl,x,h,by omega⟩
        · exact ⟨b,Or.inr (Or.inl rfl),y,hy,by omega⟩
        · exact ⟨a+b,Or.inr (Or.inr rfl),y,hy,by omega⟩
      · rintro ⟨d,rfl | rfl | rfl,y,hy,e⟩
        · exact Or.inl (by simpa [← e] using hy)
        · exact Or.inr (Or.inl ⟨y,hy,by omega⟩)
        · exact Or.inr (Or.inr ⟨y,hy,by omega⟩)

theorem partialSublist {t A} :
    (partialSums (active t A)).Sublist (shifts (A.map swapArm)) := by
  induction A with
  | nil => exact List.Sublist.refl _
  | cons p A ih =>
    obtain ⟨a,b⟩ := p
    have hfull : shifts (((a,b)::A).map swapArm) =
        (shifts (A.map swapArm)).map (0 + ·) ++ (shifts (A.map swapArm)).map (b + ·) ++
           (shifts (A.map swapArm)).map (b+a + ·) := by simp [shifts,choices,swapArm,List.append_assoc]
    rw [hfull]
    by_cases he : armEnd (a,b) < t
    · have ac : active t ((a,b)::A) = (a,b)::active t A := by simp [active,stage,he]
      rw [ac]
      by_cases ha : a = 0
      · have eq : partialSums ((a,b)::active t A) =
            (partialSums (active t A)).map (0 + ·) ++ (partialSums (active t A)).map (b + ·) := by
          simp [partialSums,partialChoices,ha]
        rw [eq]
        have h := ((ih.map (0 + ·)).append (ih.map (b + ·))).append
          (List.nil_sublist ((shifts (A.map swapArm)).map (b+a + ·)))
        simpa only [List.append_nil] using h
      · have eq : partialSums ((a,b)::active t A) =
            (partialSums (active t A)).map (0 + ·) ++ (partialSums (active t A)).map (b + ·) ++
            (partialSums (active t A)).map (b+a + ·) := by
          simp [partialSums,partialChoices,ha,armEnd,Nat.add_comm a b,List.append_assoc]
        rw [eq]
        exact ((ih.map _).append (ih.map _)).append (ih.map _)
    · by_cases hb : b < t
      · have ac : active t ((a,b)::A) = (0,b)::active t A := by simp [active,stage,he,hb]
        rw [ac]
        simp only [partialSums,partialChoices,↓reduceIte,List.flatMap_cons,List.flatMap_nil,List.append_nil]
        have h := ((ih.map (0 + ·)).append (ih.map (b + ·))).append
          (List.nil_sublist ((shifts (A.map swapArm)).map (b+a + ·)))
        simpa only [List.append_nil] using h
      · have ac : active t ((a,b)::A) = active t A := by simp [active,stage,he,hb]
        rw [ac]
        have hm : (shifts (A.map swapArm)).map (0 + ·) = shifts (A.map swapArm) := by simp
        rw [hm]
        have h := (ih.append (List.nil_sublist ((shifts (A.map swapArm)).map (b + ·)))).append
          (List.nil_sublist ((shifts (A.map swapArm)).map (b+a + ·)))
        simpa only [List.append_nil] using h

theorem small_limit {A c} (bad : Bad 1 c A) : 3^A.length+4 ≤ c+weight A ∧
    c+weight A ≤ 3^A.length+3*A.length := by
  have h := raw_count_one bad.1
  simp [total] at h
  simpa using And.intro bad.2 h

theorem center_limit {A c} (cov : covers 1 c A) : c ≤ 3*A.length+1 := by
  have h := (List.nodup_range' (s := 1) (n := c-1) (step := 1) (by decide)).length_le_of_subset
    (l₂ := A.flatMap diffs) (by
      intro x hx
      have e := List.mem_range'_1.mp hx
      have h := cov.2.2 x (by omega) (by omega)
      rcases h with h | h | ⟨t,ht,eq⟩
      · omega
      · exact List.mem_flatMap.mpr (outside_iff.mp h)
      · omega)
  simpa only [List.length_range',off_count] using (show c ≤ 3*A.length+1 from by
    simp only [List.length_range',off_count] at h
    omega)

theorem weight_swap (A : List Arm) : weight (A.map swapArm) = weight A := by
  induction A with
  | nil => rfl
  | cons p A ih =>
    obtain ⟨a,b⟩ := p
    change b+a+weight (A.map swapArm) = a+b+weight A
    omega

theorem bounds_full_deficit {A x} (h : x ∈ shifts (A.map swapArm)) : x ≤ weight A := by
  obtain ⟨y,hy,h⟩ := shifts_reverse h
  rw [weight_swap] at h
  omega

def nibbleWeight (m : Nat) : Nat :=
  #[0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4][m]?.getD 0

def nibbleBits (m : Nat) : List Nat :=
  (List.range 4).filter m.testBit

theorem nibbleWeight_spec (i : Fin 16) : nibbleWeight i = (nibbleBits i).length := by
  have h : ∀ i : Fin 16, nibbleWeight i = (nibbleBits i).length := by decide
  exact h i

def bitWeight : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, m =>
    if m = 0 then 0 else nibbleWeight (m % 16) + bitWeight fuel (m / 16)

def setBits : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, m =>
    if m = 0 then [] else nibbleBits (m % 16) ++ (setBits fuel (m / 16)).map (4 + ·)

theorem bitWeight_spec (fuel m : Nat) : bitWeight fuel m = (setBits fuel m).length := by
  induction fuel generalizing m with
  | zero => rfl
  | succ fuel ih =>
    simp only [bitWeight,setBits]
    split
    · rfl
    · have e := nibbleWeight_spec ⟨m%16,by omega⟩
      simp [e,ih]

theorem setBits_spec {fuel m x} :
    x ∈ setBits fuel m ↔ x < 4*fuel ∧ m.testBit x = true := by
  induction fuel generalizing m x with
  | zero => simp [setBits]
  | succ fuel ih =>
    by_cases e : m = 0
    · subst m
      simp [setBits]
    · have h₁ : (m % 16).testBit x = (decide (x < 4) && m.testBit x) := by
        exact Nat.testBit_mod_two_pow m 4 x
      have h₂ (i : Nat) : (m / 16).testBit i = m.testBit (4+i) := by
        change (m / 2^4).testBit i = _
        rw [← Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight]
      simp only [setBits,e,ite_false,List.mem_append,nibbleBits,List.mem_filter,List.mem_range,
        h₁,Bool.and_eq_true,decide_eq_true_eq,List.mem_map,ih,h₂]
      constructor
      · rintro (⟨hx,_,hm⟩ | ⟨i,⟨hi,hm⟩,rfl⟩) <;> exact ⟨by omega,hm⟩
      · rintro ⟨hx,hm⟩
        by_cases h : x < 4
        · exact Or.inl ⟨h,h,hm⟩
        · exact Or.inr ⟨x-4,⟨by omega,by rwa [show 4+(x-4)=x by omega]⟩,by omega⟩

theorem perm_of_sublist {L M : List Nat} (h : L.Sublist M) :
    ∃ R, M.Perm (L++R) := by
  induction h with
  | slnil => exact ⟨[],.nil⟩
  | cons x _ ih =>
    obtain ⟨R,hR⟩ := ih
    refine ⟨x::R,(hR.cons x).trans ?_⟩
    simpa only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using
      ((List.perm_append_comm (l₁ := [x])).append_right R)
  | cons_cons x _ ih =>
    obtain ⟨R,hR⟩ := ih
    exact ⟨R,hR.cons x⟩

theorem center_count_deficits {c A} (cov : covers 1 c A) (L : List Nat)
    (hL : ∀ t ∈ shifts (A.map swapArm), t ∈ L) :
    c+weight A ≤ L.length + 3*A.length := by
  have h := center_count_one cov (L.map (weight A - ·)) (by
    intro t ht
    obtain ⟨d,hd,i,hi,eq⟩ := offsets_iff.mp ht
    obtain ⟨u,hu,he⟩ := shifts_reverse hd
    exact List.mem_map.mpr ⟨u,hL u hu,by omega⟩)
  simpa [total] using h

def started (t : Nat) (A : List Arm) := A.filter fun p => p.2 < t

theorem active_started (t : Nat) (A : List Arm) :
    active t (started t A) = active t A ∧ (active t A).length = (started t A).length := by
  induction A with
  | nil => exact ⟨rfl,rfl⟩
  | cons p A ih =>
    have filter : started t (p::A) = if p.2 < t then p::started t A else started t A := by
      simp [started,List.filter_cons]
    have append (B : List Arm) : active t (p::B) =
        match stage t p with | none => active t B | some q => q::active t B := by
      unfold active
      rw [List.filterMap_cons]
      cases stage t p <;> rfl
    rw [filter,append]
    by_cases h : p.2 < t
    · by_cases e : armEnd p < t <;> simp [h,e,append,stage,ih.1,ih.2]
    · have he : ¬ armEnd p < t := by unfold armEnd; omega
      simp [h,he,stage,ih.1,ih.2]

theorem small_loss {A c t} (bad : Bad 1 c A) (maxW : weight A < 260) :
    partialCount (active t A) * 3^(A.length-(active t A).length) + 4 ≤
      bitWeight 65 (partialBits (active t A)) * 3^(A.length-(active t A).length) + 3*A.length := by
  let S := started t A
  let U := A.filter fun p => !(decide (p.2 < t))
  have part : (S++U).Perm A := List.filter_append_perm _ _
  have lens : A.length = S.length+U.length := by simpa only [List.length_append] using part.length_eq.symm
  have active_eq : active t S = active t A := (active_started t A).1
  have d : A.length-(active t A).length = U.length := by
    have eq : (active t A).length = S.length := (active_started t A).2
    omega
  let L := partialSums (active t A)
  let B := setBits 65 (partialBits (active t A))
  obtain ⟨R,pm⟩ := perm_of_sublist (M := shifts (S.map swapArm)) (L := L)
    (by simpa only [active_eq] using (partialSublist (A := S) (t := t)))
  have bound := center_count_deficits bad.1
    ((B++R).flatMap fun u => (shifts (U.map swapArm)).map (u+·)) (by
      intro x hx
      have full := (shifts_perm (part.map swapArm)).mpr hx
      rw [List.map_append] at full
      obtain ⟨u,hu,v,hv,rfl⟩ := shifts_append.mp full
      apply List.mem_flatMap.mpr
      refine ⟨u,?_,List.mem_map.mpr ⟨v,hv,rfl⟩⟩
      rcases List.mem_append.mp (pm.mem_iff.mp hu) with h | h
      · exact List.mem_append_left _ (setBits_spec.mpr
          ⟨by
            have h' := weight_perm part
            rw [weight_append] at h'
            have := bounds_full_deficit hu
            omega,partialBits_spec.mpr h⟩)
      · exact List.mem_append_right _ h)
  have l₁ := pm.length_eq
  simp only [length_shifts,List.length_map,List.length_append] at l₁
  have hbig := (small_limit bad).1
  have product : 3^A.length = L.length*3^U.length + R.length*3^U.length := by
    rw [lens,Nat.pow_add,l₁,Nat.add_mul]
  have sumConst (K : List Nat) : (K.map (fun _ => 3^U.length)).sum = K.length * 3^U.length := by
    induction K with
    | nil => simp
    | cons u K ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  simp only [List.length_flatMap,List.length_map,length_shifts,sumConst,
    List.length_append,Nat.add_mul] at bound
  change c+weight A ≤ B.length * 3^U.length + R.length * 3^U.length + 3*A.length at bound
  rw [partialCount_spec,bitWeight_spec,d]
  change L.length * 3^U.length + 4 ≤ B.length * 3^U.length + 3*A.length
  omega

end Spider
