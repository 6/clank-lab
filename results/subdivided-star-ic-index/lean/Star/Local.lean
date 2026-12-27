import Star.Bits

namespace Spider

def clip (p : Arm) : Option Arm :=
  if min p.1 p.2 ≤ 10 then some (min p.1 11, min p.2 11) else none

def clipped (A : List Arm) := A.filterMap clip

theorem clip_some {p q : Arm} (h : clip p = some q) :
    min p.1 p.2 ≤ 10 ∧ q = (min p.1 11,min p.2 11) := by
  unfold clip at h
  split at h <;> simp_all

theorem clip_none_or_same {p : Arm} (h₁ : p.1 ≤ 10) (h₂ : p.2 ≤ 10) :
    clip p = some p := by
  obtain ⟨a,b⟩ := p
  have h : min a b ≤ 10 := by omega
  simp [clip,h,Nat.min_eq_left (by omega : a ≤ 11),Nat.min_eq_left (by omega : b ≤ 11)]

theorem clip_diff {p q : Arm} (h : clip p = some q) {x} (hx : x ≤ 10) :
    x ∈ diffs q ↔ x ∈ diffs p := by
  obtain ⟨_,rfl⟩ := clip_some h
  simp only [diffs, List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem clip_le_weight {p : Arm} {x} (hx : p.1+p.2 ≤ x) (h : x ≤ 10) :
    clip p = some p :=
  clip_none_or_same (by omega) (by omega)

theorem clipped_outside {A t} (hle : t ≤ 10) (h : outside A t) :
    outside (clipped A) t := by
  obtain ⟨p,hp,ht⟩ := outside_iff.mp h
  have hm : min p.1 p.2 ≤ 10 := by
    simp only [diffs,List.mem_cons,List.not_mem_nil,or_false] at ht
    omega
  have he : clip p = some (min p.1 11,min p.2 11) := by simp [clip,hm]
  exact outside_iff.mpr ⟨_,List.mem_filterMap.mpr ⟨p,hp,he⟩,(clip_diff he hle).mpr ht⟩

theorem clipped_offsets {A t} (hle : t ≤ 10) (h : offsets 1 A t) :
    offsets 1 (clipped A) t := by
  induction A generalizing t with
  | nil => exact h
  | cons p A ih =>
    obtain ⟨a,b⟩ := p
    obtain ⟨u,hu,e⟩ := h
    have hu' : u ≤ 10 := by rcases e with e | e | e <;> omega
    have hu' := ih hu' hu
    rw [clipped, List.filterMap_cons]
    cases hc : clip (a,b) with
    | none =>
      have hm : 10 < min a b := by
        unfold clip at hc
        split at hc <;> simp_all
      change offsets 1 (clipped A) t
      have : u = t := by rcases e with e | e | e <;> omega
      exact this ▸ hu'
    | some p =>
      obtain ⟨_,rfl⟩ := clip_some hc
      change offsets 1 ((min a 11,min b 11)::clipped A) t
      refine ⟨u,hu',?_⟩
      rcases e with e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (by omega))

theorem clip_swap {p : Arm} : clip (swapArm p) = (clip p).map swapArm := by
  obtain ⟨a,b⟩ := p
  simp only [clip,swapArm,Nat.min_comm b a]
  split <;> rfl

theorem clipped_swap (A : List Arm) : clipped (A.map swapArm) = (clipped A).map swapArm := by
  induction A with
  | nil => rfl
  | cons p A ih =>
    have e : ∀ (B : List Arm) (q : Arm),
        clipped (q::B) = (match clip q with | none => clipped B | some r => r::clipped B) :=
      fun B q => by unfold clipped; rw [List.filterMap_cons]; cases clip q <;> rfl
    rw [List.map_cons,e,e,clip_swap,ih]
    cases clip p <;> rfl

theorem lift_clip {A : List Arm} {q : Arm} {B : List Arm}
    (h : (clipped A).Perm (q::B)) :
    ∃ p R, A.Perm (p::R) ∧ clip p = some q ∧ (clipped R).Perm B := by
  have hq : q ∈ clipped A := h.mem_iff.mpr (by simp)
  obtain ⟨p,hp,he⟩ := List.mem_filterMap.mp hq
  have pm := List.perm_cons_erase hp
  have pcm := pm.filterMap clip
  rw [List.filterMap_cons,he] at pcm
  exact ⟨p,A.erase p,pm,he,(pcm.symm.trans h).cons_inv⟩

def shortDiffs (p : Arm) : List Nat := (diffs p).filter (· ≤ 10)

theorem shortDiffs_spec {p : Arm} {x : Nat} :
    x ∈ shortDiffs p ↔ x ∈ diffs p ∧ x ≤ 10 := by simp [shortDiffs]

def LocalClean (A : List Arm) : Prop :=
  (∀ p q B, A.Perm (p::q::B) → ∀ x ∈ shortDiffs p, x ∉ shortDiffs q) ∧
  (∀ p q r B, A.Perm (p::q::r::B) →
    ∀ x ∈ shortDiffs p, ∀ y ∈ shortDiffs q, ∀ z ∈ shortDiffs r, x+y ≠ z)

theorem localClean_perm {A B} (h : A.Perm B) : LocalClean A → LocalClean B := by
  intro ⟨h₂,h₃⟩
  exact ⟨fun p q R pm => h₂ p q R (h.trans pm),
    fun p q r R pm => h₃ p q r R (h.trans pm)⟩

theorem clean_of_clip {A} (h₂ : DisjointDifferences A) (h₃ : NoAdditiveTriple A) :
    LocalClean (clipped A) := by
  constructor
  · intro p q B pm x hx hy
    obtain ⟨p',A',hp,ep,pm'⟩ := lift_clip pm
    obtain ⟨q',R,hq,eq,_⟩ := lift_clip pm'
    have hpx := shortDiffs_spec.mp hx
    have hqy := shortDiffs_spec.mp hy
    exact h₂ p' q' R (hp.trans (hq.cons _)) x ((clip_diff ep hpx.2).mp hpx.1)
      ((clip_diff eq hqy.2).mp hqy.1)
  · intro p q r B pm x hx y hy z hz
    obtain ⟨p',A',hp,ep,pm'⟩ := lift_clip pm
    obtain ⟨q',A'',hq,eq,pm''⟩ := lift_clip pm'
    obtain ⟨r',R,hr,er,_⟩ := lift_clip pm''
    have hx' := shortDiffs_spec.mp hx
    have hy' := shortDiffs_spec.mp hy
    have hz' := shortDiffs_spec.mp hz
    exact h₃ p' q' r' R (hp.trans ((hq.trans (hr.cons _)).cons _))
      x ((clip_diff ep hx'.2).mp hx'.1) y ((clip_diff eq hy'.2).mp hy'.1)
      z ((clip_diff er hz'.2).mp hz'.1)

def least (p : Arm) := min p.1 p.2

def shortAllowed (p : Arm) (A : List Arm) : Bool :=
  A.all fun q =>
    (shortDiffs p).all (fun x => !(shortDiffs q).contains x) &&
    (A.erase q).all fun r =>
      (shortDiffs p).all fun x =>
        (shortDiffs q).all fun y =>
          (shortDiffs r).all fun z =>
            x+y != z && x+z != y && y+z != x

theorem allowed_of_clean {p A R} (h : LocalClean ((p::A)++R)) :
    shortAllowed p A = true := by
  apply List.all_eq_true.mpr
  intro q hq
  have pmq := (List.perm_cons_erase hq).append_right R
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro x hx
    have hh := h.1 p q _ (pmq.cons p) x hx
    simpa using hh
  · apply List.all_eq_true.mpr
    intro r hr
    have pmr := (List.perm_cons_erase hr).append_right R
    have pm := (pmq.trans (pmr.cons q)).cons p
    simp only [List.all_eq_true, Bool.and_eq_true, bne_iff_ne]
    intro x hx y hy z hz
    let B := (A.erase q).erase r ++ R
    have swap₁ := List.Perm.swap r q B
    have swap₂ := (List.Perm.swap q p (r::B)).trans ((List.Perm.swap r p B).cons q)
    exact ⟨⟨h.2 p q r _ pm x hx y hy z hz,
      h.2 p r q _ (pm.trans (swap₁.cons p)) x hx z hz y hy⟩,
      h.2 q r p _ (pm.trans swap₂) y hy z hz x hx⟩

def boundedCover (bits : Nat) : Bool :=
  (List.range' 1 10).all bits.testBit

def desired (c : Nat) (A : List Arm) : Bool :=
  c ≤ 4 && A.contains (1,1) && A.contains (3,3)

def localLeaf (A : List Arm) : Bool :=
  if boundedCover (sumBits (A.map swapArm)) then
    let lo := sumBits A
    let off := outsideBits A
    (List.range' 1 11).all fun c => !boundedCover (off ||| (lo <<< c)) || desired c A
  else true

def shortArms (d : Nat) : List Arm :=
  (List.range' d (12-d)).flatMap fun e =>
    if d = e then [(d,d)] else [(d,e),(e,d)]

def prefixPossible (d : Nat) (A : List Arm) : Bool :=
  (List.range' 1 (d-1)).all (sumBits (A.map swapArm)).testBit

def localScan : Nat → Nat → List Arm → Bool
  | 0, _, A => localLeaf A
  | fuel+1, d, A =>
    if prefixPossible d A then
      localScan fuel (d+1) A &&
        (shortArms d).all fun p =>
          !shortAllowed p A || localScan fuel (d+1) (p::A)
    else true

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem local_computation : localScan 10 1 [] = true := by
  decide +kernel

theorem shortArms_mem {p : Arm} {d : Nat} (hd : least p = d)
    (ha : p.1 ≤ 11) (hb : p.2 ≤ 11) : p ∈ shortArms d := by
  obtain ⟨a,b⟩ := p
  change min a b = d at hd
  apply List.mem_flatMap.mpr
  by_cases e : a ≤ b
  · have ee : a = d := by omega
    have hdb : d ≤ b := by omega
    have hb' : b ≤ 11 := hb
    subst a
    exact ⟨b,List.mem_range'_1.mpr (by omega),by split <;> simp_all⟩
  · have ee : b = d := by omega
    have hda : d ≤ a := by omega
    have ha' : a ≤ 11 := ha
    subst b
    exact ⟨a,List.mem_range'_1.mpr (by omega),by split <;> simp_all⟩

theorem least_shortDiff {p : Arm} (h : least p ≤ 10) : least p ∈ shortDiffs p := by
  apply shortDiffs_spec.mpr
  refine ⟨?_,h⟩
  simp only [diffs,List.mem_cons,List.not_mem_nil,or_false]
  unfold least
  omega

theorem offsets_perm {A B : List Arm} (pm : A.Perm B) {t : Nat} :
    offsets 1 A t ↔ offsets 1 B t := by
  simp only [offsets_iff, shifts_perm pm]

theorem deficit_perm {A B : List Arm} (pm : A.Perm B) {t : Nat} :
    deficits 1 A t ↔ deficits 1 B t :=
  offsets_perm (pm.map swapArm)

theorem prefixPossible_sound {d : Nat} {A P : List Arm}
    (bounds : ∀ p ∈ A, d ≤ least p)
    (high : ∀ x, 0 < x → x ≤ 10 → deficits 1 (A++P) x) (hd : d ≤ 11) :
    prefixPossible d P = true := by
  apply List.all_eq_true.mpr
  intro x hx
  have hr := List.mem_range'.mp hx
  have hdef := high x (by omega) (by omega)
  obtain ⟨u,hu,v,hv,eq⟩ := offsets_append.mp (by
    unfold deficits at hdef
    rw [List.map_append] at hdef
    exact hdef : offsets 1 (A.map swapArm ++ P.map swapArm) x)
  have hh := offsets_below_labels hu (by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    have h := bounds q hq
    unfold least at h
    change u < q.2
    omega)
  exact sumBits_spec.mpr (offsets_iff.mpr ⟨v,hv,0,by decide,by omega⟩)

theorem localScan_sound {fuel d : Nat} {P A : List Arm}
    (scan : localScan fuel d P = true)
    (hc : LocalClean (A++P))
    (sorted : A.Pairwise (fun p q => least p ≤ least q))
    (high : ∀ x, 0 < x → x ≤ 10 → deficits 1 (A++P) x) (hd : d+fuel ≤ 11)
    (bounds : ∀ p ∈ A, d ≤ least p ∧ least p < d+fuel ∧ p.1 ≤ 11 ∧ p.2 ≤ 11) :
    ∃ Q, Q.Perm (A++P) ∧ localLeaf Q = true := by
  induction fuel generalizing d A P with
  | zero =>
    cases A with
    | nil => exact ⟨P,List.Perm.refl _,scan⟩
    | cons p A =>
      have hh := bounds p (by simp)
      omega
  | succ fuel ih =>
    have pref := prefixPossible_sound (fun p hp => (bounds p hp).1) high (by omega)
    rw [localScan] at scan
    simp only [pref, ↓reduceIte] at scan
    have scans := Bool.and_eq_true_iff.mp scan
    cases A with
    | nil =>
      have b : ∀ p ∈ ([] : List Arm), d+1 ≤ least p ∧ least p < d+1+fuel ∧ p.1 ≤ 11 ∧ p.2 ≤ 11 :=
        by simp
      exact ih scans.1 hc sorted high (by omega) b
    | cons p A =>
      have hp := bounds p (by simp)
      by_cases e : least p = d
      · have ht := List.all_eq_true.mp scans.2 p (shortArms_mem e hp.2.2.1 hp.2.2.2)
        have hperm : ((p::A)++P).Perm ((p::P)++A) := (List.perm_append_comm : (A++P).Perm (P++A)).cons p
        have hallowed := allowed_of_clean (localClean_perm hperm hc)
        rw [hallowed] at ht
        have ht' : localScan fuel (d+1) (p::P) = true := ht
        have hperm' : ((p::A)++P).Perm (A++(p::P)) :=
          by simpa only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using
            (List.perm_append_comm (l₁ := [p]) (l₂ := A)).append_right P
        have b (q : Arm) (hq : q ∈ A) :
            d+1 ≤ least q ∧ least q < d+1+fuel ∧ q.1 ≤ 11 ∧ q.2 ≤ 11 := by
          have hh := bounds q (List.mem_cons_of_mem _ hq)
          refine ⟨?_,by omega,hh.2.2⟩
          apply Nat.le_of_not_gt
          intro h
          have eq : least q = d := by omega
          have pm := ((List.perm_cons_erase hq).append_right P).cons p
          have hpx := least_shortDiff (p := p) (by omega : least p ≤ 10)
          have hqx := least_shortDiff (p := q) (by omega : least q ≤ 10)
          exact hc.1 p q _ pm d (e ▸ hpx) (eq ▸ hqx)
        obtain ⟨Q,hQ,hL⟩ := ih ht' (localClean_perm hperm' hc) (List.pairwise_cons.mp sorted).2
          (fun x hx hl => (deficit_perm hperm').mp (high x hx hl)) (by omega) b
        exact ⟨Q,hQ.trans hperm'.symm,hL⟩
      · have hb (q : Arm) (hq : q ∈ p::A) :
            d+1 ≤ least q ∧ least q < d+1+fuel ∧ q.1 ≤ 11 ∧ q.2 ≤ 11 := by
          have hh := bounds q hq
          have hs : least p ≤ least q := by
            rcases List.mem_cons.mp hq with rfl | hq
            · exact Nat.le_refl _
            · exact (List.pairwise_cons.mp sorted).1 _ hq
          exact ⟨by omega,by omega,hh.2.2⟩
        exact ih scans.1 hc sorted high (by omega) hb

theorem localLeaf_sound {A c} (h : localLeaf A = true) (hc : 0 < c) (hC : c ≤ 11)
    (lo : ∀ x, 0 < x → x ≤ 10 → outside A x ∨ ∃ t, offsets 1 A t ∧ x=c+t)
    (hi : ∀ x, 0 < x → x ≤ 10 → deficits 1 A x) :
    c ≤ 4 ∧ (1,1) ∈ A ∧ (3,3) ∈ A := by
  have ht : boundedCover (sumBits (A.map swapArm)) = true := by
    apply List.all_eq_true.mpr
    intro x hx
    have h := List.mem_range'_1.mp hx
    exact sumBits_spec.mpr (hi x (by omega) (by omega))
  have hl : boundedCover (outsideBits A ||| (sumBits A <<< c)) = true := by
    apply List.all_eq_true.mpr
    intro x hx
    have h := List.mem_range'_1.mp hx
    exact coversBits_spec.mpr (lo x (by omega) (by omega))
  unfold localLeaf at h
  simp [ht] at h
  have hh := h c hc (by omega)
  simp only [hl, Bool.true_eq_false, false_or, desired, Bool.and_eq_true,
    decide_eq_true_eq, List.contains_iff_mem] at hh
  exact ⟨hh.1.1,hh.1.2,hh.2⟩

theorem initial_arms {A c} (hn : 6 ≤ A.length) (bad : Bad 1 c A) :
    c ≤ 4 ∧ (1,1) ∈ A ∧ (3,3) ∈ A := by
  let C := clipped A
  let R := C.mergeSort (fun p q => decide (least p ≤ least q))
  have pm : R.Perm C := List.mergeSort_perm C _
  have sorted : R.Pairwise (fun p q => least p ≤ least q) := by
    have hs := List.pairwise_mergeSort (le := fun p q : Arm => decide (least p ≤ least q))
      (fun a b c ab bc => by simp_all only [decide_eq_true_eq]; omega)
      (fun a b => by simp only [Bool.or_eq_true,decide_eq_true_eq]; omega) C
    exact hs.imp (fun h => of_decide_eq_true h)
  have clean := localClean_perm pm.symm (clean_of_clip (disjoint_of_bad (by omega) bad) (no_triple_of_bad hn bad))
  have pos := bad.1.1
  have ha := weight_lower bad.1.2.1
  have Cpos (p : Arm) (hp : p ∈ C) :
      1 ≤ least p ∧ least p < 11 ∧ p.1 ≤ 11 ∧ p.2 ≤ 11 := by
    obtain ⟨q,hq,eq⟩ := List.mem_filterMap.mp hp
    have hpos := bad.1.2.1 q hq
    obtain ⟨h,rfl⟩ := clip_some eq
    unfold least
    omega
  have highC (x : Nat) (hx : 0 < x) (hle : x ≤ 10) : deficits 1 C x := by
    have hd : deficits 1 A x := by
      apply deficit_from_cover (by decide) bad.1 (by unfold total; omega) (by unfold total; omega)
      intro p hp
      have len := (List.perm_cons_erase hp).length_eq
      have hw := weight_lower (A := A.erase p) (fun q hq => bad.1.2.1 q (List.mem_of_mem_erase hq))
      simp only [List.length_cons] at len
      omega
    have hh := clipped_offsets hle hd
    rw [clipped_swap] at hh
    exact hh
  obtain ⟨Q,hQ,hL⟩ := localScan_sound (A := R) local_computation
    (by simpa only [List.append_nil] using clean) sorted
    (fun x hx hle => by simpa only [List.append_nil] using (deficit_perm pm).mpr (highC x hx hle))
    (by decide) (by
      intro p hp
      have hh := Cpos p (pm.mem_iff.mp hp)
      simpa using hh)
  have pm' : Q.Perm C := (by simpa only [List.append_nil] using hQ : Q.Perm R).trans pm
  have high (x : Nat) (hx : 0 < x) (hle : x ≤ 10) : deficits 1 Q x :=
    (deficit_perm pm').mpr (highC x hx hle)
  have low (x : Nat) (hx : 0 < x) (hle : x ≤ 10) :
      outside Q x ∨ ∃ t, offsets 1 Q t ∧ x = c+t := by
    rcases bad.1.2.2 x hx (by omega) with h | h | ⟨t,ht,eq⟩
    · omega
    · obtain ⟨p,hp,hd⟩ := outside_iff.mp (clipped_outside hle h)
      exact Or.inl (outside_iff.mpr ⟨p,pm'.mem_iff.mpr hp,hd⟩)
    · obtain ⟨v,hv,i,hi,e⟩ := offsets_iff.mp (clipped_offsets (by omega) ht)
      exact Or.inr ⟨t,offsets_iff.mpr ⟨v,(shifts_perm pm').mpr hv,i,hi,e⟩,eq⟩
  let c' := min c 11
  have low' (x : Nat) (hx : 0 < x) (hle : x ≤ 10) :
      outside Q x ∨ ∃ t, offsets 1 Q t ∧ x = c'+t := by
    rcases low x hx hle with h | ⟨t,ht,eq⟩
    · exact Or.inl h
    · exact Or.inr ⟨t,ht,by unfold c'; omega⟩
  obtain ⟨hc,one,three⟩ := localLeaf_sound hL (by unfold c'; omega) (by unfold c'; omega) low' high
  have orig (d : Nat) (hd : d < 11) (hm : (d,d) ∈ Q) : (d,d) ∈ A := by
    obtain ⟨p,hp,he⟩ := List.mem_filterMap.mp (pm'.mem_iff.mp hm)
    have h_eq := (clip_some he).2
    have eq₁ := congrArg Prod.fst h_eq
    have eq₂ := congrArg Prod.snd h_eq
    change d = min p.1 11 at eq₁
    change d = min p.2 11 at eq₂
    have eq : p = (d,d) := Prod.ext (by omega) (by omega)
    exact eq ▸ hp
  exact ⟨by unfold c' at hc; omega,orig 1 (by decide) one,orig 3 (by decide) three⟩

theorem initial_interval (c : Nat) (A : List Arm) (hn : 6 ≤ A.length) (bad : Bad 1 c A) :
    c ≤ 4 ∧ ∃ B : List Arm, B.length + 2 = A.length ∧ Bad 9 c B := by
  obtain ⟨hc,h₁,h₃⟩ := initial_arms hn bad
  let T := A.erase (1,1)
  have found : (3,3) ∈ T := (List.mem_erase_of_ne (by decide)).mpr h₃
  have pm₁ := List.perm_cons_erase h₁
  have pm₃ := List.perm_cons_erase found
  have b₁ := absorb_bad (by decide) (by decide) (by decide) ((bad_perm pm₁).mp bad)
  have b₁' : Bad 3 c T := b₁
  have b₃ := absorb_bad (k := 3) (by decide) (by decide) (by decide) ((bad_perm pm₃).mp b₁')
  exact ⟨hc,T.erase (3,3),by
    have len₁ := pm₁.length_eq
    have len₃ := pm₃.length_eq
    change A.length = T.length+1 at len₁
    simp only [List.length_cons] at len₃
    omega,b₃⟩

end Spider
