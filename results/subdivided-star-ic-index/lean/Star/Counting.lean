import Star.Descent

namespace Spider

def choices (p : Arm) : List Nat := [0, p.1, p.1 + p.2]
def diffs (p : Arm) : List Nat := [p.1, p.2, p.1 + p.2]

def shifts : List Arm → List Nat
  | [] => [0]
  | p :: A => (choices p).flatMap fun d => (shifts A).map (d + ·)

def swapArm (p : Arm) : Arm := (p.2, p.1)
def deficits (k : Nat) (A : List Arm) := offsets k (A.map swapArm)
def total (k c : Nat) (A : List Arm) := c + (k-1) + weight A

theorem mem_shifts_cons {p A t} :
    t ∈ shifts (p :: A) ↔ ∃ d ∈ choices p, ∃ u ∈ shifts A, t = d + u := by
  simp only [shifts, List.mem_flatMap, List.mem_map]
  constructor <;> rintro ⟨d, hd, u, hu, h⟩ <;> exact ⟨d, hd, u, hu, h.symm⟩

@[simp] theorem length_shifts (A : List Arm) : (shifts A).length = 3^A.length := by
  induction A with
  | nil => rfl
  | cons p A ih =>
    simp [shifts, choices, ih, Nat.pow_succ, Nat.mul_succ, Nat.add_assoc]

theorem offsets_iff {k A t} :
    offsets k A t ↔ ∃ d ∈ shifts A, ∃ i < k, t = d + i := by
  induction A generalizing t with
  | nil => simp [offsets, shifts]
  | cons p A ih =>
    obtain ⟨a,b⟩ := p
    simp only [offsets, mem_shifts_cons, choices, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨u, hu, ht⟩
      obtain ⟨d, hd, i, hi, rfl⟩ := ih.mp hu
      rcases ht with ht | ht | ht
      · exact ⟨0+d, ⟨0, Or.inl rfl, d, hd, rfl⟩, i, hi, by omega⟩
      · exact ⟨a+d, ⟨a, Or.inr (Or.inl rfl), d, hd, rfl⟩, i, hi, by omega⟩
      · exact ⟨a+b+d, ⟨a+b, Or.inr (Or.inr rfl), d, hd, rfl⟩, i, hi, by omega⟩
    · rintro ⟨_, ⟨d, hd, u, hu, rfl⟩, i, hi, rfl⟩
      refine ⟨u+i, ih.mpr ⟨u, hu, i, hi, rfl⟩, ?_⟩
      rcases hd with rfl | rfl | rfl <;> omega

theorem shifts_append {A B t} :
    t ∈ shifts (A ++ B) ↔ ∃ a ∈ shifts A, ∃ b ∈ shifts B, t = a+b := by
  induction A generalizing t with
  | nil => simp [shifts]
  | cons p A ih =>
    simp only [List.cons_append, mem_shifts_cons, ih]
    constructor
    · rintro ⟨d, hd, _, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨_, ⟨d, hd, a, ha, rfl⟩, b, hb, by omega⟩
    · rintro ⟨_, ⟨d, hd, a, ha, rfl⟩, b, hb, rfl⟩
      exact ⟨d, hd, _, ⟨a, ha, b, hb, rfl⟩, by omega⟩

theorem offsets_append {k A B t} :
    offsets k (A ++ B) t ↔ ∃ a, offsets k A a ∧ ∃ b ∈ shifts B, t = a+b := by
  simp only [offsets_iff, shifts_append]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, i, hi, rfl⟩
    exact ⟨_, ⟨a, ha, i, hi, rfl⟩, b, hb, by omega⟩
  · rintro ⟨_, ⟨a, ha, i, hi, rfl⟩, b, hb, rfl⟩
    exact ⟨_, ⟨a, ha, b, hb, rfl⟩, i, hi, by omega⟩

theorem shifts_perm {A B : List Arm} (h : A.Perm B) {t} :
    t ∈ shifts A ↔ t ∈ shifts B := by
  induction h generalizing t with
  | nil => rfl
  | cons p _ ih => simp only [mem_shifts_cons, ih]
  | swap p q A =>
    simp only [mem_shifts_cons]
    constructor <;> rintro ⟨d, hd, _, ⟨e, he, u, hu, rfl⟩, rfl⟩ <;>
      exact ⟨e, he, _, ⟨d, hd, u, hu, rfl⟩, by omega⟩
  | trans _ _ ih jh => rw [ih, jh]

theorem weight_append (A B : List Arm) : weight (A ++ B) = weight A + weight B := by
  induction A with
  | nil => simp [weight]
  | cons p A ih => cases p; simp [weight, ih, Nat.add_assoc]

theorem weight_perm {A B : List Arm} (h : A.Perm B) : weight A = weight B := by
  induction h with
  | nil => rfl
  | cons p _ ih => cases p; simp [weight, ih]
  | swap p q A => cases p; cases q; simp only [weight]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem outside_iff {A x} : outside A x ↔ ∃ p ∈ A, x ∈ diffs p := by
  simp only [outside, diffs, List.mem_cons, List.not_mem_nil, or_false, Prod.exists]

theorem bad_perm {k c A B} (h : A.Perm B) : Bad k c A ↔ Bad k c B := by
  simp only [Bad, covers, weight_perm h, h.length_eq, h.mem_iff, outside_iff,
    offsets_iff, shifts_perm h]

theorem zero_shift (A : List Arm) : 0 ∈ shifts A := by
  induction A with
  | nil => simp [shifts]
  | cons p A ih => exact mem_shifts_cons.mpr ⟨0, by simp [choices], 0, ih, rfl⟩

theorem offsets_of_lt {k A t} (h : t < k) : offsets k A t :=
  offsets_iff.mpr ⟨0, zero_shift _, t, h, by omega⟩

theorem shifts_reverse {A t} (h : t ∈ shifts A) :
    ∃ u ∈ shifts (A.map swapArm), t + u = weight A := by
  induction A generalizing t with
  | nil =>
    simp [shifts] at h
    exact ⟨0, by simp [shifts], by simp [h, weight]⟩
  | cons p A ih =>
    obtain ⟨a,b⟩ := p
    obtain ⟨d, hd, v, hv, rfl⟩ := mem_shifts_cons.mp h
    obtain ⟨u, hu, eq⟩ := ih hv
    simp only [choices, List.mem_cons, List.not_mem_nil, or_false] at hd
    have finish (e : Nat) (he : e ∈ choices (b,a)) (heq : d + e = a+b) :
        ∃ w ∈ shifts (((a,b) :: A).map swapArm), d+v+w = weight ((a,b) :: A) := by
      exact ⟨e+u, mem_shifts_cons.mpr ⟨e, he, u, hu, rfl⟩, by simp only [weight]; omega⟩
    rcases hd with rfl | rfl | rfl
    · exact finish (b+a) (by simp [choices]) (by omega)
    · exact finish b (by simp [choices]) rfl
    · exact finish 0 (by simp [choices]) (by omega)

theorem centered_deficit {k c A d} (hk : 0 < k) (ht : d ≤ total k c A)
    (h : ∃ t, offsets k A t ∧ total k c A - d = c+t) : deficits k A d := by
  obtain ⟨t, ht', eq⟩ := h
  obtain ⟨v, hv, i, hi, rfl⟩ := offsets_iff.mp ht'
  obtain ⟨u, hu, he⟩ := shifts_reverse hv
  exact offsets_iff.mpr ⟨u, hu, k-1-i, by omega, by unfold total at *; omega⟩

theorem weight_ge {p : Arm} {A} (h : p ∈ A) : p.1 + p.2 ≤ weight A := by
  have eq := weight_perm (List.perm_cons_erase h)
  cases p
  simp only [weight] at eq ⊢
  omega

theorem off_count (A : List Arm) :
    (A.flatMap diffs).length = 3*A.length := by
  induction A with
  | nil => rfl
  | cons p A ih => simp [diffs, ih, Nat.mul_succ]

theorem center_count {k c A} (h : covers k c A) (L : List Nat)
    (hL : ∀ t, offsets k A t → t ∈ L) :
    total k c A ≤ (c-1) + L.length + 3*A.length := by
  have hs := (List.nodup_range' (s := 1) (n := total k c A) (step := 1) (by decide)).length_le_of_subset
    (l₂ := List.range' 1 (c-1) ++ L.map (c + ·) ++ A.flatMap diffs) (by
    intro x hx
    rw [List.mem_range'_1] at hx
    obtain hb | ho | ⟨t,ht,rfl⟩ := h.2.2 x (by omega) (by unfold total at *; omega)
    · by_cases hxc : x < c
      · simp only [List.mem_append, List.mem_range'_1]; exact Or.inl (Or.inl (by omega))
      · have hm := hL (x-c) (offsets_of_lt (by omega))
        simp only [List.mem_append, List.mem_map]
        exact Or.inl (Or.inr ⟨x-c, hm, by omega⟩)
    · exact List.mem_append_right _ (List.mem_flatMap.mpr (outside_iff.mp ho))
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (hL t ht))))
  simpa only [List.length_range', List.length_append, List.length_map, off_count] using hs

theorem center_count_one {c A} (h : covers 1 c A) (L : List Nat)
    (hL : ∀ t, offsets 1 A t → t ∈ L) :
    total 1 c A ≤ L.length + 3*A.length := by
  have hs := (List.nodup_range' (s := 1) (n := total 1 c A) (step := 1) (by decide)).length_le_of_subset
    (l₂ := L.map (c + ·) ++ A.flatMap diffs) (by
      intro x hx
      rw [List.mem_range'_1] at hx
      obtain hb | ho | ⟨t,ht,rfl⟩ := h.2.2 x (by omega) (by unfold total at *; omega)
      · omega
      · exact List.mem_append_right _ (List.mem_flatMap.mpr (outside_iff.mp ho))
      · exact List.mem_append_left _ (List.mem_map_of_mem (hL t ht)))
  simpa only [List.length_range', List.length_append, List.length_map, off_count] using hs

def spread (k : Nat) (L : List Nat) := L.flatMap fun s => List.range' s k

theorem mem_spread {k L t} : t ∈ spread k L ↔ ∃ s ∈ L, ∃ i < k, t = s+i := by
  simp only [spread, List.mem_flatMap, List.mem_range'_1]
  constructor
  · rintro ⟨s, hs, h₁, h₂⟩
    exact ⟨s, hs, t-s, by omega, by omega⟩
  · rintro ⟨s, hs, i, hi, rfl⟩
    exact ⟨s, hs, by omega, by omega⟩

@[simp] theorem length_spread (k : Nat) (L : List Nat) : (spread k L).length = L.length * k := by
  induction L with
  | nil => simp [spread]
  | cons s L ih =>
    change (List.range' s k ++ spread k L).length = (L.length+1)*k
    simp [ih, Nat.succ_mul, Nat.add_comm]

theorem raw_count {k c A} (h : covers k c A) :
    total k c A ≤ (c-1) + k*3^A.length + 3*A.length := by
  simpa [Nat.mul_comm] using center_count h (spread k (shifts A))
    (fun _ h => mem_spread.mpr (offsets_iff.mp h))

theorem raw_count_one {c A} (h : covers 1 c A) :
    total 1 c A ≤ 3^A.length + 3*A.length := by
  simpa using center_count_one h (shifts A) (fun _ h => by
    obtain ⟨d, hd, i, hi, eq⟩ := offsets_iff.mp h
    have : i = 0 := by omega
    simpa [eq, this] using hd)

end Spider

namespace Spider

-- Two representations are distinct occurrences in the list, even when their sums agree.
def ShiftPair (L : List Nat) (u v : Nat) : Prop :=
  ∃ R, L.Perm (u :: v :: R)

theorem pair_symm {L u v} (h : ShiftPair L u v) : ShiftPair L v u := by
  obtain ⟨R,hR⟩ := h
  exact ⟨R,hR.trans (List.Perm.swap _ _ _)⟩

theorem difference_pair {p d} (h : d ∈ diffs p) :
    ∃ u, ShiftPair (choices p) u (u+d) := by
  obtain ⟨a,b⟩ := p
  simp only [diffs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h <;> subst d
  · exact ⟨0, [a+b], List.Perm.of_eq (by simp [choices])⟩
  · exact ⟨a, [0], (List.Perm.swap a 0 [a+b]).trans
      (List.Perm.cons a (List.Perm.swap (a+b) 0 []))⟩
  · exact ⟨0, [a], by simpa only [choices, Nat.zero_add] using
      (List.Perm.cons 0 (List.Perm.swap (a+b) a []))⟩

theorem pair_shifts_cons {p A u v x y}
    (h : ShiftPair (choices p) u v) (hx : x ∈ shifts A) (hy : y ∈ shifts A) :
    ShiftPair (shifts (p::A)) (u+x) (v+y) := by
  obtain ⟨R,hR⟩ := h
  have mx := (List.perm_cons_erase hx).map (u + ·)
  have my := (List.perm_cons_erase hy).map (v + ·)
  have hp := hR.flatMap_right (fun d => (shifts A).map (d + ·))
  refine ⟨((shifts A).erase x).map (u + ·) ++ ((shifts A).erase y).map (v + ·) ++
    R.flatMap (fun d => (shifts A).map (d + ·)), ?_⟩
  simp only [shifts]
  refine hp.trans ?_
  simp only [List.flatMap_cons, List.map_cons] at *
  refine ((mx.append (my.append_left [] |>.append_right _))).trans ?_
  simp only [List.cons_append, List.nil_append]
  exact List.Perm.cons _ (List.perm_middle.trans (List.Perm.of_eq (by rw [List.append_assoc])))

theorem one_pair {p d} (h : d ∈ diffs p) :
    ∃ u, ShiftPair (shifts [p]) u (u+d) := by
  obtain ⟨u,hp⟩ := difference_pair h
  exact ⟨u, by simpa using pair_shifts_cons hp (zero_shift []) (zero_shift [])⟩

theorem two_pair {p q x y} (hx : x ∈ diffs p) (hy : y ∈ diffs q) :
    ∃ u v, ShiftPair (shifts [p,q]) u v ∧ u+x = v+y := by
  obtain ⟨a,ha⟩ := difference_pair hx
  obtain ⟨b,R,hb⟩ := difference_pair hy
  have hb₁ : b ∈ shifts [q] := mem_shifts_cons.mpr
    ⟨b,hb.mem_iff.mpr (by simp),0,zero_shift [],by omega⟩
  have hb₂ : b+y ∈ shifts [q] := mem_shifts_cons.mpr
    ⟨b+y,hb.mem_iff.mpr (by simp),0,zero_shift [],by omega⟩
  exact ⟨a+(b+y),a+x+b,pair_shifts_cons ha hb₂ hb₁,by omega⟩

theorem three_pair {p q r x y z} (hx : x ∈ diffs p) (hy : y ∈ diffs q)
    (hz : z ∈ diffs r) (eq : x+y=z) :
    ∃ u, ShiftPair (shifts [p,q,r]) u u := by
  obtain ⟨a,ha⟩ := difference_pair hx
  obtain ⟨b,B,hb⟩ := difference_pair hy
  obtain ⟨d,D,hd⟩ := difference_pair hz
  have fromChoices {e f} (he : e ∈ choices q) (hf : f ∈ choices r) :
      e+f ∈ shifts [q,r] := by
    exact mem_shifts_cons.mpr ⟨e,he,f,mem_shifts_cons.mpr
      ⟨f,hf,0,zero_shift [],by omega⟩,rfl⟩
  have hm := pair_shifts_cons ha
    (fromChoices (e := b) (hb.mem_iff.mpr (by simp)) (hd.mem_iff.mpr (by simp : d+z ∈ d :: (d+z) :: D)))
    (fromChoices (f := d) (hb.mem_iff.mpr (by simp : b+y ∈ b :: (b+y) :: B)) (hd.mem_iff.mpr (by simp)))
  have he : a+x+(b+y+d) = a+(b+(d+z)) := by omega
  exact ⟨_,he ▸ hm⟩

theorem overlap {k A u v} (h : ShiftPair (shifts A) u v) (hgap : v-u ≤ k)
    (huv : u ≤ v) :
    ∃ L : List Nat, (∀ t, offsets k A t → t ∈ L) ∧
      L.length + (k-(v-u)) = k*3^A.length := by
  obtain ⟨R,hR⟩ := h
  have hn := hR.length_eq
  rw [length_shifts] at hn
  simp only [List.length_cons] at hn
  refine ⟨List.range' u (k+(v-u)) ++ spread k R, ?_, ?_⟩
  · intro t ht
    obtain ⟨s,hs,i,hi,rfl⟩ := offsets_iff.mp ht
    have hm := hR.mem_iff.mp hs
    simp only [List.mem_cons] at hm
    rcases hm with rfl | rfl | hm
    · exact List.mem_append_left _ (List.mem_range'_1.mpr (by omega))
    · exact List.mem_append_left _ (List.mem_range'_1.mpr (by omega))
    · exact List.mem_append_right _ (mem_spread.mpr ⟨s,hm,i,hi,rfl⟩)
  · simp only [List.length_append, List.length_range', length_spread]
    rw [hn, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_comm R.length k]
    omega

theorem extend_enumeration {k A B} {L : List Nat} (h : ∀ t, offsets k A t → t ∈ L) :
    ∃ M : List Nat, (∀ t, offsets k (A++B) t → t ∈ M) ∧
      M.length = L.length * 3^B.length := by
  refine ⟨(shifts B).flatMap (fun d => L.map (d+·)), ?_, ?_⟩
  · intro t ht
    obtain ⟨a,ha,b,hb,rfl⟩ := offsets_append.mp ht
    exact List.mem_flatMap.mpr ⟨b,hb,List.mem_map.mpr ⟨a,h a ha,by omega⟩⟩
  · have count (Q : List Nat) : (Q.flatMap (fun d => L.map (d+·))).length =
        L.length * Q.length := by
      induction Q with
      | nil => simp
      | cons a Q ih =>
        rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
          Nat.mul_succ, Nat.add_comm]
    rw [count, length_shifts]

theorem loss_bound {k c A B u v} (h : Bad k c (A++B))
    (hp : ShiftPair (shifts A) u v) (hd : v-u ≤ k) (hv : u ≤ v) :
    (k-(v-u))*3^B.length + 4 ≤ c-1 + 3*(A++B).length := by
  obtain ⟨L,hL,len⟩ := overlap hp hd hv
  obtain ⟨M,hM,m⟩ := extend_enumeration (B := B) hL
  have bound := center_count h.1 M hM
  have bad := h.2
  change k*3^(A++B).length + 4 ≤ total k c (A++B) at bad
  have eq := congrArg (· * 3^B.length) len
  rw [Nat.add_mul, ← m, Nat.mul_assoc, ← Nat.pow_add, ← List.length_append] at eq
  omega

theorem loss_bound_one {c A B u} (h : Bad 1 c (A++B))
    (hp : ShiftPair (shifts A) u u) :
    3^B.length + 4 ≤ 3*(A++B).length := by
  obtain ⟨L,hL,len⟩ := overlap (k := 1) hp (by omega) (by omega)
  obtain ⟨M,hM,m⟩ := extend_enumeration (B := B) hL
  have bound := center_count_one h.1 M hM
  have bad := h.2
  change 1*3^(A++B).length + 4 ≤ total 1 c (A++B) at bad
  simp only [Nat.sub_self, Nat.sub_zero, Nat.one_mul] at len bad
  have eq := congrArg (· * 3^B.length) len
  rw [Nat.add_mul, ← m, Nat.one_mul, ← Nat.pow_add, ← List.length_append] at eq
  omega

end Spider
