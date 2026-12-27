import Star.Counting

namespace Spider

theorem absorb_interval {k a b t} (ha : a ≤ k) (hb : b ≤ k) :
    offsets k [(a,b)] t ↔ t < k+a+b := by
  change (∃ u, u < k ∧ (t = u ∨ t = u+a ∨ t = u+a+b)) ↔ _
  constructor
  · rintro ⟨u, hu, hu'⟩
    omega
  · intro ht
    by_cases hs : a+b ≤ t
    · exact ⟨t-(a+b), by omega, Or.inr (Or.inr (by omega))⟩
    by_cases hs' : a ≤ t
    · exact ⟨t-a, by omega, Or.inr (Or.inl (by omega))⟩
    · exact ⟨t, by omega, Or.inl rfl⟩

theorem absorb_offsets {k a b A t} (ha : a ≤ k) (hb : b ≤ k) :
    offsets k ((a,b)::A) t ↔ offsets (k+a+b) A t := by
  change offsets k ([(a,b)] ++ A) t ↔ _
  rw [offsets_append]
  simp only [absorb_interval ha hb, offsets_iff]
  constructor
  · rintro ⟨u,hu,v,hv,eq⟩
    exact ⟨v,hv,u,hu,by omega⟩
  · rintro ⟨v,hv,u,hu,eq⟩
    exact ⟨u,hu,v,hv,by omega⟩

theorem absorb_bad {k c a b A} (hk : 0 < k) (ha : a ≤ k) (hb : b ≤ k)
    (h : Bad k c ((a,b)::A)) : Bad (k+a+b) c A := by
  have eq : total k c ((a,b)::A) = total (k+a+b) c A := by
    simp only [total, weight]; omega
  rcases h with ⟨⟨hc,hpos,hcov⟩,ht⟩
  change k * 3^((a,b)::A).length + 4 ≤ total k c ((a,b)::A) at ht
  rw [eq, List.length_cons, Nat.pow_succ, Nat.mul_comm (3^A.length), ← Nat.mul_assoc] at ht
  have hK : (k+a+b)*3^A.length ≤ (k*3)*3^A.length :=
    Nat.mul_le_mul_right _ (by omega)
  refine ⟨⟨hc, fun p hp => hpos p (List.mem_cons_of_mem _ hp), ?_⟩, by unfold total at ht; omega⟩
  intro x hx hxt
  have hbnd : x ≤ total k c ((a,b)::A) := eq.symm ▸ hxt
  obtain ho | ho | ⟨t,ht',heq⟩ := hcov x hx hbnd
  · exact Or.inl (by omega)
  · obtain ⟨p,hp,hd⟩ := outside_iff.mp ho
    rcases List.mem_cons.mp hp with rfl | hp
    · simp only [diffs, List.mem_cons, List.not_mem_nil, or_false] at hd
      exact Or.inl (by omega)
    · exact Or.inr (Or.inl (outside_iff.mpr ⟨p,hp,hd⟩))
  · exact Or.inr (Or.inr ⟨t,(absorb_offsets ha hb).mp ht',heq⟩)

def ternaryArms : Nat → List Arm
  | 0 => []
  | n+1 => (3^n,3^n)::ternaryArms n

@[simp] theorem ternary_length (n : Nat) : (ternaryArms n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ternaryArms, ih]

theorem ternary_weight (n : Nat) : weight (ternaryArms n) + 1 = 3^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [ternaryArms, weight, Nat.pow_succ, Nat.mul_succ, Nat.mul_zero]; omega

theorem ternary_offsets (n t : Nat) : offsets 1 (ternaryArms n) t ↔ t < 3^n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    change offsets 1 ([(3^n,3^n)] ++ ternaryArms n) t ↔ _
    rw [offsets_append]
    simp only [offsets_iff (k := 1)] at ih
    have exactShift (v : Nat) : v ∈ shifts (ternaryArms n) ↔ v < 3^n := by
      rw [← ih]
      constructor
      · exact fun h => ⟨v,h,0,by decide,rfl⟩
      · rintro ⟨d,hd,i,hi,h⟩
        have : i = 0 := by omega
        simpa [h,this] using hd
    simp only [exactShift, offsets, Nat.pow_succ, Nat.mul_succ, Nat.mul_zero]
    constructor
    · rintro ⟨x,⟨u,hu,hx⟩,y,hy,eq⟩
      omega
    · intro ht
      have hp : 0 < 3^n := Nat.pow_pos (by decide)
      by_cases h₂ : 3^n+3^n ≤ t
      · exact ⟨3^n+3^n,⟨0,by decide,Or.inr (Or.inr (by omega))⟩,t-(3^n+3^n),by omega,by omega⟩
      by_cases h₁ : 3^n ≤ t
      · exact ⟨3^n,⟨0,by decide,Or.inr (Or.inl (by omega))⟩,t-3^n,by omega,by omega⟩
      · exact ⟨0,⟨0,by decide,Or.inl rfl⟩,t,Nat.lt_of_not_ge h₁,by omega⟩

theorem ternary_prefix_mem {n : Nat} (h : 2 ≤ n) :
    (1,1) ∈ ternaryArms n ∧ (3,3) ∈ ternaryArms n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn : 2 ≤ n
    · exact ⟨List.mem_cons_of_mem _ (ih hn).1,List.mem_cons_of_mem _ (ih hn).2⟩
    · have : n=1 := by omega
      subst n
      decide

theorem ternary_positive {n : Nat} {p : Arm} (h : p ∈ ternaryArms n) : 0 < p.1 ∧ 0 < p.2 := by
  induction n with
  | zero => simp [ternaryArms] at h
  | succ n ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · exact ⟨Nat.pow_pos (by decide),Nat.pow_pos (by decide)⟩
    · exact ih hm

theorem construction (n : Nat) (hn : 4 ≤ n) :
    ∃ c A, List.length A = n ∧ covers 1 c A ∧ c + weight A = 3^n + 3 := by
  refine ⟨4,ternaryArms n,ternary_length _,⟨by decide,fun _ => ternary_positive,?_⟩,?_⟩
  · intro x hx hS
    by_cases hxc : x < 4
    · apply Or.inr; apply Or.inl; apply outside_iff.mpr
      obtain ⟨h1,h3⟩ := ternary_prefix_mem (n := n) (by omega)
      if h : x = 3 then exact ⟨(3,3),h3,by simp [diffs,h]⟩
      else exact ⟨(1,1),h1,by simp [diffs]; omega⟩
    · exact Or.inr (Or.inr ⟨x-4,(ternary_offsets n _).mpr (by have := ternary_weight n; omega),by omega⟩)
  · have := ternary_weight n
    omega

theorem off_complement {k c A d} (hd : d ≤ total k c A)
    (h : outside A (total k c A-d)) :
    ∃ p ∈ A, c+(k-1)+weight (A.erase p) ≤ d := by
  obtain ⟨p,hp,hx⟩ := outside_iff.mp h
  have hw := weight_perm (List.perm_cons_erase hp)
  obtain ⟨a,b⟩ := p
  simp only [diffs, List.mem_cons, List.not_mem_nil, or_false] at hx
  refine ⟨(a,b),hp,?_⟩
  simp only [weight] at hw
  unfold total at *
  omega

theorem deficit_from_cover {k c A d} (hk : 0 < k) (h : covers k c A)
    (hd : d ≤ total k c A) (hx : k ≤ total k c A-d)
    (hoff : ∀ p ∈ A, d < c+(k-1)+weight (A.erase p)) :
    deficits k A d := by
  obtain hs | ho | hc := h.2.2 (total k c A-d) (by omega) (by unfold total at *; omega)
  · omega
  · obtain ⟨p,hp,hp'⟩ := off_complement hd ho
    exact False.elim (Nat.not_lt_of_ge hp' (hoff p hp))
  · exact centered_deficit hk hd hc

theorem offsets_below_labels {k A t}
    (h : offsets k A t) (hl : ∀ p ∈ A, t < p.1) : t < k := by
  induction A generalizing t with
  | nil => exact h
  | cons p A ih =>
    obtain ⟨a,b⟩ := p
    obtain ⟨u,hu,he⟩ := h
    have h₁ := hl (a,b) (by simp)
    rcases he with rfl | he | he
    · exact ih hu (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    · exact False.elim (by dsimp at h₁; omega)
    · exact False.elim (by dsimp at h₁; omega)

theorem deficits_find {k A t} (ht : k ≤ t) (h : deficits k A t) :
    ∃ p ∈ A, p.2 ≤ t := by
  by_cases hn : ∃ p ∈ A, p.2 ≤ t
  · exact hn
  · simp only [not_exists, not_and, Nat.not_le] at hn
    exact False.elim (Nat.not_lt_of_ge ht (offsets_below_labels h (by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact hn q hq)))

theorem low_outside {k c A j} (hk : 0 < k) (h : covers k c A)
    (ht : c+k+j ≤ total k c A) (hl : ∀ p ∈ A, k+j < p.1) :
    outside A (c+k+j) := by
  obtain hs | ho | ⟨t,hc,heq⟩ := h.2.2 (c+k+j) (by omega) ht
  · omega
  · exact ho
  · have hj : t = k+j := by omega
    subst t
    obtain ⟨d,hd,i,hi,he⟩ := offsets_iff.mp hc
    have shift_large : ∀ B, d ∈ shifts B → (∀ p ∈ B, k+j < p.1) → d = 0 ∨ k+j < d := by
      intro B
      suffices aux : ∀ v, v ∈ shifts B → (∀ p ∈ B, k+j < p.1) → v = 0 ∨ k+j < v from aux d
      induction B with
      | nil => simp [shifts]
      | cons p B ih =>
        intro v hv hB
        obtain ⟨x,hx,y,hy,rfl⟩ := mem_shifts_cons.mp hv
        have hp := hB p (by simp)
        simp only [choices, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · simpa only [Nat.zero_add] using ih y hy (fun p hp => hB p (List.mem_cons_of_mem _ hp))
        · exact Or.inr (by omega)
        · exact Or.inr (by omega)
    rcases shift_large A hd hl with hh | hh <;> omega


theorem single_loss {k c A p d} (bad : Bad k c A) (hp : p ∈ A)
    (hd : d ∈ diffs p) (hk : d ≤ k) :
    (k-d)*3^(A.erase p).length + 4 ≤ c-1 + 3*A.length := by
  obtain ⟨u,hu⟩ := one_pair hd
  have perm := List.perm_cons_erase hp
  have h := loss_bound (A := [p]) (B := A.erase p) ((bad_perm perm).mp bad) hu (by omega) (by omega)
  simpa only [List.cons_append, List.nil_append, ← perm.length_eq,
    Nat.add_sub_cancel_left] using h

def dist (x y : Nat) : Nat := (x-y)+(y-x)

theorem double_loss {k c A p q x y} (bad : Bad k c A) (hp : p ∈ A)
    (hq : q ∈ A.erase p) (hx : x ∈ diffs p) (hy : y ∈ diffs q) (hk : dist x y ≤ k) :
    (k-dist x y)*3^((A.erase p).erase q).length + 4 ≤ c-1 + 3*A.length := by
  obtain ⟨u,v,hu,eq⟩ := two_pair hx hy
  have perm := (List.perm_cons_erase hp).trans ((List.perm_cons_erase hq).cons p)
  have hbad := (bad_perm perm).mp bad
  have len : A.length = ([p,q] ++ (A.erase p).erase q).length := perm.length_eq
  simp only [dist] at hk ⊢
  cases Nat.le_total u v with
  | inl h =>
    have hgap : v-u = (x-y)+(y-x) := by omega
    have res := loss_bound (A := [p,q]) (B := (A.erase p).erase q) hbad hu (by omega) h
    rwa [hgap, ← len] at res
  | inr h =>
    have hgap : u-v = (x-y)+(y-x) := by omega
    have res := loss_bound (A := [p,q]) (B := (A.erase p).erase q) hbad (pair_symm hu) (by omega) h
    rwa [hgap, ← len] at res

theorem pow_two (n : Nat) (h : 2 ≤ n) : 3*(n+1) ≤ 3^n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn : 2 ≤ n
    · have hh := ih hn
      simp only [Nat.pow_succ, Nat.mul_succ, Nat.mul_zero]
      omega
    · have : n = 1 := by omega
      subst n
      decide

theorem pow_one (n : Nat) (h : 1 ≤ n) : n+2 ≤ 3^n := by
  by_cases hn : 2 ≤ n
  · have := pow_two n hn
    omega
  · have : n = 1 := by omega
    subst n
    decide

theorem pow_three (n : Nat) (h : 3 ≤ n) : 3*(n+2) ≤ 3^n := by
  cases n with
  | zero => omega
  | succ n =>
    have := pow_two n (by omega)
    simp only [Nat.pow_succ, Nat.mul_succ, Nat.mul_zero]
    omega

theorem diff_ge {k c A} (hc : c ≤ 4) (hr : 3 ≤ A.length) (bad : Bad k c A)
    {p d} (hp : p ∈ A) (hd : d ∈ diffs p) : k ≤ d := by
  apply Nat.le_of_not_gt
  intro hdk
  have len := (List.perm_cons_erase hp).length_eq
  simp only [List.length_cons] at len
  have hpow := pow_two (A.erase p).length (by omega)
  have hl := single_loss bad hp hd (by omega)
  have hm := Nat.le_mul_of_pos_left (3^(A.erase p).length) (by omega : 0 < k-d)
  omega

theorem diff_ge_two {k c A} (hc : c ≤ 4) (hr : A.length = 2) (bad : Bad k c A)
    {p d} (hp : p ∈ A) (hd : d ∈ diffs p) : k-1 ≤ d := by
  apply Nat.le_of_not_gt
  intro hdk
  have len : (A.erase p).length = 1 := by simp [hp,hr]
  have hl := single_loss bad hp hd (by omega)
  rw [len] at hl
  omega

def Spaced (g : Nat) (A : List Arm) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A.erase p, ∀ d ∈ diffs p, ∀ e ∈ diffs q, g ≤ dist d e

theorem spaced_ge {k c A} (hc : c ≤ 4) (hr : 3 ≤ A.length) (bad : Bad k c A) :
    Spaced (k-2) A := by
  intro p hp q hq d hd e he
  apply Nat.le_of_not_gt
  intro hde
  have len₁ := (List.perm_cons_erase hp).length_eq
  have len₂ := (List.perm_cons_erase hq).length_eq
  simp only [List.length_cons] at len₁ len₂
  have hpow := pow_one ((A.erase p).erase q).length (by omega)
  have hl := double_loss bad hp hq hd he (by omega)
  have hm := Nat.mul_le_mul_right (3^((A.erase p).erase q).length) (by omega : 3 ≤ k-dist d e)
  omega

theorem spaced_two {k c A} (hc : c ≤ 4) (hr : A.length = 2) (bad : Bad k c A) :
    Spaced (k-5) A := by
  intro p hp q hq d hd e he
  apply Nat.le_of_not_gt
  intro hde
  have len₁ := (List.perm_cons_erase hp).length_eq
  have len₂ := (List.perm_cons_erase hq).length_eq
  have len : ((A.erase p).erase q).length = 0 := by simp only [List.length_cons] at *; omega
  have hl := double_loss bad hp hq hd he (by omega)
  simp only [len, Nat.pow_zero, Nat.mul_one] at hl
  omega

theorem outer_eq_of_center_one {k A p} (hr : 2 ≤ A.length) (bad : Bad k 1 A)
    (hp : p ∈ A) (hb : p.2 ≤ k) : p.2 = k := by
  by_cases hr' : A.length = 2
  · have len : (A.erase p).length = 1 := by simp [hp,hr']
    have h := single_loss bad hp (by simp [diffs] : p.2 ∈ diffs p) hb
    rw [len,hr'] at h
    omega
  · have := diff_ge (by decide) (by omega) bad hp (by simp [diffs] : p.2 ∈ diffs p)
    omega

theorem interval_step {k c g A} (hk : 9 ≤ k) (hc : c ≤ 4) (hr : 2 ≤ A.length)
    (hg : 6 < g) (hkg : k < 2*g) (bad : Bad k c A)
    (hmin : ∀ p ∈ A, ∀ d ∈ diffs p, k-1 ≤ d) (hsep : Spaced g A) :
    ∃ p ∈ A, p.1 ≤ k ∧ p.2 ≤ k := by
  have tailWeight (p : Arm) (hp : p ∈ A) : 2*(k-1) ≤ weight (A.erase p) := by
    have eq := (List.perm_cons_erase hp).length_eq
    cases he : A.erase p with
    | nil => simp [he] at eq; omega
    | cons q B =>
      have hq : q ∈ A := List.mem_of_mem_erase (he ▸ List.mem_cons_self)
      have h₁ := hmin q hq q.1 (by simp [diffs])
      have h₂ := hmin q hq q.2 (by simp [diffs])
      have hw := weight_ge (A := A.erase p) (p := q) (by rw [he]; simp)
      rw [he] at hw
      cases q
      simp only [weight] at *
      omega
  have hW : 4*(k-1) ≤ weight A := by
    cases hA : A with
    | nil => simp [hA] at hr
    | cons p B =>
      have hp : p ∈ A := by rw [hA]; simp
      have e := weight_perm (List.perm_cons_erase hp)
      have h := tailWeight p hp
      have h₁ := hmin p hp p.1 (by simp [diffs])
      have h₂ := hmin p hp p.2 (by simp [diffs])
      have e' : weight A = p.1 + p.2 + weight (A.erase p) := by
        rw [e]
        rfl
      rw [← hA]
      omega
  have central (d : Nat) (hd : d ≤ 2*k) : deficits k A d := by
    apply deficit_from_cover (by omega) bad.1 (by unfold total; omega) (by unfold total; omega)
    intro p hp
    have := tailWeight p hp
    have := bad.1.1
    omega
  obtain ⟨p,hp,hb⟩ := deficits_find (Nat.le_refl k) (central k (by omega))
  have hbmin := hmin p hp p.2 (by simp [diffs])
  have localOnly (q : Arm) (hq : q ∈ A) (d : Nat) (hd : d ∈ diffs q)
      (hl : d ≤ k+5) : q = p := by
    by_cases eq : q = p
    · exact eq
    · have hm := hmin q hq d hd
      have hs := hsep p hp q ((List.mem_erase_of_ne eq).mpr hq) p.2 (by simp [diffs]) d hd
      unfold dist at hs
      omega
  by_cases hsmall : ∃ q ∈ A, q.1 ≤ k
  · obtain ⟨q,hq,ha⟩ := hsmall
    have eq := localOnly q hq q.1 (by simp [diffs]) (by omega)
    exact ⟨p,hp,eq ▸ ha,hb⟩
  · simp only [not_exists, not_and, Nat.not_le] at hsmall
    have hs := hsmall p hp
    have hNear (j : Nat) (hj : j ≤ 1) (hl : ∀ q ∈ A, k+j < q.1) :
        p.1 = c+k+j := by
      obtain ⟨q,hq,hd⟩ := outside_iff.mp (low_outside (by omega) bad.1
        (k := k) (c := c) (A := A) (j := j) (by unfold total; omega) hl)
      have eq := localOnly q hq (c+k+j) hd (by omega)
      subst q
      simp only [diffs, List.mem_cons, List.not_mem_nil, or_false] at hd
      have := bad.1.1
      omega
    have ha := hNear 0 (by decide) (by simpa using hsmall)
    have hc1 : c = 1 := by
      have := bad.1.1
      by_cases hc' : 2 ≤ c
      · have hs' (q : Arm) (hq : q ∈ A) : k+1 < q.1 := by
          by_cases h : q.1 ≤ k+5
          · have eq := localOnly q hq q.1 (by simp [diffs]) h
            subst q
            omega
          · omega
        have := hNear 1 (by decide) hs'
        omega
      · omega
    subst c
    have hb' := outer_eq_of_center_one hr bad hp hb
    have hOther (q : Arm) (hq : q ∈ A.erase p) : 2*k < q.2 := by
      have h₁ := hsep p hp q hq p.1 (by simp [diffs]) q.2 (by simp [diffs])
      have h₂ := hsep p hp q hq (p.1+p.2) (by simp [diffs]) q.2 (by simp [diffs])
      have hmin' := hmin q (List.mem_of_mem_erase hq) q.2 (by simp [diffs])
      unfold dist at *
      omega
    have h2 := central (2*k) (by omega)
    have hp' : offsets k ((p::A.erase p).map swapArm) (2*k) :=
      offsets_iff.mpr (by
        obtain ⟨v,hv,i,hi,eq⟩ := offsets_iff.mp h2
        exact ⟨v,(shifts_perm ((List.perm_cons_erase hp).map swapArm)).mp hv,i,hi,eq⟩)
    obtain ⟨u,hu,he⟩ := (show ∃ u, offsets k ((A.erase p).map swapArm) u ∧
      (2*k = u ∨ 2*k = u+p.2 ∨ 2*k = u+p.2+p.1) from by cases p; exact hp')
    have hu' : u ≤ 2*k := by omega
    have hlt := offsets_below_labels hu (by
      intro q hq
      obtain ⟨r,hr,eq⟩ := List.mem_map.mp hq
      rw [← eq]
      have := hOther r hr
      change u < r.2
      omega)
    omega

theorem advance_interval (k c : Nat) (A : List Arm) (hk : 9 ≤ k) (hc : c ≤ 4)
    (hr : 3 ≤ A.length) (bad : Bad k c A) :
    ∃ B : List Arm, B.length + 1 = A.length ∧ Bad (3*k) c B := by
  obtain ⟨p,hp,ha,hb⟩ := interval_step (g := k-2) hk hc (by omega) (by omega) (by omega)
    bad (fun p hp d hd => Nat.le_trans (by omega) (diff_ge hc hr bad hp hd)) (spaced_ge hc hr bad)
  obtain ⟨a,b⟩ := p
  have ha' := diff_ge hc hr bad hp (by simp [diffs] : a ∈ diffs (a,b))
  have hb' := diff_ge hc hr bad hp (by simp [diffs] : b ∈ diffs (a,b))
  have perm := List.perm_cons_erase hp
  have step := absorb_bad (by omega) ha hb ((bad_perm perm).mp bad)
  change a ≤ k at ha
  change b ≤ k at hb
  have e : k+a+b = 3*k := by omega
  exact ⟨A.erase (a,b),perm.length_eq.symm,e ▸ step⟩

theorem advance_two (k c : Nat) (A : List Arm) (hk : 81 ≤ k) (hc : c ≤ 4)
    (hr : A.length = 2) (bad : Bad k c A) :
    ∃ K, ∃ B : List Arm, 3*k-2 ≤ K ∧ K ≤ 3*k ∧ B.length = 1 ∧ Bad K c B := by
  obtain ⟨p,hp,ha,hb⟩ := interval_step (g := k-5) (by omega) hc (by omega) (by omega) (by omega)
    bad (fun p hp d hd => diff_ge_two hc hr bad hp hd) (spaced_two hc hr bad)
  obtain ⟨a,b⟩ := p
  have ha' := diff_ge_two hc hr bad hp (by simp [diffs] : a ∈ diffs (a,b))
  have hb' := diff_ge_two hc hr bad hp (by simp [diffs] : b ∈ diffs (a,b))
  have perm := List.perm_cons_erase hp
  have step := absorb_bad (by omega) ha hb ((bad_perm perm).mp bad)
  change a ≤ k at ha
  change b ≤ k at hb
  exact ⟨k+a+b,A.erase (a,b),by omega,by omega,by simp [hp,hr],step⟩

theorem last_arm (k c : Nat) (A : List Arm) (hk : 9 ≤ k) (hc : c ≤ 4)
    (hr : A.length = 1) : ¬ Bad k c A := by
  intro bad
  obtain ⟨⟨a,b⟩,rfl⟩ := List.length_eq_one_iff.mp hr
  have hbad := bad.2
  change k*3+4 ≤ total k c [(a,b)] at hbad
  have hraw := raw_count bad.1
  change total k c [(a,b)] ≤ c-1 + k*3 + 3 at hraw
  have hc2 : 2 ≤ c := by omega
  have hmin (d : Nat) (hd : d ∈ diffs (a,b)) : k-2 ≤ d := by
    apply Nat.le_of_not_gt
    intro h
    have hh := single_loss bad (p := (a,b)) (by simp) hd (by omega)
    simp at hh
    omega
  have ha₀ := hmin a (by simp [diffs])
  have hb₀ := hmin b (by simp [diffs])
  have hkDef : deficits k [(a,b)] k := by
    apply deficit_from_cover (by omega) bad.1 (by unfold total; simp [weight]; omega)
      (by unfold total; simp [weight]; omega)
    intro p hp
    have := hc2
    omega
  obtain ⟨p,hp,hb⟩ := deficits_find (Nat.le_refl k) hkDef
  simp only [List.mem_singleton] at hp
  subst p
  change b ≤ k at hb
  have ha : a ≤ k := by
    apply Nat.le_of_not_gt
    intro ha
    have outsideAt (j : Nat) (hj : j ≤ 1) (haj : k+j < a) :
        c+k+j = a := by
      have hh := low_outside (k := k) (c := c) (A := [(a,b)]) (j := j)
        (by omega) bad.1 (by unfold total; simp [weight]; omega)
        (by intro p hp; simp only [List.mem_singleton] at hp; subst p; exact haj)
      simp only [outside_iff, exists_eq_left, diffs, List.mem_cons,
        List.not_mem_nil, or_false] at hh
      omega
    have h₀ := outsideAt 0 (by decide) (by omega)
    have h₁ := outsideAt 1 (by decide) (by omega)
    omega
  unfold total at hbad
  simp only [weight, Nat.add_zero] at hbad
  omega

end Spider
