import Hks.Local

/-! Existence and composition of tilings, and desubstitution of points. -/

namespace HKS.Proof
open HKS

theorem tile_of_mono {κ : ℤ → ℤ} (hm : StrictMono κ) (c : ℤ) : ∃ k, κ k ≤ c ∧ c < κ (k + 1) := by
  have up : ∀ n : ℕ, κ 0 + n ≤ κ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => have := hm (show (n : ℤ) < n + 1 by omega); push_cast; omega
  have dn : ∀ n : ℕ, κ (-n) ≤ κ 0 - n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => have := hm (show (-(n + 1 : ℤ)) < -n by omega); push_cast; omega
  obtain ⟨k, hk, hmax⟩ := Int.exists_greatest_of_bdd (P := fun k => κ k ≤ c)
    ⟨(c - κ 0).toNat, fun z hz => by
      by_contra hlt
      push Not at hlt
      have h1 := up (c - κ 0).toNat
      have h2 := hm hlt
      omega⟩
    ⟨-(κ 0 - c).toNat, by have := dn (κ 0 - c).toNat; omega⟩
  refine ⟨k, hk, ?_⟩
  by_contra hlt
  push Not at hlt
  have := hmax (k + 1) hlt
  omega

/-- Cut positions with prescribed gaps. -/
theorem exists_cuts (g : ℤ → ℕ) (c : ℤ) : ∃ κ : ℤ → ℤ, κ 0 = c ∧ ∀ k, κ (k + 1) = κ k + g k := by
  let E : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p => (p.1 + 1, p.2 + g p.1)
      invFun := fun p => (p.1 - 1, p.2 - g (p.1 - 1))
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have st : ∀ k : ℤ, (E ^ (k + 1)) (0, c) = E ((E ^ k) (0, c)) := by
    intro k
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
  have fst : ∀ k : ℤ, ((E ^ k) (0, c)).1 = k := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih => rw [st]; change ((E ^ (n : ℤ)) (0, c)).1 + 1 = _; rw [ih]
    | pred n ih =>
      have := st (-n - 1)
      rw [sub_add_cancel] at this
      rw [this] at ih
      change ((E ^ (-(n : ℤ) - 1)) (0, c)).1 + 1 = _ at ih
      omega
  refine ⟨fun k => ((E ^ k) (0, c)).2, by simp, fun k => ?_⟩
  simp only [st]
  change ((E ^ k) (0, c)).2 + g ((E ^ k) (0, c)).1 = _
  rw [fst]

theorem B1_imgExists :
    ∀ (α β : Type) (φ : α → List β) (y : ℤ → α) (c : ℤ), (∀ l, φ l ≠ []) →
      ∃ x κ, κ 0 = c ∧ Img φ y x κ := by
  intro α β φ y c ne
  obtain ⟨κ, h0, st⟩ := exists_cuts (fun k => (φ (y k)).length) c
  have hm : StrictMono κ := by
    apply strictMono_int_of_lt_succ
    intro k
    have := List.length_pos_iff.2 (ne (y k))
    rw [st]; omega
  choose t ht1 ht2 using tile_of_mono hm
  let b : β := (φ (y 0)).head (ne _)
  refine ⟨fun p => ((φ (y (t p)))[(p - κ (t p)).toNat]?).getD b, κ, h0, ⟨st, ?_⟩⟩
  intro k
  rw [seg_eq_list]
  intro j hj
  have ek : t (κ k + j) = k := by
    have a1 := ht1 (κ k + j)
    have a2 := ht2 (κ k + j)
    have s := st k
    have b1 := hm.lt_iff_lt.1 (lt_of_le_of_lt a1 (by rw [s]; omega : κ k + j < κ (k + 1)))
    have b2 := hm.lt_iff_lt.1 (lt_of_le_of_lt (by omega : κ k ≤ κ k + j) a2)
    omega
  simp only [ek]
  have : (κ k + (j : ℤ) - κ k).toNat = j := by omega
  rw [this, List.getElem?_eq_getElem hj, Option.getD_some]

theorem B2_imgComp :
    ∀ (α β γ : Type) (φ : α → List β) (ψ : β → List γ) y z x κ κ',
      Img φ y z κ → Img ψ z x κ' → Img (fun l => (φ l).flatMap ψ) y x (κ' ∘ κ) := by
  intro α β γ φ ψ y z x κ κ' I I'
  have w := fun c => I'.window (κ c) (φ (y c)).length
  simp only [I.read] at w
  refine ⟨fun c => ?_, fun c => (w c).2⟩
  simp only [Function.comp]
  rw [I.step, (w c).1]

variable {β : Type} {C : List β → Prop}

/-- Two tilings by a local rule that read the same letters have the same tiles there. -/
theorem Local.agree {α : Type} {φ : α → List β} (L : Local φ C)
    {y y' : ℤ → α} {x x' : ℤ → β} {κ κ' : ℤ → ℤ} (I : Img φ y x κ) (I' : Img φ y' x' κ')
    (c c' t : ℤ) (n : ℕ) (hx : ∀ j, κ c - 2 ≤ j → j < κ (c + n) + 2 → x j = x' (j + t))
    (h0 : κ' c' = κ c + t) :
    ∀ k : ℕ, k ≤ n → κ' (c' + k) = κ (c + k) + t ∧ ∀ j : ℕ, j < k → y' (c' + j) = y (c + j) := by
  have m := I.strictMono L.ne
  have m' := I'.strictMono L.ne
  have tr : ∀ p, κ c ≤ p → p ≤ κ (c + n) → ((∃ k, κ k = p) ↔ ∃ k, κ' k = p + t) := by
    intro p h1 h2
    rw [L.cut _ _ _ I, L.cut _ _ _ I']
    have : seg x (p - 2) 4 = seg x' (p + t - 2) 4 := by
      rw [seg_eq_iff]
      intro k hk
      rw [hx _ (by omega) (by omega)]
      congr 1; ring
    rw [this]
  intro k
  induction k with
  | zero => intro _; simpa using h0
  | succ k ih =>
    intro hk
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have lo : κ c ≤ κ (c + k) := m.monotone (by omega)
    have lt1 : κ (c + k) < κ (c + k + 1) := m (by omega)
    have hi : κ (c + k + 1) ≤ κ (c + n) := m.monotone (by omega)
    have lt1' : κ' (c' + k) < κ' (c' + k + 1) := m' (by omega)
    obtain ⟨j, hj⟩ := (tr _ (by omega) hi).1 ⟨_, rfl⟩
    have jb : c' + k < j := m'.lt_iff_lt.1 (by omega)
    have le1 : κ' (c' + k + 1) ≤ κ (c + k + 1) + t := by rw [← hj]; exact m'.monotone (by omega)
    obtain ⟨i, hi'⟩ := (tr (κ' (c' + k + 1) - t) (by omega) (by omega)).2 ⟨_, by ring⟩
    have ib : c + k < i := m.lt_iff_lt.1 (by omega)
    have le2 : κ (c + k + 1) ≤ κ i := m.monotone (by omega)
    have E : κ' (c' + k + 1) = κ (c + k + 1) + t := by omega
    push_cast
    rw [← add_assoc, ← add_assoc]
    refine ⟨E, fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
    · exact ih2 j h
    · apply L.inj
      have s := I.step (c + j)
      have s' := I'.step (c' + j)
      have hl : (φ (y' (c' + j))).length = (φ (y (c + j))).length := by omega
      rw [← I'.read, ← I.read, hl, eq_comm, seg_eq_iff]
      intro q hq
      rw [hx _ (by omega) (by omega), ih1]
      congr 1; ring

/-- A window of `x` found inside a finite image, placed inside a two-sided tiling. -/
theorem embed {φ : Y → List β} (ne : ∀ l, φ l ≠ []) (x : ℤ → β) (c : ℤ) (n : ℕ) (v : List Y)
    (hv : seg x c n <:+: v.flatMap φ) :
    ∃ y' x' κ' t, Img φ y' x' κ' ∧ (∀ j, c ≤ j → j < c + n → x j = x' (j + t)) ∧
      κ' 0 = 0 ∧ seg y' 0 v.length = v ∧ 0 ≤ c + t ∧ c + n + t ≤ κ' v.length := by
  obtain ⟨r, s, hrs⟩ := hv
  obtain ⟨x', κ', h0, I⟩ := B1_imgExists _ _ φ (fun k => v.getD k.toNat .i) 0 ne
  have hy : seg (fun k : ℤ => v.getD k.toNat .i) 0 v.length = v := by
    rw [seg_eq_list]; intro k hk; simp [hk]
  obtain ⟨w1, w2⟩ := I.window 0 v.length
  rw [hy, h0] at w1 w2
  have hlen := congrArg List.length hrs
  simp only [List.length_append, seg_length] at hlen
  refine ⟨_, x', κ', r.length - c, I, ?_, h0, hy, by omega, ?_⟩
  · intro j h1 h2
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j - c by omega)
    have w3 := (seg_eq_list x' 0 _).1 w2 (r.length + d) (by omega)
    have e1 : j + (r.length - c) = 0 + ((r.length + d : ℕ) : ℤ) := by push_cast; omega
    rw [e1, w3]
    simp only [← hrs]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left, seg_getElem]
    congr 1; omega
  · rw [zero_add] at w1; rw [w1]; omega

/-- Desubstitution: a point whose windows all lie in images of legal words is itself an image. -/
theorem Local.lift {φ : Y → List β} (L : Local φ C) (hM : ∀ l, (φ l).length ≤ 17) (x : ℤ → β)
    (F : ∀ c n, ∃ v, Legal h v ∧ seg x c n <:+: v.flatMap φ) :
    ∃ y κ, Pt h y ∧ Img φ y x κ := by
  classical
  let S : ℤ → Prop := fun c => C (seg x (c - 2) 4)
  -- transfer of the cut test to an embedded window
  have loc : ∀ c : ℤ, ∃ y' x' κ' t, Img φ y' x' κ' ∧
      (∀ j, c - 40 ≤ j → j < c + 40 → x j = x' (j + t)) ∧
      ∀ p, c - 38 ≤ p → p ≤ c + 38 → (S p ↔ ∃ k, κ' k = p + t) := by
    intro c
    obtain ⟨v, -, hv⟩ := F (c - 40) 80
    obtain ⟨y', x', κ', t, I, hx, -⟩ := embed L.ne x _ _ v hv
    have hx' : ∀ j, c - 40 ≤ j → j < c + 40 → x j = x' (j + t) :=
      fun j h1 h2 => hx j h1 (by push_cast; omega)
    refine ⟨y', x', κ', t, I, hx', ?_⟩
    intro p h1 h2
    rw [L.cut _ _ _ I]
    have : seg x (p - 2) 4 = seg x' (p + t - 2) 4 := by
      rw [seg_eq_iff]; intro k hk
      rw [hx' _ (by omega) (by omega)]; congr 1; ring
    change C _ ↔ _
    rw [this]
  have nxt : ∀ c, S c → ∃ l, seg x c (φ l).length = φ l ∧ S (c + (φ l).length) ∧
      ∀ p, c < p → p < c + (φ l).length → ¬ S p := by
    intro c hc
    obtain ⟨y', x', κ', t, I, hx, hS⟩ := loc c
    have m := I.strictMono L.ne
    obtain ⟨k, hk⟩ := (hS c (by omega) (by omega)).1 hc
    have b := hM (y' k)
    have s := I.step k
    refine ⟨y' k, ?_, ?_, ?_⟩
    · rw [← I.read k, seg_length, seg_eq_iff]
      intro j hj
      rw [hx _ (by omega) (by omega), hk]; congr 1; ring
    · exact (hS _ (by omega) (by omega)).2 ⟨k + 1, by omega⟩
    · intro p h1 h2 hp
      obtain ⟨j, hj⟩ := (hS p (by omega) (by omega)).1 hp
      have a := m.lt_iff_lt.1 (show κ' k < κ' j by omega)
      have b := m.lt_iff_lt.1 (show κ' j < κ' (k + 1) by omega)
      omega
  have prv : ∀ c, S c → ∃ p, p < c ∧ S p := by
    intro c hc
    obtain ⟨y', x', κ', t, I, hx, hS⟩ := loc c
    obtain ⟨k, hk⟩ := (hS c (by omega) (by omega)).1 hc
    have b := hM (y' (k - 1))
    have s := I.step (k - 1)
    rw [sub_add_cancel] at s
    have pos := List.length_pos_iff.2 (L.ne (y' (k - 1)))
    exact ⟨κ' (k - 1) - t, by omega, (hS _ (by omega) (by omega)).2 ⟨k - 1, by ring⟩⟩
  have one : ∃ c, S c := by
    obtain ⟨y', x', κ', t, I, hx, hS⟩ := loc 0
    obtain ⟨k, h1, h2⟩ := I.tile L.ne t
    have b := hM (y' k)
    have s := I.step k
    exact ⟨κ' k - t, (hS _ (by omega) (by omega)).2 ⟨k, by ring⟩⟩
  have : Inhabited Y := ⟨.i⟩
  choose! l hl1 hl2 hl3 using nxt
  have pos : ∀ q, 0 < (φ q).length := fun q => List.length_pos_iff.2 (L.ne q)
  let N : {c // S c} → {c // S c} := fun c => ⟨c.1 + (φ (l c.1)).length, hl2 _ c.2⟩
  have inj : Function.Injective N := by
    have aux : ∀ a b : {c // S c}, N a = N b → ¬ a.1 < b.1 := by
      intro a b hab hlt
      have h1 : a.1 + ((φ (l a.1)).length : ℤ) = b.1 + (φ (l b.1)).length := congrArg Subtype.val hab
      have := pos (l b.1)
      exact hl3 a.1 a.2 b.1 hlt (by omega) b.2
    intro a b hab
    have h1 := aux a b hab
    have h2 := aux b a hab.symm
    exact Subtype.ext (by omega)
  have sur : Function.Surjective N := by
    rintro ⟨c, hc⟩
    obtain ⟨p, hp, hmax⟩ := Int.exists_greatest_of_bdd (P := fun p => p < c ∧ S p)
      ⟨c, fun z hz => hz.1.le⟩ (prv c hc)
    refine ⟨⟨p, hp.2⟩, Subtype.ext ?_⟩
    change p + ((φ (l p)).length : ℤ) = c
    have h1 := pos (l p)
    have h2 := hl2 p hp.2
    rcases lt_trichotomy (p + ((φ (l p)).length : ℤ)) c with h | h | h
    · have := hmax _ ⟨h, h2⟩; omega
    · exact h
    · exact absurd hc (hl3 p hp.2 c hp.1 h)
  let E := Equiv.ofBijective N ⟨inj, sur⟩
  obtain ⟨c0, hc0⟩ := one
  let κ : ℤ → ℤ := fun k => ((E ^ k) ⟨c0, hc0⟩).1
  have st : ∀ k, κ (k + 1) = κ k + (φ (l (κ k))).length := by
    intro k
    change ((E ^ (k + 1)) ⟨c0, hc0⟩).1 = _
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    rfl
  have I : Img φ (fun k => l (κ k)) x κ := ⟨st, fun k => hl1 _ ((E ^ k) ⟨c0, hc0⟩).2⟩
  refine ⟨_, κ, ?_, I⟩
  intro c n
  have m := I.strictMono L.ne
  have mm : κ c ≤ κ (c + n) := m.monotone (by omega)
  obtain ⟨v, hv, hs⟩ := F (κ c - 2) ((κ (c + n) - κ c).toNat + 4)
  obtain ⟨y', x', κ', t, I', hx, h0, hy, b1, b2⟩ := embed L.ne x _ _ v hs
  have hx' : ∀ j, κ c - 2 ≤ j → j < κ (c + n) + 2 → x j = x' (j + t) :=
    fun j h1 h2 => hx j h1 (by push_cast; omega)
  have m' := I'.strictMono L.ne
  obtain ⟨c', hc'⟩ : ∃ c', κ' c' = κ c + t := by
    rw [L.cut _ _ _ I']
    have h1 := (L.cut _ _ _ I (κ c)).1 ⟨c, rfl⟩
    have : seg x (κ c - 2) 4 = seg x' (κ c + t - 2) 4 := by
      rw [seg_eq_iff]; intro k hk
      rw [hx' _ (by omega) (by omega)]; congr 1; ring
    rwa [← this]
  obtain ⟨a1, a2⟩ := L.agree I I' c c' t n hx' hc' n le_rfl
  have c0' : 0 ≤ c' := by
    by_contra hneg
    have := m' (show c' < 0 by omega)
    omega
  have c1' : c' + n ≤ v.length := by
    by_contra hneg
    have := m' (show (v.length : ℤ) < c' + n by omega)
    omega
  have sub : seg (fun k => l (κ k)) c n <:+: v := by
    have e1 : seg (fun k => l (κ k)) c n = seg y' c' n := by
      rw [seg_eq_iff]; intro k hk; exact (a2 k hk).symm
    obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le c0'
    have := seg_infix y' 0 v.length d n (by omega)
    rw [hy, zero_add] at this
    rw [e1]; exact this
  obtain ⟨N0, l0, r, s, e⟩ := hv
  obtain ⟨r', s', e'⟩ := sub
  exact ⟨N0, l0, r ++ r', s' ++ s, by rw [e, ← e']; simp⟩

/-- Every legal `h`-word lies in the image of a legal word. -/
theorem legalH_up (w : List Y) (hw : Legal h w) : ∃ v, Legal h v ∧ w <:+: v.flatMap h := by
  obtain ⟨n, l, r, t, e⟩ := hw
  cases n with
  | succ n =>
    rw [iterSucc] at e
    exact ⟨it h n l, ⟨n, l, [], [], by simp⟩, r, t, e.symm⟩
  | zero =>
    have : ∃ l', l ∈ h l' := by
      cases l
      · exact ⟨.i, by decide⟩
      · exact ⟨.i, by decide⟩
      · exact ⟨.i, by decide⟩
      · exact ⟨.j, by decide⟩
    obtain ⟨l', hl'⟩ := this
    obtain ⟨s1, s2, hs⟩ := List.append_of_mem hl'
    refine ⟨[l'], ⟨0, l', [], [], rfl⟩, s1 ++ r, t ++ s2, ?_⟩
    simp only [it] at e
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hs]
    calc s1 ++ r ++ w ++ (t ++ s2) = s1 ++ (r ++ w ++ t) ++ s2 := by simp
      _ = _ := by rw [← e]; simp

theorem B6_liftH : ∀ x, Pt h x → ∃ y κ, Pt h y ∧ Img h y x κ := fun x hx =>
  h_local.lift (by intro l; cases l <;> decide) x fun c n => legalH_up _ (hx c n)

end HKS.Proof
