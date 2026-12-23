import Hks.Tiling

/-! Rules whose tilings can be read off locally, and reflections. -/

namespace HKS.Proof
open HKS

/-- The cuts of any tiling by `φ` are the places where a four-letter window passes the test `C`. -/
structure Local {α β : Type} (φ : α → List β) (C : List β → Prop) : Prop where
  ne : ∀ l, φ l ≠ []
  inj : Function.Injective φ
  cut : ∀ y x κ, Img φ y x κ → ∀ c, (∃ k, κ k = c) ↔ C (seg x (c - 2) 4)

theorem h_local : Local h (fun w => w = [.i, .j, .j, .i]) where
  ne := h_ne
  inj := by intro l l'; cases l <;> cases l' <;> decide
  cut := B4_cutH

theorem cutE_words : ∀ l m : Y, ∀ d : ℕ, d < (e m).length →
    (((e l ++ e m)[(e l).length + d - 1]? ≠ some X.v ∧ (e l ++ e m)[(e l).length + d]? ≠ some X.v)
      ↔ d = 0) := by
  intro l m d hd
  have hd' : d < 4 := lt_of_lt_of_le hd (by cases m <;> decide)
  interval_cases d <;> cases l <;> cases m <;> first | (exact absurd hd (by decide)) | decide

theorem B3_cutE :
    ∀ y x κ, Img e y x κ → ∀ c, (∃ k, κ k = c) ↔ x (c - 1) ≠ .v ∧ x c ≠ .v := by
  intro y x κ I c
  obtain ⟨k, h1, h2⟩ := I.tile e_ne c
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ c - κ k by omega)
  have hlt : d < (e (y k)).length := by have := I.step k; omega
  have hp := List.length_pos_iff.2 (e_ne (y (k - 1)))
  have s : κ (k - 1) = κ k - (e (y (k - 1))).length := by
    have := I.step (k - 1); rw [sub_add_cancel] at this; omega
  have w := (I.window (k - 1) 2).2
  have e2 : seg y (k - 1) 2 = [y (k - 1), y k] := by simp [seg, List.range_succ]
  rw [e2] at w
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at w
  rw [seg_eq_list] at w
  have key := cutE_words (y (k - 1)) (y k) d hlt
  have b1 : (e (y (k - 1))).length + d - 1 < (e (y (k - 1)) ++ e (y k)).length := by
    simp only [List.length_append]; omega
  have b2 : (e (y (k - 1))).length + d < (e (y (k - 1)) ++ e (y k)).length := by
    simp only [List.length_append]; omega
  rw [List.getElem?_eq_getElem b1, List.getElem?_eq_getElem b2, ← w _ b1, ← w _ b2, s] at key
  have p1 : κ k - ((e (y (k - 1))).length : ℤ) + ((e (y (k - 1))).length + d - 1 : ℕ) = c - 1 := by
    omega
  have p2 : κ k - ((e (y (k - 1))).length : ℤ) + ((e (y (k - 1))).length + d : ℕ) = c := by
    omega
  rw [p1, p2] at key
  simp only [ne_eq, Option.some.injEq] at key
  rw [ne_eq, ne_eq, key]
  constructor
  · rintro ⟨k', hk'⟩
    have := tile_eq (I.strictMono e_ne) h1 h2 hk'
    subst this; omega
  · intro h0; exact ⟨k, by omega⟩

theorem e_local : Local e (fun w => w[1]? ≠ some X.v ∧ w[2]? ≠ some X.v) where
  ne := e_ne
  inj := by intro l l'; cases l <;> cases l' <;> decide
  cut := by
    intro y x κ I c
    rw [B3_cutE y x κ I c, seg_getElem? _ _ _ _ (by omega), seg_getElem? _ _ _ _ (by omega)]
    have p1 : c - 2 + ((1 : ℕ) : ℤ) = c - 1 := by push_cast; ring
    have p2 : c - 2 + ((2 : ℕ) : ℤ) = c := by push_cast; ring
    rw [p1, p2]; simp

variable {α β : Type} {φ : α → List β} {C : List β → Prop}

theorem Local.unique (L : Local φ C) {y y' : ℤ → α} {x : ℤ → β} {κ κ' : ℤ → ℤ}
    (I : Img φ y x κ) (I' : Img φ y' x κ') : ∃ c, ∀ k, y' k = y (k + c) ∧ κ' k = κ (k + c) := by
  obtain ⟨c, hc⟩ := (L.cut _ _ _ I (κ' 0)).2 ((L.cut _ _ _ I' (κ' 0)).1 ⟨0, rfl⟩)
  have m := I.strictMono L.ne
  have m' := I'.strictMono L.ne
  have E : κ' = fun k => κ (k + c) := by
    apply mono_unique m' (fun a b hab => m (by omega))
    · intro d
      rw [L.cut _ _ _ I' d, ← L.cut _ _ _ I d]
      constructor
      · rintro ⟨k, hk⟩; exact ⟨k - c, by simpa using hk⟩
      · rintro ⟨k, hk⟩; exact ⟨k + c, hk⟩
    · simp [hc]
  refine ⟨c, fun k => ⟨?_, congrFun E k⟩⟩
  apply L.inj
  have s := I.step (k + c)
  have s' := I'.step k
  rw [E] at s'
  simp only at s'
  have e1 : k + 1 + c = k + c + 1 := by ring
  rw [e1] at s'
  have hl : (φ (y' k)).length = (φ (y (k + c))).length := by omega
  rw [← I'.read k, ← I.read (k + c), hl, E]

theorem B7_unique :
    (∀ y y' x κ κ', Img e y x κ → Img e y' x κ' →
        ∃ c, ∀ k, y' k = y (k + c) ∧ κ' k = κ (k + c)) ∧
    (∀ y y' x κ κ', Img h y x κ → Img h y' x κ' →
        ∃ c, ∀ k, y' k = y (k + c) ∧ κ' k = κ (k + c)) :=
  ⟨fun _ _ _ _ _ I I' => e_local.unique I I', fun _ _ _ _ _ I I' => h_local.unique I I'⟩

/-- A reflection of a tiled sequence comes from a reflection of the sequence of tiles. -/
theorem Local.descend (L : Local φ C) (hC : ∀ w, C w.reverse ↔ C w)
    (hp : ∀ l, (φ l).reverse = φ l) {y : ℤ → β} {y' : ℤ → α} {κ : ℤ → ℤ} {σ : ℤ}
    (I : Img φ y' y κ) (S : Sym y σ) :
    ∃ σ', Sym y' σ' ∧ ∀ c, κ c + κ (σ' + 1 - c) = σ + 1 := by
  have hcut : ∀ c, (∃ k, κ k = c) ↔ ∃ k, κ k = σ + 1 - c := by
    intro c
    rw [L.cut _ _ _ I, L.cut _ _ _ I, ← hC]
    have := seg_reverse y σ (c - 2) 4 S
    rw [← this]
    have q : σ + 1 - (c - 2) - ((4 : ℕ) : ℤ) = σ + 1 - c - 2 := by push_cast; ring
    rw [q]
  obtain ⟨m, hm⟩ := (hcut (κ 0)).1 ⟨0, rfl⟩
  have mono := I.strictMono L.ne
  have E : κ = fun c => σ + 1 - κ (m - c) := by
    apply mono_unique mono
    · intro a b hab
      have := mono (show m - b < m - a by omega)
      simp only; omega
    · intro c
      rw [hcut c]
      constructor
      · rintro ⟨k, hk⟩; exact ⟨m - k, by simp [hk]⟩
      · rintro ⟨k, hk⟩; exact ⟨m - k, by omega⟩
    · simp [hm]
  have rel : ∀ c, κ c + κ (m - c) = σ + 1 := by
    intro c; have q : κ c = σ + 1 - κ (m - c) := congrFun E c
    omega
  refine ⟨m - 1, ?_, ?_⟩
  · intro c
    apply L.inj
    have r1 := rel c
    have r2 := rel (c + 1)
    have s := I.step c
    have s' := I.step (m - 1 - c)
    have q1 : m - 1 - c + 1 = m - c := by ring
    have q2 : m - (c + 1) = m - 1 - c := by ring
    rw [q1] at s'
    rw [q2] at r2
    have hl : (φ (y' (m - 1 - c))).length = (φ (y' c)).length := by omega
    have rv := seg_reverse y σ (κ c) (φ (y' c)).length S
    rw [I.read c, hp] at rv
    rw [← rv, ← I.read (m - 1 - c), hl]
    congr 1; omega
  · intro c
    have q : m - 1 + 1 - c = m - c := by ring
    rw [q]; exact rel c

theorem C0_descend :
    ∀ y y' κ σ, Img h y' y κ → Sym y σ →
      ∃ σ', Sym y' σ' ∧ ∀ c, κ c + κ (σ' + 1 - c) = σ + 1 := by
  intro y y' κ σ I S
  refine h_local.descend ?_ (fun l => (basePal l).1) I S
  intro w
  constructor
  · intro hw; have := congrArg List.reverse hw; simpa using this
  · intro hw; simp [hw]

end HKS.Proof
