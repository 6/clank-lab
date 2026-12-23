import Hks.Symmetric

/-! The languages of `s` and `h`. -/

namespace HKS.Proof
open HKS

theorem block_up {l l' : Y} (n : ℕ) (hl : l ∈ h l') : block n l <:+: block (n + 1) l' := by
  obtain ⟨r, t, e⟩ := List.append_of_mem hl
  refine ⟨((r.flatMap (it h n)).flatMap HKS.e), ((t.flatMap (it h n)).flatMap HKS.e), ?_⟩
  simp only [block, it, e]
  simp

theorem block_in_P (n : ℕ) (l : Y) : ∃ m, block n l <:+: P m := by
  cases l
  · exact ⟨n, List.infix_refl _⟩
  · exact ⟨n + 1, block_up n (by decide)⟩
  · exact ⟨n + 1, block_up n (by decide)⟩
  · exact ⟨n + 2, (block_up n (l' := .j) (by decide)).trans (block_up (n + 1) (by decide))⟩

/-- `w` lies in some encoded block. -/
def InBlock (w : W) : Prop := ∃ n l, w <:+: block n l

theorem inBlock_step {w : W} (hw : InBlock w) : InBlock (w.flatMap s) := by
  obtain ⟨n, l, r, t, hrt⟩ := hw
  have succ : ∃ m l', [l, m] <:+: h l' := by
    cases l
    · exact ⟨.a, .i, by decide⟩
    · exact ⟨.i, .i, by decide⟩
    · exact ⟨.a, .i, by decide⟩
    · exact ⟨.b, .j, by decide⟩
  obtain ⟨m, l', q1, q2, hq⟩ := succ
  have V' : ∃ v, ((it h n m).flatMap h).flatMap e = [X.o, X.z] ++ v := by
    have ne : it h n m ≠ [] := by
      intro h0
      have key : ∀ (n : ℕ) (l : Y), it h n l ≠ [] := by
        intro n
        induction n with
        | zero => intro l; simp [it]
        | succ n ih =>
          intro l h1
          rw [it, List.flatMap_eq_nil_iff] at h1
          cases l
          · exact ih _ (h1 .i (by decide))
          · exact ih _ (h1 .i (by decide))
          · exact ih _ (h1 .i (by decide))
          · exact ih _ (h1 .i (by decide))
      exact key _ _ h0
    obtain ⟨c, v, hv⟩ := List.exists_cons_of_ne_nil ne
    have : ∃ v', (h c).flatMap e = [X.o, X.z] ++ v' := by
      cases c
      · exact ⟨((h .i).drop 2).flatMap e, by decide⟩
      · exact ⟨((h .j).drop 2).flatMap e, by decide⟩
      · exact ⟨((h .a).drop 2).flatMap e, by decide⟩
      · exact ⟨((h .b).drop 2).flatMap e, by decide⟩
    obtain ⟨v', hv'⟩ := this
    exact ⟨v' ++ (v.flatMap h).flatMap e, by rw [hv]; simp [hv']⟩
  obtain ⟨v, hv⟩ := V'
  have g := glue (it h n l)
  refine ⟨n + 2, l', ?_⟩
  have z1 : ((it h n l).flatMap e).flatMap s <:+: block (n + 2) l' := by
    refine List.IsInfix.trans (l₂ := (([l, m].flatMap (it h n)).flatMap h).flatMap e) ?_ ?_
    · refine ⟨[X.o, X.z], v, ?_⟩
      rw [g]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_append, hv]
      simp
    · refine ⟨((q1.flatMap (it h n)).flatMap h).flatMap e,
        ((q2.flatMap (it h n)).flatMap h).flatMap e, ?_⟩
      rw [block, iterSucc, it, ← hq]
      simp only [List.flatMap_append]
  refine List.IsInfix.trans ?_ z1
  refine ⟨r.flatMap s, t.flatMap s, ?_⟩
  rw [← List.flatMap_append, ← List.flatMap_append, hrt]; rfl

theorem inBlock_it (n : ℕ) (l : X) : InBlock (it s n l) := by
  induction n with
  | zero =>
    cases l
    · exact ⟨0, .i, by decide⟩
    · exact ⟨0, .j, by decide⟩
    · exact ⟨0, .a, by decide⟩
    · exact ⟨0, .a, by decide⟩
    · exact ⟨0, .b, by decide⟩
  | succ n ih => rw [iterSucc]; exact inBlock_step ih

theorem legal_infix {α : Type} {f : α → List α} {w w' : List α} (hw : Legal f w')
    (hi : w <:+: w') : Legal f w := by
  obtain ⟨n, l, r, t, e⟩ := hw
  obtain ⟨r', t', e'⟩ := hi
  exact ⟨n, l, r ++ r', t' ++ t, by rw [e, ← e']; simp⟩

theorem A1_encode : ∀ w, legal s w ↔ ∃ n l, ∃ r t : W, block n l = r ++ w ++ t := by
  intro w
  constructor
  · rintro ⟨n, l, r, t, hw⟩
    obtain ⟨m, l', hi⟩ := inBlock_it n l
    obtain ⟨r', t', hh⟩ := (show w <:+: it s n l from ⟨r, t, hw.symm⟩).trans hi
    exact ⟨m, l', r', t', hh.symm⟩
  · rintro ⟨n, l, r, t, hw⟩
    obtain ⟨m, hm⟩ := block_in_P n l
    obtain ⟨r', t', ho⟩ := occurs m
    have : legal s (P m) := ⟨m + 1, .d, r' ++ [.o], t', by rw [ho]⟩
    exact legal_infix this ((show w <:+: block n l from ⟨r, t, hw.symm⟩).trans hm)

/-! ### Every legal word occurs in every point -/

theorem all_letters {y : ℤ → Y} (hy : Pt h y) (l : Y) : ∃ c, y c = l := by
  obtain ⟨y1, κ1, h1, I1⟩ := B6_liftH y hy
  obtain ⟨y2, κ2, h2, I2⟩ := B6_liftH y1 h1
  have w2 := I2.window 0 1
  have w1 := I1.window (κ2 0) ((seg y2 0 1).flatMap h).length
  rw [w2.2] at w1
  have hm : l ∈ ((seg y2 0 1).flatMap h).flatMap h := by
    have : seg y2 0 1 = [y2 0] := by simp [seg]
    rw [this]
    cases y2 0 <;> cases l <;> decide
  rw [← w1.2] at hm
  obtain ⟨k, hk, e⟩ := List.getElem_of_mem hm
  rw [seg_getElem] at e
  exact ⟨_, e⟩

theorem it_occurs (n : ℕ) (l : Y) : ∀ {y : ℤ → Y}, Pt h y →
    ∃ c, seg y c (it h n l).length = it h n l := by
  induction n with
  | zero =>
    intro y hy
    obtain ⟨c, hc⟩ := all_letters hy l
    exact ⟨c, by simp [it, seg, hc]⟩
  | succ n ih =>
    intro y hy
    obtain ⟨y1, κ1, h1, I1⟩ := B6_liftH y hy
    obtain ⟨c, hc⟩ := ih h1
    have := (I1.window c (it h n l).length).2
    rw [hc] at this
    exact ⟨κ1 c, by rw [iterSucc]; exact this⟩

theorem A2_everyWord : ∀ y, Pt h y → ∀ w, Legal h w → ∃ c, seg y c w.length = w := by
  rintro y hy w ⟨n, l, r, t, e⟩
  obtain ⟨c, hc⟩ := it_occurs n l hy
  refine ⟨c + r.length, ?_⟩
  rw [e] at hc
  rw [← seg_sub y c (r ++ w ++ t).length r.length w.length (by simp), hc]
  simp

/-! ### Peeling off partial tiles -/

theorem prefix_append_or {β : Type} {w u v : List β} (hw : w <+: u ++ v) :
    w <+: u ∨ ∃ w2, w = u ++ w2 ∧ w2 <+: v := by
  obtain ⟨t, ht⟩ := hw
  rcases List.append_eq_append_iff.1 ht with ⟨q, h1, -⟩ | ⟨q, h1, h2⟩
  · exact .inl ⟨q, h1.symm⟩
  · exact .inr ⟨q, h1, t, h2.symm⟩

theorem suffix_append_or {β : Type} {w u v : List β} (hw : w <:+ u ++ v) :
    w <:+ v ∨ ∃ w2, w = w2 ++ v ∧ w2 <:+ u := by
  obtain ⟨t, ht⟩ := hw
  rcases List.append_eq_append_iff.1 ht with ⟨q, h1, h2⟩ | ⟨q, h1, h2⟩
  · exact .inr ⟨q, h2, t, h1.symm⟩
  · exact .inl ⟨q, h2.symm⟩

section peel
variable {α β : Type} {φ : α → List β} {M : ℕ}

theorem peel_prefix (hM : ∀ l, (φ l).length ≤ M) : ∀ (v : List α) (w : List β),
    w <+: v.flatMap φ → ∃ w' t, w' <+: v ∧ t.length ≤ M ∧ w = w'.flatMap φ ++ t := by
  intro v
  induction v with
  | nil => intro w hw; exact ⟨[], [], by simp, by simp, by simpa using hw⟩
  | cons l v ih =>
    intro w hw
    rw [List.flatMap_cons] at hw
    rcases prefix_append_or hw with h1 | ⟨w2, rfl, h2⟩
    · exact ⟨[], w, by simp, h1.length_le.trans (hM l), by simp⟩
    · obtain ⟨w', t, p, ht, e⟩ := ih w2 h2
      exact ⟨l :: w', t, by simpa using p, ht, by simp [e]⟩

theorem peel_suffix (hM : ∀ l, (φ l).length ≤ M) : ∀ (v : List α) (w : List β),
    w <:+ v.flatMap φ → ∃ r w', w' <:+ v ∧ r.length ≤ M ∧ w = r ++ w'.flatMap φ := by
  intro v
  induction v with
  | nil => intro w hw; exact ⟨[], [], by simp, by simp, by simpa using hw⟩
  | cons l v ih =>
    intro w hw
    rw [List.flatMap_cons] at hw
    rcases suffix_append_or hw with h1 | ⟨w2, rfl, h2⟩
    · obtain ⟨r, w', p, hr, e⟩ := ih w h1
      exact ⟨r, w', p.trans (List.suffix_cons _ _), hr, e⟩
    · exact ⟨w2, v, List.suffix_cons _ _, h2.length_le.trans (hM l), rfl⟩

theorem peel (hM : ∀ l, (φ l).length ≤ M) (v : List α) (w : List β) (hw : w <:+: v.flatMap φ) :
    ∃ r w' t, w' <:+: v ∧ r.length ≤ M ∧ t.length ≤ M ∧ w = r ++ w'.flatMap φ ++ t := by
  obtain ⟨s, h1, h2⟩ := List.infix_iff_prefix_suffix.1 hw
  obtain ⟨r, v', p, hr, rfl⟩ := peel_suffix hM v s h2
  rcases prefix_append_or h1 with h3 | ⟨w2, rfl, h3⟩
  · exact ⟨w, [], [], List.nil_infix, h3.length_le.trans hr, by simp, by simp⟩
  · obtain ⟨w', t, q, ht, rfl⟩ := peel_prefix hM v' w2 h3
    exact ⟨r, w', t, q.isInfix.trans p.isInfix, hr, ht, by simp⟩

end peel

theorem h_le (l : Y) : (h l).length ≤ 17 := by cases l <;> decide
theorem e_le (l : Y) : (e l).length ≤ 4 := by cases l <;> decide

theorem legalS_down (w : W) (hw : legal s w) : ∃ v, Legal h v ∧ w <:+: v.flatMap e := by
  obtain ⟨n, l, r, t, hh⟩ := (A1_encode w).1 hw
  exact ⟨it h n l, ⟨n, l, [], [], by simp⟩, r, t, hh.symm⟩

theorem A3_peelH : ∀ w, Legal h w → ∃ r w' t, Legal h w' ∧ r.length ≤ 17 ∧ t.length ≤ 17 ∧
    w = r ++ w'.flatMap h ++ t := by
  intro w hw
  obtain ⟨v, hv, hi⟩ := legalH_up w hw
  obtain ⟨r, w', t, h1, h2, h3, h4⟩ := peel h_le v w hi
  exact ⟨r, w', t, legal_infix hv h1, h2, h3, h4⟩

theorem A4_peelE : ∀ w, legal s w → ∃ r w' t, Legal h w' ∧ r.length ≤ 4 ∧ t.length ≤ 4 ∧
    w = r ++ w'.flatMap e ++ t := by
  intro w hw
  obtain ⟨v, hv, hi⟩ := legalS_down w hw
  obtain ⟨r, w', t, h1, h2, h3, h4⟩ := peel e_le v w hi
  exact ⟨r, w', t, legal_infix hv h1, h2, h3, h4⟩

theorem B5_liftE : ∀ x, Pt s x → ∃ y κ, Pt h y ∧ Img e y x κ := fun x hx =>
  e_local.lift (fun l => (e_le l).trans (by decide)) x fun c n => legalS_down _ (hx c n)

end HKS.Proof
