import EPattern.Runs

/-! The comparison expressions for one counter, and the branches of an instruction. -/

namespace EPattern
open List

theorem evB_append (ρ : ℕ → ℕ) (a b : List Sym) : evB ρ (a ++ b) = evB ρ a ++ evB ρ b := by
  simp [evB]
@[simp] theorem evB_nil (ρ : ℕ → ℕ) : evB ρ [] = [] := rfl
theorem evB_one (ρ : ℕ → ℕ) (b : List Sym) : evB ρ (one :: b) = rep 1 1 ++ evB ρ b := rfl
theorem evB_ones (ρ : ℕ → ℕ) (k : ℕ) (b : List Sym) :
    evB ρ (ones k :: b) = rep 1 (ρ k + 1) ++ evB ρ b := by simp [evB, ones]
theorem evB_zero (ρ : ℕ → ℕ) (b : List Sym) : evB ρ (zero :: b) = 0 :: evB ρ b := rfl
theorem evB_lit (ρ : ℕ → ℕ) (w : W) : evB ρ (lit w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih => simpa [evB, lit] using ih
theorem evB_zs (ρ : ℕ → ℕ) (n : ℕ) : evB ρ (zs n) = rep 0 n := evB_lit ρ _

theorem rep_add (c : Fin 2) (m n : ℕ) : rep c m ++ rep c n = rep c (m + n) := by simp [rep]
theorem rep_add' (c : Fin 2) (m n : ℕ) (w : W) :
    rep c m ++ (rep c n ++ w) = rep c (m + n) ++ w := by rw [← append_assoc, rep_add]

/-- `κ` compares old run lengths `m` with expected new run lengths `e` when `R m e`. -/
structure Good (κ : Kind) (v : ℕ) (R : ℕ → ℕ → Prop) : Prop where
  base_ex : ∀ m e, R m e → ∃ n, ∀ ρ, ρ v = n → evB ρ κ.1 = rep 1 m
  dev_ex : ∀ m e n, R m e → 1 ≤ n → n ≠ e → ∃ ow ∈ κ.2, ∃ r s, ∀ ρ, ρ 3 = r → ρ 4 = s →
    evB ρ ow.1 = rep 1 m ∧
      (evB ρ ow.2 = rep 1 n ++ [0] ∨ e < n ∧ evB ρ ow.2 = rep 1 (e + 1))
  base_run : ∀ ρ, ∃ m e, R m e ∧ evB ρ κ.1 = rep 1 m
  dev_run : ∀ ow ∈ κ.2, ∀ ρ, ∃ m e, R m e ∧ evB ρ ow.1 = rep 1 m ∧
    ((∃ n, 1 ≤ n ∧ n < e ∧ evB ρ ow.2 = rep 1 n ++ [0]) ∨ evB ρ ow.2 = rep 1 (e + 1))
  pos : ∀ m e, R m e → 1 ≤ m ∧ 1 ≤ e

local macro "ev" : tactic =>
  `(tactic| simp only [evB_ones, evB_one, evB_zero, evB_nil, append_nil, rep_add, rep_add'])

theorem good_zero (v : ℕ) : Good kZero v (fun m e => m = 1 ∧ e = 1) where
  base_ex := by rintro _ _ ⟨rfl, rfl⟩; exact ⟨0, fun ρ _ => rfl⟩
  dev_ex := by
    rintro _ _ n ⟨rfl, rfl⟩ h h'
    exact ⟨_, mem_singleton_self _, 0, 0, fun ρ _ _ => ⟨rfl, .inr ⟨by omega, rfl⟩⟩⟩
  base_run := fun ρ => ⟨1, 1, ⟨rfl, rfl⟩, rfl⟩
  dev_run := by
    intro ow h ρ
    obtain rfl := mem_singleton.mp h
    exact ⟨1, 1, ⟨rfl, rfl⟩, rfl, .inr rfl⟩
  pos := by omega

theorem good_same (v : ℕ) : Good (kSame v) v (fun m e => 1 ≤ m ∧ e = m) where
  base_ex := by
    rintro _ m ⟨h, rfl⟩
    refine ⟨m - 1, fun ρ hρ => ?_⟩
    simp only [kSame]; ev; congr 1; omega
  dev_ex := by
    rintro _ m n ⟨h, rfl⟩ h1 h2
    rcases Nat.lt_or_gt_of_ne h2 with h3 | h3
    · refine ⟨([ones 3, ones 4], [ones 3, zero]), by simp [kSame], n - 1, m - n - 1,
        fun ρ a b => ⟨?_, .inl ?_⟩⟩ <;> ev <;> congr 2 <;> omega
    · refine ⟨([ones 3], [ones 3, one]), by simp [kSame], m - 1, 0,
        fun ρ a b => ⟨?_, .inr ⟨h3, ?_⟩⟩⟩ <;> ev <;> congr 1 <;> omega
  base_run := fun ρ => ⟨ρ v + 1, _, ⟨by omega, rfl⟩, by simp only [kSame]; ev⟩
  dev_run := by
    intro ow h ρ
    simp only [kSame, mem_cons, not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨ρ 3 + 1 + (ρ 4 + 1), _, ⟨by omega, rfl⟩, by ev, .inl ⟨ρ 3 + 1, by omega, by omega, by ev⟩⟩
    · exact ⟨ρ 3 + 1, _, ⟨by omega, rfl⟩, by ev, .inr (by ev)⟩
  pos := by omega

theorem good_inc (v : ℕ) : Good (kInc v) v (fun m e => 1 ≤ m ∧ e = m + 1) where
  base_ex := by
    rintro m _ ⟨h, rfl⟩
    refine ⟨m - 1, fun ρ hρ => ?_⟩
    simp only [kInc]; ev; congr 1; omega
  dev_ex := by
    rintro m _ n ⟨h, rfl⟩ h1 h2
    rcases Nat.lt_or_gt_of_ne h2 with h3 | h3
    · by_cases h4 : n = m
      · refine ⟨([ones 3], [ones 3, zero]), by simp [kInc], m - 1, 0,
          fun ρ a b => ⟨?_, .inl ?_⟩⟩ <;> ev <;> congr 2 <;> omega
      · refine ⟨([ones 3, ones 4], [ones 3, zero]), by simp [kInc], n - 1, m - n - 1,
          fun ρ a b => ⟨?_, .inl ?_⟩⟩ <;> ev <;> congr 2 <;> omega
    · refine ⟨([ones 3], [ones 3, one, one]), by simp [kInc], m - 1, 0,
        fun ρ a b => ⟨?_, .inr ⟨h3, ?_⟩⟩⟩ <;> ev <;> congr 1 <;> omega
  base_run := fun ρ => ⟨ρ v + 1, _, ⟨by omega, rfl⟩, by simp only [kInc]; ev⟩
  dev_run := by
    intro ow h ρ
    simp only [kInc, mem_cons, not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact ⟨ρ 3 + 1, _, ⟨by omega, rfl⟩, by ev, .inl ⟨ρ 3 + 1, by omega, by omega, by ev⟩⟩
    · exact ⟨ρ 3 + 1 + (ρ 4 + 1), _, ⟨by omega, rfl⟩, by ev, .inl ⟨ρ 3 + 1, by omega, by omega, by ev⟩⟩
    · exact ⟨ρ 3 + 1, _, ⟨by omega, rfl⟩, by ev, .inr (by ev)⟩
  pos := by omega

theorem good_dec (v : ℕ) : Good (kDec v) v (fun m e => 1 ≤ e ∧ m = e + 1) where
  base_ex := by
    rintro _ e ⟨h, rfl⟩
    refine ⟨e - 1, fun ρ hρ => ?_⟩
    simp only [kDec]; ev; congr 1; omega
  dev_ex := by
    rintro _ e n ⟨h, rfl⟩ h1 h2
    rcases Nat.lt_or_gt_of_ne h2 with h3 | h3
    · refine ⟨([ones 3, one, ones 4], [ones 3, zero]), by simp [kDec], n - 1, e - n - 1,
        fun ρ a b => ⟨?_, .inl ?_⟩⟩ <;> ev
      · congr 1; omega
      · congr 2; omega
    · refine ⟨([one, ones 3], [ones 3, one]), by simp [kDec], e - 1, 0,
        fun ρ a b => ⟨?_, .inr ⟨h3, ?_⟩⟩⟩ <;> ev <;> congr 1 <;> omega
  base_run := fun ρ => ⟨ρ v + 1 + 1, ρ v + 1, ⟨by omega, rfl⟩, by
    simp only [kDec]; ev; congr 1; omega⟩
  dev_run := by
    intro ow h ρ
    simp only [kDec, mem_cons, not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨ρ 3 + ρ 4 + 2 + 1, ρ 3 + ρ 4 + 2, ⟨by omega, rfl⟩, by ev; congr 1; omega,
        .inl ⟨ρ 3 + 1, by omega, by omega, by ev⟩⟩
    · exact ⟨ρ 3 + 1 + 1, ρ 3 + 1, ⟨by omega, rfl⟩, by ev; congr 1; omega, .inr (by ev)⟩
  pos := by omega

/-- Every branch agrees with the machine step wherever its two relations apply. -/
theorem branch_good {M : Machine} {q : ℕ} {ins : Bool × Option ℕ} (hq : M[q]? = some ins)
    {b : Branch} (hb : b ∈ branches q ins) :
    ∃ RA RB, Good b.1 0 RA ∧ Good b.2.1 1 RB ∧ ∀ m n e f, RA (m + 1) e → RB (n + 1) f →
      step M (q, m, n) = some (b.2.2, e - 1, f - 1) := by
  obtain ⟨c, _ | j⟩ := ins <;> cases c <;>
    simp only [branches, mem_cons, not_mem_nil, or_false] at hb
  · subst hb
    exact ⟨_, _, good_inc 0, good_same 1, by
      rintro m n _ _ ⟨-, rfl⟩ ⟨-, rfl⟩; simp [step, hq]⟩
  · subst hb
    exact ⟨_, _, good_same 0, good_inc 1, by
      rintro m n _ _ ⟨-, rfl⟩ ⟨-, rfl⟩; simp [step, hq]⟩
  · rcases hb with rfl | rfl
    · exact ⟨_, _, good_zero 0, good_same 1, by
        rintro m n _ _ ⟨h, rfl⟩ ⟨-, rfl⟩
        obtain rfl : m = 0 := by omega
        simp [step, hq]⟩
    · exact ⟨_, _, good_dec 0, good_same 1, by
        rintro m n e _ ⟨h, h'⟩ ⟨-, rfl⟩
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        obtain rfl : e = k + 1 := by omega
        simp [step, hq]⟩
  · rcases hb with rfl | rfl
    · exact ⟨_, _, good_same 0, good_zero 1, by
        rintro m n _ _ ⟨-, rfl⟩ ⟨h, rfl⟩
        obtain rfl : n = 0 := by omega
        simp [step, hq]⟩
    · exact ⟨_, _, good_same 0, good_dec 1, by
        rintro m n _ f ⟨-, rfl⟩ ⟨h, h'⟩
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        obtain rfl : f = k + 1 := by omega
        simp [step, hq]⟩

/-- Every step is described by some branch. -/
theorem branch_cov {M : Machine} {q a b : ℕ} {d : Config} (h : step M (q, a, b) = some d) :
    ∃ ins, M[q]? = some ins ∧ ∃ br ∈ branches q ins, br.2.2 = d.1 ∧
      ∃ RA RB, Good br.1 0 RA ∧ Good br.2.1 1 RB ∧
        RA (a + 1) (d.2.1 + 1) ∧ RB (b + 1) (d.2.2 + 1) := by
  cases hq : M[q]? with
  | none => simp [step, hq] at h
  | some ins =>
    refine ⟨ins, rfl, ?_⟩
    obtain ⟨c, _ | j⟩ := ins <;> cases c
    · simp only [step, hq, Option.some.injEq] at h; subst h
      exact ⟨_, mem_singleton_self _, rfl, _, _, good_inc 0, good_same 1, by simp, by simp⟩
    · simp only [step, hq, Option.some.injEq] at h; subst h
      exact ⟨_, mem_singleton_self _, rfl, _, _, good_same 0, good_inc 1, by simp, by simp⟩
    · cases a <;> simp only [step, hq, Option.some.injEq] at h <;> subst h
      · exact ⟨_, mem_cons_self, rfl, _, _, good_zero 0, good_same 1, by simp, by simp⟩
      · exact ⟨_, mem_cons_of_mem _ (mem_singleton_self _), rfl, _, _, good_dec 0, good_same 1,
          by simp, by simp⟩
    · cases b <;> simp only [step, hq, Option.some.injEq] at h <;> subst h
      · exact ⟨_, mem_cons_self, rfl, _, _, good_same 0, good_zero 1, by simp, by simp⟩
      · exact ⟨_, mem_cons_of_mem _ (mem_singleton_self _), rfl, _, _, good_same 0, good_dec 1,
          by simp, by simp⟩

end EPattern
