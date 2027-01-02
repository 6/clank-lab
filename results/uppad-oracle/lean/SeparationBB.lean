import Machine

namespace BlackBox
open Separation Separation.Batch Finset
open scoped Classical
noncomputable section

variable {k : ℕ}

def groups (k : ℕ) := 2^(2*k+4)
lemma group_size (k : ℕ) : groups k * q k = m k := by
  unfold groups m q
  rw [← pow_add]
  congr 1
  omega

def chance {C K : Type} [Fintype C] [Field K] (p : C → K) (f : C → Prop) :=
  ∑ c, if f c then p c else 0

/-- A distribution may depend on the entire oracle. The same distribution
and program map must serve all inputs at a given scale. -/
theorem separation (U : Machines) :
    ∃ O : Language, (∃ w, O = language (book w)) ∧
      ∀ (k : ℕ) (C K : Type) [Fintype C] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
        (p : C → K), (∀ c, 0 ≤ p c) → (∑ c, p c) = 1 →
        ∀ d : C → Code k, ∃ i : Idx k,
          chance p (fun c => correct O i (U k (d c) i)) ≤ 36 / (groups k : K) := by
  obtain ⟨O,ho,hu⟩ := deterministic U
  refine ⟨O,ho,?_⟩
  intro k C K _ _ _ _ p hp hm d
  let F := fun c i => correct O i (U k (d c) i)
  have hc (c : C) : ((univ.filter (F c)).card : K) ≤ 36 * (q k:K) := by
    have hh := hu k (d c)
    simp only [ind] at hh
    have hs : ((univ.filter (F c)).card:ℚ) < 2*((L k:ℚ)+1) := by
      simpa [F] using hh
    have hq : (1:ℚ) ≤ q k := by exact_mod_cast (Nat.one_le_pow k 2 (by decide))
    unfold L at hs
    push_cast at hs
    have hj : ((univ.filter (F c)).card:ℚ) ≤ 36 * (q k:ℚ) := by linarith
    have hn : (univ.filter (F c)).card ≤ 36 * q k := by exact_mod_cast hj
    exact_mod_cast hn
  have hpq (c : C) : (∑ i, if F c i then p c else 0) ≤ 36 * (q k:K) * p c := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hc c) (hp c)
  have hp' : (0:K) < groups k := by unfold groups; positivity
  have hh : (∑ i : Idx k, chance p (fun c => F c i)) ≤ ∑ _i : Idx k, 36/(groups k:K) := by
    unfold chance
    rw [sum_comm]
    refine (sum_le_sum (fun c _ => hpq c)).trans ?_
    rw [← mul_sum,hm,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← group_size]
    push_cast
    field_simp
    exact le_rfl
  have hne : Nonempty (Idx k) := Fin.pos_iff_nonempty.mp (by unfold m; positivity)
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le univ_nonempty hh
  exact ⟨i,hi⟩

abbrev Group (k : ℕ) := Fin (groups k)
abbrev Slot (k : ℕ) := Fin (q k)
abbrev Memory (k : ℕ) := Group k × (Slot k → Vertex k)

def pack (k : ℕ) : Idx k ≃ Group k × Slot k :=
  Fintype.equivOfCardEq (by simp [Idx,Group,Slot,group_size])

def contents (k : ℕ) : Code k ≃ Memory k :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_fin,show Fintype.card (Vertex k) = _ from rows (b k)]
    simp only [h,groups,pow_add,pow_mul])

def store : Machines := fun k d i =>
  ⟨fun _ => .stop (if (pack k i).1 = (contents k d).1
    then some ((contents k d).2 (pack k i).2) else none),1,0,by
      simpa [q] using (Nat.one_le_pow k 2 (by decide))⟩

/-- A matching menu. Store a group index and one answer per slot.
Every input is answered on exactly one of the equiprobable tapes. -/
theorem matching (O : Language) (k : ℕ) :
    ∃ d : Group k → Code k, ∀ i : Idx k,
      chance (fun _ : Group k => 1/(groups k:ℚ))
        (fun c => correct O i (store k (d c) i)) = 1/(groups k:ℚ) := by
  have sol (i : Idx k) : ∃ v, Sol none (circuit O i) v := by
    obtain ⟨v,hv⟩ := solution_exists none (circuit O i) (by simp [circuit])
      (by simp [circuit,A])
    exact ⟨v,Or.inl hv⟩
  let d := fun c : Group k => (contents k).symm
    (c,fun j => (sol ((pack k).symm (c,j))).choose)
  refine ⟨d,fun i => ?_⟩
  have iff (c : Group k) : correct O i (store k (d c) i) ↔ (pack k i).1 = c := by
    simp only [correct,Machine.run,store,execute,d,Equiv.apply_symm_apply]
    by_cases e : (pack k i).1 = c
    · subst c
      simpa using (sol i).choose_spec
    · simp [e]
  simp [chance,iff]

#print axioms separation
#print axioms matching
end
end BlackBox
