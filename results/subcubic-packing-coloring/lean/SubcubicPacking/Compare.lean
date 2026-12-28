-- What the comparison functions of the search compute.
import SubcubicPacking.Phase

namespace SubcubicPacking.Search
set_option autoImplicit false
set_option linter.all false
open Ty

theorem any_iff {α : Type} (f : α → Bool) (l : List α) : any f l = true ↔ ∃ a ∈ l, f a = true := by
  induction l with
  | nil => simp [any]
  | cons a l ih => unfold any; cases h : f a <;> simp [ih,h]

theorem any_false {α : Type} (f : α → Bool) (l : List α) : any f l = false ↔ ∀ a ∈ l, f a = false := by
  rw [← Bool.not_eq_true,any_iff]; simp

theorem cnt_eq {α : Type} (f : α → Bool) (l : List α) : cnt f l = (l.filter f).length := by
  induction l with
  | nil => rfl
  | cons a l ih => unfold cnt; cases h : f a <;> simp [ih,h]

theorem nth_eq {α : Type} (d : α) (l : List α) (n : ℕ) : nth d l n = l.getD n d := by
  induction l generalizing n with
  | nil => simp [nth]
  | cons a l ih =>
    unfold nth
    cases n with
    | zero => simp
    | succ n => simp [ih]

theorem same_iff (e f : ℕ × ℕ) : same e f = true ↔ e = f := by
  unfold same; rw [Bool.and_eq_true,Nat.beq_eq,Nat.beq_eq]; exact Prod.ext_iff.symm

theorem ends_iff (e : ℕ × ℕ) (i : ℕ) : ends e i = true ↔ e.1 = i ∨ e.2 = i := by
  unfold ends; cases h : Nat.beq e.1 i <;> simp_all [Nat.beq_eq,← Bool.not_eq_true]

theorem adj_eq (l : List (ℕ × ℕ)) (i j : ℕ) : adj l i j = St.has l i j := by
  rw [Bool.eq_iff_iff,has_iff]
  unfold adj
  rw [any_iff]
  constructor
  · rintro ⟨e,m,h⟩
    cases q : Nat.beq e.1 i
    · rw [q,cond_false,Bool.and_eq_true,Nat.beq_eq,Nat.beq_eq] at h
      exact .inr (by rw [← h.1,← h.2]; exact m)
    · rw [q,cond_true,Nat.beq_eq] at h
      rw [Nat.beq_eq] at q
      exact .inl (by rw [← q,← h]; exact m)
  · rintro (m|m)
    · exact ⟨_,m,by simp⟩
    · refine ⟨_,m,?_⟩
      cases q : Nat.beq j i
      · simp
      · rw [Nat.beq_eq] at q; simp [q]

theorem nbs_eq (l : List (ℕ × ℕ)) (i : ℕ) : nbs l i = St.nbrs l i := by
  unfold St.nbrs
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨a,b⟩ := e
    rw [List.filterMap_cons,nbs,ih]
    by_cases h : a = i
    · subst h; simp
    · by_cases h' : b = i
      · subst h'
        have : Nat.beq a b = false := by rw [← Bool.not_eq_true,Nat.beq_eq]; exact h
        simp [h,this]
      · have q : Nat.beq a i = false := by rw [← Bool.not_eq_true,Nat.beq_eq]; exact h
        have q' : Nat.beq b i = false := by rw [← Bool.not_eq_true,Nat.beq_eq]; exact h'
        simp [h,h',q,q']

theorem ix_inj (a b : Ty) : Nat.beq a.ix b.ix = true ↔ a = b := by
  rw [Nat.beq_eq]; cases a <;> cases b <;> simp [Ty.ix]

namespace St
theorem typ_eq (s : St) (i : ℕ) : s.typ i = s.t i := nth_eq _ _ _

theorem mid_eq (s : St) (i j : ℕ) : s.mid i j = s.common i j := by
  rw [Bool.eq_iff_iff]
  unfold mid common
  rw [any_iff,List.any_eq_true,nbs_eq]
  refine exists_congr fun u => and_congr_right fun _ => ?_
  rw [adj_eq,typ_eq]
  unfold St.isX
  cases s.t u <;> simp [Ty.isX]

theorem mated_iff (s : St) (e : ℕ × ℕ) : s.mated e = true ↔ ∃ x ∈ s.tm, x.2 = e := by
  unfold mated; rw [any_iff]; simp only [same_iff]

theorem openE_iff (s : St) (e : ℕ × ℕ) : s.openE e = true ↔ (∀ x ∈ s.tm, x.2 ≠ e) ∧ ∀ x ∈ s.em, x.1 ≠ e ∧ x.2 ≠ e := by
  unfold openE
  rw [Bool.and_eq_true,Bool.not_eq_true',Bool.not_eq_true',← Bool.not_eq_true,mated_iff,any_false]
  refine and_congr (by push Not; rfl) (forall₂_congr fun x _ => ?_)
  rw [← Bool.not_eq_true]
  cases h : same x.1 e
  · simp only [cond_false,same_iff]
    have : x.1 ≠ e := fun q => by rw [(same_iff _ _).mpr q] at h; cases h
    simp [this]
  · simp [(same_iff _ _).mp h]

theorem openP_iff (s : St) (i : ℕ) : s.openP i = true ↔ (s.t i = T ∨ s.t i = L) ∧ ∀ x ∈ s.tm, x.1 ≠ i := by
  unfold openP
  rw [Bool.and_eq_true,Bool.not_eq_true',any_false,typ_eq]
  refine and_congr (by cases s.t i <;> simp) (forall₂_congr fun x _ => ?_)
  rw [← Bool.not_eq_true,Nat.beq_eq]

theorem count_eq' (s : St) (t : Ty) : cnt (fun x : Ty => Nat.beq x.ix t.ix) s.ty = s.ty.count t := by
  rw [cnt_eq,List.count,List.countP_eq_length_filter]
  congr 2
  funext x
  rw [Bool.eq_iff_iff,ix_inj,beq_iff_eq]
end St

theorem distinct_iff (l : List ℕ) : St.distinct l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [St.distinct]
  | cons a l ih =>
    unfold St.distinct
    rw [Bool.and_eq_true,Bool.not_eq_true',any_false,List.nodup_cons,ih]
    refine and_congr ⟨fun h m => ?_,fun h b m => ?_⟩ Iff.rfl
    · have := h a m; simp at this
    · rw [← Bool.not_eq_true,Nat.beq_eq]; rintro rfl; exact h m

theorem eqBits_iff (l m : List Bool) : eqBits l m = true ↔ l = m := by
  induction l generalizing m with
  | nil => cases m <;> simp [eqBits]
  | cons a l ih => cases m with
    | nil => simp [eqBits]
    | cons b m => unfold eqBits; rw [Bool.and_eq_true,ih,List.cons.injEq]; cases a <;> cases b <;> simp

theorem Pat.eq_iff (p q : Pat) : Pat.eq p q = true ↔ p = q := by
  induction p generalizing q with
  | nil => cases q <;> simp [Pat.eq]
  | cons a p ih => cases q with
    | nil => simp [Pat.eq]
    | cons b q =>
      obtain ⟨a,l⟩ := a; obtain ⟨b,m⟩ := b
      unfold Pat.eq
      rw [Bool.and_eq_true,Bool.and_eq_true,ih,eqBits_iff,List.cons.injEq,Prod.mk.injEq]
      cases a <;> cases b <;> simp

theorem Tree.has_good {P : Tree} (g : P.good = true) {x : ℕ} {p : Pat} (h : P.has x p = true) : p.good = true := by
  induction P with
  | leaf => simp [Tree.has] at h
  | node l k q r il ir =>
    unfold Tree.good at g
    rw [Bool.and_eq_true,Bool.and_eq_true] at g
    unfold Tree.has at h
    cases e : Nat.beq x k
    · rw [e,cond_false] at h
      cases e' : Nat.blt x k
      · rw [e'] at h; exact ir g.2 h
      · rw [e'] at h; exact il g.1.1 h
    · rw [e,cond_true,Pat.eq_iff] at h
      exact h ▸ g.1.2

end SubcubicPacking.Search
