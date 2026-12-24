import Mathlib.Data.List.Chain
import Mathlib.Data.Fin.Tuple.Basic
import Tour.ListCycle

/-! The cyclic Gray code of the cube, and the cube without two opposite words. -/
namespace Alternating
open List
set_option autoImplicit false

theorem Adj.symm {n : ℕ} {x y : Sign n} : Adj x y → Adj y x := by
  rintro ⟨j, h⟩
  refine ⟨j, fun i => ?_⟩
  rw [h]; split <;> simp

theorem adj_cons {n : ℕ} (b : Bool) {x y : Sign n} (h : Adj x y) :
    Adj (Fin.cons b x : Sign (n+1)) (Fin.cons b y) := by
  obtain ⟨j, h⟩ := h
  refine ⟨j.succ, fun i => ?_⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [(Fin.succ_ne_zero j).symm]
  · simp [h, Fin.succ_inj]

theorem adj_head {n : ℕ} (b : Bool) (x : Sign n) :
    Adj (Fin.cons b x : Sign (n+1)) (Fin.cons (!b) x) := by
  refine ⟨0, fun i => ?_⟩
  refine Fin.cases ?_ (fun i => ?_) i <;> simp

/-- The reflected Gray code. -/
def gray : (n : ℕ) → List (Sign n)
  | 0 => [Fin.elim0]
  | n+1 => (gray n).map (Fin.cons false) ++ (gray n).reverse.map (Fin.cons true)

theorem mem_gray : ∀ (n : ℕ) (x : Sign n), x ∈ gray n
  | 0, x => by simp [gray]; exact Subsingleton.elim _ _
  | n+1, x => by
    rw [← Fin.cons_self_tail x]
    cases x 0 <;> simp [gray, mem_gray n]

theorem cons_inj {n : ℕ} (b : Bool) :
    Function.Injective (fun x : Sign n => (Fin.cons b x : Sign (n+1))) := by
  intro x y e
  funext i
  simpa using congrFun e i.succ

theorem nodup_gray : ∀ n : ℕ, (gray n).Nodup
  | 0 => by simp [gray]
  | n+1 => by
    rw [gray, List.nodup_append]
    refine ⟨(nodup_gray n).map (cons_inj _),
      (List.nodup_reverse.mpr (nodup_gray n)).map (cons_inj _), ?_⟩
    intro a ha b hb e
    simp only [List.mem_map] at ha hb
    obtain ⟨u, _, rfl⟩ := ha
    obtain ⟨v, _, rfl⟩ := hb
    simpa using congrFun e 0

theorem gray_ne (n : ℕ) : gray n ≠ [] := List.ne_nil_of_mem (mem_gray n fun _ => false)

theorem chain_gray : ∀ n : ℕ, (gray n).IsChain Adj
  | 0 => by simp [gray]
  | n+1 => by
    rw [gray, List.isChain_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.isChain_map]
      exact (chain_gray n).imp fun _ _ h => adj_cons _ h
    · rw [List.isChain_map, List.isChain_reverse]
      exact (chain_gray n).imp fun _ _ h => adj_cons _ h.symm
    · intro a ha b hb
      rw [List.getLast?_map] at ha
      rw [List.head?_map, List.head?_reverse] at hb
      simp only [Option.mem_def, Option.map_eq_some_iff] at ha hb
      obtain ⟨u, hu, rfl⟩ := ha
      obtain ⟨v, hv, rfl⟩ := hb
      rw [hu] at hv; cases hv
      exact adj_head false u

theorem head_gray : ∀ n : ℕ, (gray n).head? = some fun _ => false
  | 0 => by simp [gray]; exact Subsingleton.elim _ _
  | n+1 => by
    rw [gray, List.head?_append, List.head?_map, head_gray n]
    simp only [Option.map_some, Option.some_or, Option.some.injEq]
    funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp

theorem last_gray (n : ℕ) : (gray (n+1)).getLast? = some (Fin.cons true fun _ => false) := by
  rw [gray, List.getLast?_append, List.getLast?_map, List.getLast?_reverse, head_gray n]
  simp

/-- `ham_of_list` with the hypotheses in terms of chains. -/
theorem ham_of_chain {V : Type} {S : V → Prop} {E : Rel V} (l : List V)
    (h3 : 3 ≤ l.length) (nd : l.Nodup) (mem : ∀ x, S x ↔ x ∈ l)
    (sym : ∀ ⦃x y⦄, E x y → E y x) (c : l.IsChain E)
    (close : ∀ a ∈ l.getLast?, ∀ b ∈ l.head?, E a b) : Ham S E := by
  refine ham_of_list l h3 nd mem sym (fun i h => List.isChain_iff_getElem.mp c i h) ?_
  refine close _ ?_ _ ?_
  · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl

theorem changes_le {n : ℕ} (x : Sign n) : Changes x ≤ n - 1 := by
  unfold Changes
  generalize (fun i : Fin n => if h : i.val+1 < n then x i ^^ x ⟨i.val+1,h⟩ else false) = u
  induction n - 1 with
  | zero => exact le_rfl
  | succ m ih =>
    rw [count]
    split
    · have := Bool.toNat_le (u ⟨m, by assumption⟩); omega
    · omega

theorem ham_cube (n : ℕ) (h : 2 ≤ n) : Ham (@Tope n (n-1)) Adj := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
  refine ham_of_chain (gray (m+2)) ?_ (nodup_gray _)
    (fun x => ⟨fun _ => mem_gray _ x, fun _ => changes_le x⟩)
    (fun _ _ => Adj.symm) (chain_gray _) ?_
  · have : ∀ k, (gray k).length = 2^k := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => simp [gray, ih]; ring
    rw [this, pow_succ, pow_succ]
    have := Nat.one_le_two_pow (n := m); omega
  · intro a ha b hb
    rw [last_gray] at ha; rw [head_gray] at hb
    cases ha; cases hb
    have := adj_head true (fun _ : Fin (m+1) => false)
    convert this using 1
    funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp

end Alternating
