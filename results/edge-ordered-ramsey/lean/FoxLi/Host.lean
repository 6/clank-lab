import FoxLi.Levels
import FoxLi.Labels
import FoxLi.Walk
import Mathlib.Data.List.Lex

set_option linter.unusedSectionVars false

/-! The host: nested vertex sets, a terminal node and bin for pairs, and an order of the pairs. -/

namespace FoxLi
open Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {L M S : ℕ}

abbrev Pth (L M : ℕ) := List (Fin L × Fin M)

/-- The pair with terminal `τ` lies in bin `β` of the node `π`. -/
def Under (π : Pth L M) (β : Fin L) (τ : Pth L M × Fin L) : Prop :=
  (τ.1 = π ∧ τ.2 = β) ∨ ∃ i, (β, i) :: π <:+ τ.1

structure Host (V : Type*) [Fintype V] [DecidableEq V] (L M T P b a0 S m B : ℕ) (ηs δ η κ : ℝ) where
  W : Pth L M → Finset V
  /-- terminal node and bin of a pair -/
  tm : Sym2 V → Option (Pth L M × Fin L)
  /-- extension of the terminal graph of a node and bin to all pairs -/
  R : Pth L M → Fin L → V → V → Prop
  /-- the order of the pairs -/
  rk : Sym2 V → ℕ
  root : W [] = univ
  reg : Reg W T b a0 ηs S
  diag : ∀ u, tm s(u, u) = none
  spread : ∀ π β, π.length < T → Spread (R π β) P δ η κ m B
  term : ∀ π β u v, π.length < T → u ≠ v → u ∈ W π → v ∈ W π → R π β u v →
    tm s(u, v) = some (π, β)
  inj : Function.Injective rk
  mono : ∀ π β β' e e' τ τ', β < β' → tm e = some τ → tm e' = some τ' → Under π β τ →
    Under π β' τ' → rk e < rk e'

/-- An order that refines the lexicographic order of keys. -/
lemma exists_rank {E : Type*} [Fintype E] {A : Type*} [LinearOrder A] (key : E → A) :
    ∃ r : E → ℕ, Function.Injective r ∧ ∀ e e', key e < key e' → r e < r e' := by
  let f : E → A ×ₗ Fin (Fintype.card E) := fun e => toLex (key e, Fintype.equivFin E e)
  have fi : Function.Injective f := fun e e' h => by
    have := congrArg (fun x => (ofLex x).2) h
    exact (Fintype.equivFin E).injective this
  have st : ∀ e e', f e < f e' → #{x | f x < f e} < #{x | f x < f e'} := by
    intro e e' h
    refine card_lt_card ⟨fun x hx => ?_, fun hs => ?_⟩
    · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.trans h⟩
    · exact lt_irrefl _ (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ e, h⟩))).2
  refine ⟨fun e => #{x | f x < f e}, fun e e' h => ?_, fun e e' h => st e e' ?_⟩
  · rcases lt_trichotomy (f e) (f e') with h' | h' | h'
    · exact absurd h (st _ _ h').ne
    · exact fi h'
    · exact absurd h (st _ _ h').ne'
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)

def pkey (π : Pth L M) : List ℕ := π.reverse.flatMap fun e => [e.1.val, e.2.val]
def tkey (τ : Pth L M × Fin L) : List ℕ := pkey τ.1 ++ [τ.2.val]

lemma tkey_under {π : Pth L M} {β : Fin L} {τ : Pth L M × Fin L} (h : Under π β τ) :
    ∃ l, tkey τ = pkey π ++ β.val :: l := by
  rcases h with ⟨h1, h2⟩ | ⟨i, l, h⟩
  · exact ⟨[], by simp [tkey, h1, h2]⟩
  · refine ⟨i.val :: (pkey l ++ [τ.2.val]), ?_⟩
    simp only [tkey, ← h, pkey, List.reverse_append, List.reverse_cons, List.flatMap_append]
    simp

lemma key_lt (l l1 l2 : List ℕ) {a b : ℕ} (h : a < b) : l ++ a :: l1 < l ++ b :: l2 := by
  induction l with
  | nil => exact List.Lex.rel h
  | cons x l ih => exact List.Lex.cons ih

theorem exists_host [NeZero S] (hLM : L * M = S ^ 2) (T : ℕ) {P m B b a0 : ℕ}
    {ηs l r K η κ H lam δ : ℝ}
    (y : ℕ → ℝ) (hηs : 0 ≤ ηs) (hy : ∀ j, 0 ≤ y j) (hl : 0 < l)
    (hyy : ∀ j < T, l + (Real.exp (y j) - 1) ≤ y (j+1))
    (r0 : 0 < r) (r1 : r ≤ 1) (hr : r * Fintype.card V ≤ 1)
    (hrb : Real.exp (-(ηs ^ 2 / (2 * S))) ^ b ≤ r ^ 2)
    (hfail : ∀ m < T, (L * M : ℝ) ^ m * L * (2 ^ M * (3 * r ^ a0)) < 1 / 2)
    (hK : 0 < K) (hstart : (Fintype.card V : ℝ) ^ 2 * Real.exp (y T) ≤ K)
    (hP : 0 < P) (hcap : L * (Real.log (2 ^ T * K) / l) ≤ P)
    (hη : 0 ≤ η) (hκ : 0 ≤ κ)
    (hH1 : 1 ≤ H) (hH : m * (η * (κ * B)) ≤ H) (hlam : 0 < lam) (hs : 2 * lam * H * P ≤ 1)
    (hcount : (∑ t ∈ range T, (L * M : ℝ) ^ t) * L *
        (3 * (2 ^ Fintype.card V * 2 ^ Fintype.card V * 2 ^ m
        * (2 ^ Fintype.card V) ^ m * ((B + 1) ^ m) ^ Fintype.card V))
      * Real.exp (4 * lam ^ 2 * H ^ 2 * P * (Fintype.card V : ℝ) ^ 2 - lam * δ) < 1) :
    Nonempty (Host V L M T P b a0 S m B ηs δ η κ) := by
  obtain ⟨W, w1, w2, w3, w4⟩ := exists_sets hLM T y hηs hy hl.le hyy r0 r1 hr hrb hfail hK hstart
  let Λ := (t : Fin T) × List.Vector (Fin L × Fin M) t × Fin L
  let Te : Sym2 V → Finset Λ := fun e => univ.filter fun τ => ∀ v ∈ e, v ∈ W τ.2.1.toList
  have cT : ∀ e : Sym2 V, ¬ e.IsDiag → #(Te e) ≤ P := by
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      intro hd
      have huv : u ≠ v := fun h => hd (by simp [h])
      have a := w4 u v huv
      have a' : ∑ t ∈ range T, Zn W t u v ≤ Real.log (2 ^ T * K) / l := by
        rw [le_div_iff₀ hl, mul_comm]
        rw [← Real.log_exp (l * ∑ t ∈ range T, Zn W t u v)]
        exact Real.log_le_log (Real.exp_pos _) a
      have c : (#(Te s(u, v)) : ℝ) = L * ∑ t ∈ range T, Zn W t u v := by
        simp only [Te]
        rw [card_filter]; push_cast
        rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range (fun t => Zn W t u v), mul_sum]
        refine sum_congr rfl fun t _ => ?_
        rw [Fintype.sum_prod_type]
        unfold Zn; rw [mul_sum]
        refine sum_congr rfl fun π _ => ?_
        unfold ind; simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq]
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        congr 1; split_ifs <;> rfl
      have : (#(Te s(u, v)) : ℝ) ≤ P := by
        rw [c]; exact (mul_le_mul_of_nonneg_left a' (by positivity)).trans hcap
      exact_mod_cast this
  let g : Λ → Sym2 V → Fin P := fun τ e =>
    if h : τ ∈ Te e ∧ #(Te e) ≤ P then Fin.castLE h.2 ((Te e).equivFin ⟨τ, h.1⟩) else ⟨0, hP⟩
  have ginj : ∀ e, #(Te e) ≤ P → ∀ τ ∈ Te e, ∀ τ' ∈ Te e, g τ e = g τ' e → τ = τ' := by
    intro e he τ h τ' h' hg
    simp only [g, dif_pos (And.intro h he), dif_pos (And.intro h' he)] at hg
    have := (Te e).equivFin.injective (Fin.castLE_injective _ hg)
    exact congrArg Subtype.val this
  have cΛ : (Fintype.card Λ : ℝ) = (∑ t ∈ range T, (L * M : ℝ) ^ t) * L := by
    simp only [Λ, Fintype.card_sigma, Fintype.card_prod, card_vector, Fintype.card_fin]
    push_cast
    rw [← sum_mul, Fin.sum_univ_eq_sum_range (fun t => ((L:ℝ) * M) ^ t)]
  obtain ⟨ζ, hζ⟩ := exists_labels (V := V) hP g hη hκ hH1 hH hlam hs (by rw [cΛ]; exact hcount)
  let pr : Λ → Pth L M × Fin L := fun τ => (τ.2.1.toList, τ.2.2)
  let tm : Sym2 V → Option (Pth L M × Fin L) := fun e =>
    if h : ¬ e.IsDiag ∧ ∃ τ ∈ Te e, ζ e = g τ e then some (pr h.2.choose) else none
  obtain ⟨rk, k1, k2⟩ := exists_rank fun e : Sym2 V => (tm e).elim [] tkey
  let mk : ∀ π : Pth L M, π.length < T → Fin L → Λ := fun π h β => ⟨⟨π.length, h⟩, ⟨π, rfl⟩, β⟩
  refine ⟨⟨W, tm, fun π β u v => if h : π.length < T then ζ s(u, v) = g (mk π h β) s(u, v) else False,
    rk, w1, w3, fun u => ?_, fun π β h => ?_, fun π β u v h huv hu hv hR => ?_, k1, ?_⟩⟩
  · simp [tm]
  · simp only [dif_pos h]; exact hζ (mk π h β)
  · simp only [dif_pos h] at hR
    have nd : ¬ (s(u, v)).IsDiag := by simpa using huv
    have mem : mk π h β ∈ Te s(u, v) := by
      refine mem_filter.mpr ⟨mem_univ _, fun w hw => ?_⟩
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact hu
      · exact hv
    have ex : ∃ τ ∈ Te s(u, v), ζ s(u, v) = g τ s(u, v) := ⟨_, mem, hR⟩
    have c := ex.choose_spec
    have : ex.choose = mk π h β := ginj _ (cT _ nd) _ c.1 _ mem (c.2.symm.trans hR)
    simp only [tm, dif_pos (And.intro nd ex)]
    rw [this]; rfl
  · intro π β β' e e' τ τ' hβ he he' h h'
    refine k2 e e' ?_
    simp only [he, he', Option.elim]
    obtain ⟨l1, q1⟩ := tkey_under h
    obtain ⟨l2, q2⟩ := tkey_under h'
    rw [q1, q2]; exact key_lt _ _ _ hβ

/-! ### Coloured hosts -/

lemma sum_ind_le {β : Type*} [Fintype β] {p : β → Prop} {q : Prop} (h : ∀ b, p b → q)
    (h' : ∀ b b', p b → p b' → b = b') : ∑ b, ind (p b) ≤ ind q := by
  by_cases hq : ∃ b, p b
  · obtain ⟨b, hb⟩ := hq
    rw [ind_true (h b hb), sum_eq_single b, ind_true hb]
    · intro b' _ hne; exact ind_false fun hb' => hne (h' _ _ hb' hb)
    · simp
  · push Not at hq
    rw [sum_eq_zero fun b _ => ind_false (hq b)]; exact ind_nonneg _

lemma suffix_unique {A : Type*} {x x' : A} {l t : List A} (h : x :: l <:+ t) (h' : x' :: l <:+ t) :
    x = x' := by
  have := List.suffix_of_suffix_length_le h h' (by simp)
  have := this.eq_of_length (by simp)
  exact (List.cons.inj this).1

lemma under_unique {π : Pth L M} {β β' : Fin L} {τ : Pth L M × Fin L} (h : Under π β τ)
    (h' : Under π β' τ) : β = β' := by
  rcases h with ⟨h1, h2⟩ | ⟨i, h⟩ <;> rcases h' with ⟨h1', h2'⟩ | ⟨i', h'⟩
  · exact h2.symm.trans h2'
  · have := h'.length_le; rw [h1] at this; simp at this
  · have := h.length_le; rw [h1'] at this; simp at this
  · exact congrArg Prod.fst (suffix_unique h h')

variable {T P b a0 m B : ℕ} {ηs δ η κ : ℝ}

/-- The defects of a coloured host. -/
noncomputable def Host.field (X : Host V L M T P b a0 S m B ηs δ η κ) (hS : 0 < S) (hη : ηs < 1)
    (col : Sym2 V → Bool) : Field V L M T (S / (1 - ηs)) a0 b where
  W := X.W
  Ed π c u v := ind (∃ τ, X.tm s(u, v) = some τ ∧ π <:+ τ.1 ∧ col s(u, v) ≠ c)
  EB π β c u v := ind (∃ τ, X.tm s(u, v) = some τ ∧ Under π β τ ∧ col s(u, v) ≠ c)
  Ed0 _ _ _ _ := ind_nonneg _
  EB0 _ _ _ _ _ := ind_nonneg _
  bins π c u v := by
    refine sum_ind_le ?_ ?_
    · rintro β ⟨τ, h1, h2, h3⟩
      refine ⟨τ, h1, ?_, h3⟩
      rcases h2 with ⟨h, -⟩ | ⟨i, h⟩
      · rw [h]
      · exact (List.suffix_cons _ _).trans h
    · rintro β β' ⟨τ, h1, h2, h3⟩ ⟨τ', h1', h2', h3'⟩
      have : τ = τ' := by rw [h1] at h1'; exact Option.some.inj h1'
      subst this; exact under_unique h2 h2'
  kids π β c u v := by
    refine sum_ind_le ?_ ?_
    · rintro i ⟨τ, h1, h2, h3⟩; exact ⟨τ, h1, Or.inr ⟨i, h2⟩, h3⟩
    · rintro i i' ⟨τ, h1, h2, h3⟩ ⟨τ', h1', h2', h3'⟩
      have : τ = τ' := by rw [h1] at h1'; exact Option.some.inj h1'
      subst this; exact congrArg Prod.snd (suffix_unique h2 h2')
  reg π hπ β A hA hA0 := by
    have := X.reg π hπ β A hA (by exact_mod_cast hA0)
    refine le_trans ?_ (Nat.cast_le (α := ℝ).mpr this)
    norm_cast
    refine card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, ?_⟩
    have h := not_le.mp (mem_filter.mp hi).2
    have hS' : (0:ℝ) < S := by exact_mod_cast hS
    have h1 : 0 < 1 - ηs := by linarith
    rw [div_mul_eq_mul_div, div_lt_iff₀ h1] at h
    rw [mul_div_assoc', lt_div_iff₀ hS']
    linarith

end FoxLi
