import IncreasingPaths.Defs

/-! The remaining steps. -/

namespace IncPaths
open Finset

theorem familyBase : Family (X 0) 0 := by
  classical
  refine ⟨Unit, inferInstance, inferInstance, fun _ _ _ => 0, by simp, by simp, ?_⟩
  intro v r
  have hlen : ∀ l ∈ paths (α := X 0) (fun _ _ => 0) v r, l.length = r ∧ (v :: l).Nodup := by
    intro l hl
    simp only [paths, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hl
    exact ⟨hl.1, hl.2.1⟩
  have hle : ∀ l ∈ paths (α := X 0) (fun _ _ => 0) v r, l.length ≤ 1 := by
    intro l hl
    have := (hlen l hl).2.length_le_card
    have hc : Fintype.card (Bool × X 0) = 2 := rfl
    rw [hc, List.length_cons] at this; omega
  have hone : (paths (α := X 0) (fun _ _ => 0) v r).card ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    have h1 := hlen a ha; have h2 := hlen b hb
    have h3 := hle a ha
    match a, b, h1, h2, h3 with
    | [], [], _, _, _ => rfl
    | [], y :: b, h1, h2, _ => simp at h1 h2; omega
    | x :: a, [], h1, h2, _ => simp at h1 h2; omega
    | [x], [y], h1, h2, _ =>
      have q1 := h1.2; have q2 := h2.2
      obtain ⟨v1, ⟨⟩⟩ := v; obtain ⟨x1, ⟨⟩⟩ := x; obtain ⟨y1, ⟨⟩⟩ := y
      revert q1 q2; cases v1 <;> cases x1 <;> cases y1 <;> simp
    | [x], y :: z :: b, h1, h2, _ => have := h1.1; have := h2.1; simp at *; omega
    | x :: x' :: a, _, _, _, h3 => simp at h3
  simp only [univ_unique, sum_singleton, Fintype.card_unit, Nat.cast_one, one_mul, pow_zero]
  match r with
  | 0 => simpa [psi] using hone
  | 1 =>
    have : psi 0 1 = 0 := by simp [psi]; norm_num
    rw [this]; simpa using hone
  | r + 2 =>
    have : paths (α := X 0) (fun _ _ => 0) v (r + 2) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro l hl
      have := hle l hl; have := (hlen l hl).1; omega
    rw [this]; simp; positivity

theorem Inc.take {V : Type} {A : V → V → Prop} {t : V → V → ℕ} :
    ∀ (n lo : ℕ) (v : V) (l : List V), Inc A t lo v l → Inc A t lo v (l.take n)
  | 0, _, _, _, _ => by simp [Inc]
  | _ + 1, _, _, [], _ => by simp [Inc]
  | n + 1, _, _, w :: l, ⟨h1, h2, h3⟩ => ⟨h1, h2, Inc.take n _ w l h3⟩

theorem firstMoment (α : Type) [Fintype α] (k r : ℕ) (hα : Fintype.card α = 2 ^ k)
    (h : Family α k)
    (hlt : 2 * 2 ^ k * ((2 ^ k).choose (r + 1) * Real.exp (-psi k (r + 1 : ℕ))) < 1) :
    BipBound α k r := by
  classical
  obtain ⟨Ω, _, _, t, h1, h2, hb⟩ := h
  have : ∃ ω, ∑ v, ((paths (t ω) v (r + 1)).card : ℝ) < 1 := by
    by_contra hcon
    push Not at hcon
    have a1 : (Fintype.card Ω : ℝ) ≤ ∑ ω, ∑ v, ((paths (t ω) v (r + 1)).card : ℝ) := by
      have := sum_le_sum fun ω (_ : ω ∈ (univ : Finset Ω)) => hcon ω
      simpa using this
    rw [sum_comm] at a1
    have a2 := a1.trans (sum_le_sum fun v _ => hb v (r + 1))
    rw [sum_const, card_univ, Fintype.card_prod, hα, nsmul_eq_mul, Fintype.card_bool] at a2
    push_cast at a2 hlt
    have : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
    nlinarith
  obtain ⟨ω, hω⟩ := this
  refine ⟨t ω, h1 ω, h2 ω, fun v l hn hi => ?_⟩
  by_contra hl
  have hmem : l.take (r + 1) ∈ paths (t ω) v (r + 1) := by
    simp only [paths, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨by simp; omega, ?_, hi.take _ _ _ _⟩
    have := hn.sublist (List.take_sublist (r + 2) (v :: l))
    simpa using this
  have h3 : (1:ℝ) ≤ (paths (t ω) v (r + 1)).card := by
    exact_mod_cast card_pos.2 ⟨_, hmem⟩
  have h4 := single_le_sum (f := fun v => ((paths (t ω) v (r + 1)).card : ℝ))
    (fun _ _ => by positivity) (mem_univ v)
  linarith

/-! ### Gluing -/

section Glue
variable {α : Type} {M : ℕ} {f : α → α → ℕ} {t : Bool × α → Bool × α → ℕ}

def glueT (M : ℕ) (f : α → α → ℕ) (t : Bool × α → Bool × α → ℕ) (v w : Bool × α) : ℕ :=
  if v.1 = w.1 then f v.2 w.2 else M + t v w

theorem glue2 (hf : ∀ v w, f v w < M) : ∀ (l : List (Bool × α)) (lo : ℕ) (v), M ≤ lo →
    Inc Any (glueT M f t) lo v l → Inc Bip t (lo - M) v l
  | [], _, _, _, _ => trivial
  | w :: l, lo, v, hlo, ⟨_, hb, hc⟩ => by
    have hne : v.1 ≠ w.1 := by
      intro h
      have := hf v.2 w.2
      simp only [glueT, h, ite_eq_left] at hb
      omega
    have hcv : glueT M f t v w = M + t v w := by simp [glueT, hne]
    have h2 := glue2 hf l _ w (hlo.trans hb) hc
    rw [hcv] at h2 hb
    exact ⟨hne, by omega, by simpa using h2⟩

theorem glue1 (hf : ∀ v w, f v w < M) : ∀ (l : List (Bool × α)) (lo : ℕ) (v),
    Inc Any (glueT M f t) lo v l → ∃ l1 l2 u, l = l1.map (Prod.mk v.1) ++ l2 ∧
      Inc Any f lo v.2 l1 ∧ Inc Bip t 0 u l2 ∧ u ∈ (v :: l1.map (Prod.mk v.1)) ∧
      List.Sublist (u :: l2) (v :: l)
  | [], _, v, _ => ⟨[], [], v, rfl, trivial, trivial, by simp, by simp⟩
  | w :: l, lo, v, h => by
    obtain ⟨ha, hb, hc⟩ := h
    by_cases he : v.1 = w.1
    · obtain ⟨l1, l2, u, h2, h3, h4, h5, h6⟩ := glue1 hf l _ w hc
      have hcv : glueT M f t v w = f v.2 w.2 := by simp [glueT, he]
      rw [hcv] at hb h3
      refine ⟨w.2 :: l1, l2, u, ?_, ⟨trivial, hb, h3⟩, h4, ?_, h6.cons _⟩
      · rw [he, List.map_cons, List.cons_append, ← h2]
      · rw [he]; exact List.mem_cons_of_mem _ h5
    · have hcv : glueT M f t v w = M + t v w := by simp [glueT, he]
      have := glue2 hf (w :: l) (glueT M f t v w) v (by omega) ⟨ha, le_rfl, hc⟩
      refine ⟨[], w :: l, v, by simp, trivial, ?_, by simp, List.Sublist.refl _⟩
      exact ⟨this.1, Nat.zero_le _, this.2.2⟩

theorem glue (α : Type) (k L g : ℕ) (h1 : KBound α k L) (h2 : BipBound α k g) :
    KBound (Bool × α) (k + 1) (L + g) := by
  obtain ⟨f, f1, f2, f3⟩ := h1
  obtain ⟨t, t1, t2, t3⟩ := h2
  refine ⟨glueT (2 ^ k) f t, ?_, ?_, ?_⟩
  · intro v w
    have := f1 v.2 w.2; have := t1 v w
    simp only [glueT, pow_succ]; split_ifs <;> omega
  · intro v w
    simp only [glueT, eq_comm (a := v.1)]
    rw [f2, t2]
  · intro v l hn hi
    obtain ⟨l1, l2, u, e, i1, i2, _, s⟩ := glue1 f1 l 0 v hi
    have n2 := t3 u l2 (hn.sublist s) i2
    have n1 := f3 v.2 l1 (by
      have : (v :: l1.map (Prod.mk v.1)).Nodup := by
        refine hn.sublist ?_
        rw [e]; exact (List.sublist_append_left _ _).cons_cons _
      have h : v :: l1.map (Prod.mk v.1) = (v.2 :: l1).map (Prod.mk v.1) := rfl
      rw [h] at this; exact this.of_map) i1
    rw [e]; simp; omega

end Glue

/-! ### Transfer to injective labels and Mathlib walks -/

theorem transfer (α : Type) [Fintype α] (k L n : ℕ) (hn : n ≤ Fintype.card α)
    (h : KBound α k L) :
    ∃ f : Sym2 (Fin n) → ℕ, Function.Injective f ∧
      ∀ (u v : Fin n) (p : (SimpleGraph.completeGraph (Fin n)).Walk u v),
        p.IsPath → (p.edges.map f).Pairwise (· < ·) → p.length ≤ L := by
  classical
  obtain ⟨t, _, t2, t3⟩ := h
  obtain ⟨e⟩ : Nonempty (Fin n ↪ α) := Function.Embedding.nonempty_of_card_le (by simpa using hn)
  let g : Sym2 (Fin n) → ℕ := Sym2.lift ⟨fun a b => t (e a) (e b), fun a b => t2 _ _⟩
  let N := Fintype.card (Sym2 (Fin n))
  let i : Sym2 (Fin n) ≃ Fin N := Fintype.equivFin _
  have hlt : ∀ a b, g a * N + i a ≤ g b * N + i b → g a ≤ g b := by
    intro a b h
    by_contra hc
    push Not at hc
    have := (i b).2
    have : (g b + 1) * N ≤ g a * N := Nat.mul_le_mul_right _ hc
    rw [add_mul] at this; omega
  refine ⟨fun a => g a * N + i a, ?_, ?_⟩
  · intro a b h
    dsimp only at h
    have h1 := hlt a b h.le
    have h2 := hlt b a h.ge
    have : g a = g b := le_antisymm h1 h2
    rw [this] at h
    exact i.injective (Fin.ext (by omega))
  · intro u v p hp hinc
    have key : ∀ (u v : Fin n) (p : (SimpleGraph.completeGraph (Fin n)).Walk u v) (lo : ℕ),
        (p.edges.map fun a => g a * N + i a).Pairwise (· < ·) → (∀ a ∈ p.edges, lo ≤ g a) →
        Inc Any t lo (e u) (p.support.tail.map e) := by
      intro u v p
      induction p with
      | nil => intro lo _ _; simp [Inc]
      | @cons a b c hab p ih =>
        intro lo h1 h2
        rw [SimpleGraph.Walk.edges_cons, List.map_cons, List.pairwise_cons] at h1
        rw [SimpleGraph.Walk.support_cons, List.tail_cons, ← SimpleGraph.Walk.cons_tail_support,
          List.map_cons]
        refine ⟨trivial, h2 s(a, b) (by simp), ih _ h1.2 ?_⟩
        intro x hx
        exact hlt s(a, b) x (h1.1 _ (List.mem_map_of_mem hx)).le
    have := t3 (e u) (p.support.tail.map e) ?_ (key u v p 0 hinc fun _ _ => Nat.zero_le _)
    · simpa using this
    · rw [← List.map_cons, SimpleGraph.Walk.cons_tail_support]
      exact hp.support_nodup.map e.injective

/-! ### Numerics -/

theorem psi_ge (k r : ℕ) : ((k:ℝ) + 1) * r ^ 2 / (8 * 2 ^ k) - 5 / 8 * r ≤ psi k r := by
  have : (0:ℝ) ≤ 1 / (2 * 2 ^ k) * r := by positivity
  simp only [psi]; linarith

theorem numeric (δ : ℝ) (hδ : 0 < δ) : ∃ k₀ : ℕ, ∀ k r : ℕ, k₀ ≤ k → δ * 2 ^ k ≤ r → r ≤ 2 ^ k →
    2 * 2 ^ k * (((2 ^ k).choose r : ℝ) * Real.exp (-psi k r)) < 1 := by
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (24 / δ ^ 2)
  refine ⟨k₀, fun k r hk h1 h2 => ?_⟩
  set m : ℝ := 2 ^ k with hm
  have hmp : 0 < m := by positivity
  have hr : (r:ℝ) ≤ m := by rw [hm]; exact_mod_cast h2
  have hkk : 24 < (k:ℝ) * δ ^ 2 := by
    rw [div_lt_iff₀ (by positivity)] at hk₀
    have : (k₀:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [sq_nonneg δ]
  have hc : ((2 ^ k).choose r : ℝ) ≤ Real.exp m := by
    have h3 : ((2 ^ k).choose r : ℝ) ≤ 2 ^ (2 ^ k) := by exact_mod_cast Nat.choose_le_two_pow _ _
    refine h3.trans ?_
    have : m = ((2 ^ k : ℕ) : ℝ) * 1 := by rw [hm]; push_cast; ring
    rw [this, Real.exp_nat_mul]
    gcongr
    have := Real.add_one_le_exp (1:ℝ); linarith
  have h2m : 2 * m ≤ Real.exp m := by
    have a := Real.add_one_le_exp (m - 1)
    have b := Real.add_one_le_exp (1:ℝ)
    have : Real.exp m = Real.exp (m - 1) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
    rw [this]; nlinarith
  have hq : 3 * m ≤ ((k:ℝ) + 1) * r ^ 2 / (8 * m) := by
    rw [le_div_iff₀ (by positivity)]
    have : (δ * m) ^ 2 ≤ (r:ℝ) ^ 2 := by gcongr
    have h5 : ((k:ℝ) + 1) * (δ * m) ^ 2 ≤ (k + 1) * r ^ 2 := by gcongr
    nlinarith [sq_nonneg (δ * m), mul_pos hmp hmp]
  have hp := psi_ge k r
  calc _ ≤ Real.exp m * (Real.exp m * Real.exp (-psi k r)) := by gcongr
    _ = Real.exp (m + (m - psi k r)) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ < 1 := by rw [Real.exp_lt_one_iff]; linarith

end IncPaths
