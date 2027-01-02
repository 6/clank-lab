import Advice

/-! A countable collection of finite constraints, each rare on its own
coordinate with the rest fixed. The dependencies can be cyclic. -/
namespace BlackBox
open Separation Separation.Batch Finset Function
open scoped Classical
noncomputable section

variable {B : ℕ → Type} [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
abbrev Wld (B : ℕ → Type) := ∀ i, B i
abbrev Box (B : ℕ → Type) (N : ℕ) := ∀ i : Fin N, B i.val

variable (bad : ℕ → Wld B → Prop)

def fill {N : ℕ} (x : Box B N) : Wld B :=
  fun k => if h : k < N then x ⟨k,h⟩ else Classical.arbitrary _

def swapAt {N : ℕ} (k : Fin N) :
    Box B N × B k.val ≃ Box B N × B k.val :=
  let s : Box B N × B k.val → Box B N × B k.val :=
    fun a => (update a.1 k a.2, a.1 k)
  have h : LeftInverse s s := by intro a; simp [s]
  ⟨s,s,h,h⟩

omit [∀ i, Fintype (B i)] in
lemma fill_update {N k : ℕ} (hk : k < N) (x : Box B N) (u : B k) :
    fill (update x ⟨k,hk⟩ u) = update (fill x) k u := by
  funext j
  by_cases h : j = k
  · subst j; simp [fill,hk]
  rw [update_of_ne h]
  unfold fill
  split
  · rename_i hj
    exact update_of_ne (show (⟨j,hj⟩ : Fin N) ≠ ⟨k,hk⟩ from
      fun e => h (congrArg Fin.val e)) _ _
  · rfl

def Rare (bad : ℕ → Wld B → Prop) :=
  ∀ k w, (∑ u : B k, ind (bad k (update w k u))) ≤
    (Fintype.card (B k) : ℚ) * (1/2:ℚ)^(k+1)

lemma marginal (h : Rare bad) {N k : ℕ} (hk : k < N) :
    (∑ x : Box B N, ind (bad k (fill x))) ≤
      (Fintype.card (Box B N) : ℚ) * (1/2:ℚ)^(k+1) := by
  let c := (Fintype.card (B k) : ℚ)
  have pos : 0 < c := by unfold c; exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ pos
  have he := (swapAt (B:=B) ⟨k,hk⟩).sum_comp
    (fun a => ind (bad k (fill a.1)))
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  change (∑ x : Box B N, ∑ u : B k, ind (bad k (fill (update x ⟨k,hk⟩ u)))) =
    ∑ x : Box B N, ∑ _u : B k, ind (bad k (fill x)) at he
  simp only [fill_update hk,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at he
  unfold c
  rw [← he]
  refine (sum_le_sum (s:=univ) fun x _ => h k (fill x)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,mul_left_comm]

lemma finite_ok (h : Rare bad) (N : ℕ) : ∃ w, ∀ k < N, ¬ bad k w := by
  have ht := sum_le_sum (s:=range N) fun k hk => marginal bad h (mem_range.mp hk)
  rw [← mul_sum,geometric,sum_comm] at ht
  have small : (∑ x : Box B N, ∑ k ∈ range N, ind (bad k (fill x))) <
      ∑ _x : Box B N, (1:ℚ) := by
    refine ht.trans_lt ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
    apply mul_lt_mul_of_pos_left _ (by exact_mod_cast Fintype.card_pos)
    exact sub_lt_self _ (by positivity)
  obtain ⟨x,_,hx⟩ := exists_lt_of_sum_lt small
  refine ⟨fill x,fun k hk hb => hx.not_ge ?_⟩
  have hh := single_le_sum (f:=fun j => ind (bad j (fill x)))
    (fun j _ => by unfold ind; split <;> norm_num) (mem_range.mpr hk)
  simpa [ind,hb] using hh

def Possible (t : ℕ) (x : Wld B) :=
  ∀ N : ℕ, ∃ w, (∀ k < N, ¬ bad k w) ∧ ∀ j < t, w j = x j

lemma extend {t} {x : Wld B} (hx : Possible bad t x) :
    ∃ u, Possible bad (t+1) (update x t u) := by
  by_contra! no
  unfold Possible at no
  push Not at no
  choose N hN using no
  obtain ⟨u,_,hu⟩ := exists_max_image univ N univ_nonempty
  obtain ⟨w,hw,he⟩ := hx (N u)
  obtain ⟨j,hj,hne⟩ := hN (w t) w (fun k hk => hw k (hk.trans_le (hu _ (mem_univ _))))
  by_cases h : j = t
  · subst j; simp at hne
  rw [update_of_ne h] at hne
  exact hne (he j (by omega))

/-- No independence of the events, or ordering of the queries, is assumed. -/
theorem freeze (h : Rare bad)
    (dep : ∀ k, ∃ l, ∀ x y, (∀ i < l, x i = y i) → bad k x → bad k y) :
    ∃ w, ∀ k, ¬ bad k w := by
  let step (t) (x : {x // Possible bad t x}) : {y // Possible bad (t+1) y} :=
    ⟨update x.val t (extend bad x.property).choose,(extend bad x.property).choose_spec⟩
  have ini : Possible bad 0 (Classical.arbitrary _) := by
    intro N
    obtain ⟨w,hw⟩ := finite_ok bad h N
    exact ⟨w,hw,by simp⟩
  let a : ∀ t, {x // Possible bad t x} := Nat.rec ⟨_,ini⟩ step
  let w : Wld B := fun i => (a (i+1)).val i
  have eq (i t : ℕ) (hi : i < t) : w i = (a t).val i := by
    induction t,hi using Nat.le_induction with
    | base => rfl
    | succ t ht ih =>
      change w i = update (a t).val t _ i
      rw [update_of_ne (by omega : i ≠ t),ih]
  refine ⟨w,fun k hb => ?_⟩
  obtain ⟨l,hl⟩ := dep k
  obtain ⟨y,hy,he⟩ := (a l).property (k+1)
  exact hy k (by omega) (hl w y (fun i hi => (eq i l hi).trans (he i hi).symm) hb)

#print axioms freeze
end
end BlackBox
