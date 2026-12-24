import PCD.Glue
import PCD.Fast

/-!
# Colouring counts of glued graphs
-/

namespace PCD

open Finset

open Classical in
/-- Number of proper colourings with given rim colours. -/
noncomputable def ext (K : Cfg) {q : ℕ} (ρ : Fin 4 → Fin q) : ℤ :=
  ∑ c : K.V → Fin q, if (∀ u v, K.G.Adj u v → c u ≠ c v) ∧ c ∘ K.rim = ρ then 1 else 0

/-- Neighbours on the rim have different colours. -/
def Cyc {q : ℕ} (ρ : Fin 4 → Fin q) : Prop := ρ 0 ≠ ρ 1 ∧ ρ 1 ≠ ρ 2 ∧ ρ 2 ≠ ρ 3 ∧ ρ 3 ≠ ρ 0

/-- The three basic functions of a rim colouring. -/
def bas {q : ℕ} (h : Fin 3) (ρ : Fin 4 → Fin q) : ℤ :=
  match h with
  | 0 => 1
  | 1 => if ρ 0 = ρ 2 then 1 else 0
  | 2 => if ρ 1 = ρ 3 then 1 else 0

open Classical in
/-- `K` has state `s` for `q` colours. -/
def HasState (K : Cfg) (q : ℕ) (s : Fin 3 → ℤ) : Prop :=
  ∀ ρ : Fin 4 → Fin q, ext K ρ = if Cyc ρ then ∑ h, s h * bas h ρ else 0

variable {m : ℕ}

/-- The new edges are properly coloured. -/
def LayOK (L : Layer m) {q : ℕ} (σ : Fin 4 ⊕ Fin m → Fin q) : Prop :=
  (∀ i j, L.eo i j = true → σ (.inl i) ≠ σ (.inr j)) ∧
    ∀ j j', L.en j j' = true → j ≠ j' → σ (.inr j) ≠ σ (.inr j')

lemma proper_glue (K : Cfg) (L : Layer m) {q : ℕ} (c : K.V → Fin q) (τ : Fin m → Fin q) :
    (∀ a b, (K.glue L).Adj a b → (Sum.elim c τ) a ≠ (Sum.elim c τ) b) ↔
      (∀ u v, K.G.Adj u v → c u ≠ c v) ∧ LayOK L (Sum.elim (c ∘ K.rim) τ) := by
  constructor
  · intro h
    refine ⟨fun u v huv => h (.inl u) (.inl v) huv, fun i j hij => ?_, fun j j' hij hne => ?_⟩
    · exact h (.inl (K.rim i)) (.inr j) ⟨i, rfl, hij⟩
    · exact h (.inr j) (.inr j') ⟨hne, Or.inl hij⟩
  · rintro ⟨h1, h2, h3⟩ (u | j) (v | j') hab
    · exact h1 u v hab
    · obtain ⟨i, rfl, hi⟩ := hab; exact h2 i j' hi
    · obtain ⟨i, rfl, hi⟩ := hab; exact (h2 i j hi).symm
    · rcases hab.2 with h | h
      · exact h3 j j' h hab.1
      · exact (h3 j' j h hab.1.symm).symm

open Classical in
lemma ext_step (K : Cfg) (L : Layer m) (nr : Fin 4 → Fin 4 ⊕ Fin m) {q : ℕ} (ρ' : Fin 4 → Fin q) :
    ext (K.step L nr) ρ' = ∑ ρ : Fin 4 → Fin q, ∑ τ : Fin m → Fin q,
      if LayOK L (Sum.elim ρ τ) ∧ Sum.elim ρ τ ∘ nr = ρ' then ext K ρ else 0 := by
  have e1 : ext (K.step L nr) ρ' = ∑ c : K.V → Fin q, ∑ τ : Fin m → Fin q,
      if ((∀ u v, K.G.Adj u v → c u ≠ c v) ∧ LayOK L (Sum.elim (c ∘ K.rim) τ)) ∧
        Sum.elim (c ∘ K.rim) τ ∘ nr = ρ' then (1 : ℤ) else 0 := by
    unfold ext
    change (∑ c : K.V ⊕ Fin m → Fin q, if (∀ u v : K.V ⊕ Fin m, (K.glue L).Adj u v → c u ≠ c v) ∧
      c ∘ (K.step L nr).rim = ρ' then (1 : ℤ) else 0) = _
    rw [← (Equiv.sumArrowEquivProdArrow K.V (Fin m) (Fin q)).symm.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun c _ => sum_congr rfl fun τ _ => ?_
    have h1 : (Equiv.sumArrowEquivProdArrow K.V (Fin m) (Fin q)).symm (c, τ) = Sum.elim c τ := rfl
    have h2 : (Sum.elim c τ : K.V ⊕ Fin m → Fin q) ∘ (K.step L nr).rim
        = Sum.elim (c ∘ K.rim) τ ∘ nr := by
      funext i
      change Sum.elim c τ (K.emb (nr i)) = Sum.elim (c ∘ K.rim) τ (nr i)
      rcases nr i with a | a <;> rfl
    rw [h1, h2]
    exact if_congr (and_congr (proper_glue K L c τ) Iff.rfl) rfl rfl
  rw [e1, sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun τ _ => ?_
  rw [← sum_fiberwise_of_maps_to (g := fun c : K.V → Fin q => c ∘ K.rim)
    (t := (univ : Finset (Fin 4 → Fin q))) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun ρ _ => ?_
  rw [sum_filter]
  unfold ext
  split_ifs with h
  · refine sum_congr rfl fun c _ => ?_
    by_cases hc : c ∘ K.rim = ρ
    · subst hc; simp [h.1, h.2]
    · simp [hc]
  · refine sum_eq_zero fun c _ => ?_
    split_ifs with hc h'
    · subst hc; exact absurd ⟨h'.1.2, h'.2⟩ h
    · rfl
    · rfl

lemma ite_irr {P : Prop} (i₁ i₂ : Decidable P) (a b : ℤ) :
    @ite ℤ P i₁ a b = @ite ℤ P i₂ a b := by rw [Subsingleton.elim i₁ i₂]

open Classical in
/-- Counting identity of a layer: the matrix `M` describes it for `q` colours. -/
def LayerMatrix (L : Layer m) (nr : Fin 4 → Fin 4 ⊕ Fin m) (q : ℕ)
    (M : Matrix (Fin 3) (Fin 3) ℤ) : Prop :=
  ∀ (h : Fin 3) (ρ' : Fin 4 → Fin q),
    (∑ ρ : Fin 4 → Fin q, ∑ τ : Fin m → Fin q,
      if (LayOK L (Sum.elim ρ τ) ∧ Cyc ρ) ∧ Sum.elim ρ τ ∘ nr = ρ' then bas h ρ else 0)
    = if Cyc ρ' then ∑ h', M h' h * bas h' ρ' else 0

theorem step_state {K : Cfg} {L : Layer m} {nr : Fin 4 → Fin 4 ⊕ Fin m} {q : ℕ}
    {M : Matrix (Fin 3) (Fin 3) ℤ} (hM : LayerMatrix L nr q M) {s : Fin 3 → ℤ}
    (hs : HasState K q s) : HasState (K.step L nr) q (M.mulVec s) := by
  classical
  intro ρ'
  rw [ext_step]
  have e : ∀ (ρ : Fin 4 → Fin q) (τ : Fin m → Fin q),
      (if LayOK L (Sum.elim ρ τ) ∧ Sum.elim ρ τ ∘ nr = ρ' then ext K ρ else 0)
      = ∑ h, s h * (if (LayOK L (Sum.elim ρ τ) ∧ Cyc ρ) ∧ Sum.elim ρ τ ∘ nr = ρ'
          then bas h ρ else 0) := by
    intro ρ τ
    rw [hs ρ]
    by_cases h1 : LayOK L (Sum.elim ρ τ) <;> by_cases h2 : Cyc ρ <;>
      by_cases h3 : Sum.elim ρ τ ∘ nr = ρ' <;> simp [h1, h2, h3]
  simp only [e]
  have e2 : (∑ ρ : Fin 4 → Fin q, ∑ τ : Fin m → Fin q, ∑ h,
      s h * (if (LayOK L (Sum.elim ρ τ) ∧ Cyc ρ) ∧ Sum.elim ρ τ ∘ nr = ρ' then bas h ρ else 0))
      = ∑ h, s h * (∑ ρ : Fin 4 → Fin q, ∑ τ : Fin m → Fin q,
        if (LayOK L (Sum.elim ρ τ) ∧ Cyc ρ) ∧ Sum.elim ρ τ ∘ nr = ρ' then bas h ρ else 0) := by
    simp only [mul_sum]
    rw [sum_congr rfl fun ρ _ => sum_comm, sum_comm]
  rw [e2]
  simp only [hM _ ρ']
  split_ifs with h
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · simp

open Classical in
/-- Sum over the colourings with given colours on the new rim, when `e` lists the new rim first and
the other vertices after it. -/
lemma sum_rim (nr : Fin 4 → Fin 4 ⊕ Fin m) (e : Fin 4 ⊕ Fin m ≃ Fin 4 ⊕ Fin m)
    (he : ∀ i, e (.inl i) = nr i) {q : ℕ} (P : (Fin 4 ⊕ Fin m → Fin q) → Prop)
    (f : (Fin 4 ⊕ Fin m → Fin q) → ℤ) (ρ' : Fin 4 → Fin q) :
    (∑ ρ : Fin 4 → Fin q, ∑ τ : Fin m → Fin q,
      if P (Sum.elim ρ τ) ∧ Sum.elim ρ τ ∘ nr = ρ' then f (Sum.elim ρ τ) else 0)
    = ∑ κ : Fin m → Fin q, if P (Sum.elim ρ' κ ∘ e.symm) then f (Sum.elim ρ' κ ∘ e.symm) else 0 := by
  have h1 : ∀ F : (Fin 4 ⊕ Fin m → Fin q) → ℤ,
      (∑ ρ : Fin 4 → Fin q, ∑ τ : Fin m → Fin q, F (Sum.elim ρ τ)) = ∑ σ, F σ := by
    intro F
    rw [← (Equiv.sumArrowEquivProdArrow (Fin 4) (Fin m) (Fin q)).symm.sum_comp,
      Fintype.sum_prod_type]
    rfl
  rw [h1 fun σ => if P σ ∧ σ ∘ nr = ρ' then f σ else 0]
  rw [← (Equiv.arrowCongr e (Equiv.refl (Fin q))).sum_comp]
  rw [← h1 fun σ => _]
  rw [Finset.sum_eq_single ρ']
  · refine sum_congr rfl fun κ _ => ?_
    have h2 : (Equiv.arrowCongr e (Equiv.refl (Fin q))) (Sum.elim ρ' κ) = Sum.elim ρ' κ ∘ e.symm := by
      funext x; rfl
    have h3 : (Sum.elim ρ' κ ∘ e.symm) ∘ nr = ρ' := by
      funext i; simp [← he i]
    rw [h2]; simp only [h3, and_true]
  · intro ρ _ hne
    refine sum_eq_zero fun κ _ => ?_
    rw [ite_eq_right]
    rintro ⟨-, h⟩
    apply hne
    rw [← h]; funext i; simp [← he i, Equiv.arrowCongr]
  · intro h; exact absurd (mem_univ _) h

/-- Three weights read off the list of classes, before (`wT`) and after (`wB`) the last vertex. -/
def wT (a b c d : ℕ) (l : List ℕ) : T3 :=
  (1, if l[a]? = l[c]? then 1 else 0, if l[b]? = l[d]? then 1 else 0)

def wB (a b c d : ℕ) (h : Fin 3) (l : List ℕ) : Bool :=
  match h with
  | 0 => true
  | 1 => l[a]? = l[c]?
  | 2 => l[b]? = l[d]?

def wS {q : ℕ} (a b c d : ℕ) (h : Fin 3) (l : List (Fin q)) : ℤ :=
  match h with
  | 0 => 1
  | 1 => if l[a]? = l[c]? then 1 else 0
  | 2 => if l[b]? = l[d]? then 1 else 0

lemma wS_map {q : ℕ} (a b c d : ℕ) (h : Fin 3) (D : ℕ → Fin q) (idx : List ℕ) (k : ℕ)
    (hD : Set.InjOn D {i | i < k}) (hidx : ∀ i ∈ idx, i < k) :
    wS a b c d h (idx.map D) = if wB a b c d h idx then 1 else 0 := by
  have key : ∀ x y : ℕ, (idx.map D)[x]? = (idx.map D)[y]? ↔ idx[x]? = idx[y]? := by
    intro x y
    rw [List.getElem?_map, List.getElem?_map]
    constructor
    · intro e
      rcases hx : idx[x]? with _ | u <;> rcases hy : idx[y]? with _ | v
      · rfl
      · simp [hx, hy] at e
      · simp [hx, hy] at e
      · rw [hx, hy] at e
        simp only [Option.map_some, Option.some.injEq] at e
        rw [hD (hidx u (List.mem_of_getElem? hx)) (hidx v (List.mem_of_getElem? hy)) e]
    · intro e; rw [e]
  match h with
  | 0 => simp [wS, wB]
  | 1 => simp only [wS, wB, key, decide_eq_true_eq]
  | 2 => simp only [wS, wB, key, decide_eq_true_eq]

lemma wB_cons (a b c d : ℕ) (h : Fin 3) (j : ℕ) (idx : List ℕ) :
    (if wB (a + 1) (b + 1) (c + 1) (d + 1) h (j :: idx) then 1 else 0) = pr h (wT a b c d idx) := by
  fin_cases h <;> simp [wB, wT, pr]

/-- The four colour patterns of a properly coloured rim. -/
def pat : Fin 4 → List ℕ × ℕ
  | 0 => ([3, 2, 1, 0], 4)
  | 1 => ([2, 0, 1, 0], 3)
  | 2 => ([1, 2, 1, 0], 3)
  | 3 => ([1, 0, 1, 0], 2)

/-- Value of the basic functions on a pattern. -/
def patBas : Fin 4 → Fin 3 → ℤ
  | 0 => ![1, 0, 0]
  | 1 => ![1, 1, 0]
  | 2 => ![1, 0, 1]
  | 3 => ![1, 1, 1]

lemma pattern {q : ℕ} (ρ : Fin 4 → Fin q) (h : Cyc ρ) :
    ∃ (p : Fin 4) (D : ℕ → Fin q), Set.InjOn D {i | i < (pat p).2} ∧
      (pat p).1.map D = [ρ 3, ρ 2, ρ 1, ρ 0] ∧ ∀ h, bas h ρ = patBas p h := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  by_cases a : ρ 0 = ρ 2 <;> by_cases b : ρ 1 = ρ 3
  · refine ⟨3, fun n => if n = 0 then ρ 0 else ρ 1, ?_, ?_, ?_⟩
    · intro x hx y hy hxy
      simp only [pat, Set.mem_ofPred_eq] at hx hy
      interval_cases x <;> interval_cases y <;> simp_all
    · simp [pat, a, b]
    · intro h; fin_cases h <;> simp [bas, patBas, a, b]
  · refine ⟨1, fun n => if n = 0 then ρ 0 else if n = 1 then ρ 1 else ρ 3, ?_, ?_, ?_⟩
    · intro x hx y hy hxy
      simp only [pat, Set.mem_ofPred_eq] at hx hy
      interval_cases x <;> interval_cases y <;> simp_all [eq_comm]
    · simp [pat, a]
    · intro h; fin_cases h <;> simp [bas, patBas, a, b]
  · refine ⟨2, fun n => if n = 0 then ρ 0 else if n = 1 then ρ 1 else ρ 2, ?_, ?_, ?_⟩
    · intro x hx y hy hxy
      simp only [pat, Set.mem_ofPred_eq] at hx hy
      interval_cases x <;> interval_cases y <;> simp_all [eq_comm]
    · simp [pat, b]
    · intro h; fin_cases h <;> simp [bas, patBas, a, b]
  · refine ⟨0, fun n => if n = 0 then ρ 0 else if n = 1 then ρ 1 else if n = 2 then ρ 2 else ρ 3,
      ?_, ?_, ?_⟩
    · intro x hx y hy hxy
      simp only [pat, Set.mem_ofPred_eq] at hx hy
      interval_cases x <;> interval_cases y <;> simp_all [eq_comm]
    · simp [pat]
    · intro h; fin_cases h <;> simp [bas, patBas, a, b]

/-- **From a pattern table to the matrix of a layer.** -/
theorem layerMatrix_of_table {L : Layer m} {nr : Fin 4 → Fin 4 ⊕ Fin m}
    (e : Fin 4 ⊕ Fin m ≃ Fin 4 ⊕ Fin m) (he : ∀ i, e (.inl i) = nr i)
    (steps : List (List ℕ)) (hm : steps.length = m)
    (hst : ∀ t nb, steps[t]? = some nb → ∀ i ∈ nb, i < 4 + t)
    (a b c d : ℕ) (q : ℕ)
    (hchk : ∀ (ρ' : Fin 4 → Fin q) (κ : Fin steps.length → Fin q),
      let σ : Fin 4 ⊕ Fin m → Fin q := Sum.elim ρ' (κ ∘ Fin.cast hm.symm) ∘ e.symm
      ((LayOK L σ ∧ Cyc (σ ∘ Sum.inl)) ↔
        (Cyc ρ' ∧ chk steps [ρ' 3, ρ' 2, ρ' 1, ρ' 0] (List.ofFn κ))) ∧
      ∀ h, bas h (σ ∘ Sum.inl) = wS a b c d h ((List.ofFn κ).reverse ++ [ρ' 3, ρ' 2, ρ' 1, ρ' 0]))
    (M : Matrix (Fin 3) (Fin 3) ℤ)
    (hM : ∀ p h, ev q (pat p).2 (cnt (wB a b c d h) steps (pat p).1 (pat p).2)
      = ∑ h', M h' h * patBas p h') :
    LayerMatrix L nr q M := by
  classical
  intro h ρ'
  subst hm
  have e1 := sum_rim nr e he (fun σ : Fin 4 ⊕ Fin steps.length → Fin q =>
    LayOK L σ ∧ Cyc (σ ∘ Sum.inl)) (fun σ => bas h (σ ∘ Sum.inl)) ρ'
  simp only [Sum.elim_comp_inl] at e1
  suffices hh : (∑ κ : Fin steps.length → Fin q,
      if LayOK L (Sum.elim ρ' κ ∘ e.symm) ∧ Cyc ((Sum.elim ρ' κ ∘ e.symm) ∘ Sum.inl)
        then bas h ((Sum.elim ρ' κ ∘ e.symm) ∘ Sum.inl) else 0)
      = if Cyc ρ' then ∑ h', M h' h * bas h' ρ' else 0 by
    refine Eq.trans ?_ (e1.trans (Eq.trans ?_ hh))
    · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ite_irr _ _ _ _
    · exact sum_congr rfl fun _ _ => ite_irr _ _ _ _
  have e2 : ∀ κ : Fin steps.length → Fin q,
      (if LayOK L (Sum.elim ρ' κ ∘ e.symm) ∧ Cyc ((Sum.elim ρ' κ ∘ e.symm) ∘ Sum.inl)
        then bas h ((Sum.elim ρ' κ ∘ e.symm) ∘ Sum.inl) else 0)
      = if Cyc ρ' ∧ chk steps [ρ' 3, ρ' 2, ρ' 1, ρ' 0] (List.ofFn κ)
        then wS a b c d h ((List.ofFn κ).reverse ++ [ρ' 3, ρ' 2, ρ' 1, ρ' 0]) else 0 := by
    intro κ
    have := hchk ρ' κ
    simp only [Fin.cast_refl, Function.comp_id] at this
    rw [← this.2 h]
    exact if_congr this.1 rfl rfl
  simp only [e2]
  by_cases hc : Cyc ρ'
  · simp only [hc, true_and, ite_true]
    have e3 := S_eq_sum (wS a b c d h) steps [ρ' 3, ρ' 2, ρ' 1, ρ' 0]
    rw [← e3]
    obtain ⟨p, D, hD, hmap, hbas⟩ := pattern ρ' hc
    have hidx : ∀ i ∈ (pat p).1, i < (pat p).2 := by fin_cases p <;> decide
    have hlen : (pat p).1.length = 4 := by fin_cases p <;> rfl
    rw [← hmap, S_eq_ev (wS a b c d h) (wB a b c d h)
      (fun D idx k h1 h2 => wS_map a b c d h D idx k h1 h2) steps _ _ D hD hidx
      (by rw [hlen]; exact hst), hM]
    exact sum_congr rfl fun h' _ => by rw [hbas]
  · simp [hc]

end PCD
