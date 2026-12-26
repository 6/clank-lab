import Hurwitz.Statement

/-! The combinatorial lemma: reordering a tuple with prescribed partial products is a chain of
Hurwitz moves. -/

set_option linter.unusedSectionVars false

namespace CaseFree

variable {G : Type*} [Group G] {ι : Type*} [DecidableEq ι]

lemma HurwitzEquiv.refl (l : List G) : HurwitzEquiv l l := Relation.EqvGen.refl l

lemma HurwitzEquiv.symm {l l' : List G} (h : HurwitzEquiv l l') : HurwitzEquiv l' l :=
  Relation.EqvGen.symm _ _ h

lemma HurwitzEquiv.trans {l l' l'' : List G} (h : HurwitzEquiv l l') (h' : HurwitzEquiv l' l'') :
    HurwitzEquiv l l'' := Relation.EqvGen.trans _ _ _ h h'

lemma HurwitzEquiv.append_left (u : List G) {l l' : List G} (h : HurwitzEquiv l l') :
    HurwitzEquiv (u ++ l) (u ++ l') := by
  induction h with
  | rel x y h =>
    obtain ⟨l₁, l₂, a, b⟩ := h
    have := HurwitzMove.swap (u ++ l₁) l₂ a b
    simp only [List.append_assoc] at this
    exact Relation.EqvGen.rel _ _ this
  | refl x => exact HurwitzEquiv.refl _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

lemma HurwitzEquiv.append_right (u : List G) {l l' : List G} (h : HurwitzEquiv l l') :
    HurwitzEquiv (l ++ u) (l' ++ u) := by
  induction h with
  | rel x y h =>
    obtain ⟨l₁, l₂, a, b⟩ := h
    have := HurwitzMove.swap l₁ (l₂ ++ u) a b
    simp only [List.append_assoc, List.cons_append]
    exact Relation.EqvGen.rel _ _ this
  | refl x => exact HurwitzEquiv.refl _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-- Moving the last entry to the front. -/
lemma hurwitz_rotate (w : List G) (s : G) :
    HurwitzEquiv (w ++ [s]) (s :: w.map fun x => s⁻¹ * x * s) := by
  induction w with
  | nil => exact HurwitzEquiv.refl _
  | cons x w ih =>
    have h1 : HurwitzEquiv (x :: (w ++ [s])) (x :: s :: w.map fun x => s⁻¹ * x * s) :=
      ih.append_left [x]
    have h2 : HurwitzMove (x :: s :: w.map fun x => s⁻¹ * x * s)
        (s :: (s⁻¹ * x * s) :: w.map fun x => s⁻¹ * x * s) := HurwitzMove.swap [] _ x s
    exact h1.trans (Relation.EqvGen.rel _ _ h2)

/-- The product of `s` over the members of `A`, in the order of `c`. -/
def pr (s : ι → G) (c A : List ι) : G := ((c.filter (· ∈ A)).map s).prod

/-- The tuple with partial products `p`. -/
def tup (p : List ι → G) : List ι → List ι → List G
  | _, [] => []
  | A, j :: l => ((p A)⁻¹ * p (A ++ [j])) :: tup p (A ++ [j]) l

lemma tup_append (p : List ι → G) (A l l' : List ι) :
    tup p A (l ++ l') = tup p A l ++ tup p (A ++ l) l' := by
  induction l generalizing A with
  | nil => simp [tup]
  | cons j l ih => simp [tup, ih]

lemma tup_congr {p p' : List ι → G} (A A' l : List ι)
    (h : ∀ B, B <+: l → p (A ++ B) = p' (A' ++ B)) : tup p A l = tup p' A' l := by
  induction l generalizing A A' with
  | nil => rfl
  | cons j l ih =>
    have h0 := h [] (List.nil_prefix)
    have h1 := h [j] (by simp)
    rw [List.append_nil, List.append_nil] at h0
    simp only [tup, h0, h1]
    congr 1
    refine ih _ _ fun B hB => ?_
    have := h (j :: B) (List.cons_prefix_cons.2 ⟨rfl, hB⟩)
    simpa using this

lemma tup_conj (p : List ι → G) (s : G) (A l : List ι) :
    tup (fun B => p B * s) A l = (tup p A l).map fun x => s⁻¹ * x * s := by
  induction l generalizing A with
  | nil => rfl
  | cons j l ih => simp only [tup, List.map_cons, ih]; congr 1; group

/-- A tuple is determined by its partial products. -/
lemma eq_tup {p : List ι → G} (l A : List ι) (t : List G) (hlen : t.length = l.length)
    (h : ∀ k ≤ l.length, p A * (t.take k).prod = p (A ++ l.take k)) : t = tup p A l := by
  induction l generalizing A t with
  | nil => simpa [tup] using hlen
  | cons j l ih =>
    obtain ⟨x, t, rfl⟩ : ∃ x t', t = x :: t' := by
      cases t with
      | nil => simp at hlen
      | cons x t => exact ⟨x, t, rfl⟩
    have h1 := h 1 (by simp)
    simp only [List.take_succ_cons, List.take_zero, List.prod_singleton] at h1
    simp only [tup]
    rw [← h1, inv_mul_cancel_left]
    congr 1
    refine ih _ t (by simpa using hlen) fun k hk => ?_
    have := h (k + 1) (by simpa using hk)
    simp only [List.take_succ_cons, List.prod_cons] at this
    rw [← h1, mul_assoc, this]; simp

lemma pr_append_not (s : ι → G) (c A : List ι) (m : ι) (hm : m ∉ A) :
    pr s (c ++ [m]) A = pr s c A := by simp [pr, hm]

lemma pr_append_mem (s : ι → G) (c A : List ι) (m : ι) (hm : m ∈ A) :
    pr s (c ++ [m]) A = pr s c A * s m := by simp [pr, hm]

lemma pr_congr (s : ι → G) (c A A' : List ι) (h : ∀ i ∈ c, i ∈ A ↔ i ∈ A') :
    pr s c A = pr s c A' := by
  unfold pr
  congr 2
  exact List.filter_congr fun i hi => by simp [h i hi]

/-- **The reordering lemma.** -/
theorem bubble (s : ι → G) (c l : List ι) (hc : c.Nodup) (hl : l.Perm c) :
    HurwitzEquiv (tup (pr s c) [] l) (c.map s) := by
  induction c using List.reverseRecOn generalizing l with
  | nil => rw [List.perm_nil.1 hl]; exact HurwitzEquiv.refl _
  | append_singleton c m ih =>
    have hm : m ∈ l := hl.symm.subset (by simp)
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hm
    have hnd : (l₁ ++ m :: l₂).Nodup := hl.nodup_iff.2 hc
    have hnd' : (m :: (l₁ ++ l₂)).Nodup := (List.perm_middle.nodup_iff).1 hnd
    have hm12 : m ∉ l₁ ++ l₂ := (List.nodup_cons.1 hnd').1
    have hm1 : m ∉ l₁ := fun h => hm12 (List.mem_append_left _ h)
    have hm2 : m ∉ l₂ := fun h => hm12 (List.mem_append_right _ h)
    have hmc : m ∉ c := by
      have := (List.nodup_append_comm.1 hc); simpa using (List.nodup_cons.1 this).1
    have hperm : (l₁ ++ l₂).Perm c := by
      have h1 : (m :: (l₁ ++ l₂)).Perm (m :: c) :=
        (List.perm_middle.symm.trans hl).trans (List.perm_append_singleton m c)
      exact h1.cons_inv
    have IH := ih (l₁ ++ l₂) (List.nodup_append.1 hc).1 hperm
    rw [tup_append] at IH
    set u := tup (pr s c) [] l₁ with hu
    set w := tup (pr s c) ([] ++ l₁) l₂ with hw
    have key : tup (pr s (c ++ [m])) [] (l₁ ++ m :: l₂) =
        u ++ (s m :: w.map fun x => (s m)⁻¹ * x * s m) := by
      rw [tup_append]
      congr 1
      · refine tup_congr _ _ _ fun B hB => ?_
        exact pr_append_not s c _ m (by simpa using fun h => hm1 (hB.subset h))
      · simp only [tup, List.nil_append]
        congr 1
        · rw [pr_append_not s c l₁ m hm1, pr_append_mem s c _ m (by simp),
            pr_congr s c (l₁ ++ [m]) l₁ (fun i hi => by
              have : i ≠ m := fun h => hmc (h ▸ hi)
              simp [this]), inv_mul_cancel_left]
        · rw [hw, ← tup_conj]
          refine tup_congr _ _ _ fun B hB => ?_
          rw [pr_append_mem s c _ m (by simp)]
          congr 1
          refine pr_congr s c _ _ fun i hi => ?_
          have : i ≠ m := fun h => hmc (h ▸ hi)
          simp [this]
    rw [key, List.map_append, List.map_singleton]
    have h1 := (hurwitz_rotate w (s m)).symm.append_left u
    refine h1.trans ?_
    rw [← List.append_assoc]
    exact IH.append_right [s m]

end CaseFree
