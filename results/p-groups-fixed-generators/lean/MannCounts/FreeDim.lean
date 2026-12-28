import MannCounts.Filtration

/-! # Codimension of the powers of the augmentation ideal of a free group algebra -/

namespace Mann

open Submodule

variable (k : Type) [Field k] (d : ℕ)

/-- The free group inside its group algebra. -/
noncomputable def psiF : FreeGroup (Fin d) →* MonoidAlgebra k (FreeGroup (Fin d)) :=
  MonoidAlgebra.of k _

theorem spans_of (G : Type) [Group G] : Spans k (MonoidAlgebra.of k G) := by
  rw [Spans, eq_top_iff]
  intro x _
  exact MonoidAlgebra.mem_span_support_coeff x |> fun h => span_mono (by
    rintro _ ⟨g, _, rfl⟩; exact ⟨g, rfl⟩) h

theorem spansF : Spans k (psiF k d) := spans_of k _

abbrev Alg := MonoidAlgebra k (FreeGroup (Fin d))

/-- `x_i - 1`. -/
noncomputable def xm (i : Fin d) : Alg k d := psiF k d (FreeGroup.of i) - 1

/-- Product of `x_i - 1` along a word. -/
noncomputable def wm (w : List (Fin d)) : Alg k d := (w.map (xm k d)).prod

theorem xm_mem (i : Fin d) : xm k d i ∈ filt k (psiF k d) 1 := sub_one_mem_filt_one _

theorem wm_mem (w : List (Fin d)) : wm k d w ∈ filt k (psiF k d) w.length := by
  induction w with
  | nil => exact (trivial : _ ∈ (⊤ : Submodule k (Alg k d)))
  | cons i w ih =>
    have := mul_mem_filt (spansF k d) (xm_mem k d i) ih
    simpa [wm, add_comm] using this

/-- Words of length `n`. -/
noncomputable def wspan (n : ℕ) : Submodule k (Alg k d) := span k (wm k d '' {w | w.length = n})

theorem wspan_mul (n : ℕ) : wspan k d n * wspan k d 1 ≤ wspan k d (n + 1) := by
  rw [wspan, wspan, span_mul_span, span_le]
  rintro _ ⟨_, ⟨v, hv, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
  refine subset_span ⟨v ++ w, ?_, by simp [wm]⟩
  simp only [Set.mem_ofPred_eq] at *
  simp [hv, hw]

theorem aug_le : aug k (psiF k d) ≤ wspan k d 1 ⊔ filt k (psiF k d) 2 := by
  have hs := spansF k d
  let S := wspan k d 1 ⊔ filt k (psiF k d) 2
  have h2 : ∀ g x : FreeGroup (Fin d), (psiF k d g - 1) * (psiF k d x - 1) ∈ S := fun g x =>
    mem_sup_right (mul_mem_filt hs (m := 1) (n := 1) (sub_one_mem_filt_one g)
      (sub_one_mem_filt_one x))
  have key : ∀ g : FreeGroup (Fin d), psiF k d g - 1 ∈ S := by
    intro g
    induction g using FreeGroup.induction_on with
    | one => simp [zero_mem]
    | of i => exact mem_sup_left (subset_span ⟨[i], rfl, by simp [wm, xm]⟩)
    | inv_of i ih =>
      have h3 := h2 (FreeGroup.of i) (FreeGroup.of i)⁻¹
      have : psiF k d (FreeGroup.of i)⁻¹ - 1 = -(psiF k d (FreeGroup.of i) - 1) -
          (psiF k d (FreeGroup.of i) - 1) * (psiF k d (FreeGroup.of i)⁻¹ - 1) := by
        have e : psiF k d (FreeGroup.of i) * psiF k d (FreeGroup.of i)⁻¹ = 1 := by
          rw [← map_mul]; simp
        rw [sub_mul, mul_sub, e]; noncomm_ring
      rw [this]; exact sub_mem (neg_mem ih) h3
    | mul x y hx hy =>
      have : psiF k d (x * y) - 1 = (psiF k d x - 1) * (psiF k d y - 1) + (psiF k d x - 1) +
          (psiF k d y - 1) := by rw [map_mul]; noncomm_ring
      rw [this]; exact add_mem (add_mem (h2 x y) hx) hy
  rw [aug, span_le]
  rintro _ ⟨g, rfl⟩
  exact key g

theorem filt_le_succ (n : ℕ) :
    filt k (psiF k d) n ≤ wspan k d n ⊔ filt k (psiF k d) (n + 1) := by
  have hs := spansF k d
  induction n with
  | zero =>
    change (⊤ : Submodule k (Alg k d)) ≤ _
    rw [← hs, span_le]
    rintro _ ⟨g, rfl⟩
    have : psiF k d g = wm k d [] + (psiF k d g - 1) := by simp [wm]
    rw [this]
    exact add_mem (mem_sup_left (subset_span ⟨[], rfl, rfl⟩))
      (mem_sup_right (sub_one_mem_filt_one g))
  | succ n ih =>
    have hw : wspan k d n ≤ filt k (psiF k d) n := by
      rw [wspan, span_le]; rintro _ ⟨w, hw, rfl⟩
      have := wm_mem k d w; rwa [show w.length = n from hw] at this
    calc filt k (psiF k d) (n + 1) = filt k (psiF k d) n * aug k (psiF k d) := rfl
      _ ≤ (wspan k d n ⊔ filt k (psiF k d) (n + 1)) * aug k (psiF k d) := mul_le_mul_left ih _
      _ ≤ _ := by
        rw [Submodule.sup_mul]
        refine sup_le ?_ le_sup_right
        refine (mul_le_mul_right (aug_le k d) _).trans ?_
        rw [Submodule.mul_sup]
        exact sup_le_sup (wspan_mul k d n) ((mul_le_mul_left hw _).trans (filt_mul hs n 2))

theorem top_le (n : ℕ) : (⊤ : Submodule k (Alg k d)) ≤
    span k (wm k d '' {w | w.length < n}) ⊔ filt k (psiF k d) n := by
  induction n with
  | zero => exact le_sup_right
  | succ n ih =>
    refine ih.trans (sup_le (le_sup_of_le_left (span_mono (Set.image_mono fun w hw => ?_)))
      ((filt_le_succ k d n).trans (sup_le_sup_right (span_mono (Set.image_mono fun w hw => ?_)) _)))
    · exact Nat.lt_succ_of_lt hw
    · exact Nat.lt_succ_of_le (le_of_eq hw)

/-! ### Independence, by letting `x_i` act as `1 + X_i` on truncated words -/

/-- Prepend `i`, truncating at length `n`. -/
noncomputable def shiftOp (n : ℕ) (i : Fin d) : Module.End k (List (Fin d) →₀ k) :=
  Finsupp.linearCombination k fun w => if w.length + 1 < n then Finsupp.single (i :: w) 1 else 0

theorem shiftOp_single (n : ℕ) (i : Fin d) (w : List (Fin d)) :
    shiftOp k d n i (Finsupp.single w 1) =
      if w.length + 1 < n then Finsupp.single (i :: w) 1 else 0 := by
  simp [shiftOp]

/-- Combinations of words of length at least `m`. -/
noncomputable def deep (m : ℕ) : Submodule k (List (Fin d) →₀ k) :=
  span k ((fun w => Finsupp.single w 1) '' {w | m ≤ w.length})

theorem deep_anti : Antitone (deep k d) := fun _ _ hmn =>
  span_mono (Set.image_mono fun _ hw => le_trans hmn hw)

theorem single_mem_deep {m : ℕ} {w : List (Fin d)} (hw : m ≤ w.length) :
    Finsupp.single w (1 : k) ∈ deep k d m := subset_span ⟨w, hw, rfl⟩

theorem deep_zero : deep k d 0 = ⊤ := by
  rw [eq_top_iff]
  intro v _
  induction v using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem (ha trivial) (hb trivial)
  | single w c =>
    rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single]
    exact smul_mem _ _ (single_mem_deep k d (Nat.zero_le _))

theorem shiftOp_deep (n m : ℕ) (i : Fin d) :
    ∀ v ∈ deep k d m, shiftOp k d n i v ∈ deep k d (m + 1) := by
  intro v hv
  refine span_induction (p := fun v _ => shiftOp k d n i v ∈ deep k d (m + 1)) ?_ (by simp)
    (fun _ _ _ _ h1 h2 => by rw [map_add]; exact add_mem h1 h2)
    (fun c _ _ h1 => by rw [map_smul]; exact smul_mem _ _ h1) hv
  rintro _ ⟨w, h1, rfl⟩
  have h1' : m ≤ w.length := h1
  dsimp only
  rw [shiftOp_single]
  split_ifs with h3
  · exact single_mem_deep k d (by simp [h1'])
  · exact zero_mem _

theorem shiftOp_kill (n : ℕ) (i : Fin d) : ∀ v ∈ deep k d n, shiftOp k d n i v = 0 := by
  intro v hv
  refine span_induction (p := fun v _ => shiftOp k d n i v = 0) ?_ (by simp)
    (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
    (fun c _ _ h1 => by rw [map_smul, h1, smul_zero]) hv
  rintro _ ⟨w, h1, rfl⟩
  have h1' : n ≤ w.length := h1
  dsimp only
  rw [shiftOp_single, ite_eq_right (by omega)]

theorem shiftOp_nilp (n : ℕ) (i : Fin d) : IsNilpotent (shiftOp k d n i) := by
  refine ⟨n + 1, ?_⟩
  have h1 : ∀ m v, (shiftOp k d n i ^ m) v ∈ deep k d m := by
    intro m
    induction m with
    | zero => intro v; rw [deep_zero]; trivial
    | succ m ih => intro v; rw [pow_succ']; exact shiftOp_deep k d n m i _ (ih v)
  apply LinearMap.ext
  intro v
  rw [pow_succ']
  exact shiftOp_kill k d n i _ (h1 n v)

/-- `1 + X_i` as a unit. -/
noncomputable def actU (n : ℕ) (i : Fin d) : (Module.End k (List (Fin d) →₀ k))ˣ :=
  IsUnit.unit (a := 1 + shiftOp k d n i)
    (IsNilpotent.isUnit_one_add (R := Module.End k (List (Fin d) →₀ k)) (shiftOp_nilp k d n i))

noncomputable def act (n : ℕ) : Alg k d →ₐ[k] Module.End k (List (Fin d) →₀ k) :=
  MonoidAlgebra.lift k _ _ ((Units.coeHom _).comp (FreeGroup.lift (actU k d n)))

theorem act_xm (n : ℕ) (i : Fin d) : act k d n (xm k d i) = shiftOp k d n i := by
  simp only [act, xm, psiF, actU, map_sub, map_one, MonoidAlgebra.lift_of, MonoidHom.comp_apply,
    FreeGroup.lift_apply_of, Units.coeHom_apply, IsUnit.unit_spec]
  exact add_sub_cancel_left (1 : Module.End k (List (Fin d) →₀ k)) _

theorem act_wm (n : ℕ) (w : List (Fin d)) (hw : w.length < n) :
    act k d n (wm k d w) (Finsupp.single [] 1) = Finsupp.single w 1 := by
  induction w with
  | nil => simp [wm]
  | cons i w ih =>
    have h1 : w.length + 1 < n := by simpa using hw
    have e : wm k d (i :: w) = xm k d i * wm k d w := by simp [wm]
    rw [e, map_mul, Module.End.mul_apply, ih (by omega), act_xm, shiftOp_single, ite_eq_left h1]

theorem act_grp (n : ℕ) (g : FreeGroup (Fin d)) : ∀ m, ∀ v ∈ deep k d m,
    act k d n (psiF k d g - 1) v ∈ deep k d (m + 1) := by
  induction g using FreeGroup.induction_on with
  | one => intro m v _; simp
  | of i => intro m v hv; have := shiftOp_deep k d n m i v hv; rwa [← act_xm] at this
  | inv_of i ih =>
    intro m v hv
    have e1 : ∀ v, act k d n (psiF k d (FreeGroup.of i)⁻¹ - 1) v =
        -(act k d n (psiF k d (FreeGroup.of i) - 1) v) - act k d n (psiF k d (FreeGroup.of i) - 1)
          (act k d n (psiF k d (FreeGroup.of i)⁻¹ - 1) v) := by
      intro v
      rw [← Module.End.mul_apply, ← map_mul, ← LinearMap.neg_apply, ← map_neg (act k d n),
        ← LinearMap.sub_apply, ← map_sub (act k d n)]
      congr 2
      have e : psiF k d (FreeGroup.of i) * psiF k d (FreeGroup.of i)⁻¹ = 1 := by
        rw [← map_mul]; simp
      rw [sub_mul, mul_sub, e]; noncomm_ring
    have h1 : ∀ j ≤ m + 1, act k d n (psiF k d (FreeGroup.of i)⁻¹ - 1) v ∈ deep k d j := by
      intro j
      induction j with
      | zero => intro _; rw [deep_zero]; trivial
      | succ j ihj =>
        intro hj
        rw [e1]
        exact sub_mem (neg_mem (deep_anti k d hj (ih m v hv))) (ih j _ (ihj (by omega)))
    exact h1 _ le_rfl
  | mul x y hx hy =>
    intro m v hv
    have : psiF k d (x * y) - 1 = (psiF k d x - 1) * (psiF k d y - 1) + (psiF k d x - 1) +
        (psiF k d y - 1) := by rw [map_mul]; noncomm_ring
    rw [this, map_add, map_add, map_mul]
    exact add_mem (add_mem (deep_anti k d (Nat.le_succ _) (hx _ _ (hy _ _ hv))) (hx _ _ hv))
      (hy _ _ hv)

theorem act_filt (n m : ℕ) : ∀ a ∈ filt k (psiF k d) m, ∀ j, ∀ v ∈ deep k d j,
    act k d n a v ∈ deep k d (m + j) := by
  have aug1 : ∀ a ∈ aug k (psiF k d), ∀ j, ∀ v ∈ deep k d j, act k d n a v ∈ deep k d (j + 1) := by
    intro a ha j v hv
    refine span_induction (p := fun a _ => act k d n a v ∈ deep k d (j + 1)) ?_ (by simp)
      (fun _ _ _ _ h1 h2 => by rw [map_add]; exact add_mem h1 h2)
      (fun c _ _ h1 => by rw [map_smul]; exact smul_mem _ _ h1) ha
    rintro _ ⟨g, rfl⟩
    exact act_grp k d n g j v hv
  induction m with
  | zero =>
    intro a _ j v hv
    rw [zero_add]
    have ha : a ∈ span k (Set.range (psiF k d)) := by rw [spansF k d]; trivial
    refine span_induction (p := fun a _ => act k d n a v ∈ deep k d j) ?_ (by simp)
      (fun _ _ _ _ h1 h2 => by rw [map_add]; exact add_mem h1 h2)
      (fun c _ _ h1 => by rw [map_smul]; exact smul_mem _ _ h1) ha
    rintro _ ⟨g, rfl⟩
    have := add_mem (deep_anti k d (Nat.le_succ _) (act_grp k d n g j v hv)) hv
    simpa using this
  | succ m ih =>
    intro a ha j v hv
    refine Submodule.mul_induction_on (C := fun a => act k d n a v ∈ deep k d (m + 1 + j)) ha ?_
      (fun _ _ h1 h2 => by rw [map_add]; exact add_mem h1 h2)
    intro b hb c hc
    rw [map_mul]
    have := ih b hb _ _ (aug1 c hc j v hv)
    rwa [show m + (j + 1) = m + 1 + j by ring] at this

/-- Words of length less than `n`. -/
abbrev Short (d n : ℕ) := {w : List (Fin d) // w.length < n}

/-- Evaluate at the empty word and keep the words shorter than `n`. -/
noncomputable def coords (n : ℕ) : Alg k d →ₗ[k] (Short d n →₀ k) :=
  (Finsupp.lsubtypeDomain {w : List (Fin d) | w.length < n}).comp
    ((LinearMap.applyₗ (Finsupp.single [] (1 : k))).comp (act k d n).toLinearMap)

theorem coords_wm (n : ℕ) (w : Short d n) : coords k d n (wm k d w.1) = Finsupp.single w 1 := by
  classical
  ext v
  change (act k d n (wm k d w.1) (Finsupp.single [] 1)) v.1 = _
  rw [act_wm k d n w.1 w.2, Finsupp.single_apply, Finsupp.single_apply]
  simp [Subtype.ext_iff]

theorem coords_filt (n : ℕ) : filt k (psiF k d) n ≤ LinearMap.ker (coords k d n) := by
  intro a ha
  rw [LinearMap.mem_ker]
  have h1 := act_filt k d n n a ha 0 (Finsupp.single [] 1) (by rw [deep_zero]; trivial)
  rw [add_zero] at h1
  ext v
  change (act k d n a (Finsupp.single [] 1)) v.1 = 0
  refine span_induction (p := fun x _ => x v.1 = 0) ?_ (by simp)
    (fun _ _ _ _ h1 h2 => by rw [Finsupp.add_apply, h1, h2, add_zero])
    (fun c _ _ h1 => by rw [Finsupp.smul_apply, h1, smul_zero]) h1
  rintro _ ⟨w, hw, rfl⟩
  have hw' : n ≤ w.length := hw
  refine Finsupp.single_eq_of_ne ?_
  intro e
  have := v.2
  rw [e] at this; omega

noncomputable def quotBasis (n : ℕ) : Module.Basis (Short d n) k (Alg k d ⧸ filt k (psiF k d) n) :=
  Module.Basis.mk (v := fun w => (filt k (psiF k d) n).mkQ (wm k d w.1))
    (by
      refine LinearIndependent.of_comp ((filt k (psiF k d) n).liftQ _ (coords_filt k d n)) ?_
      have : (⇑((filt k (psiF k d) n).liftQ _ (coords_filt k d n)) ∘
          fun w : Short d n => (filt k (psiF k d) n).mkQ (wm k d w.1)) =
          fun w => Finsupp.single w 1 := by
        funext w; exact coords_wm k d n w
      rw [this]
      exact Finsupp.linearIndependent_single_one k _)
    (by
      have h1 := map_mono (f := (filt k (psiF k d) n).mkQ) (top_le k d n)
      rw [Submodule.map_sup, mkQ_map_self, sup_bot_eq, map_span, ← Set.image_comp, Submodule.map_top,
        range_mkQ] at h1
      refine h1.trans (span_mono ?_)
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨⟨w, hw⟩, rfl⟩)

theorem short_equiv (n : ℕ) : Nonempty (Short d n ≃ Σ j : Fin n, List.Vector (Fin d) j) :=
  ⟨{ toFun := fun w => ⟨⟨w.1.length, w.2⟩, ⟨w.1, rfl⟩⟩
     invFun := fun q => ⟨q.2.1, by rw [q.2.2]; exact q.1.2⟩
     left_inv := fun _ => rfl
     right_inv := by rintro ⟨⟨j, hj⟩, ⟨w, hw⟩⟩; dsimp only at hw; subst hw; rfl }⟩

instance (n : ℕ) : Finite (Short d n) := Finite.of_equiv _ (short_equiv d n).some.symm

instance filt_quot_finite (n : ℕ) : Module.Finite k (Alg k d ⧸ filt k (psiF k d) n) :=
  Module.Finite.of_basis (quotBasis k d n)

theorem finrank_filt (n : ℕ) :
    Module.finrank k (Alg k d ⧸ filt k (psiF k d) n) = ∑ j ∈ Finset.range n, d ^ j := by
  have := Fintype.ofFinite (Short d n)
  rw [Module.finrank_eq_card_basis (quotBasis k d n), Fintype.card_congr (short_equiv d n).some,
    Fintype.card_sigma, Finset.sum_range]
  simp

end Mann
