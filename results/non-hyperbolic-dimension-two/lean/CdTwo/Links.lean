import CdTwo.Complex

/-!
From rooted links to cone data: `links` gives `ConeData (X n) ε` for both kinds of link. With
`ConeData.pull`, `linkExact` and `linkLoopFree` this gives both link conditions of `CubeCx.morse`
for every covering of `X n`.
-/

open Finset

namespace CdTwo

open Lab Cell

variable {n : ℕ} {ε : Bool} {w : Fin 3 → Bool × Lab n}

namespace RL

variable (R : RL ε w) (g : Fin 3 → Option (Lab n))

/-- A set of directions, at most one in each coordinate, pairwise compatible. -/
def Cl (ε : Bool) (w : Fin 3 → Bool × Lab n) (g : Fin 3 → Option (Lab n)) : Prop :=
  (∀ i l, g i = some l → Dir ε w i l) ∧
    ∀ i j l m, i ≠ j → g i = some l → g j = some m → Com ε w i l j m

/-- The largest rank. -/
def rk : ℕ := univ.sup fun i => match g i with | none => 0 | some l => R.ρ i l

open Classical in
/-- The apex: the parent of a direction of largest rank, or the root. -/
noncomputable def A : Fin 3 × Lab n :=
  if h : ∃ p : Fin 3 × Lab n, g p.1 = some p.2 ∧ R.ρ p.1 p.2 = R.rk g ∧ R.rk g ≠ 0 then
    (R.pc h.choose.1 h.choose.2, R.pl h.choose.1 h.choose.2) else (R.o, R.lo)

variable {R g}

lemma le_rk {i : Fin 3} {l : Lab n} (h : g i = some l) : R.ρ i l ≤ R.rk g := by
  have := le_sup (f := fun i => match g i with | none => 0 | some l => R.ρ i l) (mem_univ i)
  simp only [h] at this; exact this

lemma rk_le {m : ℕ} (h : ∀ i l, g i = some l → R.ρ i l ≤ m) : R.rk g ≤ m := by
  refine Finset.sup_le fun i _ => ?_
  cases e : g i with
  | none => exact Nat.zero_le _
  | some l => exact h i l e

lemma ex_top (h : R.rk g ≠ 0) : ∃ i l, g i = some l ∧ R.ρ i l = R.rk g := by
  obtain ⟨i, -, hi⟩ := exists_mem_eq_sup univ univ_nonempty
    (fun i => match g i with | none => 0 | some l => R.ρ i l)
  have hi : R.rk g = _ := hi
  cases e : g i with
  | none => simp only [e] at hi; exact absurd hi h
  | some l => simp only [e] at hi; exact ⟨i, l, e, hi.symm⟩

/-- The direction of largest rank is unique. -/
lemma top_lt (hg : Cl ε w g) {i j : Fin 3} {l m : Lab n} (hi : g i = some l) (hj : g j = some m)
    (hij : i ≠ j) (h : R.ρ i l = R.rk g) (h0 : R.rk g ≠ 0) : R.ρ j m < R.rk g := by
  rw [← h]
  exact (R.d i l j m (hg.1 _ _ hi) (hg.1 _ _ hj) hij (hg.2 _ _ _ _ hij hi hj) (by rwa [h])
    (by rw [h]; exact le_rk hj)).1

lemma A_zero (h : R.rk g = 0) : R.A g = (R.o, R.lo) := by
  unfold A; rw [dite_eq_right]; rintro ⟨_, _, _, h'⟩; exact h' h

lemma A_top (hg : Cl ε w g) {i : Fin 3} {l : Lab n} (hi : g i = some l) (h : R.ρ i l = R.rk g)
    (h0 : R.rk g ≠ 0) : R.A g = (R.pc i l, R.pl i l) := by
  have ex : ∃ p : Fin 3 × Lab n, g p.1 = some p.2 ∧ R.ρ p.1 p.2 = R.rk g ∧ R.rk g ≠ 0 :=
    ⟨(i, l), hi, h, h0⟩
  unfold A; rw [dite_eq_left ex]
  obtain ⟨h1, h2, -⟩ := ex.choose_spec
  have e : ex.choose.1 = i := by
    by_contra hne
    exact (top_lt hg hi h1 (Ne.symm hne) h h0).ne h2
  have e' : ex.choose.2 = l := by
    rw [e, hi] at h1; exact (Option.some.inj h1).symm
  rw [e, e']

/-- The set contains its apex. -/
def In (R : RL ε w) (g : Fin 3 → Option (Lab n)) : Prop := g (R.A g).1 = some (R.A g).2

/-- Without its apex, the set has no direction in the coordinate of the apex, and the apex is
compatible with everything in the set. -/
lemma apex (hg : Cl ε w g) (h : ¬ R.In g) : g (R.A g).1 = none ∧ Dir ε w (R.A g).1 (R.A g).2 ∧
    R.ρ (R.A g).1 (R.A g).2 ≤ R.rk g ∧
    (R.rk g ≠ 0 → R.ρ (R.A g).1 (R.A g).2 < R.rk g) ∧
    ∀ i l, g i = some l → Com ε w i l (R.A g).1 (R.A g).2 := by
  by_cases h0 : R.rk g = 0
  · have hA := A_zero (R := R) (g := g) h0
    unfold In at h
    rw [hA] at h ⊢
    have key : ∀ i l, g i = some l → i ≠ R.o ∧ Com ε w i l R.o R.lo := by
      intro i l hi
      rcases R.b i l (hg.1 _ _ hi) (Nat.le_zero.mp (h0 ▸ le_rk hi)) with ⟨rfl, rfl⟩ | h'
      · exact absurd hi h
      · exact h'
    refine ⟨?_, R.r0, by rw [R.ρ0]; exact Nat.zero_le _, fun h => absurd h0 h,
      fun i l hi => (key i l hi).2⟩
    cases e : g R.o with
    | none => rfl
    | some l => exact absurd rfl (key _ _ e).1
  · obtain ⟨i, l, hi, hl⟩ := ex_top h0
    have hA := A_top hg hi hl h0
    unfold In at h
    rw [hA] at h ⊢
    obtain ⟨c1, c2, c3, c4⟩ := R.c i l (hg.1 _ _ hi) (by rwa [hl])
    rw [hl] at c4
    have key : ∀ j m, g j = some m → j ≠ R.pc i l ∧ Com ε w j m (R.pc i l) (R.pl i l) := by
      intro j m hj
      by_cases hij : i = j
      · subst hij
        rw [hi] at hj; obtain rfl := Option.some.inj hj
        exact ⟨c2.symm, c3⟩
      · rcases (R.d i l j m (hg.1 _ _ hi) (hg.1 _ _ hj) hij (hg.2 _ _ _ _ hij hi hj)
          (by rwa [hl]) (by rw [hl]; exact le_rk hj)).2 with ⟨rfl, rfl⟩ | h'
        · exact absurd hj h
        · exact h'
    refine ⟨?_, c1, c4.le, fun _ => c4, fun j m hj => (key j m hj).2⟩
    cases e : g (R.pc i l) with
    | none => rfl
    | some m => exact absurd rfl (key _ _ e).1

lemma Cl.add (hg : Cl ε w g) {o : Fin 3} {l : Lab n} (h1 : Dir ε w o l)
    (h2 : ∀ i m, i ≠ o → g i = some m → Com ε w i m o l) :
    Cl ε w (Function.update g o (some l)) := by
  constructor
  · intro i m hi
    by_cases e : i = o
    · subst e; rw [Function.update_self] at hi; obtain rfl := Option.some.inj hi; exact h1
    · rw [Function.update_of_ne e] at hi; exact hg.1 _ _ hi
  · intro i j m m' hij hi hj
    by_cases e : i = o
    · subst e
      rw [Function.update_self] at hi; obtain rfl := Option.some.inj hi
      rw [Function.update_of_ne hij.symm] at hj; exact (h2 _ _ hij.symm hj).symm hij.symm
    · rw [Function.update_of_ne e] at hi
      by_cases e' : j = o
      · subst e'; rw [Function.update_self] at hj; obtain rfl := Option.some.inj hj
        exact h2 _ _ e hi
      · rw [Function.update_of_ne e'] at hj; exact hg.2 _ _ _ _ hij hi hj

lemma Cl.del (hg : Cl ε w g) (j : Fin 3) : Cl ε w (Function.update g j none) := by
  have h : ∀ i l, Function.update g j none i = some l → g i = some l := by
    intro i l hi
    by_cases e : i = j
    · subst e; rw [Function.update_self] at hi; exact absurd hi (by simp)
    · rwa [Function.update_of_ne e] at hi
  exact ⟨fun i l hi => hg.1 _ _ (h _ _ hi), fun i j l m hij hi hj =>
    hg.2 _ _ _ _ hij (h _ _ hi) (h _ _ hj)⟩

/-- Changing one coordinate keeps rank and apex if a direction of largest rank stays and nothing
of larger rank comes in. -/
lemma keep (hg : Cl ε w g) {j : Fin 3} {a : Option (Lab n)} (hg' : Cl ε w (Function.update g j a))
    (ha : ∀ l, a = some l → R.ρ j l ≤ R.rk g)
    (ht : R.rk g ≠ 0 → ∃ i l, i ≠ j ∧ g i = some l ∧ R.ρ i l = R.rk g) :
    R.rk (Function.update g j a) = R.rk g ∧ R.A (Function.update g j a) = R.A g := by
  have le : R.rk (Function.update g j a) ≤ R.rk g := by
    refine rk_le fun i l hi => ?_
    by_cases e : i = j
    · subst e; rw [Function.update_self] at hi; exact ha l hi
    · rw [Function.update_of_ne e] at hi; exact le_rk hi
  by_cases h0 : R.rk g = 0
  · have h0' : R.rk (Function.update g j a) = 0 := Nat.le_zero.mp (h0 ▸ le)
    exact ⟨h0'.trans h0.symm, by rw [A_zero h0, A_zero h0']⟩
  · obtain ⟨i, l, hij, hi, hl⟩ := ht h0
    have hi' : Function.update g j a i = some l := by rwa [Function.update_of_ne hij]
    have e : R.rk (Function.update g j a) = R.rk g := le_antisymm le (by rw [← hl]; exact le_rk hi')
    exact ⟨e, by rw [A_top hg hi hl h0, A_top hg' hi' (hl.trans e.symm) (by rwa [e])]⟩

/-- Taking away a direction either keeps rank and apex, or lowers the rank, also after adding
the apex. -/
lemma del (hg : Cl ε w g) {j : Fin 3} {m : Lab n} (hj : g j = some m) :
    (R.rk (Function.update g j none) = R.rk g ∧ R.A (Function.update g j none) = R.A g) ∨
    (R.rk g ≠ 0 ∧ R.ρ j m = R.rk g ∧ R.rk (Function.update g j none) < R.rk g) := by
  by_cases h : R.rk g ≠ 0 ∧ R.ρ j m = R.rk g
  · refine .inr ⟨h.1, h.2, ?_⟩
    rw [Nat.lt_iff_le_pred (Nat.pos_of_ne_zero h.1)]
    refine rk_le fun i l hi => ?_
    have e : i ≠ j := by
      rintro rfl; rw [Function.update_self] at hi; exact absurd hi (by simp)
    rw [Function.update_of_ne e] at hi
    exact Nat.le_pred_of_lt (top_lt hg hj hi e.symm h.2 h.1)
  · refine .inl (keep hg (hg.del j) (fun l h => absurd h (by simp)) fun h0 => ?_)
    obtain ⟨i, l, hi, hl⟩ := ex_top h0
    refine ⟨i, l, ?_, hi, hl⟩
    rintro rfl
    rw [hj] at hi; obtain rfl := Option.some.inj hi
    exact h ⟨h0, hl⟩

/-- Add the apex. -/
noncomputable def ap (R : RL ε w) (g : Fin 3 → Option (Lab n)) : Fin 3 → Option (Lab n) :=
  Function.update g (R.A g).1 (some (R.A g).2)

lemma ap_cl (hg : Cl ε w g) (h : ¬ R.In g) : Cl ε w (R.ap g) := by
  obtain ⟨-, h2, -, -, h5⟩ := apex hg h
  exact hg.add h2 fun i m _ hi => h5 i m hi

lemma ap_same (hg : Cl ε w g) (h : ¬ R.In g) : R.rk (R.ap g) = R.rk g ∧ R.A (R.ap g) = R.A g := by
  obtain ⟨h1, -, h3, -, -⟩ := apex hg h
  refine keep hg (ap_cl hg h) (fun l hl => by obtain rfl := Option.some.inj hl; exact h3)
    fun h0 => ?_
  obtain ⟨i, l, hi, hl⟩ := ex_top h0
  exact ⟨i, l, fun e => by rw [e, h1] at hi; exact absurd hi (by simp), hi, hl⟩

lemma ap_in (hg : Cl ε w g) (h : ¬ R.In g) : R.In (R.ap g) := by
  unfold In; rw [(ap_same hg h).2]; exact Function.update_self _ _ _

/-- The four rules of `ConeData`, for sets of directions. -/
lemma rule₂ (hg : Cl ε w g) (h : ¬ R.In g) {j : Fin 3} {m : Lab n} (hj : g j = some m) :
    (¬ R.In (Function.update g j none) ∧ R.rk (Function.update g j none) = R.rk g ∧
      R.A (Function.update g j none) = R.A g ∧
      R.ap (Function.update g j none) = Function.update (R.ap g) j none) ∨
    (R.rk (Function.update (R.ap g) j none) < R.rk g ∧
      R.rk (Function.update g j none) < R.rk g) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := apex hg h
  have hjo : j ≠ (R.A g).1 := fun e => by rw [← e, hj] at h1; exact absurd h1 (by simp)
  rcases del (R := R) hg hj with ⟨e1, e2⟩ | ⟨e0, e1, e2⟩
  · refine .inl ⟨?_, e1, e2, ?_⟩
    · unfold In; rw [e2, Function.update_of_ne hjo.symm, h1]; simp
    · unfold ap; rw [e2, Function.update_comm hjo]
  · refine .inr ⟨?_, e2⟩
    have hj' : R.ap g j = some m := by unfold ap; rwa [Function.update_of_ne hjo]
    obtain ⟨s1, -⟩ := ap_same hg h
    rcases del (R := R) (ap_cl hg h) hj' with ⟨f1, f2⟩ | ⟨-, -, f⟩
    · exfalso
      obtain ⟨i, l, hi, hl⟩ := ex_top (R := R) (g := Function.update (R.ap g) j none)
        (by rw [f1, s1]; exact e0)
      have hij : i ≠ j := by
        rintro rfl; rw [Function.update_self] at hi; exact absurd hi (by simp)
      rw [Function.update_of_ne hij] at hi
      have := top_lt (ap_cl hg h) hj' hi hij.symm (e1.trans s1.symm) (by rwa [s1])
      rw [hl, f1] at this; exact lt_irrefl _ this
    · rwa [s1] at f

lemma rule₃ (hg : Cl ε w g) (h : R.In g) :
    ¬ R.In (Function.update g (R.A g).1 none) ∧
    R.ap (Function.update g (R.A g).1 none) = g ∧
    R.A (Function.update g (R.A g).1 none) = R.A g ∧
    R.rk (Function.update g (R.A g).1 none) = R.rk g := by
  rcases del (R := R) hg h with ⟨e1, e2⟩ | ⟨e0, e1, -⟩
  · refine ⟨?_, ?_, e2, e1⟩
    · unfold In; rw [e2, Function.update_self]; simp
    · unfold ap; rw [e2, Function.update_idem]
      exact (Function.update_eq_self_iff).mpr h.symm
  · exfalso
    obtain ⟨i, l, hi, hl⟩ := ex_top e0
    have hA := A_top hg hi hl e0
    have := (R.c i l (hg.1 _ _ hi) (by rwa [hl])).2.2.2
    rw [hA] at e1
    dsimp only at e1
    omega

lemma rule₄ (hg : Cl ε w g) (h : R.In g) {j : Fin 3} {m : Lab n} (hj : g j = some m)
    (hjo : j ≠ (R.A g).1) :
    (R.In (Function.update g j none) ∧ R.rk (Function.update g j none) = R.rk g) ∨
      R.rk (Function.update g j none) < R.rk g := by
  rcases del (R := R) hg hj with ⟨e1, e2⟩ | ⟨-, -, e⟩
  · refine .inl ⟨?_, e1⟩
    unfold In; rw [e2, Function.update_of_ne hjo.symm]; exact h
  · exact .inr e

end RL

/-! ### Cubes at a corner are sets of directions -/

/-- Side and label of a vertex cell. -/
def sl : Cell n → Bool × Lab n
  | .v σ x => (σ, x)
  | .e σ x _ => (σ, x)

lemma fin_sl (ε : Bool) (c : Cell n) : c.fin ε = .v (sl (c.fin ε)).1 (sl (c.fin ε)).2 := by
  cases c <;> cases ε <;> rfl

/-- The corner of kind `ε`. -/
def cor (ε : Bool) (c : Fin 3 → Cell n) : Fin 3 → Bool × Lab n := fun i => sl ((c i).fin ε)

lemma vt_cor (ε : Bool) (c : Fin 3 → Cell n) (i : Fin 3) : vt (cor ε c) i = (c i).fin ε :=
  (fin_sl ε (c i)).symm

/-- The directions of a cube at its corner of kind `ε`. -/
def dirs (ε : Bool) (c : Fin 3 → Cell n) : Fin 3 → Option (Lab n) :=
  fun i => if (c i).isE = true then some (nl ε (c i)) else none

/-- The cube with a given corner and given directions. -/
def cub (ε : Bool) (w : Fin 3 → Bool × Lab n) (g : Fin 3 → Option (Lab n)) : Fin 3 → Cell n :=
  fun i => match g i with | none => vt w i | some l => dc ε w i l

lemma cub_dirs (ε : Bool) (c : Fin 3 → Cell n) : cub ε (cor ε c) (dirs ε c) = c := by
  funext i
  unfold cub dirs
  by_cases h : (c i).isE = true
  · simp only [h, ite_true]; exact (eq_mk h (fin_sl ε (c i))).symm
  · simp only [h]; show vt (cor ε c) i = c i
    rw [vt_cor]
    cases e : c i with
    | v => rfl
    | e => rw [e] at h; exact absurd rfl h

lemma cor_cub (ε : Bool) (w : Fin 3 → Bool × Lab n) (g : Fin 3 → Option (Lab n)) :
    cor ε (cub ε w g) = w := by
  funext i
  unfold cor cub
  cases g i with
  | none => rfl
  | some l => simp only [dc, mk_fin, sl]

lemma dirs_cub (ε : Bool) (w : Fin 3 → Bool × Lab n) (g : Fin 3 → Option (Lab n)) :
    dirs ε (cub ε w g) = g := by
  funext i
  unfold dirs cub
  cases g i with
  | none => rfl
  | some l => simp only [dc, mk_isE, mk_nl, ite_true]

lemma VC.sub {c c' : Fin 3 → Cell n} (h : VC c)
    (m : ∀ j τ z, (c' j).Has τ z → (c j).Has τ z) : VC c' :=
  fun j => (h j).mono (m j false) (m (j + 1) true)

lemma VC.cor {c : Fin 3 → Cell n} (h : VC c) (ε : Bool) : VC (vt (cor ε c)) :=
  h.sub fun j τ z hj => by rw [vt_cor] at hj; exact hj.of_fin

/-- The directions of a cube are pairwise compatible. -/
lemma cl_dirs {c : Fin 3 → Cell n} (ho : ∀ i, (c i).ok) (h : VC c) (ε : Bool) :
    RL.Cl ε (cor ε c) (dirs ε c) := by
  have e : ∀ i l, dirs ε c i = some l → dc ε (cor ε c) i l = c i := by
    intro i l hi
    have := congrFun (cub_dirs ε c) i
    unfold cub at this; rw [hi] at this; exact this
  have base : ∀ j τ z, (vt (cor ε c) j).Has τ z → (c j).Has τ z := fun j τ z hj => by
    rw [vt_cor] at hj; exact hj.of_fin
  have up : ∀ (c' : Fin 3 → Cell n) i l, dirs ε c i = some l →
      (∀ j τ z, (c' j).Has τ z → (c j).Has τ z) →
      ∀ j τ z, (Function.update c' i (dc ε (cor ε c) i l) j).Has τ z → (c j).Has τ z := by
    intro c' i l hi hc' j τ z hj
    by_cases h : j = i
    · subst h; rw [Function.update_self, e _ _ hi] at hj; exact hj
    · rw [Function.update_of_ne h] at hj; exact hc' _ _ _ hj
  exact ⟨fun i l hi => ⟨by rw [e i l hi]; exact ho i, h.sub (up _ _ _ hi base)⟩,
    fun i j l m _ hi hj => h.sub (up _ _ _ hj (up _ _ _ hi base))⟩

/-- Pairwise compatible directions give a cube: links are flag. -/
lemma cub_ok (hw : VC (vt w)) {g : Fin 3 → Option (Lab n)} (hg : RL.Cl ε w g) :
    (∀ i, (cub ε w g i).ok) ∧ VC (cub ε w g) := by
  constructor
  · intro i
    unfold cub
    cases e : g i with
    | none => trivial
    | some l => exact (hg.1 i l e).1
  · intro i
    have ne : i ≠ i + 1 := by revert i; decide
    unfold cub
    cases e : g i with
    | none =>
      cases e' : g (i + 1) with
      | none => exact hw i
      | some m =>
        have := (hg.1 _ _ e').2 i
        rwa [Function.update_self, Function.update_of_ne ne] at this
    | some l =>
      cases e' : g (i + 1) with
      | none =>
        have := (hg.1 _ _ e).2 i
        rwa [Function.update_self, Function.update_of_ne ne.symm] at this
      | some m =>
        have := (hg.2 _ _ _ _ ne e e') i
        rwa [Function.update_self, Function.update_of_ne ne, Function.update_self] at this

lemma cub_del (g : Fin 3 → Option (Lab n)) (j : Fin 3) :
    cub ε w (Function.update g j none) = Function.update (cub ε w g) j ((cub ε w g j).fin ε) := by
  funext i
  by_cases h : i = j
  · subst h
    rw [Function.update_self]
    unfold cub; rw [Function.update_self]
    cases g i with
    | none => rfl
    | some l => simp only [dc, mk_fin]; rfl
  · rw [Function.update_of_ne h]; unfold cub; rw [Function.update_of_ne h]

/-- **Every link of `X` has cone data.** -/
noncomputable def links (hn : Odd n) (hn1 : 1 < n) (ε : Bool) : ConeData (X n) ε := by
  classical
  let V := {w : Fin 3 → Bool × Lab n // VC (vt w)}
  let R : ∀ w : V, RL ε w.1 := fun w => (rl hn hn1 ε w.1 w.2).some
  let P : (X n).Cube → V := fun c => ⟨cor ε c.1, c.2.2.cor ε⟩
  let G : (X n).Cube → Fin 3 → Option (Lab n) := fun c => dirs ε c.1
  have hG : ∀ c, RL.Cl ε (P c).1 (G c) := fun c => cl_dirs c.2.1 c.2.2 ε
  let mkc : ∀ (w : V) g, RL.Cl ε w.1 g → (X n).Cube := fun w g h => ⟨cub ε w.1 g, cub_ok w.2 h⟩
  have P_mk : ∀ w g h, P (mkc w g h) = w := fun w g h => Subtype.ext (cor_cub ε w.1 g)
  have G_mk : ∀ w g h, G (mkc w g h) = g := fun w g h => dirs_cub ε w.1 g
  have ext : ∀ c c', P c = P c' → G c = G c' → c = c' := by
    intro c c' h1 h2
    apply Subtype.ext
    rw [← cub_dirs ε c.1, ← cub_dirs ε c'.1]
    have h1 : cor ε c.1 = cor ε c'.1 := congrArg Subtype.val h1
    have h2 : dirs ε c.1 = dirs ε c'.1 := h2
    rw [h1, h2]
  have dd : ∀ c j, (X n).d ε j c = mkc (P c) (Function.update (G c) j none) ((hG c).del j) := by
    intro c j
    apply Subtype.ext
    show _ = cub ε (cor ε c.1) (Function.update (dirs ε c.1) j none)
    rw [cub_del, cub_dirs]
  have Pd : ∀ c j, P ((X n).d ε j c) = P c := fun c j => (congrArg P (dd c j)).trans (P_mk _ _ ((hG c).del j))
  have Gd : ∀ c j, G ((X n).d ε j c) = Function.update (G c) j none := fun c j => (congrArg G (dd c j)).trans (G_mk _ _ ((hG c).del j))
  have mem : ∀ c i, i ∈ (X n).col c ↔ ∃ l, G c i = some l := by
    intro c i
    show i ∈ univ.filter _ ↔ ∃ l, (if (c.1 i).isE = true then some (nl ε (c.1 i)) else none) = some l
    by_cases h : (c.1 i).isE = true <;> simp [h]
  let rk : (X n).Cube → ℕ := fun c => (R (P c)).rk (G c)
  let A : (X n).Cube → Fin 3 × Lab n := fun c => (R (P c)).A (G c)
  let I : (X n).Cube → Prop := fun c => (R (P c)).In (G c)
  let ap : (X n).Cube → (X n).Cube := fun c =>
    if h : ¬ I c then mkc (P c) ((R (P c)).ap (G c)) (RL.ap_cl (hG c) h) else c
  have ap_eq : ∀ c (h : ¬ I c), ap c = mkc (P c) ((R (P c)).ap (G c)) (RL.ap_cl (hG c) h) :=
    fun c h => dite_eq_left h
  have Pa : ∀ c, ¬ I c → P (ap c) = P c := fun c h => (congrArg P (ap_eq c h)).trans (P_mk _ _ (RL.ap_cl (hG c) h))
  have Ga : ∀ c, ¬ I c → G (ap c) = (R (P c)).ap (G c) := fun c h => (congrArg G (ap_eq c h)).trans (G_mk _ _ (RL.ap_cl (hG c) h))
  refine ⟨rk, fun c => (A c).1, I, ap, ?_, ?_, ?_, ?_⟩
  · intro c h
    obtain ⟨h1, -, -, -, -⟩ := RL.apex (hG c) h
    obtain ⟨s1, -⟩ := RL.ap_same (hG c) h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [mem]; rintro ⟨l, hl⟩
      have h1 : G c (A c).1 = none := h1
      rw [h1] at hl; exact absurd hl (by simp)
    · ext i
      rw [mem, mem_insert, mem, Ga c h]
      by_cases e : i = (A c).1
      · constructor
        · exact fun _ => .inl e
        · intro _; rw [e]; exact ⟨_, Function.update_self _ _ _⟩
      · have : (R (P c)).ap (G c) i = G c i := Function.update_of_ne e _ _
        rw [this]; simp [e]
    · apply ext
      · rw [Pd, Pa c h]
      · rw [Gd, Ga c h]
        show Function.update (Function.update (G c) (A c).1 _) (A c).1 none = G c
        rw [Function.update_idem]; exact Function.update_eq_self_iff.mpr h1.symm
    · show (R (P (ap c))).In (G (ap c))
      rw [Pa c h, Ga c h]; exact RL.ap_in (hG c) h
    · show (R (P (ap c))).rk (G (ap c)) = _
      rw [Pa c h, Ga c h]; exact s1
  · intro c h j hj
    obtain ⟨m, hm⟩ := (mem c j).mp hj
    have := RL.rule₂ (hG c) h hm
    rw [← Gd, ← Ga c h, ← Gd] at this
    rcases this with ⟨t1, t2, t3, t4⟩ | ⟨t1, t2⟩
    · have t1' : ¬ I ((X n).d ε j c) := by
        show ¬ (R (P ((X n).d ε j c))).In _; rw [Pd]; exact t1
      refine .inl ⟨t1', ?_, ?_, ?_⟩
      · show (R (P ((X n).d ε j c))).rk _ = _; rw [Pd]; exact t2
      · show ((R (P ((X n).d ε j c))).A _).1 = _; rw [Pd, t3]
      · apply ext
        · rw [Pa _ t1', Pd, Pd, Pa c h]
        · rw [Ga _ t1', Pd, t4]
    · refine .inr ⟨?_, ?_⟩
      · show (R (P ((X n).d ε j (ap c)))).rk _ < _; rw [Pd, Pa c h]; exact t1
      · show (R (P ((X n).d ε j c))).rk _ < _; rw [Pd]; exact t2
  · intro c h
    have := RL.rule₃ (hG c) h
    have e : Function.update (G c) ((R (P c)).A (G c)).1 none = G ((X n).d ε (A c).1 c) := (Gd _ _).symm
    rw [e] at this
    obtain ⟨t1, t2, t3, t4⟩ := this
    have t1' : ¬ I ((X n).d ε (A c).1 c) := by
      show ¬ (R (P ((X n).d ε (A c).1 c))).In _; rw [Pd]; exact t1
    refine ⟨(mem c _).mpr ⟨_, h⟩, t1', ?_, ?_, ?_⟩
    · apply ext
      · rw [Pa _ t1', Pd]
      · rw [Ga _ t1', Pd]; exact t2
    · show ((R (P ((X n).d ε (A c).1 c))).A _).1 = _; rw [Pd, t3]
    · show (R (P ((X n).d ε (A c).1 c))).rk _ = _; rw [Pd]; exact t4
  · intro c h j hj hjo
    obtain ⟨m, hm⟩ := (mem c j).mp hj
    have := RL.rule₄ (hG c) h hm hjo
    rw [← Gd] at this
    rcases this with ⟨t1, t2⟩ | t
    · refine .inl ⟨?_, ?_⟩
      · show (R (P ((X n).d ε j c))).In _; rw [Pd]; exact t1
      · show (R (P ((X n).d ε j c))).rk _ = _; rw [Pd]; exact t2
    · right
      show (R (P ((X n).d ε j c))).rk _ < _; rw [Pd]; exact t

end CdTwo
