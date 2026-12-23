import DW.LGVPaths

/-! # Swapping tails at a common point -/

namespace DW.Lgv

/-- Cut a path at `v`. -/
def cut (v : ℤ × ℤ) : ℤ × ℤ → List Step → List Step × List Step
  | _, [] => ([], [])
  | p, c :: s => if p = v then ([], c :: s) else (c :: (cut v (go p c) s).1, (cut v (go p c) s).2)

theorem cut_append (v p : ℤ × ℤ) (s : List Step) : (cut v p s).1 ++ (cut v p s).2 = s := by
  induction s generalizing p with
  | nil => rfl
  | cons c s ih => rw [cut]; split_ifs <;> simp [ih]

theorem cut_fin {v p : ℤ × ℤ} {s : List Step} (h : v ∈ visits p s) : fin p (cut v p s).1 = v := by
  induction s generalizing p with
  | nil => simp at h; simp [cut, h]
  | cons c s ih =>
    rw [cut]
    split_ifs with hp
    · exact hp
    · rw [visits_cons, List.mem_cons] at h
      exact ih (h.resolve_left fun g => hp g.symm)

theorem cut_unique {v p : ℤ × ℤ} {a b : List Step} (h : fin p a = v) : cut v p (a ++ b) = (a, b) := by
  induction a generalizing p with
  | nil =>
    simp only [fin_nil] at h
    cases b <;> simp [cut, h]
  | cons c a ih =>
    have hp : p ≠ v := by
      rintro rfl
      have := (from_start (fin_mem (go p c) a)).1
      rw [fin_cons] at h
      rw [h] at this
      rcases this with g | g
      · have := congrArg Prod.fst g
        cases c <;> simp [go] at this
      · cases c <;> simp only [go] at g <;> omega
    rw [List.cons_append, cut, ite_eq_right hp, ih h]

variable {ι : Type} (A : ι → ℤ × ℤ)

/-- Path `l` continues after `v` like path `τ l`. -/
def tails (v : ℤ × ℤ) (τ : Equiv.Perm ι) (f : ι → List Step) : ι → List Step :=
  fun l => (cut v (A l) (f l)).1 ++ (cut v (A (τ l)) (f (τ l))).2

/-- The paths through `w`. -/
def inc (f : ι → List Step) (w : ℤ × ℤ) : Set ι := {l | w ∈ visits (A l) (f l)}

/-- The points on two paths. -/
def shared (f : ι → List Step) : Set (ℤ × ℤ) := {w | (inc A f w).Nontrivial}

variable {A} {v : ℤ × ℤ} {τ : Equiv.Perm ι} {f : ι → List Step}

theorem tails_fixed {l : ι} (h : τ l = l) : tails A v τ f l = f l := by
  rw [tails, h, cut_append]

/-- The two pieces, where `τ` moves only paths through `v`. -/
theorem tails_split (H : ∀ l, τ l ≠ l → l ∈ inc A f v) {l : ι} (h : τ l ≠ l) :
    ∃ a b c d, f l = a ++ b ∧ f (τ l) = c ++ d ∧ fin (A l) a = v ∧ fin (A (τ l)) c = v ∧
      tails A v τ f l = a ++ d :=
  ⟨_, _, _, _, (cut_append v (A l) (f l)).symm, (cut_append v (A (τ l)) (f (τ l))).symm,
    cut_fin (H l h), cut_fin (H (τ l) fun g => h (τ.injective g)), rfl⟩

theorem tails_fin (H : ∀ l, τ l ≠ l → l ∈ inc A f v) (l : ι) :
    fin (A l) (tails A v τ f l) = fin (A (τ l)) (f (τ l)) := by
  by_cases h : τ l = l
  · rw [tails_fixed h, h]
  · obtain ⟨a, b, c, d, -, h2, h3, h4, h5⟩ := tails_split H h
    rw [h5, h2, fin_append, fin_append, h3, h4]

theorem tails_left (H : ∀ l, τ l ≠ l → l ∈ inc A f v) {w : ℤ × ℤ} (hw : w = v ∨ w.1 < v.1) :
    inc A (tails A v τ f) w = inc A f w := by
  ext l
  simp only [inc, Set.mem_ofPred_eq]
  by_cases h : τ l = l
  · rw [tails_fixed h]
  · obtain ⟨a, b, c, d, h1, -, h3, -, h5⟩ := tails_split H h
    rw [h5, h1, mem_append, mem_append, h3]
    have key : ∀ b, w ∈ visits v b → w ∈ visits (A l) a := by
      intro b hb
      have := (from_start hb).1
      have : w = v := by
        rcases this with g | g
        · exact g
        · rcases hw with rfl | hw
          · rfl
          · omega
      rw [this, ← h3]; exact fin_mem _ _
    exact ⟨fun g => Or.inl (g.elim id (key _)), fun g => Or.inl (g.elim id (key _))⟩

theorem tails_right (H : ∀ l, τ l ≠ l → l ∈ inc A f v) {w : ℤ × ℤ} (hw : ¬ (w = v ∨ w.1 < v.1)) :
    inc A (tails A v τ f) w = τ ⁻¹' inc A f w := by
  ext l
  simp only [inc, Set.mem_ofPred_eq, Set.mem_preimage]
  by_cases h : τ l = l
  · rw [tails_fixed h, h]
  · obtain ⟨a, b, c, d, -, h2, h3, h4, h5⟩ := tails_split H h
    rw [h5, h2, mem_append, mem_append, h3, h4]
    have key : ∀ p a, fin p a = v → w ∉ visits p a := by
      intro p a h hb
      have := (to_end hb).1
      rw [h] at this
      exact hw this
    simp only [key _ _ h3, key _ _ h4, false_or]

theorem tails_shared (H : ∀ l, τ l ≠ l → l ∈ inc A f v) :
    shared A (tails A v τ f) = shared A f := by
  ext w
  simp only [shared, Set.mem_ofPred_eq]
  by_cases hw : w = v ∨ w.1 < v.1
  · rw [tails_left H hw]
  · rw [tails_right H hw]
    constructor
    · rintro ⟨a, ha, b, hb, hab⟩
      exact ⟨τ a, ha, τ b, hb, fun g => hab (τ.injective g)⟩
    · rintro ⟨a, ha, b, hb, hab⟩
      exact ⟨τ.symm a, by simpa using ha, τ.symm b, by simpa using hb,
        fun g => hab (τ.symm.injective g)⟩

/-- Every point of the new paths lies on an old one. -/
theorem tails_mem (H : ∀ l, τ l ≠ l → l ∈ inc A f v) {l : ι} {w : ℤ × ℤ}
    (h : w ∈ visits (A l) (tails A v τ f l)) : ∃ m, w ∈ visits (A m) (f m) := by
  change l ∈ inc A (tails A v τ f) w at h
  by_cases hw : w = v ∨ w.1 < v.1
  · rw [tails_left H hw] at h; exact ⟨l, h⟩
  · rw [tails_right H hw] at h; exact ⟨τ l, h⟩

theorem tails_tails (H : ∀ l, τ l ≠ l → l ∈ inc A f v) (hτ : ∀ l, τ (τ l) = l) :
    tails A v τ (tails A v τ f) = f := by
  funext l
  by_cases h : τ l = l
  · rw [tails_fixed h, tails_fixed h]
  · have h' : τ (τ l) ≠ τ l := fun g => h (τ.injective g)
    have e1 : cut v (A l) (tails A v τ f l) = ((cut v (A l) (f l)).1, (cut v (A (τ l)) (f (τ l))).2) :=
      cut_unique (cut_fin (H l h))
    have e2 : cut v (A (τ l)) (tails A v τ f (τ l)) =
        ((cut v (A (τ l)) (f (τ l))).1, (cut v (A (τ (τ l))) (f (τ (τ l)))).2) :=
      cut_unique (cut_fin (H _ h'))
    rw [tails, e1, e2, hτ, cut_append]

/-! ## Canonical choices -/

/-- A chosen point of a set. -/
noncomputable def pt (S : Set (ℤ × ℤ)) : ℤ × ℤ := by
  classical exact if h : S.Nonempty then h.some else 0

theorem pt_mem {S : Set (ℤ × ℤ)} (h : S.Nonempty) : pt S ∈ S := by
  rw [pt, dite_eq_left h]; exact h.some_mem

theorem exists_pair (ι : Type) [Fintype ι] [DecidableEq ι] : ∃ tr : Set ι → Equiv.Perm ι,
    ∀ T, T.Nontrivial → (∀ l, tr T (tr T l) = l) ∧ Equiv.Perm.sign (tr T) = -1 ∧
      ∀ l, tr T l ≠ l → l ∈ T := by
  have : ∀ T : Set ι, ∃ τ : Equiv.Perm ι, T.Nontrivial → (∀ l, τ (τ l) = l) ∧
      Equiv.Perm.sign τ = -1 ∧ ∀ l, τ l ≠ l → l ∈ T := by
    intro T
    by_cases h : T.Nontrivial
    · obtain ⟨a, ha, b, hb, hab⟩ := h
      refine ⟨Equiv.swap a b, fun _ => ⟨fun l => Equiv.swap_apply_self a b l,
        Equiv.Perm.sign_swap hab, fun l hl => ?_⟩⟩
      by_contra hT
      exact hl (Equiv.swap_apply_of_ne_of_ne (fun g => hT (g ▸ ha)) (fun g => hT (g ▸ hb)))
    · exact ⟨1, fun g => (h g).elim⟩
  choose tr htr using this
  exact ⟨tr, htr⟩

end DW.Lgv
