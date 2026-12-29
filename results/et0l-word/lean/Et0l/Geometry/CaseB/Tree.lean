import Et0l.Geometry.CaseB
import Et0l.Geometry.Families.Ball

/-!
# Nested families of cuts and their vertices

A group `H` acts on an invariant nested family `E` of subsets of `H`. The vertices of the structure
tree are used in the form of orientations of `E`, so the tree itself is not needed. For a vertex `o`
the set `Zone σ E o` consists of the elements whose edges pass `o`. There is a Lipschitz retraction
of `H` to `Zone σ E o`, and the stabilizer of `o` acts on `Zone σ E o` with finitely many orbits. So
the stabilizer is finitely generated and undistorted.
-/

namespace Et0l.CaseB

open Families Pointwise

/-! ## Distances and words -/

section dist

variable {H : Type} [Group H] {m : ℕ} {σ : Fin m → H}

/-- The word distance. -/
noncomputable def dd (σ : Fin m → H) (u v : H) : ℕ := wlen σ (u⁻¹ * v)

theorem dd_self (u : H) : dd σ u u = 0 := by simp [dd, wlen_one]

theorem dd_comm (hσ : IsSymmGen σ) (u v : H) : dd σ u v = dd σ v u := by
  unfold dd; rw [← wlen_inv hσ]; congr 1; group

theorem dd_tri (hσ : IsSymmGen σ) (u v w : H) : dd σ u w ≤ dd σ u v + dd σ v w := by
  unfold dd
  have := wlen_mul hσ (u⁻¹ * v) (v⁻¹ * w)
  rwa [show u⁻¹ * v * (v⁻¹ * w) = u⁻¹ * w by group] at this

@[simp] theorem dd_mul_left (g u v : H) : dd σ (g * u) (g * v) = dd σ u v := by
  unfold dd; congr 1; group

theorem dd_step (h : H) (a : Fin m) : dd σ h (h * σ a) ≤ 1 := by
  have := wlen_le_of_eval (φ := σ) [a]
  simpa [dd, eval] using this

theorem eval_cons (a : Fin m) (w : List (Fin m)) : eval σ (a :: w) = σ a * eval σ w := by
  simp [eval]

/-- Points of a walk are at most as far apart as their times. -/
theorem dd_take (g : H) (w : List (Fin m)) {i j : ℕ} (hij : i ≤ j) :
    dd σ (g * eval σ (w.take i)) (g * eval σ (w.take j)) ≤ j - i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [dd_mul_left, List.take_add, eval_append]
  unfold dd
  rw [inv_mul_cancel_left]
  refine (wlen_le_of_eval _).trans ?_
  simp only [List.length_take]; omega

/-- On a geodesic the distance is the difference of the times. -/
theorem Geod.dd_take (hσ : IsSymmGen σ) (g : H) {w : List (Fin m)} (hw : Geod σ w) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ w.length) :
    j - i ≤ dd σ (g * eval σ (w.take i)) (g * eval σ (w.take j)) := by
  have h1 := CaseB.dd_take (σ := σ) 1 w (Nat.zero_le i)
  have h2 := CaseB.dd_take (σ := σ) 1 w hj
  have h3 := dd_tri hσ (1 * eval σ (w.take 0)) (1 * eval σ (w.take i)) (1 * eval σ (w.take w.length))
  have h4 := dd_tri hσ (1 * eval σ (w.take i)) (1 * eval σ (w.take j)) (1 * eval σ (w.take w.length))
  have h5 : dd σ (1 * eval σ (w.take 0)) (1 * eval σ (w.take w.length)) = w.length := by
    rw [List.take_length, hw]; simp [dd, eval]
  rw [dd_mul_left] at *
  simp only [dd_mul_left] at *
  omega

theorem take_succ_eval (g : H) (w : List (Fin m)) {i : ℕ} (hi : i < w.length) :
    g * eval σ (w.take (i + 1)) = g * eval σ (w.take i) * σ w[i] := by
  rw [List.take_succ_eq_append_getElem hi, eval_append]; simp [eval, mul_assoc]

/-- A property that changes between two times changes at some step. -/
theorem exists_change (P : ℕ → Prop) {i t : ℕ} (hit : i ≤ t) (h1 : P i) (h2 : ¬ P t) :
    ∃ s, i ≤ s ∧ s < t ∧ P s ∧ ¬ P (s + 1) := by
  induction t, hit using Nat.le_induction with
  | base => exact absurd h1 h2
  | succ t ht ih =>
    by_cases h : P t
    · exact ⟨t, ht, Nat.lt_succ_self t, h, h2⟩
    · obtain ⟨s, a, b, c⟩ := ih h
      exact ⟨s, a, by omega, c⟩

/-- Finitely many bounds have a common one. -/
theorem finite_bound {α : Type*} {S : Set α} (hS : S.Finite) (P : α → ℕ → Prop)
    (mono : ∀ x n n', n ≤ n' → P x n → P x n') (h : ∀ x ∈ S, ∃ n, P x n) :
    ∃ n, ∀ x ∈ S, P x n := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert _ _ ih =>
    obtain ⟨n, hn⟩ := ih fun x hx => h x (Set.mem_insert_of_mem _ hx)
    obtain ⟨n', hn'⟩ := h _ (Set.mem_insert _ _)
    refine ⟨max n n', ?_⟩
    rintro x (rfl | hx)
    · exact mono _ _ _ (le_max_right _ _) hn'
    · exact mono _ _ _ (le_max_left _ _) (hn x hx)

theorem finite_wlen_le (hσ : IsSymmGen σ) (r : ℕ) : {h : H | wlen σ h ≤ r}.Finite :=
  (ball σ r).finite_toSet.subset fun _ h => (mem_ball hσ).2 h

end dist

/-! ## Families of cuts -/

variable {H : Type} [Group H] {m : ℕ}

/-- The elements with an edge that leaves or enters `A`. -/
def bd (σ : Fin m → H) (A : Set H) : Set H := {h | ∃ a, ¬ (h ∈ A ↔ h * σ a ∈ A)}

/-- An invariant nested family with uniformly bounded and locally finite boundaries. -/
structure Fam (σ : Fin m → H) (E : Set (Set H)) (D : ℕ) : Prop where
  smul : ∀ g : H, ∀ A ∈ E, g • A ∈ E
  compl : ∀ A ∈ E, Aᶜ ∈ E
  nested : ∀ A ∈ E, ∀ B ∈ E, Nested A B
  bdd : ∀ A ∈ E, ∀ h ∈ bd σ A, ∀ h' ∈ bd σ A, dd σ h h' ≤ D
  fin : ∀ h a, {A ∈ E | h ∈ A ∧ h * σ a ∉ A}.Finite

/-- A vertex: an orientation of the family at finite distance from the elements. -/
structure Ori (E : Set (Set H)) (o : Set (Set H)) : Prop where
  sub : o ⊆ E
  xor : ∀ A ∈ E, Aᶜ ∈ o ↔ A ∉ o
  meet : ∀ A ∈ o, ∀ B ∈ o, (A ∩ B).Nonempty
  fin : ∀ h, {A ∈ E | h ∈ A ∧ A ∉ o}.Finite

/-- The elements which are at the vertex `o` or have an edge passing it. -/
def Zone (σ : Fin m → H) (E o : Set (Set H)) : Set H :=
  {h | (∀ A ∈ E, h ∈ A → A ∈ o) ∨ ∃ a, ∀ A ∈ E, h ∈ A → h * σ a ∈ A → A ∈ o}

/-- `M` is the largest cut that contains `h` but not the vertex `o`. -/
structure Top (E o : Set (Set H)) (M : Set H) (h : H) : Prop where
  mem : M ∈ E
  out : M ∉ o
  self : h ∈ M
  max : ∀ B ∈ E, B ∉ o → h ∈ B → B ⊆ M

variable {σ : Fin m → H} {E o : Set (Set H)} {D : ℕ}

theorem Ori.up (ho : Ori E o) {A B : Set H} (hA : A ∈ o) (hB : B ∈ E) (h : A ⊆ B) : B ∈ o := by
  by_contra hn
  obtain ⟨x, h1, h2⟩ := ho.meet A hA _ ((ho.xor B hB).2 hn)
  exact h2 (h h1)

/-- Cuts that do not contain the vertex are disjoint or comparable. -/
theorem comparable (hE : Fam σ E D) (ho : Ori E o) {A B : Set H} (hA : A ∈ E) (hB : B ∈ E)
    (hA' : A ∉ o) (hB' : B ∉ o) {h : H} (h1 : h ∈ A) (h2 : h ∈ B) : A ⊆ B ∨ B ⊆ A := by
  rcases hE.nested A hA B hB with h' | h' | h' | h'
  · exact absurd (show h ∈ A ∩ B from ⟨h1, h2⟩) (by simp [h'])
  · left; intro x hx; by_contra hn; exact absurd (show x ∈ A ∩ Bᶜ from ⟨hx, hn⟩) (by simp [h'])
  · right; intro x hx; by_contra hn; exact absurd (show x ∈ Aᶜ ∩ B from ⟨hn, hx⟩) (by simp [h'])
  · have := ho.meet _ ((ho.xor A hA).2 hA') _ ((ho.xor B hB).2 hB')
    rw [h'] at this; exact absurd this Set.not_nonempty_empty

theorem sep_finite (hσ : IsSymmGen σ) (hE : Fam σ E D) (h z : H) :
    {A ∈ E | h ∈ A ∧ z ∉ A}.Finite := by
  obtain ⟨w, hw⟩ := exists_word hσ (h⁻¹ * z)
  obtain rfl : h * eval σ w = z := by rw [hw]; group
  clear hw
  induction w generalizing h with
  | nil => refine Set.finite_empty.subset ?_; rintro A ⟨-, h1, h2⟩; simp [eval] at h2; exact h2 h1
  | cons a w ih =>
    refine ((hE.fin h a).union (ih (h * σ a))).subset ?_
    rintro A ⟨h1, h2, h3⟩
    rw [eval_cons, ← mul_assoc] at h3
    by_cases h4 : h * σ a ∈ A
    · exact Or.inr ⟨h1, h4, h3⟩
    · exact Or.inl ⟨h1, h2, h4⟩

/-- In a finite family of pairwise comparable cuts there is a largest one. -/
theorem exists_max_cut (hE : Fam σ E D) (ho : Ori E o) {S : Set (Set H)} (hS : S.Finite)
    (hne : S.Nonempty) (hSE : ∀ A ∈ S, A ∈ E ∧ A ∉ o) (hc : ∀ A ∈ S, ∀ B ∈ S, (A ∩ B).Nonempty) :
    ∃ M ∈ S, ∀ B ∈ S, B ⊆ M := by
  obtain ⟨M, hM⟩ := hS.exists_maximal hne
  refine ⟨M, hM.prop, fun B hB => ?_⟩
  obtain ⟨x, h1, h2⟩ := hc B hB M hM.prop
  rcases comparable hE ho (hSE B hB).1 (hSE M hM.prop).1 (hSE B hB).2 (hSE M hM.prop).2 h1 h2
    with h | h
  · exact h
  · exact hM.le_of_ge hB h

theorem exists_top (hE : Fam σ E D) (ho : Ori E o) {h : H} {A : Set H} (hA : A ∈ E) (hA' : A ∉ o)
    (hh : h ∈ A) : ∃ M, Top E o M h := by
  obtain ⟨M, h1, h2⟩ := exists_max_cut hE ho (ho.fin h) ⟨A, hA, hh, hA'⟩ (fun B hB => ⟨hB.1, hB.2.2⟩)
    (fun B hB C hC => ⟨h, hB.2.1, hC.2.1⟩)
  exact ⟨M, h1.1, h1.2.2, h1.2.1, fun B a b c => h2 B ⟨a, c, b⟩⟩

theorem Top.congr (hE : Fam σ E D) (ho : Ori E o) {M : Set H} {h h' : H} (hM : Top E o M h)
    (hh : h' ∈ M) : Top E o M h' := by
  refine ⟨hM.mem, hM.out, hh, fun B h1 h2 h3 => ?_⟩
  rcases comparable hE ho h1 hM.mem h2 hM.out h3 hh with h | h
  · exact h
  · exact hM.max B h1 h2 (h hM.self)

theorem Top.unique {M M' : Set H} {h : H} (hM : Top E o M h) (hM' : Top E o M' h) : M = M' :=
  (hM'.max M hM.mem hM.out hM.self).antisymm (hM.max M' hM'.mem hM'.out hM'.self)

/-- The boundary of a largest cut belongs to the zone. -/
theorem Top.bd_sub (hE : Fam σ E D) (ho : Ori E o) {M : Set H} {h : H} (hM : Top E o M h) :
    bd σ M ⊆ Zone σ E o := by
  rintro u ⟨a, ha⟩
  refine Or.inr ⟨a, fun B hB h1 h2 => ?_⟩
  by_contra hB'
  apply ha
  constructor
  · intro h3; exact (hM.congr hE ho h3).max B hB hB' h1 h2
  · intro h3; exact (hM.congr hE ho h3).max B hB hB' h2 h1

/-- Elements of the zone in a cut without the vertex are in its boundary. -/
theorem mem_bd {M : Set H} (hM : M ∈ E) (hM' : M ∉ o) {h : H} (h1 : h ∈ M) (h2 : h ∈ Zone σ E o) :
    h ∈ bd σ M := by
  rcases h2 with h2 | ⟨a, h2⟩
  · exact absurd (h2 M hM h1) hM'
  · exact ⟨a, fun h3 => hM' (h2 M hM h1 (h3.1 h1))⟩

theorem bd_nonempty (hσ : IsSymmGen σ) {A : Set H} {u v : H} (hu : u ∈ A) (hv : v ∉ A) :
    (bd σ A).Nonempty := by
  obtain ⟨w, hw⟩ := exists_word hσ (u⁻¹ * v)
  have e : v = u * eval σ (w.take w.length) := by rw [List.take_length, hw]; group
  obtain ⟨s, -, h1, h2, h3⟩ := exists_change (fun i => u * eval σ (w.take i) ∈ A)
    (Nat.zero_le w.length) (by simpa [eval] using hu) (by rw [← e]; exact hv)
  rw [take_succ_eval _ _ h1] at h3
  exact ⟨_, w[s], fun h => h3 (h.1 h2)⟩

theorem Top.bd_nonempty (hσ : IsSymmGen σ) (ho : Ori E o) {M : Set H} {h : H} (hM : Top E o M h) :
    (bd σ M).Nonempty := by
  have h1 := (ho.xor M hM.mem).2 hM.out
  obtain ⟨x, hx, -⟩ := ho.meet _ h1 _ h1
  exact CaseB.bd_nonempty hσ hM.self hx

theorem exists_top_of_notMem (hE : Fam σ E D) (ho : Ori E o) {h : H} (hh : h ∉ Zone σ E o) :
    ∃ M, Top E o M h ∧ ∀ a, h * σ a ∈ M := by
  simp only [Zone, Set.mem_setOf_eq, not_or, not_forall, not_exists] at hh
  obtain ⟨⟨A, h1, h2, h3⟩, h4⟩ := hh
  obtain ⟨M, hM⟩ := exists_top hE ho h1 h3 h2
  refine ⟨M, hM, fun a => ?_⟩
  obtain ⟨B, h5, h6, h7, h8⟩ := h4 a
  exact hM.max B h5 h8 h6 h7

/-! ## The retraction to the zone of a vertex -/

/-- What the retraction does. -/
structure Retr (σ : Fin m → H) (E o : Set (Set H)) (D : ℕ) (r : H → H) : Prop where
  mem : ∀ h, r h ∈ Zone σ E o
  id : ∀ h ∈ Zone σ E o, r h = h
  top : ∀ h ∉ Zone σ E o, ∃ M, Top E o M h ∧ (∀ a, h * σ a ∈ M) ∧ r h ∈ bd σ M ∧
    ∀ h' ∈ M, dd σ (r h') (r h) ≤ D

theorem exists_retr (hσ : IsSymmGen σ) (hE : Fam σ E D) (ho : Ori E o) :
    ∃ r, Retr σ E o D r := by
  classical
  have : ∀ M : Set H, ∃ p, (bd σ M).Nonempty → p ∈ bd σ M := fun M => by
    by_cases h : (bd σ M).Nonempty
    · exact ⟨h.some, fun _ => h.some_mem⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose pt hpt using this
  have : ∀ h, ∃ M, h ∉ Zone σ E o → Top E o M h ∧ ∀ a, h * σ a ∈ M := fun h => by
    by_cases hh : h ∈ Zone σ E o
    · exact ⟨∅, fun h' => absurd hh h'⟩
    · obtain ⟨M, hM⟩ := exists_top_of_notMem hE ho hh
      exact ⟨M, fun _ => hM⟩
  choose T hT using this
  have hp : ∀ h ∉ Zone σ E o, pt (T h) ∈ bd σ (T h) := fun h hh =>
    hpt _ ((hT h hh).1.bd_nonempty hσ ho)
  refine ⟨fun h => if h ∈ Zone σ E o then h else pt (T h), fun h => ?_, fun h hh => by simp [hh],
    fun h hh => ⟨T h, (hT h hh).1, (hT h hh).2, by simpa [hh] using hp h hh, fun h' hh' => ?_⟩⟩
  · by_cases hh : h ∈ Zone σ E o
    · simp [hh]
    · simpa [hh] using (hT h hh).1.bd_sub hE ho (hp h hh)
  · by_cases h2 : h' ∈ Zone σ E o
    · simp only [h2, hh, if_true, if_false]
      exact hE.bdd _ (hT h hh).1.mem _ (mem_bd (hT h hh).1.mem (hT h hh).1.out hh' h2) _ (hp h hh)
    · have : T h' = T h := (hT h' h2).1.unique ((hT h hh).1.congr hE ho hh')
      simp [h2, hh, this, dd_self]

theorem Retr.step (hσ : IsSymmGen σ) (hE : Fam σ E D) {r : H → H} (hr : Retr σ E o D r)
    (h : H) (a : Fin m) : dd σ (r h) (r (h * σ a)) ≤ D + 1 := by
  by_cases h1 : h ∈ Zone σ E o
  · by_cases h2 : h * σ a ∈ Zone σ E o
    · rw [hr.id _ h1, hr.id _ h2]; exact (dd_step h a).trans (by omega)
    · obtain ⟨M, hM, -, h3, h4⟩ := hr.top _ h2
      by_cases h5 : h ∈ M
      · exact (h4 h h5).trans (by omega)
      · rw [hr.id h h1]
        exact (hE.bdd M hM.mem h ⟨a, fun h6 => h5 (h6.2 hM.self)⟩ _ h3).trans (by omega)
  · obtain ⟨M, hM, h2, h3, h4⟩ := hr.top _ h1
    rw [dd_comm hσ]; exact (h4 _ (h2 a)).trans (by omega)

theorem Retr.lip (hσ : IsSymmGen σ) (hE : Fam σ E D) {r : H → H} (hr : Retr σ E o D r) (u v : H) :
    dd σ (r u) (r v) ≤ (D + 1) * dd σ u v := by
  obtain ⟨w, h1, h2⟩ := wlen_spec hσ (u⁻¹ * v)
  obtain rfl : u * eval σ w = v := by rw [h2]; group
  rw [show dd σ u (u * eval σ w) = w.length from h1.symm]
  clear h1 h2
  induction w generalizing u with
  | nil => simp [eval, dd_self]
  | cons a w ih =>
    have h1 := hr.step hσ hE u a
    have h2 := ih (u * σ a)
    have h3 := dd_tri hσ (r u) (r (u * σ a)) (r (u * σ a * eval σ w))
    rw [eval_cons, ← mul_assoc, List.length_cons, mul_add]
    omega

/-! ## Translations -/

theorem smul_mem_smul {g : H} {A : Set H} : g • A ∈ g • o ↔ A ∈ o :=
  Set.smul_mem_smul_set_iff

theorem mem_smul_ori {g : H} {A : Set H} : A ∈ g • o ↔ g⁻¹ • A ∈ o :=
  Set.mem_smul_set_iff_inv_smul_mem

theorem Fam.smul_iff (hE : Fam σ E D) {g : H} {A : Set H} : g • A ∈ E ↔ A ∈ E :=
  ⟨fun h => by simpa using hE.smul g⁻¹ _ h, hE.smul g A⟩

theorem mem_smul_cut {g h : H} {A : Set H} : h ∈ g • A ↔ g⁻¹ * h ∈ A :=
  Set.mem_smul_set_iff_inv_smul_mem

theorem Ori.smul (hE : Fam σ E D) (ho : Ori E o) (g : H) : Ori E (g • o) where
  sub := by
    intro A hA
    exact hE.smul_iff.1 (ho.sub (mem_smul_ori.1 hA))
  xor := by
    intro A hA
    rw [mem_smul_ori, mem_smul_ori, Set.smul_set_compl]
    exact ho.xor _ (hE.smul _ _ hA)
  meet := by
    intro A hA B hB
    obtain ⟨x, h1, h2⟩ := ho.meet _ (mem_smul_ori.1 hA) _ (mem_smul_ori.1 hB)
    rw [mem_smul_cut, inv_inv] at h1 h2
    exact ⟨_, h1, h2⟩
  fin := by
    intro h
    refine ((ho.fin (g⁻¹ * h)).image fun A => g • A).subset ?_
    rintro A ⟨h1, h2, h3⟩
    refine ⟨g⁻¹ • A, ⟨hE.smul _ _ h1, ?_, fun h4 => h3 (mem_smul_ori.2 h4)⟩, by simp⟩
    rw [mem_smul_cut]; simpa using h2

theorem zone_smul (hE : Fam σ E D) {g h : H} : g * h ∈ Zone σ E (g • o) ↔ h ∈ Zone σ E o := by
  have key : ∀ {o : Set (Set H)} (g h : H), h ∈ Zone σ E o → g * h ∈ Zone σ E (g • o) := by
    rintro o g h (h1 | ⟨a, h1⟩)
    · refine Or.inl fun A hA h2 => mem_smul_ori.2 (h1 _ (hE.smul _ _ hA) ?_)
      rw [mem_smul_cut]; simpa using h2
    · refine Or.inr ⟨a, fun A hA h2 h3 => mem_smul_ori.2 (h1 _ (hE.smul _ _ hA) ?_ ?_)⟩
      · rw [mem_smul_cut]; simpa using h2
      · rw [mem_smul_cut]; simpa [mul_assoc] using h3
  exact ⟨fun h1 => by simpa using key g⁻¹ _ h1, key g h⟩

/-! ## Finitely many vertices near `1` -/

/-- The vertices whose zone contains `1`. -/
def Near (σ : Fin m → H) (E : Set (Set H)) : Set (Set (Set H)) := {o | Ori E o ∧ 1 ∈ Zone σ E o}

theorem near_finite (hE : Fam σ E D) : (Near σ E).Finite := by
  let S : Set (Set H) := ⋃ a, ({A ∈ E | 1 ∈ A ∧ 1 * σ a ∉ A} ∪ compl '' {A ∈ E | 1 ∈ A ∧ 1 * σ a ∉ A})
  have hS : S.Finite := Set.finite_iUnion fun a => (hE.fin 1 a).union ((hE.fin 1 a).image _)
  refine Set.Finite.of_finite_image (f := fun o => o ∩ S)
    (hS.finite_subsets.subset (by rintro _ ⟨o, -, rfl⟩; exact Set.inter_subset_right)) ?_
  -- a cut outside `S` belongs to the vertex if and only if it contains `1`
  have key : ∀ o ∈ Near σ E, ∀ A ∈ E, A ∉ S → (A ∈ o ↔ 1 ∈ A) := by
    rintro o ⟨ho, hz⟩ A hA hAS
    have h1 : ∀ B ∈ E, B ∉ S → 1 ∈ B → B ∈ o := by
      intro B hB hBS hB1
      rcases hz with hz | ⟨a, hz⟩
      · exact hz B hB hB1
      · refine hz B hB hB1 (by_contra fun h => hBS ?_)
        exact Set.mem_iUnion.2 ⟨a, Or.inl ⟨hB, hB1, h⟩⟩
    refine ⟨fun h => by_contra fun h2 => ?_, h1 A hA hAS⟩
    refine (ho.xor A hA).1 (h1 Aᶜ (hE.compl A hA) (fun h3 => hAS ?_) h2) h
    obtain ⟨a, h3 | ⟨B, h3, h4⟩⟩ := Set.mem_iUnion.1 h3
    · exact Set.mem_iUnion.2 ⟨a, Or.inr ⟨Aᶜ, h3, compl_compl A⟩⟩
    · rw [compl_inj_iff.1 h4] at h3
      exact Set.mem_iUnion.2 ⟨a, Or.inl h3⟩
  have sub : ∀ o ∈ Near σ E, ∀ o' ∈ Near σ E, o ∩ S = o' ∩ S → o ⊆ o' := by
    intro o ho o' ho' h A hA
    have hAE := ho.1.sub hA
    by_cases hAS : A ∈ S
    · exact (h ▸ (⟨hA, hAS⟩ : A ∈ o ∩ S) : A ∈ o' ∩ S).1
    · exact (key o' ho' A hAE hAS).2 ((key o ho A hAE hAS).1 hA)
  exact fun o ho o' ho' h => (sub o ho o' ho' h).antisymm (sub o' ho' o ho h.symm)

/-- The stabilizer of a vertex. -/
abbrev Stab (o : Set (Set H)) : Subgroup H := MulAction.stabilizer H o

theorem exists_proj (hσ : IsSymmGen σ) (hE : Fam σ E D) :
    ∃ N, ∀ o ∈ Near σ E, ∀ h ∈ Zone σ E o, ∃ j ∈ Stab o, dd σ j h ≤ N := by
  obtain ⟨N, hN⟩ := finite_bound ((near_finite hE).prod (near_finite hE))
    (fun p n => ∀ h : H, h⁻¹ • p.1 = p.2 → ∃ j ∈ Stab p.1, dd σ j h ≤ n)
    (fun p n n' h1 h2 h h3 => by obtain ⟨j, a, b⟩ := h2 h h3; exact ⟨j, a, b.trans h1⟩)
    (by
      rintro ⟨o, o'⟩ -
      by_cases h : ∃ h : H, h⁻¹ • o = o'
      · obtain ⟨h0, hh0⟩ := h
        refine ⟨wlen σ h0, fun h hh => ⟨h * h0⁻¹, ?_, ?_⟩⟩
        · change h⁻¹ • o = o' at hh
          change (h * h0⁻¹) • o = o
          rw [mul_smul, hh0, ← hh, smul_inv_smul]
        · unfold dd; simp
      · exact ⟨0, fun h' hh' => absurd ⟨h', hh'⟩ h⟩)
  refine ⟨N, fun o ho h hh => hN (o, h⁻¹ • o) ⟨ho, ho.1.smul hE _, ?_⟩ h rfl⟩
  have := (zone_smul (σ := σ) (o := o) hE (g := h⁻¹) (h := h)).2 hh
  simpa using this

/-! ## The stabilizer as a coarse retract -/

/-- Generators `τ` of the stabilizer and a map to it that sends steps to steps. -/
structure Coarse (σ : Fin m → H) (o : Set (Set H)) (r : H → H) (N L : ℕ) {n : ℕ}
    (τ : Fin n → Stab o) (ρ : H → Stab o) : Prop where
  symm : IsSymmGen τ
  near : ∀ h, dd σ (ρ h : H) (r h) ≤ N
  step : ∀ h a, ∃ c, τ c = (ρ h)⁻¹ * ρ (h * σ a)
  len : ∀ c, wlen σ (τ c : H) ≤ L
  undist : ∀ j : Stab o, wlen τ j ≤ wlen σ (j : H)

theorem lift_word {o : Set (Set H)} {n : ℕ} {τ : Fin n → Stab o} {ρ : H → Stab o}
    (hs : ∀ h a, ∃ c, τ c = (ρ h)⁻¹ * ρ (h * σ a)) (g : H) (w : List (Fin m)) :
    ∃ b : List (Fin n), b.length = w.length ∧
      ∀ i, eval τ (b.take i) = (ρ g)⁻¹ * ρ (g * eval σ (w.take i)) := by
  induction w generalizing g with
  | nil => exact ⟨[], rfl, fun i => by simp [eval]⟩
  | cons a w ih =>
    obtain ⟨c, hc⟩ := hs g a
    obtain ⟨b, h1, h2⟩ := ih (g * σ a)
    refine ⟨c :: b, by simp [h1], fun i => ?_⟩
    cases i with
    | zero => simp [eval]
    | succ i => rw [List.take_succ_cons, List.take_succ_cons, eval_cons, eval_cons, h2, hc]; group

theorem exists_coarse (hσ : IsSymmGen σ) (hE : Fam σ E D) {N : ℕ} (ho : o ∈ Near σ E)
    (hN : ∀ h ∈ Zone σ E o, ∃ j ∈ Stab o, dd σ j h ≤ N) {r : H → H} (hr : Retr σ E o D r) :
    ∃ (n : ℕ) (τ : Fin n → Stab o) (ρ : H → Stab o), Coarse σ o r N (2 * N + D + 1) τ ρ := by
  classical
  set L := 2 * N + D + 1
  have hJZ : ∀ j ∈ Stab o, j ∈ Zone σ E o := by
    intro j hj
    have := (zone_smul (σ := σ) (o := o) hE (g := j) (h := 1)).2 ho.2
    rwa [MulAction.mem_stabilizer_iff.1 hj, mul_one] at this
  have : ∀ h, ∃ j : Stab o, dd σ (j : H) (r h) ≤ N ∧ (h ∈ Stab o → (j : H) = h) := by
    intro h
    by_cases hh : h ∈ Stab o
    · exact ⟨⟨h, hh⟩, by rw [hr.id h (hJZ h hh), dd_self]; omega, fun _ => rfl⟩
    · obtain ⟨j, h1, h2⟩ := hN _ (hr.mem h)
      exact ⟨⟨j, h1⟩, h2, fun h3 => absurd h3 hh⟩
  choose ρ hρ hρ' using this
  have hfin : {j : Stab o | wlen σ (j : H) ≤ L}.Finite :=
    (finite_wlen_le hσ L).preimage Subtype.val_injective.injOn
  have := hfin.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin {j : Stab o | wlen σ (j : H) ≤ L}
  let τ : Fin n → Stab o := fun c => (e.symm c).1
  have surj : ∀ j : Stab o, wlen σ (j : H) ≤ L → ∃ c, τ c = j := fun j hj =>
    ⟨e ⟨j, hj⟩, by simp [τ]⟩
  have hs : ∀ h a, ∃ c, τ c = (ρ h)⁻¹ * ρ (h * σ a) := by
    intro h a
    apply surj
    have h1 := hr.step hσ hE h a
    have h2 := dd_tri hσ (ρ h : H) (r h) (ρ (h * σ a))
    have h3 := dd_tri hσ (r h) (r (h * σ a)) (ρ (h * σ a))
    have h4 := hρ h
    have h5 := hρ (h * σ a)
    rw [dd_comm hσ] at h5
    change dd σ (ρ h : H) (ρ (h * σ a)) ≤ L
    omega
  have word : ∀ j : Stab o, ∃ b : List (Fin n), b.length = wlen σ (j : H) ∧ eval τ b = j := by
    intro j
    obtain ⟨w, h1, h2⟩ := wlen_spec hσ (j : H)
    obtain ⟨b, h3, h4⟩ := lift_word hs 1 w
    refine ⟨b, h3.trans h1, ?_⟩
    have := h4 w.length
    rw [← h3, List.take_length, h3, List.take_length, h2, one_mul] at this
    rw [this]
    ext
    rw [Subgroup.coe_mul, Subgroup.coe_inv, hρ' 1 (one_mem _), hρ' _ j.2]; simp
  refine ⟨n, τ, ρ, ⟨⟨fun c => ?_, ?_⟩, hρ, hs, fun c => (e.symm c).2, fun j => ?_⟩⟩
  · apply surj
    rw [Subgroup.coe_inv, wlen_inv hσ]; exact (e.symm c).2
  · rw [eq_top_iff]
    rintro j -
    obtain ⟨b, -, rfl⟩ := word j
    exact Subgroup.list_prod_mem _ fun x hx => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
      exact Subgroup.subset_closure ⟨c, rfl⟩
  · obtain ⟨b, h1, h2⟩ := word j
    rw [← h1]; conv_lhs => rw [← h2]
    exact wlen_le_of_eval b

end Et0l.CaseB
