import Quartic.Minor
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Finsupp.Multiset

/-!
# Coefficients of the block rank witnesses

Rows carry ordinary monomial exponents. Columns are ideal multiples, cubes,
or cubes multiplied by a variable. Mean support consists of the two endpoint
blocks, and quadratic support consists of the ordered pairs of their variables.
-/

open scoped BigOperators

namespace QuarticCoefficients

variable {E V W F R : Type*}

abbrev Monomial := Multiset

/-- The linear and bilinear coordinates belong to disjoint summands. -/
abbrev Parameter (E V : Type*) := E × (V ⊕ (V × V))

structure Supports (E V : Type*) where
  linear : E → Finset V
  quadratic : E → Finset (V × V)

/-- Place the variable slots in one block. -/
def blockVariables {B U : Type*} (b : B) (slots : Finset U) : Finset (B × U) :=
  slots.map ⟨fun u => (b, u), fun _ _ h => congrArg Prod.snd h⟩

/-- The actual supports of an edge component. Pair and triple use two and
three blocks respectively, with eight slots in each block. -/
def blockSupports {B U : Type*} [DecidableEq B] [DecidableEq U]
    (ends : E → B × B) (slots : Finset U) : Supports E (B × U) where
  linear e := blockVariables (ends e).1 slots ∪ blockVariables (ends e).2 slots
  quadratic e := blockVariables (ends e).1 slots ×ˢ blockVariables (ends e).2 slots

inductive Column (E V : Type*) where
  | ideal (e : E) (m : Monomial V)
  | cube (e : E)
  | shift (e : E) (h : V)

private abbrev exponent {V : Type*} [DecidableEq V] (d : Monomial V) : V →₀ ℕ :=
  Multiset.toFinsupp d

variable [DecidableEq V] [CommSemiring R]

/-- Ordered triples count one, three, or six terms according to multiplicity. -/
def cubeEntry (s : Finset V) (a : V → R) (d : Monomial V) : R :=
  ∑ x ∈ s, ∑ y ∈ s, ∑ z ∈ s,
    if d = x ::ₘ y ::ₘ {z} then a x * a y * a z else 0

/-- The numerical entry formula uses the same row division as the checkers. -/
def entry (S : Supports E V) (a : Parameter E V → R) (d : Monomial V) :
    Column E V → R
  | .ideal e m =>
      ∑ q ∈ S.quadratic e,
        if d = q.1 ::ₘ q.2 ::ₘ m then a (e, .inr q) else 0
  | .cube e => cubeEntry (S.linear e) (fun x => a (e, .inl x)) d
  | .shift e h =>
      if h ∈ d then
        cubeEntry (S.linear e) (fun x => a (e, .inl x)) (d.erase h)
      else 0

noncomputable def linearForm (s : Finset V) (a : V → R) : MvPolynomial V R :=
  ∑ x ∈ s, MvPolynomial.monomial (Finsupp.single x 1) (a x)

noncomputable def quadraticForm (s : Finset (V × V)) (a : V × V → R) : MvPolynomial V R :=
  ∑ q ∈ s, MvPolynomial.monomial (Finsupp.single q.1 1 + Finsupp.single q.2 1) (a q)

/-- The polynomial represented by a column, with ordinary monomial scaling. -/
noncomputable def columnPolynomial (S : Supports E V) (a : Parameter E V → R) :
    Column E V → MvPolynomial V R
  | .ideal e m =>
      quadraticForm (S.quadratic e) (fun q => a (e, .inr q)) *
        MvPolynomial.monomial (exponent m) 1
  | .cube e => linearForm (S.linear e) (fun x => a (e, .inl x)) ^ 3
  | .shift e h => linearForm (S.linear e) (fun x => a (e, .inl x)) ^ 3 *
      MvPolynomial.X h

private theorem exponent_cons (x : V) (d : Monomial V) :
    exponent (x ::ₘ d) = Finsupp.single x 1 + exponent d := by
  change Multiset.toFinsupp (x ::ₘ d) = Finsupp.single x 1 + Multiset.toFinsupp d
  rw [← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]

theorem cubeEntry_eq_coeff (s : Finset V) (a : V → R) (d : Monomial V) :
    cubeEntry s a d = (linearForm s a ^ 3).coeff (exponent d) := by
  rw [pow_succ, pow_succ, pow_one]
  simp only [linearForm, Finset.sum_mul, Finset.mul_sum, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, cubeEntry]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun x _ => ?_
  have h : Finsupp.single x 1 + Finsupp.single y 1 + Finsupp.single z 1 =
      exponent (z ::ₘ y ::ₘ {x}) := by
    simp only [exponent_cons, exponent, Multiset.toFinsupp_singleton]
    ac_rfl
  simp only [h, Multiset.toFinsupp.injective.eq_iff, eq_comm (a := d),
    mul_left_comm, mul_comm]

theorem entry_eq_coeff (S : Supports E V) (a : Parameter E V → R)
    (d : Monomial V) (c : Column E V) :
    entry S a d c = (columnPolynomial S a c).coeff (exponent d) := by
  cases c with
  | ideal e m =>
    simp only [entry, columnPolynomial, quadraticForm, Finset.sum_mul,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial, mul_one, add_assoc, ← exponent_cons,
      Multiset.toFinsupp.injective.eq_iff]
    apply Finset.sum_congr rfl
    intro q _
    simp only [eq_comm (a := d)]
  | cube e => exact cubeEntry_eq_coeff ..
  | shift e h =>
    simp only [columnPolynomial, MvPolynomial.coeff_mul_X', entry,
      exponent, Multiset.toFinsupp_support, Multiset.mem_toFinset]
    split
    · rename_i hd
      have he : exponent d - Finsupp.single h 1 = exponent (d.erase h) := by
        have eq := congrArg exponent (Multiset.cons_erase hd)
        rw [exponent_cons, add_comm] at eq
        rw [← eq, add_tsub_cancel_right]
      rw [he, cubeEntry_eq_coeff]
    · rfl

private theorem pair_eq {a b x y : V} :
    a ::ₘ ({b} : Monomial V) = x ::ₘ {y} ↔ a = x ∧ b = y ∨ a = y ∧ b = x := by
  rw [Multiset.cons_eq_cons]
  simp only [Multiset.singleton_inj, Multiset.singleton_eq_cons_iff]
  constructor
  · rintro (h | ⟨_, m, ⟨h₁, _⟩, ⟨h₂, _⟩⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h₂.symm, h₁⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · by_cases h : a = b
      · exact Or.inl ⟨h, h.symm⟩
      · exact Or.inr ⟨h, 0, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

private theorem triple_eq {a b c x y z : V} :
    a ::ₘ b ::ₘ ({c} : Monomial V) = x ::ₘ y ::ₘ {z} ↔
      (a = x ∧ b = y ∧ c = z) ∨ (a = x ∧ b = z ∧ c = y) ∨
      (a = y ∧ b = x ∧ c = z) ∨ (a = y ∧ b = z ∧ c = x) ∨
      (a = z ∧ b = x ∧ c = y) ∨ (a = z ∧ b = y ∧ c = x) := by
  constructor
  · intro h
    have hmem : a ∈ x ::ₘ y ::ₘ ({z} : Monomial V) :=
      h ▸ Multiset.mem_cons_self _ _
    have hmem' : a = x ∨ a = y ∨ a = z := by
      simpa only [Multiset.mem_cons, Multiset.mem_singleton] using hmem
    rcases hmem' with rfl | rfl | rfl
    · have h' := (Multiset.cons_inj_right a).1 h
      rw [pair_eq] at h'
      rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · rw [Multiset.cons_swap x a] at h
      have h' := (Multiset.cons_inj_right a).1 h
      rw [pair_eq] at h'
      rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · have h₀ : x ::ₘ y ::ₘ ({a} : Monomial V) = a ::ₘ x ::ₘ {y} := by
        simp only [← Multiset.singleton_add, add_comm, add_left_comm]
      rw [h₀] at h
      have h' := (Multiset.cons_inj_right a).1 h
      rw [pair_eq] at h'
      rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
      simp only [← Multiset.singleton_add, add_assoc, add_comm, add_left_comm]

private theorem cubeEntry_restrict (s t : Finset V) (a : V → R) (d : Monomial V)
    (ht : t ⊆ s) (hd : ∀ x ∈ d, x ∈ t) :
    cubeEntry s a d = cubeEntry t a d := by
  unfold cubeEntry
  refine (Finset.sum_subset ht ?_).symm.trans (Finset.sum_congr rfl fun x _ => ?_)
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => ?_
    have h : d ≠ x ::ₘ y ::ₘ ({z} : Monomial V) := by
      intro h
      apply hx
      apply hd
      simp [h]
    simp [h]
  · refine (Finset.sum_subset ht ?_).symm.trans (Finset.sum_congr rfl fun y _ => ?_)
    · intro y _ hy
      refine Finset.sum_eq_zero fun z _ => ?_
      have h : d ≠ x ::ₘ y ::ₘ ({z} : Monomial V) := by
        intro h
        apply hy
        apply hd
        simp [h]
      simp [h]
    · refine (Finset.sum_subset ht ?_).symm
      intro z _ hz
      have h : d ≠ x ::ₘ y ::ₘ ({z} : Monomial V) := by
        intro h
        apply hz
        apply hd
        simp [h]
      simp [h]

/-- A cube has no coefficient at any monomial using a variable outside its support. -/
theorem cubeEntry_eq_zero_of_missing (s : Finset V) (a : V → R) (d : Monomial V)
    {w : V} (hw : w ∈ d) (hs : w ∉ s) : cubeEntry s a d = 0 := by
  unfold cubeEntry
  refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy =>
    Finset.sum_eq_zero fun z hz => ?_
  have h : d ≠ x ::ₘ y ::ₘ ({z} : Monomial V) := by
    intro h
    apply hs
    rw [h] at hw
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  simp [h]

/-- Pair ideal matching is equivalent to the checker's successive row divisions. -/
theorem ideal_row_division_iff (d m : Monomial V) (x y : V) :
    d = x ::ₘ y ::ₘ m ↔ x ∈ d ∧ y ∈ d.erase x ∧ (d.erase x).erase y = m := by
  constructor
  · rintro rfl
    simp only [Multiset.mem_cons_self, Multiset.erase_cons_head, and_self]
  · rintro ⟨hx, hy, hm⟩
    calc
      d = x ::ₘ d.erase x := (Multiset.cons_erase hx).symm
      _ = x ::ₘ y ::ₘ (d.erase x).erase y :=
        congrArg (Multiset.cons x) (Multiset.cons_erase hy).symm
      _ = _ := by rw [hm]

/-- A shift with an absent multiplier gives a zero entry. -/
theorem entry_shift_eq_zero_of_missing (S : Supports E V) (a : Parameter E V → R)
    (e : E) (d : Monomial V) (h : V) (hh : h ∉ d) :
    entry S a d (.shift e h) = 0 := by
  simp [entry, hh]

/-- A shifted row with a variable outside the edge after division is a zero entry. -/
theorem entry_shift_eq_zero_of_wrong_support (S : Supports E V) (a : Parameter E V → R)
    (e : E) (d : Monomial V) (h : V) {w : V}
    (hw : w ∈ d.erase h) (hs : w ∉ S.linear e) :
    entry S a d (.shift e h) = 0 := by
  by_cases hh : h ∈ d
  · simp [entry, hh, cubeEntry_eq_zero_of_missing _ _ _ hw hs]
  · exact entry_shift_eq_zero_of_missing S a e d h hh

/-- The exact mixed-cube formula used on the nonzero positions of the triple checker. -/
theorem cubeEntry_mixed (s : Finset V) (a : V → R) {x y z : V}
    (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) (hxz : x ≠ z) (hyz : y ≠ z) :
    cubeEntry s a (x ::ₘ y ::ₘ {z}) =
      (if x = y then 3 else 6) * a x * a y * a z := by
  have hsub : ({x, y, z} : Finset V) ⊆ s := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  rw [cubeEntry_restrict s {x, y, z} _ _ hsub (by simp)]
  by_cases hxy : x = y
  · subst y
    simp [cubeEntry, Finset.sum_insert, hxz, Ne.symm hxz, triple_eq]
    ring
  · simp [cubeEntry, Finset.sum_insert, hxy, hxz, hyz,
      Ne.symm hxy, Ne.symm hxz, Ne.symm hyz, triple_eq]
    ring

/-- Multiplication by the variable from the third block removes exactly one occurrence. -/
theorem entry_shift_mixed (S : Supports E V) (a : Parameter E V → R) (e : E)
    {x y z : V} (h : V) (hx : x ∈ S.linear e) (hy : y ∈ S.linear e)
    (hz : z ∈ S.linear e) (hxz : x ≠ z) (hyz : y ≠ z) :
    entry S a (h ::ₘ x ::ₘ y ::ₘ {z}) (.shift e h) =
      (if x = y then 3 else 6) * a (e, .inl x) * a (e, .inl y) * a (e, .inl z) := by
  simp only [entry, Multiset.mem_cons_self, ite_true, Multiset.erase_cons_head]
  exact cubeEntry_mixed _ _ hx hy hz hxz hyz

/-- The endpoint blocks of a bilinear component are disjoint. Thus, on matching
positions, its ideal multiplication entry is a single quadratic coordinate. -/
theorem entry_ideal_of_match (S : Supports E V) (a : Parameter E V → R)
    (e : E) (m : Monomial V) (q : V × V) (hq : q ∈ S.quadratic e)
    (endpoints : ∀ u ∈ S.quadratic e, ∀ v ∈ S.quadratic e, u.1 ≠ v.2) :
    entry S a (q.1 ::ₘ q.2 ::ₘ m) (.ideal e m) = a (e, .inr q) := by
  classical
  have distinct : ∀ v ∈ S.quadratic e,
      q.1 ::ₘ q.2 ::ₘ m = v.1 ::ₘ v.2 ::ₘ m → v = q := by
    intro v hv heq
    have hp : q.1 ::ₘ ({q.2} : Monomial V) = v.1 ::ₘ {v.2} := by
      apply add_right_cancel (b := m)
      simpa only [← Multiset.singleton_add, add_assoc] using heq
    rcases pair_eq.mp hp with ⟨h₁, h₂⟩ | ⟨h, _⟩
    · exact Prod.ext h₁.symm h₂.symm
    · exact (endpoints q hq v hv h).elim
  simp only [entry]
  calc
    _ = ∑ v ∈ S.quadratic e, if v = q then a (e, .inr q) else 0 := by
      apply Finset.sum_congr rfl
      intro v hv
      by_cases h : v = q
      · subst v
        simp
      · have hn : q.1 ::ₘ q.2 ::ₘ m ≠ v.1 ::ₘ v.2 ::ₘ m :=
          fun heq => h (distinct v hv heq)
        simp [h, hn]
    _ = _ := by simp [hq]

/-- Distinct endpoint blocks give the disjointness needed by the ideal checker. -/
theorem blockSupports_disjoint {B U : Type*} [DecidableEq B] [DecidableEq U]
    (ends : E → B × B) (slots : Finset U) (e : E) (apart : (ends e).1 ≠ (ends e).2)
    (u : (B × U) × (B × U)) (hu : u ∈ (blockSupports ends slots).quadratic e)
    (v : (B × U) × (B × U)) (hv : v ∈ (blockSupports ends slots).quadratic e) :
    u.1 ≠ v.2 := by
  simp only [blockSupports, Finset.mem_product, blockVariables, Finset.mem_map] at hu hv
  obtain ⟨_, _, he⟩ := hu.1
  obtain ⟨_, _, hf⟩ := hv.2
  intro h
  exact apart (((congrArg Prod.fst he).trans (congrArg Prod.fst h)).trans
    (congrArg Prod.fst hf).symm)

/-- A sparse ideal column contributes zero at a position that no shifted term reaches. -/
theorem entry_ideal_of_no_match (S : Supports E V) (a : Parameter E V → R)
    (e : E) (m d : Monomial V)
    (h : ∀ q ∈ S.quadratic e, d ≠ q.1 ::ₘ q.2 ::ₘ m) :
    entry S a d (.ideal e m) = 0 := by
  exact Finset.sum_eq_zero fun q hq => by simp [h q hq]


noncomputable def parameterMatrix (S : Supports E V) :
    Matrix (Monomial V) (Column E V) (MvPolynomial (Parameter E V) ℤ) :=
  fun d c => (columnPolynomial S MvPolynomial.X c).coeff (exponent d)

def numericMatrix (S : Supports E V) (p : ℕ) (point : Parameter E V → ℤ) :
    Matrix (Monomial V) (Column E V) (ZMod p) :=
  fun d c => entry S (fun k => (point k : ZMod p)) d c

theorem map_cubeEntry {A : Type*} [CommSemiring A] (f : R →+* A)
    (s : Finset V) (a : V → R) (d : Monomial V) :
    f (cubeEntry s a d) = cubeEntry s (fun x => f (a x)) d := by
  simp [cubeEntry, map_sum, apply_ite f]

theorem map_entry {A : Type*} [CommSemiring A] (f : R →+* A)
    (S : Supports E V) (a : Parameter E V → R) (d : Monomial V) (c : Column E V) :
    f (entry S a d c) = entry S (fun k => f (a k)) d c := by
  cases c <;> simp [entry, map_sum, apply_ite f, map_cubeEntry]

/-- Any ordered row and column selection commutes with specialization.
Injective selections are exactly the raw submatrices used as minors. -/
theorem specialize_selected {r c : Type*} (S : Supports E V)
    (rows : r → Monomial V) (cols : c → Column E V)
    (p : ℕ) (point : Parameter E V → ℤ) :
    ((parameterMatrix S).submatrix rows cols).map (QuarticMinor.specialize p point) =
      (numericMatrix S p point).submatrix rows cols := by
  funext i j
  change QuarticMinor.specialize p point
    ((columnPolynomial S MvPolynomial.X (cols j)).coeff (exponent (rows i))) = _
  rw [← entry_eq_coeff, map_entry]
  simp [QuarticMinor.specialize, numericMatrix, Matrix.submatrix]

section Global

variable [DecidableEq W]

/-- An injection of components and spatial variables gives an injection of
parameter coordinates, preserving the linear and quadratic slots. -/
def parameterEmbedding (i : E ↪ F) (j : V ↪ W) : Parameter E V ↪ Parameter F W :=
  i.prodMap (j.sumMap (j.prodMap j))

def Column.relabel (i : E ↪ F) (j : V ↪ W) : Column E V → Column F W
  | .ideal e m => .ideal (i e) (m.map j)
  | .cube e => .cube (i e)
  | .shift e h => .shift (i e) (j h)

omit [DecidableEq V] [DecidableEq W] in
theorem Column.relabel_injective (i : E ↪ F) (j : V ↪ W) :
    Function.Injective (Column.relabel i j) := by
  intro a b h
  cases a <;> cases b <;> simp_all [Column.relabel, i.injective.eq_iff,
    j.injective.eq_iff, (Multiset.map_injective j.injective).eq_iff]

/-- Local components have exactly their own endpoint variables in the global
assignment. No restrictions are imposed on the supports of other components. -/
structure Relabels (S : Supports E V) (T : Supports F W) (i : E ↪ F) (j : V ↪ W) : Prop where
  linear : ∀ e, T.linear (i e) = (S.linear e).map j
  quadratic : ∀ e, T.quadratic (i e) = (S.quadratic e).map (j.prodMap j)

private theorem blockVariables_map {B D U : Type*} (j : B ↪ D) (b : B) (slots : Finset U) :
    (blockVariables b slots).map (j.prodMap (Function.Embedding.refl U)) =
      blockVariables (j b) slots := by
  simp only [blockVariables, Finset.map_map]
  rfl

omit [DecidableEq V] [DecidableEq W] in
/-- Compatible edge labels give the needed support identity under any block
injection, with the slot order preserved within each block. -/
theorem blockSupports_relabels {B D U : Type*} [DecidableEq B] [DecidableEq D] [DecidableEq U]
    (ends : E → B × B) (ends' : F → D × D) (slots : Finset U) (i : E ↪ F) (j : B ↪ D)
    (h : ∀ e, ends' (i e) = (j (ends e).1, j (ends e).2)) :
    Relabels (blockSupports ends slots) (blockSupports ends' slots)
      i (j.prodMap (Function.Embedding.refl U)) where
  linear e := by simp [blockSupports, h, Finset.map_union, blockVariables_map]
  quadratic e := by simp [blockSupports, h, Finset.prodMap_map_product, blockVariables_map]


private theorem cubeEntry_relabel (j : V ↪ W) (s : Finset V) (a : W → R) (d : Monomial V) :
    cubeEntry (s.map j) a (d.map j) = cubeEntry s (fun x => a (j x)) d := by
  simp only [cubeEntry, Finset.sum_map]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => ?_
  have h : (x ::ₘ y ::ₘ ({z} : Monomial V)).map j = j x ::ₘ j y ::ₘ {j z} := by simp
  simp only [← h, (Multiset.map_injective j.injective).eq_iff]

theorem entry_relabel {S : Supports E V} {T : Supports F W}
    {i : E ↪ F} {j : V ↪ W} (h : Relabels S T i j)
    (point : Parameter F W → R) (d : Monomial V) (c : Column E V) :
    entry T point (d.map j) (c.relabel i j) =
      entry S (point ∘ parameterEmbedding i j) d c := by
  cases c with
  | ideal e m =>
    simp only [Column.relabel, entry, h.quadratic, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro q _
    change (if d.map j = j q.1 ::ₘ j q.2 ::ₘ m.map j
      then point (i e, .inr (j q.1, j q.2)) else 0) = _
    have hm : (q.1 ::ₘ q.2 ::ₘ m).map j = j q.1 ::ₘ j q.2 ::ₘ m.map j := by simp
    simp only [← hm, (Multiset.map_injective j.injective).eq_iff]
    rfl
  | cube e =>
    simp [Column.relabel, entry, h.linear, cubeEntry_relabel, parameterEmbedding]
  | shift e x =>
    simp [Column.relabel, entry, h.linear, Multiset.mem_map, j.injective.eq_iff,
      ← Multiset.map_erase j j.injective, cubeEntry_relabel, parameterEmbedding]

/-- Extend the local integer coordinates by zero in every unused slot. -/
noncomputable def extendPoint (i : E ↪ F) (j : V ↪ W) (point : Parameter E V → ℤ) :
    Parameter F W → ℤ :=
  Function.extend (parameterEmbedding i j) point (fun _ => 0)

theorem specialize_relabelled_selected {S : Supports E V} {T : Supports F W}
    {i : E ↪ F} {j : V ↪ W} (h : Relabels S T i j)
    {r c : Type*} (rows : r → Monomial V) (cols : c → Column E V)
    (p : ℕ) (point : Parameter E V → ℤ) :
    ((parameterMatrix T).submatrix (fun a => (rows a).map j)
      (fun b => (cols b).relabel i j)).map (QuarticMinor.specialize p (extendPoint i j point)) =
      (numericMatrix S p point).submatrix rows cols := by
  rw [specialize_selected]
  funext a b
  change entry T (fun k => ((extendPoint i j point k : ℤ) : ZMod p))
    ((rows a).map j) ((cols b).relabel i j) = _
  rw [entry_relabel h]
  have hpoint : (fun k => ((extendPoint i j point k : ℤ) : ZMod p)) ∘
      parameterEmbedding i j = fun k => (point k : ZMod p) := by
    funext k
    simp [extendPoint, (parameterEmbedding i j).injective.extend_apply]
  rw [hpoint]
  rfl

theorem det_ne_zero_of_relabelled_selected {S : Supports E V} {T : Supports F W}
    {i : E ↪ F} {j : V ↪ W} (h : Relabels S T i j)
    {r : Type*} [Fintype r] [DecidableEq r] (rows : r ↪ Monomial V)
    (cols : r ↪ Column E V) (p : ℕ) (point : Parameter E V → ℤ)
    (witness : ((numericMatrix S p point).submatrix rows cols).det ≠ 0) :
    ((parameterMatrix T).submatrix (fun a => (rows a).map j)
      (fun b => (cols b).relabel i j)).det ≠ 0 := by
  let rowEmbedding : r ↪ Monomial W :=
    ⟨_, (Multiset.map_injective j.injective).comp rows.injective⟩
  let colEmbedding : r ↪ Column F W :=
    ⟨_, (Column.relabel_injective i j).comp cols.injective⟩
  apply QuarticMinor.det_ne_zero_of_specialization (parameterMatrix T) rowEmbedding colEmbedding
    p (extendPoint i j point)
  change (((parameterMatrix T).submatrix (fun a => (rows a).map j)
    (fun b => (cols b).relabel i j)).map (QuarticMinor.specialize p (extendPoint i j point))).det ≠ 0
  rw [specialize_relabelled_selected h]
  exact witness

end Global

end QuarticCoefficients
