import Et0l.Geometry.Junction

/-!
# Walks along fixed words

A map `p : ℤ → G` with short steps is turned into connected sets of vertices: `sg φ p m` consists
of the vertices on a fixed word from `p m` to `p (m + 1)`. The word depends only on the group
element `(p m)⁻¹ * p (m + 1)`.
-/

namespace Et0l.JunctionB

open Et0l.Families Et0l.Edge

variable {G : Type} [Group G] {k : ℕ} {φ : Fin k → G}

/-- A fixed shortest word for a group element. -/
noncomputable def wd (hφ : IsSymmGen φ) (g : G) : List (Fin k) := (wlen_spec hφ g).choose

theorem wd_length (hφ : IsSymmGen φ) (g : G) : (wd hφ g).length = wlen φ g :=
  (wlen_spec hφ g).choose_spec.1

theorem eval_wd (hφ : IsSymmGen φ) (g : G) : eval φ (wd hφ g) = g :=
  (wlen_spec hφ g).choose_spec.2

/-- The vertices on the fixed word from `p m` to `p (m + 1)`. -/
def sg (hφ : IsSymmGen φ) (p : ℤ → G) (m : ℤ) : Set G :=
  {g | ∃ q ≤ (wd hφ ((p m)⁻¹ * p (m + 1))).length,
    g = p m * eval φ ((wd hφ ((p m)⁻¹ * p (m + 1))).take q)}

/-- The union of the pieces with index in `I`. -/
def Seg (hφ : IsSymmGen φ) (p : ℤ → G) (I : Set ℤ) : Set G := {g | ∃ m ∈ I, g ∈ sg hφ p m}

variable (hφ : IsSymmGen φ) {p p' : ℤ → G} {m m' : ℤ} {g h : G} {I I' : Set ℤ} {μ C : ℕ}

theorem Seg.mono (h : I ⊆ I') : Seg hφ p I ⊆ Seg hφ p I' := fun _ ⟨m, hm, hg⟩ => ⟨m, h hm, hg⟩

theorem sg_left (p : ℤ → G) (m : ℤ) : p m ∈ sg hφ p m := ⟨0, Nat.zero_le _, by simp [eval]⟩

theorem sg_right (p : ℤ → G) (m : ℤ) : p (m + 1) ∈ sg hφ p m :=
  ⟨_, le_rfl, by rw [List.take_length, eval_wd]; simp⟩

theorem sg_congr (h : p m = p' m') (h' : p (m + 1) = p' (m' + 1)) :
    sg hφ p m = sg hφ p' m' := by
  unfold sg; rw [h, h']

theorem mem_sg_mul (x : G) : g ∈ sg hφ (fun j => x * p j) m ↔ x⁻¹ * g ∈ sg hφ p m := by
  unfold sg
  have e : (x * p m)⁻¹ * (x * p (m + 1)) = (p m)⁻¹ * p (m + 1) := by group
  simp only [e, Set.mem_ofPred_eq]
  refine exists_congr fun q => and_congr_right fun _ => ?_
  rw [inv_mul_eq_iff_eq_mul, mul_assoc]

/-- The steps have length at most `μ`. -/
def Steps (φ : Fin k → G) (p : ℤ → G) (μ : ℕ) : Prop := ∀ m, dst φ (p m) (p (m + 1)) ≤ μ

include hφ in
theorem Steps.dst_le (hp : Steps φ p μ) (m : ℤ) (j : ℕ) : dst φ (p m) (p (m + j)) ≤ j * μ := by
  induction j with
  | zero => simp [dst_self]
  | succ j ih =>
    have h1 := dst_tri hφ (p m) (p (m + j)) (p (m + j + 1))
    have h2 := hp (m + j)
    have e : m + ((j + 1 : ℕ) : ℤ) = m + j + 1 := by push_cast; ring
    rw [e, Nat.succ_mul]
    omega

include hφ in
theorem Steps.dst_abs (hp : Steps φ p μ) (m m' : ℤ) :
    dst φ (p m) (p m') ≤ (m - m').natAbs * μ := by
  rcases le_total m m' with h | h
  · have := hp.dst_le hφ m (m - m').natAbs
    rwa [show m + ((m - m').natAbs : ℤ) = m' by omega] at this
  · have := hp.dst_le hφ m' (m - m').natAbs
    rwa [show m' + ((m - m').natAbs : ℤ) = m by omega, dst_comm hφ] at this

theorem sg_near (hp : Steps φ p μ) (hg : g ∈ sg hφ p m) : dst φ (p m) g ≤ μ := by
  obtain ⟨q, h1, rfl⟩ := hg
  have h2 := hp m
  have h3 := wd_length hφ ((p m)⁻¹ * p (m + 1))
  have h4 := wlen_le_of_eval (φ := φ) ((wd hφ ((p m)⁻¹ * p (m + 1))).take q)
  rw [List.length_take] at h4
  unfold dst at *
  rw [inv_mul_cancel_left]
  omega

theorem sg_link (hg : g ∈ sg hφ p m) : Link (cay φ) (sg hφ p m) (p m) g := by
  obtain ⟨q, h1, rfl⟩ := hg
  induction q with
  | zero => simpa [eval] using Link.refl (sg_left hφ p m)
  | succ q ih =>
    have h2 := ih (by omega)
    have hlt : q < (wd hφ ((p m)⁻¹ * p (m + 1))).length := by omega
    have e : p m * eval φ ((wd hφ ((p m)⁻¹ * p (m + 1))).take (q + 1)) =
        p m * eval φ ((wd hφ ((p m)⁻¹ * p (m + 1))).take q) *
          φ ((wd hφ ((p m)⁻¹ * p (m + 1)))[q]) := by
      rw [List.take_succ_eq_append_getElem hlt, eval_append, mul_assoc]
      simp [eval]
    by_cases h3 : p m * eval φ ((wd hφ ((p m)⁻¹ * p (m + 1))).take q) =
        p m * eval φ ((wd hφ ((p m)⁻¹ * p (m + 1))).take (q + 1))
    · rw [← h3]; exact h2
    · refine h2.trans (.cons ((cay_adj hφ).2 ⟨h3, ?_⟩) h2.right (.refl ⟨q + 1, h1, rfl⟩))
      rw [e]; exact dst_gen _ _

theorem sg_encard (hp : Steps φ p μ) (m : ℤ) : (sg hφ p m).encard ≤ (μ + 1 : ℕ) := by
  have h : sg hφ p m ⊆ (fun q => p m * eval φ ((wd hφ ((p m)⁻¹ * p (m + 1))).take q)) ''
      (Finset.range (μ + 1) : Set ℕ) := by
    rintro g ⟨q, h1, rfl⟩
    refine ⟨q, ?_, rfl⟩
    have h2 := hp m
    rw [wd_length] at h1
    unfold dst at h2
    simp only [Finset.coe_range, Set.mem_Iio]
    omega
  refine (Set.encard_le_encard h).trans ((Set.encard_image_le _ _).trans ?_)
  rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range]

/-- Walk along the pieces. -/
theorem link_steps {S : Set G} (j : ℕ) (hm : p m ∈ S) (h : ∀ i : ℕ, i < j → sg hφ p (m + i) ⊆ S) :
    Link (cay φ) S (p m) (p (m + j)) := by
  induction j with
  | zero => simpa using Link.refl hm
  | succ j ih =>
    have h1 := ih fun i hi => h i (by omega)
    have h2 := (sg_link hφ (sg_right hφ p (m + j))).mono (h j (by omega))
    rw [show m + ((j + 1 : ℕ) : ℤ) = m + j + 1 by push_cast; ring]
    exact h1.trans h2

theorem link_le {S : Set G} (hmm : m ≤ m') (hm : p m ∈ S)
    (h : ∀ i, m ≤ i → i < m' → sg hφ p i ⊆ S) : Link (cay φ) S (p m) (p m') := by
  have := link_steps hφ (m := m) (S := S) (p := p) (m' - m).toNat hm
    fun i hi => h _ (by omega) (by omega)
  rwa [show m + ((m' - m).toNat : ℤ) = m' by omega] at this

/-- Unions over intervals are connected. -/
theorem seg_conn (hI : I.OrdConnected) (hg : g ∈ Seg hφ p I) (hh : h ∈ Seg hφ p I) :
    Link (cay φ) (Seg hφ p I) g h := by
  have sub : ∀ i ∈ I, sg hφ p i ⊆ Seg hφ p I := fun i hi x hx => ⟨i, hi, hx⟩
  have key : ∀ g h m m', m ∈ I → m' ∈ I → m ≤ m' → g ∈ sg hφ p m → h ∈ sg hφ p m' →
      Link (cay φ) (Seg hφ p I) g h := by
    intro g h m m' hm hm' hle hg hh
    refine ((sg_link hφ hg).mono (sub m hm)).symm.trans (.trans ?_
      ((sg_link hφ hh).mono (sub m' hm')))
    exact link_le hφ hle (sub m hm (sg_left hφ p m)) fun i h1 h2 =>
      sub i (hI.out hm hm' ⟨h1, h2.le⟩)
  obtain ⟨m, hm, hg⟩ := hg
  obtain ⟨m', hm', hh⟩ := hh
  rcases le_total m m' with hle | hle
  · exact key g h m m' hm hm' hle hg hh
  · exact (key h g m' m hm' hm hle hh hg).symm

/-- `p` is a quasi-geodesic on `I`. -/
def Qg (φ : Fin k → G) (p : ℤ → G) (I : Set ℤ) (C : ℕ) : Prop :=
  ∀ m ∈ I, ∀ m' ∈ I, (m - m').natAbs ≤ C * (dst φ (p m) (p m') + 1)

theorem Qg.gap (hq : Qg φ p I C) (hp : Steps φ p μ) (hm : m ∈ I) (hm' : m' ∈ I)
    (hg : g ∈ sg hφ p m) (hh : h ∈ sg hφ p m') {r : ℕ} (hr : dst φ g h ≤ r) :
    (m - m').natAbs ≤ C * (r + 2 * μ + 1) := by
  refine (hq m hm m' hm').trans (Nat.mul_le_mul_left _ ?_)
  have h1 := sg_near hφ hp hg
  have h2 := sg_near hφ hp hh
  have h3 := dst_tri hφ (p m) g (p m')
  have h4 := dst_tri hφ g h (p m')
  have h5 := dst_comm hφ h (p m')
  omega

/-- The same with a vertex instead of the second piece. -/
theorem Qg.gap' (hq : Qg φ p I C) (hp : Steps φ p μ) (hm : m ∈ I) (hm' : m' ∈ I)
    (hg : g ∈ sg hφ p m) {r : ℕ} (hr : dst φ (p m') g ≤ r) :
    (m - m').natAbs ≤ C * (r + 2 * μ + 1) :=
  hq.gap hφ hp hm hm' hg (sg_left hφ p m') (by rwa [dst_comm hφ])

/-- Polynomial growth along a quasi-geodesic. -/
theorem Qg.poly (hq : Qg φ p Set.univ C) (hp : Steps φ p μ) (x : G) (t : ℕ) :
    {g | g ∈ Seg hφ p Set.univ ∧ dst φ x g ≤ t}.encard ≤
      ((μ + 1) * (2 * (C * (2 * μ + 3)) + 1) * (t + 1) : ℕ) := by
  classical
  by_cases hne : ∃ m₀, ∃ g₀ ∈ sg hφ p m₀, dst φ x g₀ ≤ t
  · obtain ⟨m₀, g₀, hg₀, hx⟩ := hne
    set M := C * (2 * t + 2 * μ + 1) with hM
    have h1 : {g | g ∈ Seg hφ p Set.univ ∧ dst φ x g ≤ t} ⊆
        ⋃ m ∈ Finset.Icc (m₀ - M) (m₀ + M), sg hφ p m := by
      rintro g ⟨⟨m, -, hg⟩, hgx⟩
      have h2 : dst φ g g₀ ≤ 2 * t := by
        have := dst_tri hφ g x g₀
        have := dst_comm hφ g x
        omega
      have h3 := hq.gap hφ hp trivial trivial hg hg₀ h2
      refine Set.mem_iUnion₂.2 ⟨m, Finset.mem_Icc.2 ⟨by omega, by omega⟩, hg⟩
    have h2 : ∀ F : Finset ℤ, (⋃ m ∈ F, sg hφ p m).encard ≤ (F.card * (μ + 1) : ℕ) := by
      intro F
      induction F using Finset.induction_on with
      | empty => simp
      | insert a F ha ih =>
        rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha]
        refine (Set.encard_union_le _ _).trans ((add_le_add (sg_encard hφ hp a) ih).trans ?_)
        rw [← Nat.cast_add]
        exact_mod_cast (by rw [Nat.succ_mul, Nat.add_comm] :
          μ + 1 + F.card * (μ + 1) = (F.card + 1) * (μ + 1)).le
    refine (Set.encard_le_encard h1).trans ((h2 _).trans ?_)
    have h3 : (Finset.Icc (m₀ - M) (m₀ + M)).card = 2 * M + 1 := by
      rw [Int.card_Icc]; omega
    rw [h3]
    have h4 : M ≤ C * (2 * μ + 3) * (t + 1) := by
      rw [hM, mul_assoc]; exact Nat.mul_le_mul_left _ (by nlinarith [Nat.zero_le (μ * t)])
    exact_mod_cast (by nlinarith [Nat.zero_le (μ * t), Nat.zero_le μ, h4] :
      (2 * M + 1) * (μ + 1) ≤ (μ + 1) * (2 * (C * (2 * μ + 3)) + 1) * (t + 1))
  · have : {g | g ∈ Seg hφ p Set.univ ∧ dst φ x g ≤ t} = ∅ := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨m, -, hg⟩, h⟩
      exact hne ⟨m, g, hg, h⟩
    rw [this]; simp

end Et0l.JunctionB
