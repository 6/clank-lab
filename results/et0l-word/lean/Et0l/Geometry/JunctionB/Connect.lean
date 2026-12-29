import Et0l.Geometry.JunctionB.Ends

/-!
# The connections at a vertex of degree at least two

Proposition J.1 of the paper. The tracks stay as they are. The connections consist of pieces of the
geodesic `P`, which agrees with the line `Λ` in a window, and of the return walk `W`.
-/

namespace Et0l.JunctionB

open Et0l.Families Et0l.Edge Et0l.Junction

variable {G : Type} [Group G] {k : ℕ} {φ : Fin k → G}

/-! ## The indices of the connections -/

section Index
variable {D A B : ℕ} {lo hi : ℤ} {κ : Fin (D + 2) → ℤ} {q q' : Fin (D + 2)} {m m' : ℤ}

/-- The indices of the pieces of the geodesic that belong to the connection `q`. -/
def Iq (A : ℕ) (lo hi : ℤ) (κ : Fin (D + 2) → ℤ) (q : Fin (D + 2)) : Set ℤ :=
  {m | (q = Fin.last _ ∧ lo ≤ m ∧ m < hi ∧ (m < κ 0 - A ∨ κ (Fin.last _) + A ≤ m)) ∨
    (q ≠ Fin.last _ ∧ κ q + A ≤ m ∧ m < κ (finRotate _ q) - A)}

/-- The positions are far apart. -/
def Gaps (Γ : ℕ) (κ : Fin (D + 2) → ℤ) : Prop := ∀ p q, p < q → κ p + Γ ≤ κ q

theorem Gaps.le {Γ : ℕ} (h : Gaps Γ κ) {p q : Fin (D + 2)} (hpq : p ≤ q) : κ p ≤ κ q := by
  rcases hpq.eq_or_lt with rfl | h'
  · exact le_rfl
  · have := h p q h'; omega

theorem rot_val (hq : q ≠ Fin.last _) : (finRotate _ q).val = q.val + 1 :=
  coe_finRotate_of_ne_last hq

theorem index_lt {Γ : ℕ} (h : Gaps Γ κ) (hqq : q < q') (hm : m ∈ Iq A lo hi κ q)
    (hm' : m' ∈ Iq A lo hi κ q') : A ≤ (m - m').natAbs := by
  have hq : q ≠ Fin.last _ := (lt_of_lt_of_le hqq (Fin.le_last _)).ne
  have h1 : κ (finRotate _ q) ≤ κ q' := h.le (by
    rw [Fin.le_def, rot_val hq]; exact hqq)
  have h2 : κ 0 ≤ κ q := h.le (Fin.zero_le _)
  rcases hm with ⟨h3, -⟩ | ⟨-, h3, h4⟩
  · exact (hq h3).elim
  rcases hm' with ⟨rfl, -, -, h5 | h5⟩ | ⟨-, h5, h6⟩ <;> omega

theorem index_ne {Γ : ℕ} (h : Gaps Γ κ) (hqq : q ≠ q') (hm : m ∈ Iq A lo hi κ q)
    (hm' : m' ∈ Iq A lo hi κ q') : A ≤ (m - m').natAbs := by
  rcases lt_or_gt_of_ne hqq with h1 | h1
  · exact index_lt h h1 hm hm'
  · have := index_lt h h1 hm' hm; omega

theorem index_fst {Γ : ℕ} (h : Gaps Γ κ) (hB : B < Γ) (hqq : q ≠ q')
    (hm : m ∈ Iq A lo hi κ q') : m < κ q - A ∨ κ q + B < m := by
  rcases hm with ⟨rfl, -, -, h1 | h1⟩ | ⟨h0, h1, h2⟩
  · have := h.le (Fin.zero_le q); omega
  · have := h q _ (lt_of_le_of_ne (Fin.le_last q) hqq); omega
  · rcases lt_or_gt_of_ne hqq with h3 | h3
    · have := h _ _ h3; omega
    · have : κ (finRotate _ q') ≤ κ q := h.le (by rw [Fin.le_def, rot_val h0]; exact h3)
      omega

theorem index_snd {Γ : ℕ} (h : Gaps Γ κ) (hB : B < Γ) (hqq : q ≠ q')
    (hm : m ∈ Iq A lo hi κ q') :
    κ (finRotate _ q) + A ≤ m ∨ m < κ (finRotate _ q) - B := by
  rcases hm with ⟨rfl, -, -, h1 | h1⟩ | ⟨h0, h1, h2⟩
  · have := h 0 (finRotate _ q) (by rw [Fin.lt_def, rot_val hqq]; simp)
    omega
  · have : κ (finRotate _ q) ≤ κ (Fin.last _) := h.le (Fin.le_last _); omega
  · rcases le_or_gt (finRotate _ q) q' with h3 | h3
    · have := h.le h3; omega
    · have h4 : finRotate _ q' ≠ finRotate _ q := fun e => hqq ((finRotate _).injective e).symm
      have := h (finRotate _ q') (finRotate _ q) (lt_of_le_of_ne (by
        rw [Fin.le_def, rot_val h0]; exact h3) h4)
      omega

end Index

/-! ## The line seen from a position -/

/-- The line in coordinates in which the position `κ` is `1`. -/
def ln (Λ : ℤ → G) (κ : ℤ) (j : ℤ) : G := (Λ κ)⁻¹ * Λ (κ + j)

theorem mem_ln (hφ : IsSymmGen φ) {Λ : ℤ → G} {κ j : ℤ} {h : G} :
    (Λ κ)⁻¹ * h ∈ sg hφ (ln Λ κ) j ↔ h ∈ sg hφ Λ (κ + j) := by
  rw [show ln Λ κ = fun j => (Λ κ)⁻¹ * Λ (κ + j) from rfl, mem_sg_mul hφ (p := fun j => Λ (κ + j)),
    sg_congr hφ (p := fun j => Λ (κ + j)) (p' := Λ) (m := j) (m' := κ + j) rfl
      (by simp only [add_assoc])]
  simp

/-! ## The connections -/

/-- Everything that is fixed at the stage of the vertex. -/
structure Frame (φ : Fin k → G) (J : Subgroup G) (D A B n T Rm μ C : ℕ) (len : ℕ) (lo hi : ℤ)
    (Λ P W : ℤ → G) (κ : Fin (D + 2) → ℤ) : Prop where
  sΛ : Steps φ Λ μ
  sP : Steps φ P μ
  sW : Steps φ W μ
  qΛ : Qg φ Λ Set.univ C
  qP : Qg φ P (Set.Icc lo hi) C
  jΛ : ∀ m, Λ m ∈ J
  jP : ∀ m, P m ∈ J
  jW : ∀ m, W m ∈ J
  win : ∀ m, -(n : ℤ) ≤ m → m ≤ n → P m = Λ m
  lo_le : lo ≤ -n
  le_hi : (n : ℤ) ≤ hi
  W0 : W 0 = P lo
  W1 : W len = P hi
  gaps : Gaps (2 * A + B + 2) κ
  κlo : ∀ p, -(n : ℤ) + A + B + 2 ≤ κ p
  κhi : ∀ p, κ p + A + B + 2 ≤ n
  hA : C * (T + 2 * μ + 1) < A
  hB : C * (Rm + 2 * μ + 1) ≤ B

/-- The connection `q`. -/
def Psi (hφ : IsSymmGen φ) {D : ℕ} (A len : ℕ) (lo hi : ℤ) (P W : ℤ → G) (κ : Fin (D + 2) → ℤ)
    (q : Fin (D + 2)) : Set G :=
  {g | g ∈ Seg hφ P (Iq A lo hi κ q) ∨ (q = Fin.last _ ∧ g ∈ Seg hφ W (Set.Ico 0 (len : ℤ)))}

variable (hφ : IsSymmGen φ) {J : Subgroup G} {D A B n T Rm μ C len : ℕ} {lo hi : ℤ}
  {Λ P W : ℤ → G} {κ : Fin (D + 2) → ℤ}

theorem Frame.sg_eq (F : Frame φ J D A B n T Rm μ C len lo hi Λ P W κ) {m : ℤ}
    (h1 : -(n : ℤ) ≤ m) (h2 : m < n) : sg hφ P m = sg hφ Λ m :=
  sg_congr hφ (F.win m h1 h2.le) (F.win (m + 1) (by omega) (by omega))

theorem Iq_sub (F : Frame φ J D A B n T Rm μ C len lo hi Λ P W κ) {q : Fin (D + 2)} {m : ℤ}
    (hm : m ∈ Iq A lo hi κ q) : lo ≤ m ∧ m < hi := by
  rcases hm with ⟨-, h1, h2, -⟩ | ⟨-, h1, h2⟩
  · exact ⟨h1, h2⟩
  · have := F.κlo q; have := F.κhi (finRotate _ q); have := F.lo_le; have := F.le_hi
    omega

theorem Frame.conn (F : Frame φ J D A B n T Rm μ C len lo hi Λ P W κ) (q : Fin (D + 2)) :
    ∀ g ∈ Psi hφ A len lo hi P W κ q, ∀ h ∈ Psi hφ A len lo hi P W κ q,
      Link (cay φ) (Psi hφ A len lo hi P W κ q) g h := by
  by_cases hq : q = Fin.last _
  · subst hq
    have a1 := F.κlo 0
    have a2 := F.κhi (Fin.last _)
    have a3 := F.lo_le
    have a4 := F.le_hi
    have i1 : ∀ i, lo ≤ i → i < κ 0 - A → i ∈ Iq A lo hi κ (Fin.last _) := fun i h1 h2 =>
      .inl ⟨rfl, h1, by have := F.κhi 0; omega, .inl h2⟩
    have i2 : ∀ i, κ (Fin.last _) + A ≤ i → i < hi → i ∈ Iq A lo hi κ (Fin.last _) :=
      fun i h1 h2 => .inl ⟨rfl, by have := F.κlo (Fin.last _); omega, h2, .inr h1⟩
    have sP : ∀ i ∈ Iq A lo hi κ (Fin.last _), sg hφ P i ⊆ Psi hφ A len lo hi P W κ (Fin.last _) :=
      fun i hi g hg => .inl ⟨i, hi, hg⟩
    have sW : ∀ i : ℤ, 0 ≤ i → i < len → sg hφ W i ⊆ Psi hφ A len lo hi P W κ (Fin.last _) :=
      fun i h1 h2 g hg => .inr ⟨rfl, i, ⟨h1, h2⟩, hg⟩
    have b0 : P lo ∈ Psi hφ A len lo hi P W κ (Fin.last _) :=
      sP lo (i1 lo le_rfl (by omega)) (sg_left hφ P lo)
    have ret : Link (cay φ) (Psi hφ A len lo hi P W κ (Fin.last _)) (P lo) (P hi) := by
      have := link_le hφ (p := W) (m := 0) (m' := len) (by omega) (F.W0 ▸ b0) sW
      rwa [F.W0, F.W1] at this
    have key : ∀ g ∈ Psi hφ A len lo hi P W κ (Fin.last _),
        Link (cay φ) (Psi hφ A len lo hi P W κ (Fin.last _)) (P lo) g := by
      rintro g (⟨m, hm, hg⟩ | ⟨-, m, ⟨h1, h2⟩, hg⟩)
      · have hm' := hm
        rcases hm with ⟨-, h1, h2, h3 | h3⟩ | ⟨h0, -⟩
        · exact (link_le hφ h1 b0 fun i h4 h5 => sP i (i1 i h4 (by omega))).trans
            ((sg_link hφ hg).mono (sP m hm'))
        · refine ret.trans (.trans (Link.symm ?_) ((sg_link hφ hg).mono (sP m hm')))
          exact link_le hφ h2.le (sP m hm' (sg_left hφ P m)) fun i h4 h5 =>
            sP i (i2 i (by omega) h5)
        · exact (h0 rfl).elim
      · have h3 := link_le hφ (p := W) (m := 0) (m' := m) h1 (F.W0 ▸ b0) fun i h4 h5 =>
          sW i h4 (by omega)
        rw [F.W0] at h3
        exact h3.trans ((sg_link hφ hg).mono (sW m h1 h2))
    exact fun g hg h hh => (key g hg).symm.trans (key h hh)
  · have e : Psi hφ A len lo hi P W κ q =
        Seg hφ P (Set.Ico (κ q + A) (κ (finRotate _ q) - A)) := by
      ext g
      simp [Psi, Seg, Iq, hq]
    rw [e]
    exact fun g hg h hh => seg_conn hφ Set.ordConnected_Ico hg hh

/-- The points of the terminals near a port lie in the connections. -/
theorem Frame.term (F : Frame φ J D A B n T Rm μ C len lo hi Λ P W κ) {p : Fin (D + 2)} {b : Bool}
    {a : G} (ha : a ∈ Seg hφ (ln Λ (κ p)) (Ti A b)) (hR : dst φ 1 a ≤ Rm) :
    ∃ m : ℤ, Λ (κ p) * a ∈ sg hφ P m ∧ m - κ p ∈ Ti A b ∧ (m - κ p).natAbs ≤ B := by
  obtain ⟨j, hj, haj⟩ := ha
  have h1 : Λ (κ p) * a ∈ sg hφ Λ (κ p + j) := (mem_ln hφ).1 (by simpa using haj)
  have h2 : dst φ (Λ (κ p)) (Λ (κ p) * a) ≤ Rm := by
    have := dst_mul (φ := φ) (Λ (κ p)) 1 a
    rw [mul_one] at this; omega
  have h3 := (F.qΛ.gap' hφ F.sΛ trivial trivial h1 h2).trans F.hB
  have := F.κlo p
  have := F.κhi p
  refine ⟨κ p + j, ?_, by simpa using hj, h3⟩
  rw [F.sg_eq hφ (by omega) (by omega)]
  exact h1

theorem Frame.fst (F : Frame φ J D A B n T Rm μ C len lo hi Λ P W κ) {q : Fin (D + 2)} {a : G}
    (ha : a ∈ Seg hφ (ln Λ (κ q)) (Ti A true)) (hR : dst φ 1 a ≤ Rm) :
    Λ (κ q) * a ∈ Psi hφ A len lo hi P W κ q := by
  obtain ⟨m, h1, h2, h3⟩ := F.term hφ ha hR
  simp only [Ti, Set.mem_Ici] at h2
  refine .inl ⟨m, ?_, h1⟩
  have := F.κlo q; have := F.κhi q; have := F.lo_le; have := F.le_hi
  by_cases hq : q = Fin.last _
  · subst hq
    exact .inl ⟨rfl, by omega, by omega, .inr (by omega)⟩
  · have := F.gaps q (finRotate _ q) (by rw [Fin.lt_def, rot_val hq]; omega)
    exact .inr ⟨hq, by omega, by push_cast at this; omega⟩

theorem Frame.snd (F : Frame φ J D A B n T Rm μ C len lo hi Λ P W κ) {q : Fin (D + 2)} {a : G}
    (ha : a ∈ Seg hφ (ln Λ (κ (finRotate _ q))) (Ti A false)) (hR : dst φ 1 a ≤ Rm) :
    Λ (κ (finRotate _ q)) * a ∈ Psi hφ A len lo hi P W κ q := by
  obtain ⟨m, h1, h2, h3⟩ := F.term hφ ha hR
  simp only [Ti, Set.mem_Iio] at h2
  refine .inl ⟨m, ?_, h1⟩
  have := F.lo_le; have := F.le_hi
  by_cases hq : q = Fin.last _
  · subst hq
    have e : finRotate (D + 2) (Fin.last _) = 0 := finRotate_last
    rw [e] at h2 h3
    have := F.κlo 0; have := F.κhi 0
    exact .inl ⟨rfl, by omega, by omega, .inl (by omega)⟩
  · have := F.gaps q (finRotate _ q) (by rw [Fin.lt_def, rot_val hq]; omega)
    exact .inr ⟨hq, by push_cast at this; omega, by omega⟩

/-- Two connections are far from each other. The return walk is far from the window. -/
theorem Frame.apart (F : Frame φ J D A B n T Rm μ C len lo hi Λ P W κ) {ρ : ℕ}
    (hρ : T + 2 * μ < ρ) (hW : ∀ i : ℤ, 0 ≤ i → i ≤ len → ∀ m : ℤ, -(n : ℤ) ≤ m → m ≤ n →
      ρ ≤ dst φ (W i) (Λ m)) {q q' : Fin (D + 2)} (hqq : q ≠ q') {g h : G}
    (hg : g ∈ Psi hφ A len lo hi P W κ q) (hh : h ∈ Psi hφ A len lo hi P W κ q') :
    T < dst φ g h := by
  have ret : ∀ q' : Fin (D + 2), q' ≠ Fin.last _ → ∀ i ∈ Set.Ico 0 (len : ℤ), ∀ g ∈ sg hφ W i,
      ∀ m ∈ Iq A lo hi κ q', ∀ h ∈ sg hφ P m, T < dst φ g h := by
    rintro q' hq' i ⟨h1, h2⟩ g hg m hm h hh
    rcases hm with ⟨h0, -⟩ | ⟨-, h3, h4⟩
    · exact (hq' h0).elim
    have := F.κlo q'; have := F.κhi (finRotate _ q')
    have h5 := hW i h1 h2.le m (by omega) (by omega)
    rw [← F.win m (by omega) (by omega)] at h5
    have := sg_near hφ F.sW hg
    have := sg_near hφ F.sP hh
    have := dst_tri hφ (W i) g (P m)
    have := dst_tri hφ g h (P m)
    have := dst_comm hφ h (P m)
    omega
  rcases hg with ⟨m, hm, hg⟩ | ⟨rfl, i, hi', hg⟩
  · rcases hh with ⟨m', hm', hh⟩ | ⟨rfl, i, hi', hh⟩
    · by_contra hcon
      have h1 := index_ne F.gaps hqq hm hm'
      have h2 := Iq_sub F hm
      have h3 := Iq_sub F hm'
      have h4 := F.qP.gap hφ F.sP ⟨h2.1, h2.2.le⟩ ⟨h3.1, h3.2.le⟩ hg hh (not_lt.1 hcon)
      have := F.hA
      omega
    · rw [dst_comm hφ]; exact ret q hqq i hi' h hh m hm g hg
  · rcases hh with ⟨m', hm', hh⟩ | ⟨rfl, -⟩
    · exact ret q' (Ne.symm hqq) i hi' g hg m' hm' h hh
    · exact (hqq rfl).elim

/-- Proposition J.1. -/
theorem Frame.connect (F : Frame φ J D A B n T Rm μ C len lo hi Λ P W κ) {ρ l C₂ n' t Q : ℕ}
    {R : Fin (D + 2) → ℕ} {u : Fin (D + 2) → ℕ → G} {σ : Fin (D + 2) → Bool}
    {S : Fin (D + 2) → Bool → Set G} {e : Fin (D + 2) → Bool → G}
    (hρ : C₂ * (Rm + T + μ + 1) * l + Rm + T + 2 * μ < ρ)
    (hB : C * (C₂ * (Rm + T + μ + 1) * l + Rm + T + 2 * μ + 1) ≤ B)
    (hW : ∀ i : ℤ, 0 ≤ i → i ≤ len → ∀ m : ℤ, -(n : ℤ) ≤ m → m ≤ n → ρ ≤ dst φ (W i) (Λ m))
    (hR : ∀ p, R p ≤ Rm) (hQ : ∀ q, ∀ g ∈ Psi hφ A len lo hi P W κ q, dst φ 1 g ≤ Q)
    (ul : ∀ p, ∀ i ≤ n', dst φ 1 (u p i) ≤ i * l)
    (esc : ∀ p, ∀ i ≤ n', ∀ y ∈ J, ∀ y' ∈ J, i ≤ C₂ * (dst φ y' (y * u p i) + 1))
    (hsep : ∀ p p', p ≠ p' → ∀ i ≤ n', ∀ i' ≤ n',
      2 * Rm + T < dst φ (Λ (κ p) * u p i) (Λ (κ p') * u p' i'))
    (hS : Arrive φ (D + 2) n' t T R (fun p b => Seg hφ (ln Λ (κ p)) (Ti A b)) (fun p => Λ (κ p))
      u σ S e) :
    Connect φ (D + 2) t T Q S e (fun p => !σ p) S (Psi hφ A len lo hi P W κ) := by
  -- a point of a track near a connection
  have near : ∀ p τ q', ∀ g ∈ S p τ, dst φ 1 g ≤ t → ∀ h ∈ Psi hφ A len lo hi P W κ q',
      dst φ g h ≤ T → ∃ m ∈ Iq A lo hi κ q', h ∈ sg hφ P m ∧ (m - κ p).natAbs ≤ B := by
    intro p τ q' g hg ht h hh hgh
    obtain ⟨i, hi', h1⟩ := hS.tube p τ g hg ht
    have h2 := h1.trans (hR p)
    have key : ∀ y' ∈ J, dst φ y' h ≤ μ →
        dst φ (Λ (κ p)) h ≤ C₂ * (Rm + T + μ + 1) * l + Rm + T := by
      intro y' hy' h3
      have h4 : i ≤ C₂ * (Rm + T + μ + 1) := by
        refine (esc p i hi' _ (F.jΛ (κ p)) y' hy').trans (Nat.mul_le_mul_left _ ?_)
        have := dst_tri hφ y' h (Λ (κ p) * u p i)
        have := dst_tri hφ h g (Λ (κ p) * u p i)
        have := dst_comm hφ h g
        have := dst_comm hφ g (Λ (κ p) * u p i)
        omega
      have h5 := (ul p i hi').trans (Nat.mul_le_mul_right l h4)
      have h6 := dst_mul (φ := φ) (Λ (κ p)) 1 (u p i)
      rw [mul_one] at h6
      have := dst_tri hφ (Λ (κ p)) (Λ (κ p) * u p i) h
      have := dst_tri hφ (Λ (κ p) * u p i) g h
      omega
    have a1 := F.κlo p
    have a2 := F.κhi p
    rcases hh with ⟨m, hm, hh⟩ | ⟨-, m, ⟨h3, h4⟩, hh⟩
    · refine ⟨m, hm, hh, ?_⟩
      have h3 := key _ (F.jP m) (sg_near hφ F.sP hh)
      rw [← F.win (κ p) (by omega) (by omega)] at h3
      have h4 := Iq_sub F hm
      have := F.lo_le; have := F.le_hi
      exact (F.qP.gap' hφ F.sP ⟨h4.1, h4.2.le⟩ ⟨by omega, by omega⟩ hh h3).trans hB
    · have h5 := sg_near hφ F.sW hh
      have h6 := key _ (F.jW m) h5
      have h7 := hW m h3 h4.le (κ p) (by omega) (by omega)
      have := dst_tri hφ (W m) h (Λ (κ p))
      have := dst_comm hφ h (Λ (κ p))
      omega
  -- a terminal is far from the other track
  have term : ∀ p τ, ∀ g ∈ S p τ, dst φ 1 g ≤ t → ∀ m h, h ∈ sg hφ P m → (m - κ p).natAbs ≤ B →
      m - κ p ∈ Ti A (xor (σ p) !τ) → T < dst φ g h := by
    intro p τ g hg ht m h hh h1 h2
    have := F.κlo p
    have := F.κhi p
    rw [F.sg_eq hφ (by omega) (by omega)] at hh
    have h3 := hS.apart_term p τ g hg ht ((Λ (κ p))⁻¹ * h) ⟨m - κ p, h2, (mem_ln hφ).2 (by
      rwa [add_sub_cancel])⟩
    rw [mul_inv_cancel_left] at h3
    omega
  have tp : ∀ q q', q ≠ q' → ∀ g, g ∈ S q (!σ q) ∨
      g ∈ S (finRotate _ q) (!!σ (finRotate _ q)) → dst φ 1 g ≤ t →
      ∀ h ∈ Psi hφ A len lo hi P W κ q', T < dst φ g h := by
    intro q q' hqq g hg ht h hh
    by_contra hcon
    rcases hg with hg | hg
    · obtain ⟨m, h1, h2, h3⟩ := near _ _ q' g hg ht h hh (not_lt.1 hcon)
      refine hcon (term _ _ g hg ht m h h2 h3 ?_)
      have := index_fst (B := B) F.gaps (by omega) hqq h1
      have e : xor (σ q) (!!σ q) = false := by cases σ q <;> rfl
      rw [e]; simp only [Ti, Set.mem_Iio]; omega
    · obtain ⟨m, h1, h2, h3⟩ := near _ _ q' g hg ht h hh (not_lt.1 hcon)
      refine hcon (term _ _ g hg ht m h h2 h3 ?_)
      have := index_snd (B := B) F.gaps (by omega) hqq h1
      have e : xor (σ (finRotate _ q)) (!!!σ (finRotate _ q)) = true := by
        cases σ (finRotate _ q) <;> rfl
      rw [e]; simp only [Ti, Set.mem_Ici]; omega
  -- two tracks
  have tt : ∀ p τ p' τ', (p = p' → τ ≠ τ') → ∀ g ∈ S p τ, ∀ h ∈ S p' τ', dst φ 1 g ≤ t →
      dst φ 1 h ≤ t → T < dst φ g h := by
    intro p τ p' τ' hne g hg h hh ht ht'
    by_cases hp : p = p'
    · subst hp
      have h1 := hne rfl
      cases τ <;> cases τ'
      · exact (h1 rfl).elim
      · have := hS.apart p g hg h hh ht; omega
      · have := hS.apart p h hh g hg ht'; rw [dst_comm hφ]; omega
      · exact (h1 rfl).elim
    · obtain ⟨i, hi, h1⟩ := hS.tube p τ g hg ht
      obtain ⟨i', hi', h2⟩ := hS.tube p' τ' h hh ht'
      have := hsep p p' hp i hi i' hi'
      have := hR p
      have := hR p'
      have := dst_tri hφ (Λ (κ p) * u p i) g (Λ (κ p') * u p' i')
      have := dst_tri hφ g h (Λ (κ p') * u p' i')
      have := dst_comm hφ h (Λ (κ p') * u p' i')
      omega
  refine ⟨fun _ _ => subset_rfl, hQ, F.conn hφ, ?_, ?_, ?_⟩
  · intro q
    obtain ⟨a, h1, h2, h3⟩ := hS.link q (!σ q)
    have e1 : xor (σ q) (!σ q) = true := by cases σ q <;> rfl
    rw [e1] at h1
    exact ⟨_, F.fst hφ h1 (h2.trans (hR q)), h3⟩
  · intro q
    obtain ⟨a, h1, h2, h3⟩ := hS.link (finRotate _ q) (!!σ (finRotate _ q))
    have e1 : xor (σ (finRotate _ q)) (!!σ (finRotate _ q)) = false := by
      cases σ (finRotate _ q) <;> rfl
    rw [e1] at h1
    exact ⟨_, F.snd hφ h1 (h2.trans (hR _)), h3⟩
  · intro q q' hqq g hg h hh ht ht'
    have hrot : finRotate _ q ≠ finRotate _ q' := fun e => hqq ((finRotate _).injective e)
    rcases hg with (hg | hg) | hg
    · rcases hh with (hh | hh) | hh
      · exact F.apart hφ (by omega) hW hqq hg hh
      · rw [dst_comm hφ]; exact tp q' q hqq.symm h (.inl hh) ht' g hg
      · rw [dst_comm hφ]; exact tp q' q hqq.symm h (.inr hh) ht' g hg
    · rcases hh with (hh | hh) | hh
      · exact tp q q' hqq g (.inl hg) ht h hh
      · exact tt _ _ _ _ (fun e => (hqq e).elim) g hg h hh ht ht'
      · refine tt _ _ _ _ (fun e => ?_) g hg h hh ht ht'
        rw [e]; cases σ (finRotate _ q') <;> simp
    · rcases hh with (hh | hh) | hh
      · exact tp q q' hqq g (.inr hg) ht h hh
      · refine tt _ _ _ _ (fun e => ?_) g hg h hh ht ht'
        rw [← e]; cases σ (finRotate _ q) <;> simp
      · exact tt _ _ _ _ (fun e => (hrot e).elim) g hg h hh ht ht'

end Et0l.JunctionB
