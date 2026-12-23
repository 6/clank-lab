import Hks.Lift

/-! Symmetric points are fixed by the centred expansion. -/

namespace HKS.Proof
open HKS

/-- The word `w` is read from `y`, centred on the axis `σ`. -/
def Cen (y : ℤ → Y) (σ : ℤ) (w : List Y) : Prop :=
  ∃ c : ℤ, 2 * c + w.length = σ + 1 ∧ seg y c w.length = w

theorem Cen.image {y y' : ℤ → Y} {κ : ℤ → ℤ} {σ σ' : ℤ} {w : List Y} (I : Img h y' y κ)
    (hc : ∀ c, κ c + κ (σ' + 1 - c) = σ + 1) (H : Cen y' σ' w) : Cen y σ (w.flatMap h) := by
  obtain ⟨c, h1, h2⟩ := H
  obtain ⟨w1, w2⟩ := I.window c w.length
  rw [h2] at w1 w2
  refine ⟨κ c, ?_, w2⟩
  have := hc c
  have e : σ' + 1 - c = c + w.length := by omega
  rw [e] at this
  omega

theorem Cen.sub {y : ℤ → Y} {σ : ℤ} {r w t : List Y} (hl : r.length = t.length)
    (H : Cen y σ (r ++ w ++ t)) : Cen y σ w := by
  obtain ⟨c, h1, h2⟩ := H
  simp only [List.length_append] at h1
  refine ⟨c + r.length, by push_cast at h1; omega, ?_⟩
  rw [← seg_sub y c (r ++ w ++ t).length r.length w.length (by simp), h2]
  simp

theorem Cen.unique {y : ℤ → Y} {σ : ℤ} {w w' : List Y} (H : Cen y σ w) (H' : Cen y σ w')
    (hl : w.length = w'.length) : w = w' := by
  obtain ⟨c, h1, h2⟩ := H
  obtain ⟨c', h1', h2'⟩ := H'
  rw [← h2, ← h2', hl]
  congr 1; omega

theorem Cen.exists {y : ℤ → Y} {σ : ℤ} (S : Sym y σ) : ∃ l, Cen y σ [l] ∨ Cen y σ [l, l] := by
  rcases Int.even_or_odd' σ with ⟨m, rfl | rfl⟩
  · exact ⟨y m, Or.inl ⟨m, by simp, by simp [seg]⟩⟩
  · refine ⟨y m, Or.inr ⟨m, by simp; ring, ?_⟩⟩
    have := S m
    have e : 2 * m + 1 - m = m + 1 := by ring
    rw [e] at this
    simp [seg, List.range_succ, this]

/-- The three possible centres. -/
def Core (t : List Y) : Prop := t = [.i] ∨ t = [.j] ∨ t = [.j, .j]

theorem core_step {y y' : ℤ → Y} {κ : ℤ → ℤ} {σ σ' : ℤ} (I : Img h y' y κ)
    (hc : ∀ c, κ c + κ (σ' + 1 - c) = σ + 1) {t : List Y} (ht : Core t) (H : Cen y' σ' t) :
    Cen y σ t := by
  have H1 := H.image I hc
  rcases ht with rfl | rfl | rfl
  · exact Cen.sub (r := (h .i).take 8) (t := (h .i).drop 9) (by decide) H1
  · exact Cen.sub (r := (h .j).take 7) (t := (h .j).drop 8) (by decide) H1
  · exact Cen.sub (r := (h .j).take 14) (t := (h .j).drop 1) (by decide) H1

/-- One step up: the centre letters under `h`. -/
theorem centre_step {y y' : ℤ → Y} {κ : ℤ → ℤ} {σ σ' : ℤ} (I : Img h y' y κ)
    (hc : ∀ c, κ c + κ (σ' + 1 - c) = σ + 1) :
    (Cen y' σ' [.i] → Cen y σ [.i]) ∧ (Cen y' σ' [.j] → Cen y σ [.j]) ∧
    (Cen y' σ' [.a] → Cen y σ [.i, .i]) ∧ (Cen y' σ' [.b] → Cen y σ [.j]) ∧
    ∀ l, Cen y' σ' [l, l] → Cen y σ [.j, .j] := by
  refine ⟨core_step I hc (.inl rfl), core_step I hc (.inr (.inl rfl)), ?_, ?_, ?_⟩
  · intro H; have H1 := H.image I hc
    exact Cen.sub (r := [.j]) (t := [.j]) (by decide) H1
  · intro H; have H1 := H.image I hc
    exact Cen.sub (r := [.j, .i]) (t := [.i, .j]) (by decide) H1
  · intro l H; have H1 := H.image I hc
    cases l
    · exact Cen.sub (r := (h .i).take 16) (t := (h .i).drop 1) (by decide) H1
    · exact Cen.sub (r := (h .j).take 14) (t := (h .j).drop 1) (by decide) H1
    · exact Cen.sub (r := (h .a).take 3) (t := (h .a).drop 1) (by decide) H1
    · exact Cen.sub (r := (h .b).take 4) (t := (h .b).drop 1) (by decide) H1

theorem parent {y : ℤ → Y} {σ : ℤ} (hy : Pt h y) (S : Sym y σ) :
    ∃ y' κ σ', Pt h y' ∧ Img h y' y κ ∧ Sym y' σ' ∧ ∀ c, κ c + κ (σ' + 1 - c) = σ + 1 := by
  obtain ⟨y', κ, h1, I⟩ := B6_liftH y hy
  obtain ⟨σ', h2, h3⟩ := C0_descend _ _ _ _ I S
  exact ⟨y', κ, σ', h1, I, h2, h3⟩

theorem core_exists {y : ℤ → Y} {σ : ℤ} (hy : Pt h y) (S : Sym y σ) : ∃ t, Core t ∧ Cen y σ t := by
  obtain ⟨y1, κ1, σ1, p1, I1, S1, c1⟩ := parent hy S
  obtain ⟨y2, κ2, σ2, p2, I2, S2, c2⟩ := parent p1 S1
  obtain ⟨s1, s2, s3, s4, s5⟩ := centre_step I1 c1
  obtain ⟨t1, t2, t3, t4, t5⟩ := centre_step I2 c2
  obtain ⟨l, H | H⟩ := Cen.exists S2
  · cases l
    · exact ⟨_, .inl rfl, s1 (t1 H)⟩
    · exact ⟨_, .inr (.inl rfl), s2 (t2 H)⟩
    · exact ⟨_, .inr (.inr rfl), s5 _ (t3 H)⟩
    · exact ⟨_, .inr (.inl rfl), s2 (t4 H)⟩
  · exact ⟨_, .inr (.inr rfl), s5 _ (t5 l H)⟩

theorem core_unique {y : ℤ → Y} {σ : ℤ} {t t' : List Y} (ht : Core t) (ht' : Core t')
    (H : Cen y σ t) (H' : Cen y σ t') : t = t' := by
  have par : ∀ {w w' : List Y}, Cen y σ w → Cen y σ w' → w.length = 1 → w'.length = 2 → False := by
    rintro w w' ⟨c, h1, -⟩ ⟨c', h1', -⟩ e e'
    omega
  rcases ht with rfl | rfl | rfl <;> rcases ht' with rfl | rfl | rfl <;>
    first
      | rfl
      | exact H.unique H' rfl
      | exact (par H H' rfl rfl).elim
      | exact (par H' H rfl rfl).elim

/-- `h` applied `n` times to a word. -/
def up : ℕ → List Y → List Y
  | 0, w => w
  | n + 1, w => (up n w).flatMap h

theorem up_length (n : ℕ) (w : List Y) (hw : w ≠ []) : n + 1 ≤ (up n w).length := by
  induction n with
  | zero => exact List.length_pos_iff.2 hw
  | succ n ih =>
    have key : ∀ v : List Y, 4 * v.length ≤ (v.flatMap h).length := by
      intro v
      induction v with
      | nil => simp
      | cons l v iv =>
        have : 4 ≤ (h l).length := by cases l <;> decide
        simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
    have := key (up n w)
    simp only [up]; omega

theorem core_tower (n : ℕ) : ∀ {y : ℤ → Y} {σ : ℤ} {t : List Y}, Pt h y → Sym y σ → Core t →
    Cen y σ t → Cen y σ (up n t) := by
  induction n with
  | zero => intro y σ t _ _ _ H; exact H
  | succ n ih =>
    intro y σ t hy S ht H
    obtain ⟨y', κ, σ', hy', I, S', hc⟩ := parent hy S
    obtain ⟨t', ht', H'⟩ := core_exists hy' S'
    obtain rfl := core_unique ht' ht (core_step I hc ht' H') H
    exact (ih hy' S' ht' H').image I hc

/-- Two symmetric points with the same centre are translates of one another. -/
theorem core_determines {y y' : ℤ → Y} {σ σ' : ℤ} {t : List Y} (hy : Pt h y) (hy' : Pt h y')
    (S : Sym y σ) (S' : Sym y' σ') (ht : Core t) (H : Cen y σ t) (H' : Cen y' σ' t) :
    ∃ s, σ' = σ + 2 * s ∧ ∀ c, y c = y' (c + s) := by
  obtain ⟨d, hd, -⟩ := id H
  obtain ⟨d', hd', -⟩ := id H'
  have hσ : σ' = σ + 2 * (d' - d) := by omega
  refine ⟨d' - d, hσ, fun c => ?_⟩
  have tn : t ≠ [] := by rcases ht with rfl | rfl | rfl <;> simp
  let n : ℕ := (2 * c - σ).natAbs + 1
  obtain ⟨q, h1, h2⟩ := core_tower n hy S ht H
  obtain ⟨q', h1', h2'⟩ := core_tower n hy' S' ht H'
  have hl := up_length n t tn
  have hq : q' = q + (d' - d) := by omega
  have h3 := (seg_eq_iff _ _ _ _ _).1 (h2.trans h2'.symm)
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ c - q by omega)
  have := h3 k (by omega)
  have e1 : q + (k : ℤ) = c := by omega
  have e2 : q' + (k : ℤ) = c + (d' - d) := by omega
  rwa [e1, e2] at this

theorem C1_symFixed :
    ∀ y σ, Pt h y → Sym y σ → ∃ κ, Img h y y κ ∧ ∀ c, κ c + κ (σ + 1 - c) = σ + 1 := by
  intro y σ hy S
  obtain ⟨y', κ, σ', hy', I, S', hc⟩ := parent hy S
  obtain ⟨t, ht, H'⟩ := core_exists hy' S'
  obtain ⟨s, hs, hyy⟩ := core_determines hy hy' S S' ht (core_step I hc ht H') H'
  refine ⟨fun c => κ (c + s), ⟨fun c => ?_, fun c => ?_⟩, fun c => ?_⟩
  · have := I.step (c + s)
    have e : c + 1 + s = c + s + 1 := by ring
    simp only [e, hyy c]; exact this
  · simp only [hyy c]; exact I.read (c + s)
  · have := hc (c + s)
    have e : σ + 1 - c + s = σ' + 1 - (c + s) := by rw [hs]; ring
    simp only [e]; exact this

theorem C2_axesFinite : {y : ℤ → Y | Pt h y ∧ (Sym y 0 ∨ Sym y (-1))}.Finite := by
  classical
  let G : List Y → ℤ → (ℤ → Y) := fun t σ =>
    if H : ∃ y, Pt h y ∧ Sym y σ ∧ Cen y σ t then H.choose else fun _ => .i
  apply (((Set.finite_singleton [Y.i]).union ((Set.finite_singleton [Y.j]).union
    (Set.finite_singleton [Y.j, Y.j]))).image2 G ((Set.finite_singleton (0 : ℤ)).union
    (Set.finite_singleton (-1)))).subset
  have aux : ∀ y σ, Pt h y → Sym y σ → ∃ t, Core t ∧ G t σ = y := by
    intro y σ hy S
    obtain ⟨t, ht, H⟩ := core_exists hy S
    have hex : ∃ y, Pt h y ∧ Sym y σ ∧ Cen y σ t := ⟨y, hy, S, H⟩
    obtain ⟨p1, p2, p3⟩ := hex.choose_spec
    obtain ⟨s, hs, e⟩ := core_determines p1 hy p2 S ht p3 H
    have s0 : s = 0 := by omega
    refine ⟨t, ht, ?_⟩
    simp only [G, dite_eq_left hex]
    funext c
    rw [e c, s0, add_zero]
  rintro y ⟨hy, S | S⟩
  · obtain ⟨t, ht, e⟩ := aux y 0 hy S
    exact ⟨t, by rcases ht with rfl | rfl | rfl <;> simp, 0, by simp, e⟩
  · obtain ⟨t, ht, e⟩ := aux y (-1) hy S
    exact ⟨t, by rcases ht with rfl | rfl | rfl <;> simp, -1, by simp, e⟩

end HKS.Proof
