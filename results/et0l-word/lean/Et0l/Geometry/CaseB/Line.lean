import Et0l.Geometry.CaseB
import Et0l.Geometry.Families.Ball

/-!
# Lemma G.2: recurrent lines with distant returns

Uses only `BottleneckInput`. Sequences of letters are points of the compact space `ℤ → Fin m`.
-/

namespace Et0l.CaseB

open Families

section words

variable {G : Type} [Group G] {m : ℕ} {σ : Fin m → G}

/-- The window of length `n` from position `s`. -/
def win (x : ℤ → Fin m) (s : ℤ) (n : ℕ) : List (Fin m) :=
  (List.range n).map fun j : ℕ => x (s + j)

@[simp] theorem win_length (x : ℤ → Fin m) (s : ℤ) (n : ℕ) : (win x s n).length = n := by
  simp [win]

theorem win_add (x : ℤ → Fin m) (s : ℤ) (n n' : ℕ) :
    win x s (n + n') = win x s n ++ win x (s + n) n' := by
  simp only [win, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  simp [add_assoc]

theorem win_congr {x y : ℤ → Fin m} {s t : ℤ} {n : ℕ}
    (h : ∀ j : ℕ, j < n → x (s + j) = y (t + j)) : win x s n = win y t n := by
  apply List.map_congr_left
  intro j hj
  exact h j (List.mem_range.1 hj)

theorem win_take (x : ℤ → Fin m) (s : ℤ) {n j : ℕ} (h : j ≤ n) :
    (win x s n).take j = win x s j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [win_add, List.take_left' (by simp)]

theorem Geod.mid (hσ : IsSymmGen σ) {a b c : List (Fin m)} (h : Geod σ (a ++ b ++ c)) :
    Geod σ b := by
  unfold Geod at *
  rw [eval_append, eval_append] at h
  have h1 := wlen_mul hσ (eval σ a * eval σ b) (eval σ c)
  have h2 := wlen_mul hσ (eval σ a) (eval σ b)
  have h3 := wlen_le_of_eval (φ := σ) a
  have h4 := wlen_le_of_eval (φ := σ) b
  have h5 := wlen_le_of_eval (φ := σ) c
  simp only [List.length_append] at h
  omega

/-- The window `[-n, n]` of `x` lies on a geodesic, at distance at least `ρ` from some walk with the
same ends. -/
def Cond (σ : Fin m → G) (n ρ : ℕ) (x : ℤ → Fin m) : Prop :=
  ∃ u v w' : List (Fin m), Geod σ (u ++ win x (-n) (2 * n) ++ v) ∧
    eval σ w' = eval σ (u ++ win x (-n) (2 * n) ++ v) ∧
    ∀ i ≤ w'.length, ∀ j ≤ 2 * n,
      ρ ≤ wlen σ ((eval σ (w'.take i))⁻¹ * (eval σ u * eval σ (win x (-n) j)))

theorem Cond.shift {n n' ρ ρ' : ℕ} {x : ℤ → Fin m} (h : Cond σ n ρ x) (s : ℤ)
    (h1 : n' + s.natAbs ≤ n) (h2 : ρ' ≤ ρ) : Cond σ n' ρ' fun j => x (j + s) := by
  obtain ⟨u, v, w', h3, h4, h5⟩ := h
  obtain ⟨p, hp⟩ : ∃ p : ℕ, (p : ℤ) = n - n' + s := ⟨(n - n' + s : ℤ).toNat, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, (q : ℤ) = n - n' - s := ⟨(n - n' - s : ℤ).toNat, by omega⟩
  have e1 : ∀ j, win x (-n + p) j = win (fun j => x (j + s)) (-n') j := by
    intro j
    apply win_congr
    intro i _
    exact congrArg x (by omega)
  have e : win x (-n) (2 * n) =
      win x (-n) p ++ win (fun j => x (j + s)) (-n') (2 * n') ++ win x (-n + (p + 2 * n' : ℕ)) q := by
    rw [show 2 * n = (p + 2 * n') + q by omega, win_add, win_add, e1]
  have e2 : u ++ win x (-n) (2 * n) ++ v = (u ++ win x (-n) p) ++
      win (fun j => x (j + s)) (-n') (2 * n') ++ (win x (-n + (p + 2 * n' : ℕ)) q ++ v) := by
    rw [e]; simp only [List.append_assoc]
  rw [e2] at h3 h4
  refine ⟨_, _, w', h3, h4, fun i hi j hj => h2.trans ?_⟩
  have := h5 i hi (p + j) (by omega)
  rwa [win_add, eval_append, e1, ← mul_assoc (eval σ u), ← eval_append] at this

theorem Cond.congr {n ρ : ℕ} {x y : ℤ → Fin m} (h : Cond σ n ρ x)
    (hy : ∀ j : ℤ, |j| ≤ n → y j = x j) : Cond σ n ρ y := by
  have e : win y (-n) (2 * n) = win x (-n) (2 * n) :=
    win_congr fun j hj => hy _ (abs_le.2 ⟨by omega, by omega⟩)
  obtain ⟨u, v, w', h3, h4, h5⟩ := h
  refine ⟨u, v, w', e ▸ h3, e ▸ h4, fun i hi j hj => ?_⟩
  rw [← win_take y _ hj, e, win_take x _ hj]
  exact h5 i hi j hj

/-- Sets that are determined near each point by a finite window are open. -/
theorem isOpen_of_window {S : Set (ℤ → Fin m)}
    (h : ∀ x ∈ S, ∃ n : ℕ, ∀ y : ℤ → Fin m, (∀ j : ℤ, |j| ≤ n → y j = x j) → y ∈ S) :
    IsOpen S := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨n, hn⟩ := h x hx
  refine ⟨(Set.Icc (-n : ℤ) n).pi fun j => {x j}, fun y hy => hn y fun j hj => ?_, ?_, ?_⟩
  · exact hy j (abs_le.1 hj)
  · exact isOpen_set_pi (Set.finite_Icc _ _) fun _ _ => isOpen_discrete _
  · intro j _; rfl

theorem isClosed_cond (n ρ : ℕ) : IsClosed {x | Cond σ n ρ x} := by
  rw [← isOpen_compl_iff]
  refine isOpen_of_window fun x hx => ⟨n, fun y hy hc => hx ?_⟩
  exact Cond.congr hc fun j hj => (hy j hj).symm

/-- One long detour gives a window. -/
theorem exists_cond (hσ : IsSymmGen σ) (hB : ∀ ε : ℕ, ∃ w w' : List (Fin m), Geod σ w ∧
      eval σ w' = eval σ w ∧ ∃ i ≤ w.length, ∀ j ≤ w'.length,
        ε < wlen σ ((eval σ (w.take i))⁻¹ * eval σ (w'.take j)))
    (n ρ : ℕ) : ∃ x, Cond σ n ρ x := by
  obtain ⟨w, w', h1, h2, i, hi, h3⟩ := hB (n + ρ)
  have a1 : n + ρ < i := by
    have h := h3 0 (Nat.zero_le _)
    have h' := wlen_le_of_eval (φ := σ) (w.take i)
    have e : eval σ (w'.take 0) = 1 := by simp [eval]
    rw [e, mul_one, wlen_inv hσ] at h
    simp only [List.length_take] at h'
    omega
  have a2 : n + ρ < w.length - i := by
    have h := h3 _ le_rfl
    have h' := wlen_le_of_eval (φ := σ) (w.drop i)
    have e : (eval σ (w.take i))⁻¹ * eval σ (w'.take w'.length) = eval σ (w.drop i) := by
      rw [List.take_length, h2, inv_mul_eq_iff_eq_mul, ← eval_append, List.take_append_drop]
    rw [e] at h
    simp only [List.length_drop] at h'
    omega
  have hpos : 0 < w.length := by omega
  let x : ℤ → Fin m := fun j => w.getD (i + j).toNat (w[0])
  have hw : ∀ j ≤ 2 * n, win x (-n) j = (w.drop (i - n)).take j := by
    intro j hj
    apply List.ext_getElem
    · simp; omega
    · intro l hl hl'
      simp only [win_length] at hl
      have : ((i : ℤ) + (-n + l)).toNat = i - n + l := by omega
      simp only [win, x, List.getElem_map, List.getElem_range, List.getElem_take,
        List.getElem_drop, this]
      rw [List.getD_eq_getElem]
  have e : w.take (i - n) ++ win x (-n) (2 * n) ++ w.drop (i - n + 2 * n) = w := by
    rw [hw _ le_rfl, List.append_assoc, ← List.drop_drop, List.take_append_drop,
      List.take_append_drop]
  refine ⟨x, w.take (i - n), w.drop (i - n + 2 * n), w', by rw [e]; exact h1, by rw [e]; exact h2,
    fun l hl j hj => ?_⟩
  -- the distance from the window to its centre is at most `n`
  have c : wlen σ ((eval σ (w.take i))⁻¹ * (eval σ (w.take (i - n)) * eval σ (win x (-n) j)))
      ≤ n := by
    have t : eval σ (w.take i) = eval σ (w.take (i - n)) * eval σ (win x (-n) n) := by
      rw [hw n (by omega), ← eval_append, ← List.take_add]
      congr 2; omega
    rw [t, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    rcases le_total j n with h | h
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
      rw [hk, win_add, eval_append, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, wlen_inv hσ]
      have := wlen_le_of_eval (φ := σ) (win x (-↑(j + k) + j) k)
      simp only [win_length] at this
      omega
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [win_add, eval_append, inv_mul_cancel_left]
      have := wlen_le_of_eval (φ := σ) (win x (-n + n) k)
      simp only [win_length] at this
      omega
  have d := h3 l hl
  have tri := wlen_mul hσ
    ((eval σ (w.take i))⁻¹ * (eval σ (w.take (i - n)) * eval σ (win x (-n) j)))
    ((eval σ (w'.take l))⁻¹ * (eval σ (w.take (i - n)) * eval σ (win x (-n) j)))⁻¹
  rw [wlen_inv hσ, show ∀ a b c : G, a⁻¹ * b * (c⁻¹ * b)⁻¹ = a⁻¹ * c by intros; group] at tri
  omega

/-- A nonempty closed shift-invariant set of sequences contains a uniformly recurrent one. -/
theorem exists_recurrent {S : Set (ℤ → Fin m)} (hS : IsClosed S) (hne : S.Nonempty)
    (hinv : ∀ x ∈ S, ∀ s : ℤ, (fun j => x (j + s)) ∈ S) :
    ∃ x ∈ S, ∀ (n : ℕ) (i : ℤ), ∃ g : ℕ, ∀ k : ℤ, ∃ k', k ≤ k' ∧ k' ≤ k + g ∧
      ∀ j : ℤ, |j| ≤ n → x (j + k') = x (j + i) := by
  have hcont : ∀ s : ℤ, Continuous fun (x : ℤ → Fin m) j => x (j + s) := fun s =>
    continuous_pi fun j => continuous_apply _
  let P : Set (Set (ℤ → Fin m)) :=
    {M | IsClosed M ∧ M.Nonempty ∧ ∀ x ∈ M, ∀ s : ℤ, (fun j => x (j + s)) ∈ M}
  obtain ⟨M, hMS, hM⟩ := zorn_superset_nonempty P (by
    intro c hc hchain hcne
    refine ⟨⋂₀ c, ⟨isClosed_sInter fun M hM => (hc hM).1, ?_, ?_⟩, fun M hM =>
      Set.sInter_subset_of_mem hM⟩
    · have := hcne.to_subtype
      exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        (fun a ha b hb => (hchain.total ha hb).elim (fun h => ⟨a, ha, subset_rfl, h⟩)
          fun h => ⟨b, hb, h, subset_rfl⟩) (fun M hM => (hc hM).2.1)
        (fun M hM => (hc hM).1.isCompact) (fun M hM => (hc hM).1)
    · intro x hx s M hM
      exact (hc hM).2.2 x (hx M hM) s) S ⟨hS, hne, hinv⟩
  obtain ⟨hMc, ⟨x, hx⟩, hMi⟩ := hM.prop
  refine ⟨x, hMS hx, fun n i => ?_⟩
  let U : Set (ℤ → Fin m) := {y | ∀ j : ℤ, |j| ≤ n → y j = x (j + i)}
  have hU : IsOpen U := isOpen_of_window fun y hy => ⟨n, fun z hz j hj => (hz j hj).trans (hy j hj)⟩
  -- each point of `M` has a shift in `U`
  have cover : M ⊆ ⋃ s : ℤ, (fun (y : ℤ → Fin m) j => y (j + s)) ⁻¹' U := by
    by_contra hcon
    obtain ⟨y, hy, hy'⟩ := Set.not_subset.1 hcon
    let N : Set (ℤ → Fin m) := M ∩ ⋂ s : ℤ, ((fun (y : ℤ → Fin m) j => y (j + s)) ⁻¹' U)ᶜ
    have hN : N ∈ P := by
      refine ⟨hMc.inter (isClosed_iInter fun s => (hU.preimage (hcont s)).isClosed_compl),
        ⟨y, hy, ?_⟩, ?_⟩
      · simpa using hy'
      · rintro z ⟨hz, hz'⟩ s
        refine ⟨hMi z hz s, Set.mem_iInter.2 fun t ht => ?_⟩
        refine Set.mem_iInter.1 hz' (t + s) ?_
        intro j hj
        have := ht j hj
        simpa [add_assoc] using this
    have := hM.le_of_le hN Set.inter_subset_left hx
    exact Set.mem_iInter.1 this.2 i fun j _ => rfl
  obtain ⟨F, hF⟩ := hMc.isCompact.elim_finite_subcover _ (fun s => hU.preimage (hcont s)) cover
  let g := F.sup Int.natAbs
  refine ⟨2 * g, fun k => ?_⟩
  obtain ⟨s, hs, h⟩ := Set.mem_iUnion₂.1 (hF (hMi x hx (k + g)))
  have hsg : s.natAbs ≤ g := Finset.le_sup (f := Int.natAbs) hs
  refine ⟨k + g + s, by omega, by push_cast; omega, fun j hj => ?_⟩
  have := h j hj
  simp only at this
  rw [← this]
  exact congrArg x (by ring)

/-- The path with the letters `x` through `1` at time `0`. -/
noncomputable def path (σ : Fin m → G) (x : ℤ → Fin m) (i : ℤ) : G :=
  if 0 ≤ i then eval σ (win x 0 i.toNat) else (eval σ (win x i (-i).toNat))⁻¹

theorem path_add_one (x : ℤ → Fin m) (i : ℤ) : path σ x (i + 1) = path σ x i * σ (x i) := by
  have one : ∀ s, eval σ (win x s 1) = σ (x s) := by intro s; simp [win, eval]
  unfold path
  by_cases h : 0 ≤ i
  · rw [ite_eq_left h, ite_eq_left (by omega), show (i + 1).toNat = i.toNat + 1 by omega, win_add,
      eval_append, one]
    congr 3; omega
  · have e : eval σ (win x i (-i).toNat) =
        σ (x i) * eval σ (win x (i + 1) (-(i + 1)).toNat) := by
      rw [show (-i).toNat = 1 + (-(i + 1)).toNat by omega, win_add, eval_append, one]
      simp
    rw [ite_eq_right h, e]
    split_ifs with h'
    · obtain rfl : i = -1 := by omega
      simp [win, eval]
    · group

theorem path_add (x : ℤ → Fin m) (i : ℤ) (n : ℕ) :
    path σ x (i + n) = path σ x i * eval σ (win x i n) := by
  induction n with
  | zero => simp [win, eval]
  | succ n ih =>
    rw [win_add, eval_append, ← mul_assoc, ← ih, Nat.cast_succ, ← add_assoc, path_add_one]
    simp [win, eval]

end words

/-- **Lemma G.2**, from the cited characterization of virtually free groups. -/
theorem lineStatement (hB : BottleneckInput) : LineStatement := by
  intro G _ k φ hφ J m σ ⟨hσ, C, hC⟩ hJ
  have hB' := (hB J m σ hσ).not.1 hJ
  push Not at hB'
  have mono : ∀ {n ρ : ℕ} {x : ℤ → Fin m}, Cond σ (n + 1) (ρ + 1) x → Cond σ n ρ x := by
    intro n ρ x h
    simpa using h.shift (n' := n) (ρ' := ρ) 0 (by simp) (by omega)
  -- the sequences all of whose windows have distant returns
  let S : Set (ℤ → Fin m) := {x | ∀ n ρ, Cond σ n ρ x}
  have hSc : IsClosed S := by
    have : S = ⋂ n, ⋂ ρ, {x | Cond σ n ρ x} := by ext; simp [S]
    rw [this]
    exact isClosed_iInter fun n => isClosed_iInter fun ρ => isClosed_cond n ρ
  have hSn : S.Nonempty := by
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => {x | Cond σ n n x}) (fun n x h => mono h)
      (fun n => exists_cond hσ hB' n n) (isClosed_cond 0 0).isCompact (fun n => isClosed_cond n n)
    refine ⟨x, fun n ρ => ?_⟩
    simpa using (Set.mem_iInter.1 hx (n + ρ)).shift (n' := n) (ρ' := ρ) 0 (by simp) (by omega)
  have hSi : ∀ x ∈ S, ∀ s : ℤ, (fun j => x (j + s)) ∈ S := fun x hx s n ρ =>
    (hx (n + s.natAbs) ρ).shift s le_rfl le_rfl
  obtain ⟨x, hx, hrec⟩ := exists_recurrent hSc hSn hSi
  have diff : ∀ i (n : ℕ), (path σ x i)⁻¹ * path σ x (i + n) = eval σ (win x i n) := by
    intro i n; rw [path_add, inv_mul_cancel_left]
  have geo : ∀ i (n : ℕ), wlen σ (eval σ (win x i n)) = n := by
    intro i n
    obtain ⟨u, v, w', h, -⟩ := (hx (n + i.natAbs) 0)
    obtain ⟨p, hp⟩ : ∃ p : ℕ, (p : ℤ) = i + (n + i.natAbs : ℕ) :=
      ⟨(i + (n + i.natAbs : ℕ)).toNat, by omega⟩
    obtain ⟨q, hq⟩ : ∃ q : ℕ, 2 * (n + i.natAbs) = p + n + q :=
      ⟨2 * (n + i.natAbs) - (p + n), by omega⟩
    rw [hq, win_add, win_add, show (-((n + i.natAbs : ℕ) : ℤ) + p) = i by omega] at h
    have := Geod.mid hσ (Geod.mid hσ h)
    unfold Geod at this
    rw [← this, win_length]
  refine ⟨path σ x, fun i => ⟨x i, path_add_one x i⟩, ?_, ?_, ?_⟩
  · intro i j
    rcases le_total i j with h | h
    · obtain ⟨n, rfl⟩ := Int.le.dest h
      rw [diff, geo]; omega
    · obtain ⟨n, rfl⟩ := Int.le.dest h
      rw [← wlen_inv hσ, mul_inv_rev, inv_inv, diff, geo]; omega
  · intro n i
    obtain ⟨g, hg⟩ := hrec n i
    refine ⟨g, fun k => ?_⟩
    obtain ⟨k', h1, h2, h3⟩ := hg k
    refine ⟨k', h1, h2, fun j hj => ?_⟩
    have hj' := abs_le.1 hj
    rcases le_total 0 j with h | h
    · obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le h
      rw [diff, diff]
      congr 1
      refine win_congr fun a ha => ?_
      rw [add_comm k', add_comm i]
      exact h3 a (abs_le.2 ⟨by omega, by omega⟩)
    · obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h)
      obtain rfl : j = -l := by omega
      have e : ∀ c : ℤ, (path σ x c)⁻¹ * path σ x (c + -l) = (eval σ (win x (c + -l) l))⁻¹ := by
        intro c
        rw [← diff, mul_inv_rev, inv_inv, neg_add_cancel_right]
      rw [e, e]
      congr 2
      refine win_congr fun a ha => ?_
      have := h3 (-l + a) (abs_le.2 ⟨by omega, by omega⟩)
      rw [show k' + -(l : ℤ) + a = -l + a + k' by ring, show i + -(l : ℤ) + a = -l + a + i by ring]
      exact this
  · intro n ρ
    obtain ⟨u, v, w', h1, h2, h3⟩ := hx n (C * (ρ + 1) + 1)
    have e : ∀ j ≤ 2 * n, eval σ u * eval σ (win x (-n) j) =
        eval σ u * (path σ x (-n))⁻¹ * path σ x ((j : ℤ) - n) := by
      intro j _
      rw [← diff, mul_assoc, show (-n : ℤ) + j = j - n by ring]
    refine ⟨_, w', u.length, eval σ u * (path σ x (-n))⁻¹, h1, h2, ?_, ?_, ?_⟩
    · simp
    · intro j hj
      rw [← e j hj, ← eval_append, ← win_take x (-n) hj, List.append_assoc, List.take_length_add_append,
        List.take_append_of_le_length (by simpa using hj)]
    · intro i hi j hj
      by_contra hcon
      push Not at hcon
      have h4 := h3 i hi j hj
      rw [e j hj] at h4
      have h5 := h4.trans (hC _)
      have h6 := Nat.mul_le_mul_left C (show wlen φ (((eval σ (w'.take i))⁻¹ *
        (eval σ u * (path σ x (-n))⁻¹ * path σ x ((j : ℤ) - n)) : J) : G) + 1 ≤ ρ + 1 by omega)
      omega

/-- info: 'Et0l.CaseB.lineStatement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lineStatement

end Et0l.CaseB
