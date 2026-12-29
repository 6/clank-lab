import Et0l.Geometry.Junction.One
import Et0l.Geometry.JunctionB.Anchors

/-!
# Appendix J: everything that is chosen at a vertex in Case B
-/

namespace Et0l.JunctionB

open Et0l.Families Et0l.Edge Et0l.Junction Et0l.CaseB

variable {G : Type} [Group G] {k : ℕ} {φ : Fin k → G}

theorem SeesOne.mono {H : Subgroup G} {r Δ Δ' : ℕ} (h : SeesOne φ H r Δ) (hΔ : Δ ≤ Δ') :
    SeesOne φ H r Δ' := fun x g a ha b hb h1 h2 =>
  h x g a ha b hb (lt_of_le_of_lt hΔ h1) (lt_of_le_of_lt hΔ h2)

theorem exists_max {a : ℕ} (f : Fin a → ℕ) : ∃ M, ∀ i, f i ≤ M :=
  ⟨∑ i, f i, fun i => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)⟩

/-- A prefix of a listed word is a positive word. -/
theorem U_eq {P : ℕ} {t : Fin 2 → G} {w : (n : ℕ) → Fin (n ^ P) → ℕ → Fin 2} (n : ℕ)
    (x : Fin (n ^ P)) (i : ℕ) :
    Fam.U (⟨2, t, w⟩ : Fam G P) n x i = pos t ((List.range i).map (w n x)) := by
  simp [Fam.U, pos, List.map_map, Function.comp_def]

/-- One family is long. -/
theorem long_one {P M : ℕ} {F : Fin M → Fam G P} {N : Set ℕ} {e C₁ : ℕ}
    (hC₁ : ∀ l, Admits3 l → ∀ s g, IsProd φ F N 0 l s g → s ≤ C₁ * (wlen φ g + 1) ^ e)
    (c : Fin M) {n : ℕ} (hn : n ∈ N) (x : Fin (n ^ P)) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ n) : j - i ≤ C₁ * (dst φ ((F c).U n x i) ((F c).U n x j) + 1) ^ e :=
  hC₁ [c] trivial _ _ ⟨1, _, 1, j - i, 0, by simp [wlen_one],
    ⟨n, hn, x, i, j, hij, hj, rfl, .inl rfl⟩, ⟨rfl, by simp [wlen_one]⟩, by simp, by simp⟩

theorem goal : Junction.GoalB := by
  intro hChain hExit hLine G _ k φ hφ hNo H hU hVF Δ₀ T d hT hd _
  obtain ⟨H', hle, hU', hV', Δ₁, hΔr, hsees⟩ :=
    hChain G k φ hφ hNo H hU hVF (4000 * (1000 * T)) (by omega)
  obtain ⟨J, t, hX⟩ := hExit G k φ hφ hNo H' hU' hV'
  obtain ⟨m₀, σ, hσ⟩ := hX.undist
  obtain ⟨Λ, hΛ⟩ := hLine G k φ hφ J m₀ σ hσ hX.not_free
  obtain ⟨hσ, C, hC⟩ := hσ
  obtain ⟨μ, hμ⟩ := exists_max fun a => wlen φ (σ a : G)
  obtain ⟨l, hl⟩ := exists_max fun a => wlen φ (t a)
  obtain ⟨C₂, hC₂⟩ := hX.escape
  refine ⟨H', hle, ⟨hU', hV'⟩, 2, d, t, .inr ⟨le_rfl, hX.inj⟩, ?_⟩
  intro P M F N _ hG b _ w ω hF _
  obtain ⟨e, he⟩ := hG.long
  obtain ⟨C₁, hC₁⟩ := he 0
  -- the line in `G`
  set L : ℤ → G := fun i => (Λ i : G) with hL
  have sL : Steps φ L μ := line_steps hμ hΛ
  have qL : Qg φ L Set.univ C := line_qg hC hΛ
  -- the numbers
  let β₀ : Bd := ⟨1000 * T, max Δ₀ Δ₁, l,
    (μ + 1) * (2 * (C * (2 * μ + 3)) + 1) + (C₁ * 2 ^ e + 1), e + 1, 0,
    fun r => C₂ * (r + μ + 1)⟩
  let A : ℕ := C * (10000 * (1000 * T) + 2 * μ + 1) +
    C * (C₂ * (4000 * (1000 * T) + l + μ + 1) * l + 4000 * (1000 * T) + l + 2 * μ + 1) +
    C * (T + 2 * μ + 1) + 1
  let β : Bd := { β₀ with q := (farM β₀ μ C A + 1) * μ }
  have hc₁ : ∀ t, (μ + 1) * (2 * (C * (2 * μ + 3)) + 1) * (t + 1) ≤ β.c * (t + 1) ^ β.e := by
    intro t
    refine Nat.mul_le_mul (Nat.le_add_right _ _) ?_
    exact Nat.le_self_pow (Nat.succ_ne_zero e) _
  have hc₂ : ∀ t, C₁ * (2 * t + 1) ^ e + 1 ≤ β.c * (t + 1) ^ β.e := by
    intro t
    have h1 : (2 * t + 1) ^ e ≤ 2 ^ e * (t + 1) ^ e := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by omega) _
    have h2 : (t + 1) ^ e ≤ (t + 1) ^ (e + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : 1 ≤ (t + 1) ^ (e + 1) := Nat.one_le_pow _ _ (by omega)
    calc C₁ * (2 * t + 1) ^ e + 1 ≤ C₁ * (2 ^ e * (t + 1) ^ (e + 1)) + (t + 1) ^ (e + 1) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (h1.trans (Nat.mul_le_mul_left _ h2))) h3
      _ = (C₁ * 2 ^ e + 1) * (t + 1) ^ (e + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  have hJ : ∀ κ j, ln L κ j ∈ J := fun κ j => J.mul_mem (J.inv_mem (Λ κ).2) (Λ (κ + j)).2
  let E : Fin d → EndFam φ := fun _ =>
    { β := β
      H := H'
      ι := ℤ
      ne := ⟨0⟩
      L := fun i => Seg hφ (ln L i) Set.univ
      D := fun i b => Seg hφ (ln L i) (Ti A b)
      s_pos := by change 0 < 1000 * T; omega
      le := hΔr.trans (le_max_right _ _)
      sees := SeesOne.mono hsees (le_max_right _ _)
      isEnd := fun i => isEnd_line hφ (ln_zero L i) (ln_steps sL i) (ln_qg qL i)
        (fun j => hX.le (hJ i j))
        (by change C * (10000 * (1000 * T) + 2 * μ + 1) < A; simp only [A]; omega)
        hc₁ (hΔr.trans (le_max_right _ _)) le_rfl }
  -- the words
  have hUp : ∀ j n x i, (F (b j)).U n x i = pos t ((List.range i).map (w j n x)) := by
    intro j n x i
    rw [hF j]; exact U_eq n x i
  have ustep : ∀ j n x i, dst φ ((F (b j)).U n x i) ((F (b j)).U n x (i + 1)) ≤ l := by
    intro j n x i
    rw [hUp, hUp]
    simpa [dst, pos, List.range_succ] using hl (w j n x i)
  have uzero : ∀ j n x, (F (b j)).U n x 0 = 1 := fun j n x => by rw [hUp]; simp [pos]
  have ulen : ∀ j n x i, dst φ 1 ((F (b j)).U n x i) ≤ i * l := by
    intro j n x i
    induction i with
    | zero => simp [uzero, dst_self]
    | succ i ih =>
      have := ustep j n x i
      have := dst_tri hφ 1 ((F (b j)).U n x i) ((F (b j)).U n x (i + 1))
      rw [Nat.succ_mul]; omega
  have uesc : ∀ j n x i, ∀ y ∈ J, ∀ y' ∈ J, i ≤ C₂ * (dst φ y' (y * (F (b j)).U n x i) + 1) := by
    intro j n x i y hy y' hy'
    have := hC₂ y hy y' hy' ((List.range i).map (w j n x))
    rw [hUp]
    simpa [dst] using this
  refine ⟨E, fun j => ⟨rfl, rfl, le_max_left _ _⟩, ?_, ?_⟩
  · intro j i n hn x
    refine isHalf_line hφ (J := J) (C₁ := C₁) (e := e) (C₂ := C₂) (ln_steps sL i) (ln_qg qL i)
      (hJ i) (ln_zero L i) (uzero j n x) ?_ (fun i _ => ustep j n x i)
      (fun i i' h1 h2 => long_one hC₁ (b j) hn x h1 h2) ?_ hc₂ (fun r => le_rfl) ?_
    · rw [hUp]
      refine H'.list_prod_mem fun g hg => ?_
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hg
      exact hX.mem a
    · intro y hy i' _
      simpa using uesc j n x i' 1 J.one_mem y hy
    · change C * (C₂ * (4000 * (1000 * T) + l + μ + 1) * l + 4000 * (1000 * T) + l + 2 * μ + 1) < A
      simp only [A]; omega
  -- the ports
  intro m R i₀
  obtain ⟨Rm, hR⟩ := exists_max R
  obtain ⟨γ, hγ⟩ := hX.apart (2 * Rm + T)
  let B : ℕ := C * (C₂ * (Rm + T + μ + 1) * l + Rm + T + 2 * μ + 1)
  let Γ : ℕ := (2 * A + B + 2) + C * (γ + 1) + 1
  obtain ⟨κ, hgap, hwin⟩ := exists_positions (line_recur hΛ)
    (fun p => C * (m p + 2 * μ + 1) + 1) i₀ Γ
  have hAg : ∀ p, (E p).Agree (i₀ p) (m p) (κ p) := fun p g hg =>
    ⟨agree_ln hφ sL qL le_rfl (hwin p) hg, fun b => agree_ln hφ sL qL le_rfl (hwin p) hg⟩
  obtain ⟨Qy, hQy⟩ := exists_max fun p => dst φ 1 (L (κ p))
  obtain _ | _ | D := d
  · omega
  · -- degree one
    refine ⟨id, fun p => L (κ p), κ, Qy + Rm, Function.injective_id, hAg,
      fun p => (hQy p).trans (Nat.le_add_right _ _), fun t' => ⟨t', 0, ?_⟩⟩
    intro n _ _ x σ' S e' hS
    exact ⟨_, _, _, connect_one hφ hQy (fun p => Nat.add_le_add_left (hR p) _) hS⟩
  · -- degree at least two
    have hgap' : Gaps (2 * A + B + 2) κ := fun p q h => by
      have := hgap p q h
      simp only [Γ] at this
      push_cast at this ⊢
      have : (0 : ℤ) ≤ C * (γ + 1) := by positivity
      omega
    obtain ⟨n₁, len, lo, hi, p, W, hFr, hW⟩ := exists_frame (T := T) (Rm := Rm) hφ hσ hμ hC hΛ
      (C₂ * (Rm + T + μ + 1) * l + Rm + T + 2 * μ + 1) hgap' (by simp only [A]; omega)
      (Nat.mul_le_mul_left _ (by omega))
    obtain ⟨Q, hQ⟩ := hFr.bounded hφ
    refine ⟨id, fun p => L (κ p), κ, Qy + Q, Function.injective_id, hAg,
      fun p => (hQy p).trans (Nat.le_add_right _ _), fun t' => ⟨t', 0, ?_⟩⟩
    intro n _ _ x σ' S e' hS
    refine ⟨_, _, _, hFr.connect hφ (C₂ := C₂) (l := l) (Nat.lt_succ_self _) le_rfl hW hR
      (fun q g hg => (hQ q g hg).trans (Nat.le_add_left _ _)) (fun q i _ => ulen q n (x q) i)
      (fun q i _ y hy y' hy' => uesc q n (x q) i y hy y' hy') ?_ hS⟩
    intro q q' hqq i _ i' _
    have h1 : γ ≤ dst φ (L (κ q)) (L (κ q')) := by
      by_contra hcon
      have h2 := (qL (κ q) trivial (κ q') trivial).trans
        (Nat.mul_le_mul_left C (by omega : _ ≤ γ + 1))
      have h3 : Γ ≤ (κ q - κ q').natAbs := by
        rcases lt_or_gt_of_ne hqq with h | h
        · have := hgap _ _ h; omega
        · have := hgap _ _ h; omega
      simp only [Γ] at h3
      omega
    change 2 * Rm + T < dst φ (L (κ q) * (F (b q)).U n (x q) i)
      (L (κ q') * (F (b q')).U n (x q') i')
    rw [hUp, hUp]
    exact hγ _ (Λ (κ q)).2 _ (Λ (κ q')).2 h1 _ _

/-- info: 'Et0l.JunctionB.goal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms goal

end Et0l.JunctionB
