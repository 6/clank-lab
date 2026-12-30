import Griggs.N123
import Griggs.Rank3Reduce
import Griggs.Theorem1

/-!
# Unpadded Rank-3 Nesting (`prop:unpadded`) and Finite Mendelsohn–Dulmage

Proves **Proposition 1 (`prop:unpadded`)** from first principles in pure Lean 4 core
(taking only `AndersonGriggsHyp` and `WangRank2Hyp` for the degenerate/equal-middle
reductions, and proving finite bipartite Mendelsohn–Dulmage directly via alternating-path
induction with zero additional hypotheses):

> Every finite graded, rank-unimodal rank-3 NMP poset `P ∈ NM(r0, r1, r2, r3)` with
> `r0 ≠ r3` and `min(r0, r3) ≤ 7` is nested.
-/

namespace Griggs

open Classical

/-! ## Part 1: Finite Bipartite Mendelsohn–Dulmage (Left-Saturating Form, [MD58]) -/

/-- Auxiliary deterministic alternating walk starting at `y0` with `u y0 ∉ range f`. -/
private noncomputable def mdWalk {m n k : Nat} (f : Fin m → Fin n)
    (σ : Fin k → Fin m) (u : Fin k → Fin n) (y0 : Fin k) : Nat → Option (Fin k)
  | 0 => some y0
  | t + 1 =>
    match mdWalk f σ u y0 t with
    | none => none
    | some yt =>
      if h : ∃ y', u y' = f (σ yt) then some (Classical.choose h) else none

private theorem mdWalk_some_pred {m n k : Nat} {f : Fin m → Fin n}
    {σ : Fin k → Fin m} {u : Fin k → Fin n} {y0 : Fin k} {t : Nat} {y' : Fin k}
    (h : mdWalk f σ u y0 (t + 1) = some y') :
    ∃ yt, mdWalk f σ u y0 t = some yt ∧ u y' = f (σ yt) := by
  dsimp [mdWalk] at h
  cases hw : mdWalk f σ u y0 t with
  | none => rw [hw] at h; cases h
  | some yt =>
    rw [hw] at h
    by_cases hex : ∃ y'', u y'' = f (σ yt)
    · simp only [hex, dite_true] at h
      injection h with heq
      subst heq
      exact ⟨yt, rfl, Classical.choose_spec hex⟩
    · simp only [hex, dite_false] at h
      cases h

private theorem mdWalk_ne_y0 {m n k : Nat} {f : Fin m → Fin n}
    {σ : Fin k → Fin m} {u : Fin k → Fin n} {y0 : Fin k}
    (hy0 : ∀ x, f x ≠ u y0) (t : Nat) :
    mdWalk f σ u y0 (t + 1) ≠ some y0 := by
  intro h
  rcases mdWalk_some_pred h with ⟨yt, _, heq⟩
  exact hy0 (σ yt) heq.symm

private theorem mdWalk_inj {m n k : Nat} {f : Fin m → Fin n}
    (hf_inj : ∀ x₁ x₂, f x₁ = f x₂ → x₁ = x₂)
    {σ : Fin k → Fin m} (hσ_inj : ∀ y₁ y₂, σ y₁ = σ y₂ → y₁ = y₂)
    {u : Fin k → Fin n} {y0 : Fin k} (hy0 : ∀ x, f x ≠ u y0) :
    ∀ s t y, mdWalk f σ u y0 s = some y → mdWalk f σ u y0 t = some y → s = t := by
  intro s
  induction s with
  | zero =>
    intro t y hs ht
    dsimp [mdWalk] at hs; injection hs with hy; subst hy
    cases t with
    | zero => rfl
    | succ t' => exact False.elim (mdWalk_ne_y0 hy0 t' ht)
  | succ s' ih =>
    intro t y hs ht
    cases t with
    | zero =>
      dsimp [mdWalk] at ht; injection ht with hy; subst hy
      exact False.elim (mdWalk_ne_y0 hy0 s' hs)
    | succ t' =>
      rcases mdWalk_some_pred hs with ⟨ys, hws, heqs⟩
      rcases mdWalk_some_pred ht with ⟨yt, hwt, heqt⟩
      have hys_eq : ys = yt := hσ_inj _ _ (hf_inj _ _ (heqs.symm.trans heqt))
      subst hys_eq
      exact congrArg Nat.succ (ih t' ys hws hwt)

private theorem mdWalk_mono_none {m n k : Nat} {f : Fin m → Fin n}
    {σ : Fin k → Fin m} {u : Fin k → Fin n} {y0 : Fin k} {t : Nat}
    (h : mdWalk f σ u y0 t = none) : mdWalk f σ u y0 (t + 1) = none := by
  dsimp [mdWalk]; rw [h]

private theorem mdWalk_terminates {m n k : Nat} {f : Fin m → Fin n}
    (hf_inj : ∀ x₁ x₂, f x₁ = f x₂ → x₁ = x₂)
    {σ : Fin k → Fin m} (hσ_inj : ∀ y₁ y₂, σ y₁ = σ y₂ → y₁ = y₂)
    {u : Fin k → Fin n} {y0 : Fin k} (hy0 : ∀ x, f x ≠ u y0) :
    ∃ T, T < k ∧ (∃ yT, mdWalk f σ u y0 T = some yT) ∧ mdWalk f σ u y0 (T + 1) = none := by
  -- First show `mdWalk` cannot stay `some` for all `t ≤ k` (pigeonhole on `Fin k`).
  have hex_none : ∃ t ≤ k, mdWalk f σ u y0 t = none := by
    apply Classical.byContradiction; intro hall
    have hsome : ∀ t : Fin (k + 1), ∃ y, mdWalk f σ u y0 t.val = some y := by
      intro t
      cases hw : mdWalk f σ u y0 t.val with
      | none => exact False.elim (hall ⟨t.val, Nat.lt_succ_iff.mp t.isLt, hw⟩)
      | some y => exact ⟨y, rfl⟩
    let g : Fin (k + 1) → Fin k := fun t => Classical.choose (hsome t)
    have hg_inj : ∀ t₁ t₂, g t₁ = g t₂ → t₁ = t₂ := by
      intro t₁ t₂ heq
      have h1 : mdWalk f σ u y0 t₁.val = some (g t₁) := Classical.choose_spec (hsome t₁)
      have h2 : mdWalk f σ u y0 t₂.val = some (g t₂) := Classical.choose_spec (hsome t₂)
      rw [← heq] at h2
      exact Fin.ext (mdWalk_inj hf_inj hσ_inj hy0 t₁.val t₂.val (g t₁) h1 h2)
    have hcard := cardPred_image_inj g hg_inj (fun _ => True)
    rw [cardPred_true (k + 1)] at hcard
    have hle := cardPred_le_n k (fun y => ∃ t, True ∧ g t = y)
    omega
  -- Find the least `t` with `mdWalk ... t = none`; since `mdWalk ... 0 = some y0`, `t = T + 1`.
  have hfind : ∀ b : Nat, (∃ t ≤ b, mdWalk f σ u y0 t = none) →
      ∃ T < b, (∃ yT, mdWalk f σ u y0 T = some yT) ∧ mdWalk f σ u y0 (T + 1) = none := by
    intro b
    induction b with
    | zero =>
      rintro ⟨t, ht0, htn⟩
      have : t = 0 := by omega
      subst this; dsimp [mdWalk] at htn; cases htn
    | succ b' ih =>
      rintro ⟨t, htb, htn⟩
      by_cases hprev : ∃ t' ≤ b', mdWalk f σ u y0 t' = none
      · rcases ih hprev with ⟨T, hTb, h1, h2⟩
        exact ⟨T, Nat.lt_succ_of_lt hTb, h1, h2⟩
      · have htb_eq : t = b' + 1 := by
          apply Classical.byContradiction; intro hne
          exact hprev ⟨t, by omega, htn⟩
        subst htb_eq
        cases hwb : mdWalk f σ u y0 b' with
        | none => exact False.elim (hprev ⟨b', Nat.le_refl _, hwb⟩)
        | some yT => exact ⟨b', Nat.lt_succ_self b', ⟨yT, hwb⟩, htn⟩
  exact hfind k hex_none

/-- **Finite Bipartite Mendelsohn–Dulmage (left-saturating form, [MD58]):**
    Given `E : BipGraph m n`, a left-saturating matching `f : Fin m → Fin n`, and a partial
    matching `(σ, u)` of size `k`, there exists a left-saturating matching `g : Fin m → Fin n`
    whose image covers `{u y | y : Fin k}`. -/
theorem mendelsohn_dulmage_sat {m n k : Nat} (E : BipGraph m n)
    (f : Fin m → Fin n) (hf_inj : ∀ x₁ x₂, f x₁ = f x₂ → x₁ = x₂) (hf_edge : ∀ x, E x (f x))
    (σ : Fin k → Fin m) (u : Fin k → Fin n)
    (hσ_inj : ∀ y₁ y₂, σ y₁ = σ y₂ → y₁ = y₂) (hu_inj : ∀ y₁ y₂, u y₁ = u y₂ → y₁ = y₂)
    (hsu_edge : ∀ y, E (σ y) (u y)) :
    ∃ g : Fin m → Fin n,
      (∀ x₁ x₂, g x₁ = g x₂ → x₁ = x₂) ∧
      (∀ x, E x (g x)) ∧
      (∀ y, ∃ x, g x = u y) := by
  -- Strong induction on the number of `y : Fin k` whose `u y` is not in `range f`.
  suffices hmain : ∀ d : Nat,
      ∀ (f : Fin m → Fin n),
        (∀ x₁ x₂, f x₁ = f x₂ → x₁ = x₂) →
        (∀ x, E x (f x)) →
        cardPred k (fun y => ∀ x, f x ≠ u y) ≤ d →
        ∃ g : Fin m → Fin n,
          (∀ x₁ x₂, g x₁ = g x₂ → x₁ = x₂) ∧
          (∀ x, E x (g x)) ∧
          (∀ y, ∃ x, g x = u y) from
    hmain (cardPred k (fun y => ∀ x, f x ≠ u y)) f hf_inj hf_edge (Nat.le_refl _)
  intro d
  induction d with
  | zero =>
    intro f hf_inj hf_edge hle
    have h0 : cardPred k (fun y => ∀ x, f x ≠ u y) = 0 := Nat.eq_zero_of_le_zero hle
    have hnone := (cardPred_eq_zero_iff _).mp h0
    refine ⟨f, hf_inj, hf_edge, fun y => ?_⟩
    apply Classical.byContradiction; intro hne
    exact hnone y (fun x hx => hne ⟨x, hx⟩)
  | succ d' ih =>
    intro f hf_inj hf_edge hle
    by_cases h0 : cardPred k (fun y => ∀ x, f x ≠ u y) = 0
    · exact ih f hf_inj hf_edge (by omega)
    · -- Pick an uncovered `y0`
      have hex_y0 : ∃ y0 : Fin k, ∀ x, f x ≠ u y0 := by
        apply Classical.byContradiction; intro hno
        exact h0 ((cardPred_eq_zero_iff _).mpr (fun y hy => hno ⟨y, hy⟩))
      rcases hex_y0 with ⟨y0, hy0⟩
      rcases mdWalk_terminates hf_inj hσ_inj hy0 with ⟨T, _, ⟨yT, hwT⟩, hwT1⟩
      have hT_end : ∀ y', u y' ≠ f (σ yT) := by
        intro y' hy'
        dsimp [mdWalk] at hwT1
        rw [hwT] at hwT1
        have hex : ∃ y'', u y'' = f (σ yT) := ⟨y', hy'⟩
        simp only [hex, dite_true] at hwT1
        cases hwT1
      let inPath : Fin k → Prop := fun y => ∃ t ≤ T, mdWalk f σ u y0 t = some y
      let f' : Fin m → Fin n := fun x =>
        if h : ∃ y, inPath y ∧ σ y = x then u (Classical.choose h) else f x
      have hf'_on : ∀ y, inPath y → f' (σ y) = u y := fun y hy => by
        have hex : ∃ y', inPath y' ∧ σ y' = σ y := ⟨y, hy, rfl⟩
        dsimp [f']
        simp only [hex, dite_true]
        have heq := hσ_inj _ _ (Classical.choose_spec hex).2
        rw [heq]
      have hf'_edge : ∀ x, E x (f' x) := fun x => by
        dsimp [f']
        split
        · next hex =>
          have hspec := Classical.choose_spec hex
          exact Eq.subst (motive := fun z => E z (u (Classical.choose hex))) hspec.2 (hsu_edge (Classical.choose hex))
        · exact hf_edge x
      have hf'_inj : ∀ x₁ x₂, f' x₁ = f' x₂ → x₁ = x₂ := by
        intro x₁ x₂ heq
        dsimp [f'] at heq
        split at heq <;> split at heq
        · next h1 h2 =>
          have hy := hu_inj _ _ heq
          rw [← (Classical.choose_spec h1).2, ← (Classical.choose_spec h2).2, hy]
        · next h1 h2 =>
          -- `u y₁ = f x₂` with `inPath y₁`, `¬ ∃ y, inPath y ∧ σ y = x₂`
          rcases (Classical.choose_spec h1).1 with ⟨t, htT, hwt⟩
          cases t with
          | zero =>
            dsimp [mdWalk] at hwt; injection hwt with hy; rw [← hy] at heq
            exact False.elim (hy0 x₂ heq.symm)
          | succ t' =>
            rcases mdWalk_some_pred hwt with ⟨yt', hwt', hu_eq⟩
            have hx2 : σ yt' = x₂ := hf_inj _ _ (hu_eq.symm.trans heq)
            exact False.elim (h2 ⟨yt', ⟨t', by omega, hwt'⟩, hx2⟩)
        · next h1 h2 =>
          rcases (Classical.choose_spec h2).1 with ⟨t, htT, hwt⟩
          cases t with
          | zero =>
            dsimp [mdWalk] at hwt; injection hwt with hy; rw [← hy] at heq
            exact False.elim (hy0 x₁ heq)
          | succ t' =>
            rcases mdWalk_some_pred hwt with ⟨yt', hwt', hu_eq⟩
            have hx1 : σ yt' = x₁ := hf_inj _ _ (hu_eq.symm.trans heq.symm)
            exact False.elim (h1 ⟨yt', ⟨t', by omega, hwt'⟩, hx1⟩)
        · exact hf_inj x₁ x₂ heq
      -- Every `y` previously covered by `f` is still covered by `f'`, and `y0` is newly covered.
      have hsub : ∀ y : Fin k, (∀ x, f' x ≠ u y) → (∀ x, f x ≠ u y) := by
        intro y hy_uncov x hfx
        by_cases hon : ∃ y', inPath y' ∧ σ y' = x
        · rcases hon with ⟨y', ⟨t, htT, hwt⟩, hσx⟩
          have ht_lt : t < T := by
            apply Classical.byContradiction; intro hge
            have hteq : t = T := by omega
            subst hteq
            rw [hwT] at hwt; injection hwt with hy'T
            rw [hy'T, hσx] at hT_end
            exact hT_end y hfx.symm
          have hex_next : ∃ y'', u y'' = f (σ y') := ⟨y, by rw [hσx]; exact hfx.symm⟩
          have hw_next : mdWalk f σ u y0 (t + 1) = some (Classical.choose hex_next) := by
            dsimp [mdWalk]; rw [hwt]; simp only [hex_next, dite_true]
          have hchoose_eq : Classical.choose hex_next = y :=
            hu_inj _ _ ((Classical.choose_spec hex_next).trans (by rw [hσx]; exact hfx))
          rw [hchoose_eq] at hw_next
          have hy_in : inPath y := ⟨t + 1, by omega, hw_next⟩
          exact hy_uncov (σ y) (hf'_on y hy_in)
        · have hf'x : f' x = f x := by dsimp [f']; simp only [hon, dite_false]
          exact hy_uncov x (hf'x.trans hfx)
      have hy0_cov : ¬ (∀ x, f' x ≠ u y0) := fun h =>
        h (σ y0) (hf'_on y0 ⟨0, Nat.zero_le T, rfl⟩)
      have hlt := cardPred_lt_of_strict_sub _ _ hsub y0 hy0 hy0_cov
      exact ih f' hf'_inj hf'_edge (by omega)

/-! ## Part 2: Arithmetic Helper & Unpadded Nesting Constructors -/

/-- For `1 ≤ a ≤ 7` and any `s : Nat`, `a * s < s * s + 2 * a`. -/
private theorem quad_bound_le7 (a s : Nat) (ha1 : 1 ≤ a) (ha7 : a ≤ 7) :
    a * s < s * s + 2 * a := by
  have ha8 : a * a < 8 * a := by
    have : a * a ≤ 7 * a := Nat.mul_le_mul_right a ha7
    omega
  have h2s2 : (2 * s) * (2 * s) = 4 * (s * s) := by
    calc (2 * s) * (2 * s) = 2 * (s * (2 * s)) := Nat.mul_assoc 2 s (2 * s)
      _ = 2 * ((2 * s) * s) := by rw [Nat.mul_comm s (2 * s)]
      _ = 2 * (2 * (s * s)) := by rw [Nat.mul_assoc 2 s s]
      _ = 4 * (s * s) := by rw [← Nat.mul_assoc 2 2 (s * s)]
  have hsq : 4 * (a * s) ≤ 4 * (s * s) + a * a := by
    by_cases h : a ≤ 2 * s
    · let d := 2 * s - a
      have h2s : 2 * s = a + d := by dsimp [d]; omega
      have h4as : 4 * (a * s) = 2 * (a * a) + 2 * (a * d) := by
        calc 4 * (a * s) = 2 * (2 * (a * s)) := by rw [← Nat.mul_assoc 2 2 (a * s)]
          _ = 2 * (a * (2 * s)) := by rw [← Nat.mul_assoc 2 a s, Nat.mul_comm 2 a, Nat.mul_assoc a 2 s]
          _ = 2 * (a * (a + d)) := by rw [h2s]
          _ = 2 * (a * a + a * d) := by rw [Nat.mul_add]
          _ = 2 * (a * a) + 2 * (a * d) := Nat.mul_add 2 (a * a) (a * d)
      have h4ss : 4 * (s * s) = a * a + 2 * (a * d) + d * d := by
        calc 4 * (s * s) = (2 * s) * (2 * s) := h2s2.symm
          _ = (a + d) * (a + d) := by rw [h2s]
          _ = a * (a + d) + d * (a + d) := Nat.add_mul a d (a + d)
          _ = (a * a + a * d) + (d * a + d * d) := by rw [Nat.mul_add, Nat.mul_add]
          _ = a * a + 2 * (a * d) + d * d := by rw [Nat.mul_comm d a]; omega
      omega
    · let d := a - 2 * s
      have ha_eq : a = 2 * s + d := by dsimp [d]; omega
      have h4as : 4 * (a * s) = 2 * (4 * (s * s)) + 2 * (d * (2 * s)) := by
        calc 4 * (a * s) = 2 * (2 * (a * s)) := by rw [← Nat.mul_assoc 2 2 (a * s)]
          _ = 2 * (a * (2 * s)) := by rw [← Nat.mul_assoc 2 a s, Nat.mul_comm 2 a, Nat.mul_assoc a 2 s]
          _ = 2 * ((2 * s + d) * (2 * s)) := by rw [ha_eq]
          _ = 2 * ((2 * s) * (2 * s) + d * (2 * s)) := by rw [Nat.add_mul]
          _ = 2 * (4 * (s * s)) + 2 * (d * (2 * s)) := by rw [h2s2, Nat.mul_add]
      have haa : a * a = 4 * (s * s) + 2 * (d * (2 * s)) + d * d := by
        calc a * a = (2 * s + d) * (2 * s + d) := by rw [ha_eq]
          _ = (2 * s) * (2 * s + d) + d * (2 * s + d) := Nat.add_mul (2 * s) d (2 * s + d)
          _ = ((2 * s) * (2 * s) + (2 * s) * d) + (d * (2 * s) + d * d) := by rw [Nat.mul_add, Nat.mul_add]
          _ = 4 * (s * s) + 2 * (d * (2 * s)) + d * d := by rw [h2s2, Nat.mul_comm (2 * s) d]; omega
      omega
  omega

/-- **Nesting builder for `r0 < r3 < r1 < r2`:**
    Given `F : N123Flow P` and an `L_0`-saturating matching `φ : Fin r0 ↪ Fin r3` in `H(F)`,
    produces a nesting with chain rank sets `{0,1,2,3}`, `{1,2,3}`, `{1,2}`, `{2}`. -/
private theorem hasNesting_of_r0_lt_r3 {r0 r1 r2 r3 : Nat}
    (P : GradedPoset 3 (rank3Vec r0 r1 r2 r3)) (hr31 : r3 < r1)
    (F : N123Flow P)
    (φ : Fin r0 → Fin r3) (hφ_inj : ∀ x₁ x₂, φ x₁ = φ x₂ → x₁ = x₂)
    (uOfX : Fin r0 → Fin r1)
    (huX_edge : ∀ x, P.layer 0 1 x (uOfX x))
    (huX_pi : ∀ x, F.pi (uOfX x) = φ x) :
    HasNesting P := by
  have hk_pos : 1 ≤ r1 / r3 := by
    have hr3 : 0 < r3 := P.pos 3
    exact (Nat.le_div_iff_mul_le hr3).mpr (by omega)
  have hex_rep : ∀ y : Fin r3, ∃ u : Fin r1, F.pi u = y := fun y => by
    have hpos : 0 < cardPred r1 (fun u => F.pi u = y) := Nat.lt_of_lt_of_le (by omega) (F.fiber_lo y)
    apply Classical.byContradiction; intro hno
    have h0 := (cardPred_eq_zero_iff (fun u : Fin r1 => F.pi u = y)).mpr (fun u hu => hno ⟨u, hu⟩)
    omega
  let uOfY : Fin r3 → Fin r1 := fun y =>
    if h : ∃ x, φ x = y then uOfX (Classical.choose h) else Classical.choose (hex_rep y)
  have huY_pi : ∀ y, F.pi (uOfY y) = y := fun y => by
    dsimp [uOfY]
    split
    · next h => rw [huX_pi, Classical.choose_spec h]
    · exact Classical.choose_spec (hex_rep y)
  have huY_inj : ∀ y₁ y₂, uOfY y₁ = uOfY y₂ → y₁ = y₂ := fun y₁ y₂ h => by
    rw [← huY_pi y₁, ← huY_pi y₂, h]
  have huY_phi : ∀ x, uOfY (φ x) = uOfX x := fun x => by
    have h : ∃ x', φ x' = φ x := ⟨x, rfl⟩
    dsimp [uOfY]; simp only [h, dite_true]
    rw [hφ_inj _ _ (Classical.choose_spec h)]
  -- Identify every chain by its unique `L_2` element `v : Fin r2`.
  let cid : Elem (rank3Vec r0 r1 r2 r3) → Fin r2
    | ⟨⟨0, _⟩, x⟩ => F.M (uOfX x)
    | ⟨⟨1, _⟩, u⟩ => F.M u
    | ⟨⟨2, _⟩, v⟩ => v
    | ⟨⟨3, _⟩, y⟩ => F.M (uOfY y)
  have hle01 : ∀ x, P.le ⟨0, x⟩ ⟨1, uOfX x⟩ := fun x => huX_edge x
  have hle12 : ∀ u, P.le ⟨1, u⟩ ⟨2, F.M u⟩ := fun u => F.M_edge u
  have hle23 : ∀ y, P.le ⟨2, F.M (uOfY y)⟩ ⟨3, y⟩ := fun y => by
    have := F.pi_edge (uOfY y); rw [huY_pi y] at this; exact this
  refine ⟨r2, cid, ?_, ?_, ?_⟩
  · intro v; exact ⟨⟨2, v⟩, rfl⟩
  · intro ⟨⟨ia, hia⟩, xa⟩ ⟨⟨ib, hib⟩, xb⟩ hab
    match ia, ib with
    | 0, 0 =>
      have hu : uOfX xa = uOfX xb := F.M_inj _ _ hab
      have hφ : φ xa = φ xb := by rw [← huX_pi xa, ← huX_pi xb, hu]
      have hx : xa = xb := hφ_inj _ _ hφ
      subst hx; exact Or.inl (P.le_refl _)
    | 0, 1 =>
      have hu : uOfX xa = xb := F.M_inj _ _ hab
      subst hu; exact Or.inl (hle01 xa)
    | 0, 2 =>
      dsimp [cid] at hab; subst hab
      exact Or.inl (P.le_trans _ _ _ (hle01 xa) (hle12 (uOfX xa)))
    | 0, 3 =>
      have hu : uOfX xa = uOfY xb := F.M_inj _ _ hab
      have hφ : φ xa = xb := (huX_pi xa).symm.trans ((congrArg F.pi hu).trans (huY_pi xb))
      subst hφ
      have h23' : P.le ⟨2, F.M (uOfX xa)⟩ ⟨3, φ xa⟩ := by
        have h := hle23 (φ xa); rw [huY_phi xa] at h; exact h
      exact Or.inl (P.le_trans _ _ _ (hle01 xa) (P.le_trans _ _ _ (hle12 (uOfX xa)) h23'))
    | 1, 0 =>
      have hu : xa = uOfX xb := F.M_inj _ _ hab
      subst hu; exact Or.inr (hle01 xb)
    | 1, 1 =>
      have hx : xa = xb := F.M_inj _ _ hab
      subst hx; exact Or.inl (P.le_refl _)
    | 1, 2 =>
      dsimp [cid] at hab; subst hab; exact Or.inl (hle12 xa)
    | 1, 3 =>
      have hu : xa = uOfY xb := F.M_inj _ _ hab
      subst hu; exact Or.inl (P.le_trans _ _ _ (hle12 (uOfY xb)) (hle23 xb))
    | 2, 0 =>
      dsimp [cid] at hab; subst hab
      exact Or.inr (P.le_trans _ _ _ (hle01 xb) (hle12 (uOfX xb)))
    | 2, 1 =>
      dsimp [cid] at hab; subst hab; exact Or.inr (hle12 xb)
    | 2, 2 =>
      dsimp [cid] at hab; subst hab; exact Or.inl (P.le_refl _)
    | 2, 3 =>
      dsimp [cid] at hab; subst hab; exact Or.inl (hle23 xb)
    | 3, 0 =>
      have hu : uOfY xa = uOfX xb := F.M_inj _ _ hab
      have hφ : xa = φ xb := (huY_pi xa).symm.trans ((congrArg F.pi hu).trans (huX_pi xb))
      subst hφ
      have h23' : P.le ⟨2, F.M (uOfX xb)⟩ ⟨3, φ xb⟩ := by
        have h := hle23 (φ xb); rw [huY_phi xb] at h; exact h
      exact Or.inr (P.le_trans _ _ _ (hle01 xb) (P.le_trans _ _ _ (hle12 (uOfX xb)) h23'))
    | 3, 1 =>
      have hu : uOfY xa = xb := F.M_inj _ _ hab
      subst hu; exact Or.inr (P.le_trans _ _ _ (hle12 (uOfY xa)) (hle23 xa))
    | 3, 2 =>
      dsimp [cid] at hab; subst hab; exact Or.inr (hle23 xa)
    | 3, 3 =>
      have hx : xa = xb := huY_inj _ _ (F.M_inj _ _ hab)
      subst hx; exact Or.inl (P.le_refl _)
  · -- Rank-set monotonicity: rank 2 always present; rank 3 implies rank 1; rank 0 implies rank 3 (and 1).
    have h2 : ∀ c : Fin r2, chainRanks cid c 2 := fun c => ⟨c, rfl⟩
    have h3_1 : ∀ c : Fin r2, chainRanks cid c 3 → chainRanks cid c 1 := fun c ⟨y, hy⟩ => ⟨uOfY y, hy⟩
    have h0_3 : ∀ c : Fin r2, chainRanks cid c 0 → chainRanks cid c 3 := fun c ⟨x, hx⟩ =>
      ⟨φ x, by dsimp [cid] at hx ⊢; rw [huY_phi x]; exact hx⟩
    -- Therefore `{2} ⊂ {1,2} ⊂ {1,2,3} ⊂ {0,1,2,3}`!
    have htot : ∀ c₁ c₂ : Fin r2,
        (∀ i, chainRanks cid c₁ i → chainRanks cid c₂ i) ∨
        (∀ i, chainRanks cid c₂ i → chainRanks cid c₁ i) := by
      intro c₁ c₂
      by_cases h01 : chainRanks cid c₁ 0
      · exact Or.inr (fun ⟨iv, hiv⟩ _ => match iv with
          | 0 => h01 | 1 => h3_1 c₁ (h0_3 c₁ h01) | 2 => h2 c₁ | 3 => h0_3 c₁ h01)
      · by_cases h02 : chainRanks cid c₂ 0
        · exact Or.inl (fun ⟨iv, hiv⟩ _ => match iv with
            | 0 => h02 | 1 => h3_1 c₂ (h0_3 c₂ h02) | 2 => h2 c₂ | 3 => h0_3 c₂ h02)
        · by_cases h31 : chainRanks cid c₁ 3
          · exact Or.inr (fun ⟨iv, hiv⟩ hi => match iv with
              | 0 => False.elim (h02 hi) | 1 => h3_1 c₁ h31 | 2 => h2 c₁ | 3 => h31)
          · by_cases h32 : chainRanks cid c₂ 3
            · exact Or.inl (fun ⟨iv, hiv⟩ hi => match iv with
                | 0 => False.elim (h01 hi) | 1 => h3_1 c₂ h32 | 2 => h2 c₂ | 3 => h32)
            · by_cases h11 : chainRanks cid c₁ 1
              · exact Or.inr (fun ⟨iv, hiv⟩ hi => match iv with
                  | 0 => False.elim (h02 hi) | 1 => h11 | 2 => h2 c₁ | 3 => False.elim (h32 hi))
              · exact Or.inl (fun ⟨iv, hiv⟩ hi => match iv with
                  | 0 => False.elim (h01 hi) | 1 => False.elim (h11 hi) | 2 => h2 c₂ | 3 => False.elim (h31 hi))
    intro c₁ c₂ hle i hi
    rcases htot c₁ c₂ with h12 | h21
    · exact h12 i hi
    · apply Classical.byContradiction; intro hni
      have hlt := cardPred_lt_of_strict_sub _ _ h21 i hi hni
      have hle4 : cardPred 4 (chainRanks cid c₁) ≤ cardPred 4 (chainRanks cid c₂) := hle
      omega

/-- **Nesting builder for `r3 < r0 < r1 < r2`:**
    Given `F : N123Flow P`, `uY : Fin r3 ↪ Fin r1` with `F.pi (uY y) = y`, and an
    `L_0`-saturating matching `N2 : Fin r0 ↪ Fin r1` covering `range uY`,
    produces a nesting with chain rank sets `{0,1,2,3}`, `{0,1,2}`, `{1,2}`, `{2}`. -/
private theorem hasNesting_of_r3_lt_r0 {r0 r1 r2 r3 : Nat}
    (P : GradedPoset 3 (rank3Vec r0 r1 r2 r3))
    (F : N123Flow P)
    (uY : Fin r3 → Fin r1)
    (huY_pi : ∀ y, F.pi (uY y) = y)
    (N2 : Fin r0 → Fin r1) (hN2_inj : ∀ x₁ x₂, N2 x₁ = N2 x₂ → x₁ = x₂)
    (hN2_edge : ∀ x, P.layer 0 1 x (N2 x))
    (hN2_cov : ∀ y, ∃ x, N2 x = uY y) :
    HasNesting P := by
  have huY_inj : ∀ y₁ y₂, uY y₁ = uY y₂ → y₁ = y₂ := fun y₁ y₂ h => by
    rw [← huY_pi y₁, ← huY_pi y₂, h]
  let cid : Elem (rank3Vec r0 r1 r2 r3) → Fin r2
    | ⟨⟨0, _⟩, x⟩ => F.M (N2 x)
    | ⟨⟨1, _⟩, u⟩ => F.M u
    | ⟨⟨2, _⟩, v⟩ => v
    | ⟨⟨3, _⟩, y⟩ => F.M (uY y)
  have hle01 : ∀ x, P.le ⟨0, x⟩ ⟨1, N2 x⟩ := fun x => hN2_edge x
  have hle12 : ∀ u, P.le ⟨1, u⟩ ⟨2, F.M u⟩ := fun u => F.M_edge u
  have hle23 : ∀ y, P.le ⟨2, F.M (uY y)⟩ ⟨3, y⟩ := fun y => by
    have := F.pi_edge (uY y); rw [huY_pi y] at this; exact this
  refine ⟨r2, cid, ?_, ?_, ?_⟩
  · intro v; exact ⟨⟨2, v⟩, rfl⟩
  · intro ⟨⟨ia, hia⟩, xa⟩ ⟨⟨ib, hib⟩, xb⟩ hab
    match ia, ib with
    | 0, 0 =>
      have hx : xa = xb := hN2_inj _ _ (F.M_inj _ _ hab)
      subst hx; exact Or.inl (P.le_refl _)
    | 0, 1 =>
      have hu : N2 xa = xb := F.M_inj _ _ hab
      subst hu; exact Or.inl (hle01 xa)
    | 0, 2 =>
      dsimp [cid] at hab; subst hab
      exact Or.inl (P.le_trans _ _ _ (hle01 xa) (hle12 (N2 xa)))
    | 0, 3 =>
      have hu : N2 xa = uY xb := F.M_inj _ _ hab
      exact Or.inl (P.le_trans _ _ _ (hle01 xa)
        (P.le_trans _ _ _ (hle12 (N2 xa)) (by rw [hu]; exact hle23 xb)))
    | 1, 0 =>
      have hu : xa = N2 xb := F.M_inj _ _ hab
      subst hu; exact Or.inr (hle01 xb)
    | 1, 1 =>
      have hx : xa = xb := F.M_inj _ _ hab
      subst hx; exact Or.inl (P.le_refl _)
    | 1, 2 => dsimp [cid] at hab; subst hab; exact Or.inl (hle12 xa)
    | 1, 3 =>
      have hu : xa = uY xb := F.M_inj _ _ hab
      subst hu; exact Or.inl (P.le_trans _ _ _ (hle12 (uY xb)) (hle23 xb))
    | 2, 0 =>
      dsimp [cid] at hab; subst hab
      exact Or.inr (P.le_trans _ _ _ (hle01 xb) (hle12 (N2 xb)))
    | 2, 1 => dsimp [cid] at hab; subst hab; exact Or.inr (hle12 xb)
    | 2, 2 => dsimp [cid] at hab; subst hab; exact Or.inl (P.le_refl _)
    | 2, 3 => dsimp [cid] at hab; subst hab; exact Or.inl (hle23 xb)
    | 3, 0 =>
      have hu : uY xa = N2 xb := F.M_inj _ _ hab
      exact Or.inr (P.le_trans _ _ _ (hle01 xb)
        (P.le_trans _ _ _ (hle12 (N2 xb)) (by rw [← hu]; exact hle23 xa)))
    | 3, 1 =>
      have hu : uY xa = xb := F.M_inj _ _ hab
      subst hu; exact Or.inr (P.le_trans _ _ _ (hle12 (uY xa)) (hle23 xa))
    | 3, 2 => dsimp [cid] at hab; subst hab; exact Or.inr (hle23 xa)
    | 3, 3 =>
      have hx : xa = xb := huY_inj _ _ (F.M_inj _ _ hab)
      subst hx; exact Or.inl (P.le_refl _)
  · -- Rank-set monotonicity: `{2} ⊂ {1,2} ⊂ {0,1,2} ⊂ {0,1,2,3}`!
    have h2 : ∀ c : Fin r2, chainRanks cid c 2 := fun c => ⟨c, rfl⟩
    have h0_1 : ∀ c : Fin r2, chainRanks cid c 0 → chainRanks cid c 1 := fun c ⟨x, hx⟩ => ⟨N2 x, hx⟩
    have h3_0 : ∀ c : Fin r2, chainRanks cid c 3 → chainRanks cid c 0 := fun c ⟨y, hy⟩ => by
      rcases hN2_cov y with ⟨x, hx⟩
      exact ⟨x, by dsimp [cid] at hy ⊢; rw [hx]; exact hy⟩
    have htot : ∀ c₁ c₂ : Fin r2,
        (∀ i, chainRanks cid c₁ i → chainRanks cid c₂ i) ∨
        (∀ i, chainRanks cid c₂ i → chainRanks cid c₁ i) := by
      intro c₁ c₂
      by_cases h31 : chainRanks cid c₁ 3
      · exact Or.inr (fun ⟨iv, hiv⟩ _ => match iv with
          | 0 => h3_0 c₁ h31 | 1 => h0_1 c₁ (h3_0 c₁ h31) | 2 => h2 c₁ | 3 => h31)
      · by_cases h32 : chainRanks cid c₂ 3
        · exact Or.inl (fun ⟨iv, hiv⟩ _ => match iv with
            | 0 => h3_0 c₂ h32 | 1 => h0_1 c₂ (h3_0 c₂ h32) | 2 => h2 c₂ | 3 => h32)
        · by_cases h01 : chainRanks cid c₁ 0
          · exact Or.inr (fun ⟨iv, hiv⟩ hi => match iv with
              | 0 => h01 | 1 => h0_1 c₁ h01 | 2 => h2 c₁ | 3 => False.elim (h32 hi))
          · by_cases h02 : chainRanks cid c₂ 0
            · exact Or.inl (fun ⟨iv, hiv⟩ hi => match iv with
                | 0 => h02 | 1 => h0_1 c₂ h02 | 2 => h2 c₂ | 3 => False.elim (h31 hi))
            · by_cases h11 : chainRanks cid c₁ 1
              · exact Or.inr (fun ⟨iv, hiv⟩ hi => match iv with
                  | 0 => False.elim (h02 hi) | 1 => h11 | 2 => h2 c₁ | 3 => False.elim (h32 hi))
              · exact Or.inl (fun ⟨iv, hiv⟩ hi => match iv with
                  | 0 => False.elim (h01 hi) | 1 => False.elim (h11 hi) | 2 => h2 c₂ | 3 => False.elim (h31 hi))
    intro c₁ c₂ hle i hi
    rcases htot c₁ c₂ with h12 | h21
    · exact h12 i hi
    · apply Classical.byContradiction; intro hni
      have hlt := cardPred_lt_of_strict_sub _ _ h21 i hi hni
      have hle4 : cardPred 4 (chainRanks cid c₁) ≤ cardPred 4 (chainRanks cid c₂) := hle
      omega

/-! ## Part 3: Strict Core of Proposition 1 (`r0, r3 < r1 < r2`, `r0 ≠ r3`, `min(r0, r3) ≤ 7`) -/

private theorem prop_unpadded_core {r0 r1 r2 r3 : Nat}
    (P : GradedPoset 3 (rank3Vec r0 r1 r2 r3)) (hNMP : HasNMP P)
    (h01 : r0 < r1) (h31 : r3 < r1) (h12 : r1 < r2)
    (hne : r0 ≠ r3) (hmin7 : min r0 r3 ≤ 7) :
    HasNesting P := by
  have hr0 : 0 < r0 := P.pos 0
  have hr3 : 0 < r3 := P.pos 3
  rcases N123_exists P hNMP h31 h12 with ⟨F⟩
  let k := r1 / r3
  let t := r1 % r3
  have hk1 : 1 ≤ k := (Nat.le_div_iff_mul_le hr3).mpr (by omega)
  have ht_lt : t < r3 := Nat.mod_lt r1 hr3
  have hdiv : r1 = k * r3 + t := by
    have := Nat.div_add_mod r1 r3; rw [Nat.mul_comm] at this; exact this.symm
  have hbig_card : cardPred r3 F.bigSet = t := F.card_bigSet hr3
  let HF : BipGraph r0 r3 := fun x y => ∃ u : Fin r1, P.layer 0 1 x u ∧ F.pi u = y
  by_cases h03 : r0 < r3
  · -- Case 1: `r0 = a < b = r3`, `1 ≤ a ≤ 7`.
    have ha7 : r0 ≤ 7 := by omega
    have hHall : ∀ S : Fin r0 → Prop, cardPred r0 S ≤ cardPred r3 (bipNbhd HF S) := by
      intro S
      apply Classical.byContradiction; intro hlt
      let s := cardPred r0 S
      let m := cardPred r3 (bipNbhd HF S)
      have hs1 : 1 ≤ s := by dsimp [s]; omega
      have hms : m ≤ s - 1 := by dsimp [m, s]; omega
      have hnb_sub : ∀ u : Fin r1, bipNbhd (P.layer 0 1) S u → bipNbhd HF S (F.pi u) := by
        intro u ⟨x, hxS, hxu⟩; exact ⟨x, hxS, u, hxu, rfl⟩
      have hcard_nb : cardPred r1 (bipNbhd (P.layer 0 1) S) ≤
          sumFin (fun y : Fin r3 => if bipNbhd HF S y then cardPred r1 (fun u => F.pi u = y) else 0) := by
        calc cardPred r1 (bipNbhd (P.layer 0 1) S)
            ≤ cardPred r1 (fun u => bipNbhd HF S (F.pi u)) := cardPred_mono _ _ hnb_sub
          _ = sumFin (fun y : Fin r3 => cardPred r1 (fun u => bipNbhd HF S (F.pi u) ∧ F.pi u = y)) :=
              (sumFin_cardPred_fiber F.pi _).symm
          _ = sumFin (fun y : Fin r3 => if bipNbhd HF S y then cardPred r1 (fun u => F.pi u = y) else 0) := by
              apply sumFin_congr; intro y
              by_cases hy : bipNbhd HF S y
              · simp only [hy, ite_true]
                apply cardPred_congr; intro u; exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hy, h⟩⟩
              · simp only [hy, ite_false]
                exact (cardPred_eq_zero_iff _).mpr (fun u ⟨hu, hpi⟩ => hy (hpi ▸ hu))
      have hsum_le : sumFin (fun y : Fin r3 => if bipNbhd HF S y then cardPred r1 (fun u => F.pi u = y) else 0) ≤
          k * m + min m t := by
        exact sumFin_le_d_mul_add_min (fun y : Fin r3 => cardPred r1 (fun u => F.pi u = y)) k t
          (fun y => F.fiber_hi y) (by
            have : cardPred r3 (fun y => cardPred r1 (fun u => F.pi u = y) = k + 1) = cardPred r3 F.bigSet := by
              apply cardPred_congr; intro y; rfl
            rw [this, hbig_card]; exact Nat.le_refl t)
          (bipNbhd HF S)
      have hsum_le2 : k * m + min m t ≤ k * (s - 1) + min (s - 1) t := by
        have hm1 : k * m ≤ k * (s - 1) := Nat.mul_le_mul_left k hms
        have hm2 : min m t ≤ min (s - 1) t := by omega
        omega
      have hnmp := hNMP.layer_nmp (i := 0) (j := 1) (by decide) S
      have hcomb : r1 * s ≤ r0 * (k * (s - 1) + min (s - 1) t) :=
        Nat.le_trans hnmp (Nat.mul_le_mul_left r0 (Nat.le_trans hcard_nb (Nat.le_trans hsum_le hsum_le2)))
      have hq := quad_bound_le7 r0 s hr0 ha7
      have hr0_s : r0 * (s - 1) + r0 = r0 * s := by
        rw [← Nat.mul_succ]; congr 1; omega
      have hs_s : s * (s - 1) + s = s * s := by
        rw [← Nat.mul_succ]; congr 1; omega
      have hks : k * (r0 * (s - 1)) + r0 + s ≤ k * (r3 * s) := by
        have h1 : (r0 + 1) * s ≤ r3 * s := Nat.mul_le_mul_right s (by omega)
        have h3 : (r0 + 1) * s = r0 * s + s := by rw [Nat.add_mul, Nat.one_mul]
        have h4 : r0 * (s - 1) + r0 + s ≤ r3 * s := by omega
        have h5 := Nat.mul_le_mul_left k h4
        rw [Nat.mul_add, Nat.mul_add] at h5
        have hk_r0 : r0 ≤ k * r0 := Nat.le_mul_of_pos_left r0 hk1
        have hk_s : s ≤ k * s := Nat.le_mul_of_pos_left s hk1
        omega
      have hstrict : r0 * (k * (s - 1) + min (s - 1) t) < r1 * s := by
        rw [hdiv, Nat.add_mul, Nat.mul_add, Nat.mul_assoc k r3 s, ← Nat.mul_assoc r0 k (s - 1), Nat.mul_comm r0 k, Nat.mul_assoc k r0 (s - 1)]
        by_cases hst : s - 1 ≤ t
        · have hmin : min (s - 1) t = s - 1 := Nat.min_eq_left hst
          rw [hmin]
          have h2 : s * (s - 1) ≤ s * t := Nat.mul_le_mul_left s hst
          rw [Nat.mul_comm t s]; omega
        · have hmin : min (s - 1) t = t := Nat.min_eq_right (by omega)
          rw [hmin]
          by_cases hsa : r0 ≤ s
          · have : r0 * t ≤ s * t := Nat.mul_le_mul_right t hsa
            rw [Nat.mul_comm t s]; omega
          · have h1 : (r0 - s) * t ≤ (r0 - s) * (s - 1) := Nat.mul_le_mul_left (r0 - s) (by omega)
            have h2 : r0 * t = (r0 - s) * t + s * t := by
              rw [← Nat.add_mul]; congr 1; omega
            have h3 : (r0 - s) * (s - 1) + s * (s - 1) = r0 * (s - 1) := by
              rw [← Nat.add_mul]; congr 1; omega
            rw [Nat.mul_comm t s]; omega
      omega
    rcases hall_marriage HF hHall with ⟨φ, hφ_inj, hφ_edge⟩
    let uOfX : Fin r0 → Fin r1 := fun x => Classical.choose (hφ_edge x)
    exact hasNesting_of_r0_lt_r3 P h31 F φ hφ_inj uOfX
      (fun x => (Classical.choose_spec (hφ_edge x)).1)
      (fun x => (Classical.choose_spec (hφ_edge x)).2)
  · -- Case 2: `r3 = a < b = r0`, `1 ≤ a ≤ 7`.
    have h30 : r3 < r0 := by omega
    have ha7 : r3 ≤ 7 := by omega
    let HFT : BipGraph r3 r0 := fun y x => HF x y
    have hHall : ∀ J : Fin r3 → Prop, cardPred r3 J ≤ cardPred r0 (bipNbhd HFT J) := by
      intro J
      apply Classical.byContradiction; intro hlt
      let j := cardPred r3 J
      let m := cardPred r0 (bipNbhd HFT J)
      have hj1 : 1 ≤ j := by dsimp [j]; omega
      have hmj : m ≤ j - 1 := by dsimp [m, j]; omega
      -- `U_J = {u ∈ L_1 | F.pi u ∈ J}` has `|U_J| ≥ k * j + (j + t - r3)`.
      let UJ : Fin r1 → Prop := fun u => J (F.pi u)
      have hUJ_card : cardPred r1 UJ = sumFin (fun y : Fin r3 => if J y then cardPred r1 (fun u => F.pi u = y) else 0) := by
        rw [← sumFin_cardPred_fiber F.pi UJ]
        apply sumFin_congr; intro y
        by_cases hy : J y
        · simp only [hy, ite_true]
          apply cardPred_congr; intro u; exact ⟨fun h => h.2, fun h => ⟨by dsimp [UJ]; rw [h]; exact hy, h⟩⟩
        · simp only [hy, ite_false]
          exact (cardPred_eq_zero_iff _).mpr (fun u ⟨hu, hpi⟩ => hy (by dsimp [UJ] at hu; rw [← hpi]; exact hu))
      have hUJ_ge : k * j + (j + t - r3) ≤ cardPred r1 UJ := by
        rw [hUJ_card]
        exact sumFin_ge_q_mul_add_excess (fun y : Fin r3 => cardPred r1 (fun u => F.pi u = y)) k t
          (fun y => F.fiber_lo y) (by
            have : cardPred r3 (fun y => k + 1 ≤ cardPred r1 (fun u => F.pi u = y)) = cardPred r3 F.bigSet := by
              apply cardPred_congr; intro y
              have hlo := F.fiber_lo y; have hhi := F.fiber_hi y
              dsimp [N123Flow.bigSet, k]; omega
            rw [this, hbig_card]; exact Nat.le_refl t)
          J
      -- Every `x ∈ L_0 \ Γ_{HFT}(J)` has `Γ_{01}(x) ⊆ L_1 \ U_J`, so NMP gives `r0 * |U_J| ≤ r1 * m`.
      let compX : Fin r0 → Prop := fun x => ¬ bipNbhd HFT J x
      have hnb_disj : ∀ u : Fin r1, bipNbhd (P.layer 0 1) compX u → ¬ UJ u := by
        rintro u ⟨x, hx, hxu⟩ huJ
        exact hx ⟨F.pi u, huJ, u, hxu, rfl⟩
      have hnb_le : cardPred r1 (bipNbhd (P.layer 0 1) compX) + cardPred r1 UJ ≤ r1 := by
        have h1 : cardPred r1 (bipNbhd (P.layer 0 1) compX) ≤ cardPred r1 (fun u => ¬ UJ u) :=
          cardPred_mono _ _ hnb_disj
        have h2 := cardPred_compl UJ
        omega
      have hcomp_card : cardPred r0 compX + m = r0 := by
        have h := cardPred_compl (bipNbhd HFT J)
        dsimp [compX, m]; omega
      have hnmp : r1 * cardPred r0 compX ≤ r0 * cardPred r1 (bipNbhd (P.layer 0 1) compX) :=
        hNMP.layer_nmp (i := 0) (j := 1) (by decide) compX
      have hcomb : r0 * cardPred r1 UJ ≤ r1 * m := by
        have h1 : r1 * cardPred r0 compX + r1 * m = r1 * r0 := by
          rw [← Nat.mul_add, hcomp_card]
        have h2 : r0 * cardPred r1 (bipNbhd (P.layer 0 1) compX) + r0 * cardPred r1 UJ ≤ r0 * r1 := by
          rw [← Nat.mul_add]; exact Nat.mul_le_mul_left r0 hnb_le
        rw [Nat.mul_comm r0 r1] at h2; omega
      have hcomb2 : r0 * (k * j + (j + t - r3)) ≤ r1 * (j - 1) :=
        Nat.le_trans (Nat.mul_le_mul_left r0 hUJ_ge) (Nat.le_trans hcomb (Nat.mul_le_mul_left r1 hmj))
      -- Show `r1 * (j - 1) < r0 * (k * j + (j + t - r3))` via `j^2 - r3 * j + 2 * r3 > 0`!
      have hq := quad_bound_le7 r3 j hr3 ha7
      have hr3_j : r3 * (j - 1) + r3 = r3 * j := by
        rw [← Nat.mul_succ]; congr 1; omega
      have hj_j : j * (j - 1) + j = j * j := by
        rw [← Nat.mul_succ]; congr 1; omega
      have hstrict : r1 * (j - 1) < r0 * (k * j + (j + t - r3)) := by
        have hkj : k * r3 * (j - 1) + j + r3 ≤ r0 * (k * j) := by
          have h1 : (r3 + 1) * j ≤ r0 * j := Nat.mul_le_mul_right j (by omega)
          have h3 : (r3 + 1) * j = r3 * j + j := by rw [Nat.add_mul, Nat.one_mul]
          have h4 : r3 * (j - 1) + j + r3 ≤ r0 * j := by omega
          have h5 := Nat.mul_le_mul_left k h4
          rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc k r3 (j - 1), ← Nat.mul_assoc k r0 j, Nat.mul_comm k r0, Nat.mul_assoc r0 k j] at h5
          have hk_j : j ≤ k * j := Nat.le_mul_of_pos_left j hk1
          have hk_r3 : r3 ≤ k * r3 := Nat.le_mul_of_pos_left r3 hk1
          omega
        rw [hdiv, Nat.add_mul, Nat.mul_add]
        by_cases hjtr : j + t ≤ r3
        · have h1 : t * (j - 1) ≤ (r3 - j) * (j - 1) := Nat.mul_le_mul_right (j - 1) (by omega)
          have h2 : (r3 - j) * (j - 1) + j * (j - 1) = r3 * (j - 1) := by
            rw [← Nat.add_mul]; congr 1; omega
          omega
        · have hjle : j ≤ r3 := cardPred_le_n r3 J
          have h1 : (r3 + 1) * (j + t - r3) ≤ r0 * (j + t - r3) := Nat.mul_le_mul_right _ (by omega)
          have h3 : t * (j - 1) + j * (j - 1) = (r3 + (j + t - r3)) * (j - 1) := by
            rw [← Nat.add_mul]; congr 1; omega
          have h4 : (r3 + (j + t - r3)) * (j - 1) = r3 * (j - 1) + (j + t - r3) * (j - 1) := Nat.add_mul _ _ _
          have h5 : (j + t - r3) * (j - 1) ≤ (j + t - r3) * (r3 + 1) := Nat.mul_le_mul_left _ (by omega)
          rw [Nat.mul_comm (j + t - r3) (r3 + 1)] at h5
          omega
      omega
    rcases hall_marriage HFT hHall with ⟨σ, hσ_inj, hσ_edge⟩
    let uY : Fin r3 → Fin r1 := fun y => Classical.choose (hσ_edge y)
    have huY_edge : ∀ y, P.layer 0 1 (σ y) (uY y) := fun y => (Classical.choose_spec (hσ_edge y)).1
    have huY_pi : ∀ y, F.pi (uY y) = y := fun y => (Classical.choose_spec (hσ_edge y)).2
    have huY_inj : ∀ y₁ y₂, uY y₁ = uY y₂ → y₁ = y₂ := fun y₁ y₂ h => by
      rw [← huY_pi y₁, ← huY_pi y₂, h]
    -- Also get an `L_0`-saturating matching `f01 : Fin r0 ↪ Fin r1` of `G_{01}` by Hall + NMP.
    have hHall01 : ∀ S : Fin r0 → Prop, cardPred r0 S ≤ cardPred r1 (bipNbhd (P.layer 0 1) S) := by
      intro S
      have h := hNMP.layer_nmp (i := 0) (j := 1) (by decide) S
      have h1 : r0 * cardPred r0 S ≤ r1 * cardPred r0 S := Nat.mul_le_mul_right _ (by omega)
      exact Nat.le_of_mul_le_mul_left (Nat.le_trans h1 h) hr0
    rcases hall_marriage (P.layer 0 1) hHall01 with ⟨f01, hf01_inj, hf01_edge⟩
    rcases mendelsohn_dulmage_sat (P.layer 0 1) f01 hf01_inj hf01_edge σ uY hσ_inj huY_inj huY_edge with
      ⟨N2, hN2_inj, hN2_edge, hN2_cov⟩
    exact hasNesting_of_r3_lt_r0 P F uY huY_pi N2 hN2_inj hN2_edge hN2_cov

/-! ## Part 4: Proposition 1 (`prop:unpadded`) -/

/-- **Proposition 1 (`prop:unpadded`):** Every finite graded, rank-unimodal rank-3 NMP poset
    `P ∈ NM(r0, r1, r2, r3)` with `r0 ≠ r3` and `min(r0, r3) ≤ 7` is nested. -/
theorem prop_unpadded {r0 r1 r2 r3 : Nat}
    (P : GradedPoset 3 (rank3Vec r0 r1 r2 r3)) (hNMP : HasNMP P)
    (hU : IsRankUnimodal (rank3Vec r0 r1 r2 r3))
    (hne : r0 ≠ r3) (hmin7 : min r0 r3 ≤ 7)
    (hAG : AndersonGriggsHyp) (hWang : WangRank2Hyp) :
    HasNesting P := by
  have hsym_eq : ∀ {a b : Nat} (Q : GradedPoset 3 (rank3Vec a b b a)),
      HasNMP Q → a ≤ b → HasNesting Q := by
    intro a b Q hNQ hab
    apply hAG.apply Q hNQ
    · refine ⟨⟨1, by omega⟩, ?_, ?_⟩
      · intro ⟨i, hi⟩ ⟨j, hj⟩ hij hjm
        change i ≤ j at hij; change j ≤ 1 at hjm
        match i, j with
        | 0, 0 | 1, 1 => exact Nat.le_refl _
        | 0, 1 => exact hab
        | 1, 0 | _, 2 | _, 3 | 2, _ | 3, _ | _ + 4, _ | _, _ + 4 => omega
      · intro ⟨i, hi⟩ ⟨j, hj⟩ hmi hij
        change 1 ≤ i at hmi; change i ≤ j at hij
        match i, j with
        | 1, 1 | 2, 2 | 3, 3 => exact Nat.le_refl _
        | 1, 2 => exact Nat.le_refl _
        | 1, 3 | 2, 3 => exact hab
        | 0, _ | _, 0 | 2, 1 | 3, 1 | 3, 2 | _ + 4, _ | _, _ + 4 => omega
    · intro ⟨i, hi⟩
      match i with
      | 0 | 1 | 2 | 3 => rfl
  have hpad_eq01 : ∀ {x0 x1 x2 x3 : Nat} (Q : GradedPoset 3 (rank3Vec x0 x1 x2 x3)),
      HasNMP Q → x0 ≤ x1 → x1 ≤ x2 → x1 ≤ x3 →
      IsRankUnimodal (rank3Vec x1 x1 x2 x3) → HasNesting Q := by
    intro x0 x1 x2 x3 Q hNQ h01 h12 h13 hU'
    exact rank3_pad_bottom_to x1 Q hNQ h01 (Nat.le_refl x1) h12 h13
      (fun Q' hNQ' => rank3_contract_01_eq Q' hNQ' hU' hWang)
  have hU_of_peak2 : ∀ (x0 x1 x2 x3 : Nat), x0 ≤ x1 → x1 ≤ x2 → x3 ≤ x2 →
      IsRankUnimodal (rank3Vec x0 x1 x2 x3) := fun x0 x1 x2 x3 h01 h12 h32 => by
    refine ⟨⟨2, by omega⟩, ?_, ?_⟩
    · intro ⟨i, hi⟩ ⟨j, hj⟩ hij hjm
      change i ≤ j at hij; change j ≤ 2 at hjm
      match i, j with
      | 0, 0 | 1, 1 | 2, 2 => exact Nat.le_refl _
      | 0, 1 => dsimp [rank3Vec]; omega
      | 0, 2 => dsimp [rank3Vec]; omega
      | 1, 2 => dsimp [rank3Vec]; omega
      | 1, 0 | 2, 0 | 2, 1 | _, 3 | 3, _ | _ + 4, _ | _, _ + 4 => omega
    · intro ⟨i, hi⟩ ⟨j, hj⟩ hmi hij
      change 2 ≤ i at hmi; change i ≤ j at hij
      match i, j with
      | 2, 2 | 3, 3 => exact Nat.le_refl _
      | 2, 3 => dsimp [rank3Vec]; omega
      | 0, _ | 1, _ | _, 0 | _, 1 | 3, 2 | _ + 4, _ | _, _ + 4 => omega
  have htrans : ∀ {a0 a1 a2 a3 b0 b1 b2 b3 : Nat}, a0 = b0 → a1 = b1 → a2 = b2 → a3 = b3 →
      (Q : GradedPoset 3 (rank3Vec a0 a1 a2 a3)) → HasNMP Q →
      (∀ Q' : GradedPoset 3 (rank3Vec b0 b1 b2 b3), HasNMP Q' → HasNesting Q') → HasNesting Q := by
    intro a0 a1 a2 a3 b0 b1 b2 b3 h0 h1 h2 h3 Q hNQ hfn
    subst h0; subst h1; subst h2; subst h3; exact hfn Q hNQ
  rcases hU with ⟨⟨m, hm⟩, hinc, hdec⟩
  match m with
  | 0 =>
    have h01 : r1 ≤ r0 := hdec 0 1 (by dsimp [Fin.le_def]; omega) (by dsimp [Fin.le_def]; omega)
    have h12 : r2 ≤ r1 := hdec 1 2 (by dsimp [Fin.le_def]; omega) (by dsimp [Fin.le_def]; omega)
    have h23 : r3 ≤ r2 := hdec 2 3 (by dsimp [Fin.le_def]; omega) (by dsimp [Fin.le_def]; omega)
    exact rank3_dual_nest P hNMP (fun Pd hNd => rank3_monotone_nested Pd hNd h23 h12 h01)
  | 3 =>
    have h01 : r0 ≤ r1 := hinc 0 1 (by dsimp [Fin.le_def]; omega) (by dsimp [Fin.le_def]; omega)
    have h12 : r1 ≤ r2 := hinc 1 2 (by dsimp [Fin.le_def]; omega) (by dsimp [Fin.le_def]; omega)
    have h23 : r2 ≤ r3 := hinc 2 3 (by dsimp [Fin.le_def]; omega) (by dsimp [Fin.le_def]; omega)
    exact rank3_monotone_nested P hNMP h01 h12 h23
  | 1 =>
    have h01 : r0 ≤ r1 := hinc 0 1 (by dsimp [Fin.le_def]; omega) (by dsimp [Fin.le_def]; omega)
    have h21 : r2 ≤ r1 := hdec 1 2 (by dsimp [Fin.le_def]; omega) (by dsimp [Fin.le_def]; omega)
    have h32 : r3 ≤ r2 := hdec 2 3 (by dsimp [Fin.le_def]; omega) (by dsimp [Fin.le_def]; omega)
    by_cases h20 : r2 ≤ r0
    · exact rank3_dual_nest P hNMP (fun Pd hNd =>
        hpad_eq01 Pd hNd h32 h21 h20 (hU_of_peak2 r2 r2 r1 r0 (Nat.le_refl _) h21 h01))
    · by_cases h32_eq : r3 = r2
      · exact rank3_dual_nest P hNMP (fun Pd hNd =>
          htrans h32_eq rfl rfl rfl Pd hNd (fun Q' hNQ' =>
            rank3_contract_01_eq Q' hNQ' (hU_of_peak2 r2 r2 r1 r0 (Nat.le_refl _) h21 h01) hWang))
      · by_cases h12_eq : r1 = r2
        · by_cases h03 : r0 ≤ r3
          · exact rank3_pad_bottom P hNMP h03 (by omega) (by omega) (fun Q' hNQ' =>
              htrans rfl h12_eq rfl rfl Q' hNQ' (fun Q'' hNQ'' => hsym_eq Q'' hNQ'' (by omega)))
          · exact rank3_dual_nest P hNMP (fun Pd hNd =>
              rank3_pad_bottom Pd hNd (by omega) (by omega) (by omega) (fun Q' hNQ' =>
                htrans rfl rfl h12_eq rfl Q' hNQ' (fun Q'' hNQ'' => hsym_eq Q'' hNQ'' (by omega))))
        · -- Strict core via poset dual: `NM(r3, r2, r1, r0)` with `r3, r0 < r2 < r1`!
          exact rank3_dual_nest P hNMP (fun Pd hNd =>
            prop_unpadded_core Pd hNd (by omega) (by omega) (by omega) (by omega) (by omega))
  | 2 =>
    have h01 : r0 ≤ r1 := hinc 0 1 (by dsimp [Fin.le_def]; omega) (by dsimp [Fin.le_def]; omega)
    have h12 : r1 ≤ r2 := hinc 1 2 (by dsimp [Fin.le_def]; omega) (by dsimp [Fin.le_def]; omega)
    have h32 : r3 ≤ r2 := hdec 2 3 (by dsimp [Fin.le_def]; omega) (by dsimp [Fin.le_def]; omega)
    by_cases h13 : r1 ≤ r3
    · exact hpad_eq01 P hNMP h01 h12 h13 (hU_of_peak2 r1 r1 r2 r3 (Nat.le_refl _) h12 h32)
    · by_cases h01_eq : r0 = r1
      · exact htrans h01_eq rfl rfl rfl P hNMP (fun Q' hNQ' =>
          rank3_contract_01_eq Q' hNQ' (hU_of_peak2 r1 r1 r2 r3 (Nat.le_refl _) h12 h32) hWang)
      · by_cases h12_eq : r1 = r2
        · by_cases h03 : r0 ≤ r3
          · exact rank3_pad_bottom P hNMP h03 (by omega) (by omega) (fun Q' hNQ' =>
              htrans rfl h12_eq rfl rfl Q' hNQ' (fun Q'' hNQ'' => hsym_eq Q'' hNQ'' (by omega)))
          · exact rank3_dual_nest P hNMP (fun Pd hNd =>
              rank3_pad_bottom Pd hNd (by omega) (by omega) (by omega) (fun Q' hNQ' =>
                htrans rfl rfl h12_eq rfl Q' hNQ' (fun Q'' hNQ'' => hsym_eq Q'' hNQ'' (by omega))))
        · exact prop_unpadded_core P hNMP (by omega) (by omega) (by omega) hne hmin7

end Griggs
