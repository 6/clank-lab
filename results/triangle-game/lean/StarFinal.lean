import StarMain

/-!
# The choice of the constants, and the theorems for large `n`
-/

namespace StarTwins

open Finset PlainGame
open SmallHeavy hiding Params State Turn Run exists_turn partners
open scoped Classical

/-- The parameters: `q = ⌈√(β n)⌉`, `e = ⌈η q⌉`, `θ = η / 2`, and the exponents that keep the rows at most
`μ q²` and the rectangles at most `ε q⁴`. -/
noncomputable def par (β η μ ε : ℝ) (n : ℕ) : Params :=
  ⟨⌈√(β * n)⌉₊, ⌈η * ⌈√(β * n)⌉₊⌉₊, η / 2, 4 * Real.log (2 * n) / (μ * (⌈√(β * n)⌉₊ : ℝ) ^ 2),
    (4 * Real.log (2 * n) + n * Real.log 4) / (ε * (⌈√(β * n)⌉₊ : ℝ) ^ 4)⟩

/-- What is needed of `n`; `M` is any number. -/
lemma large {β η μ ε : ℝ} (hβ : 2 < β) (hη : 0 < η) (hη1 : η ≤ 1) (hμ : 0 < μ) (hε : 0 < ε) (M : ℝ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 1 ≤ n ∧ M ≤ (par β η μ ε n).q ∧ β * n ≤ ((par β η μ ε n).q : ℝ) ^ 2 ∧
      ((par β η μ ε n).q : ℝ) ^ 2 ≤ 2 * β * n ∧ ((par β η μ ε n).e : ℝ) ≤ 2 * η * (par β η μ ε n).q ∧
      Fits (par β η μ ε n) (η / (2 * (par β η μ ε n).q)) ∧
      ∀ (N : ℕ) (S : ℕ → State (Fin n)) (u v : ℕ → Fin n), Run (par β η μ ε n) N S u v → ∀ t ≤ N,
        (∀ r, ((S t).queue (.inl r) : ℝ) ≤ μ * ((par β η μ ε n).q : ℝ) ^ 2) ∧
        ∀ R, ((S t).queue (.inr R) : ℝ) ≤ ε * ((par β η μ ε n).q : ℝ) ^ 4 := by
  have hβ0 : 0 < β := by linarith
  set ξ := min (η * μ / 8) (1 / 8) with hξ
  have hξ0 : 0 < ξ := lt_min (by positivity) (by norm_num)
  obtain ⟨n₁, hn₁⟩ := Balancing.smallness_eventually (ε := 1) (C := √β + 1) one_pos hξ0
  set M' := max (max M 3) (max (1 / η) (3 / (η * ε))) with hM'
  refine ⟨max (max n₁ 1) ⌈M' ^ 2 / β⌉₊, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hsmall := hn₁ n ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
  have hbig : M' ^ 2 / β ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  simp only [par]
  have hq1 : √(β * n) ≤ ⌈√(β * (n : ℝ))⌉₊ := Nat.le_ceil _
  have hq2 : (⌈√(β * (n : ℝ))⌉₊ : ℝ) ≤ √(β * n) + 1 := (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
  generalize ⌈√(β * (n : ℝ))⌉₊ = q at *
  have hsM : M' ≤ √(β * n) := by
    refine Real.le_sqrt_of_sq_le ?_
    have := (div_le_iff₀ hβ0).1 hbig
    linarith
  have hs3 : 3 ≤ √(β * n) := ((le_max_right _ _).trans (le_max_left _ _)).trans hsM
  have hsq : √(β * n) ^ 2 = β * n := Real.sq_sqrt (by positivity)
  have hMq : M' ≤ q := hsM.trans hq1
  have hq3 : (3 : ℝ) ≤ q := hs3.trans hq1
  have hq0 : (0 : ℝ) < q := by linarith
  have hq1' : 1 ≤ q := by exact_mod_cast hq0
  have hqn : β * n ≤ (q : ℝ) ^ 2 := (Real.sqrt_le_left hq0.le).1 hq1
  have hηq : 1 ≤ η * q := by
    have : 1 / η ≤ q := ((le_max_left _ _).trans (le_max_right _ _)).trans hMq
    have := (div_le_iff₀ hη).1 this
    linarith
  have hεq : 3 ≤ η * ε * q := by
    have : 3 / (η * ε) ≤ q := ((le_max_right _ _).trans (le_max_right _ _)).trans hMq
    have := (div_le_iff₀ (by positivity)).1 this
    linarith
  have hlog : 0 < Real.log (2 * (n : ℝ)) := Real.log_pos (by linarith)
  have hnq : 2 * (n : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  have hlq : Real.log (2 * (n : ℝ)) ≤ ξ * q := by
    have h1 : (q : ℝ) ≤ (√β + 1) * √n := by
      rw [Real.sqrt_mul hβ0.le] at hq2
      have := Real.one_le_sqrt.2 hnR
      linarith
    have h2 := hsmall q h1
    unfold Balancing.lam at h2
    rw [one_mul, div_mul_eq_mul_div, div_le_iff₀ (by linarith)] at h2
    have h3 : ξ * n ≤ ξ * q * q := by nlinarith
    exact le_of_mul_le_mul_right (h2.trans h3) hq0
  have x1 : ξ * q ≤ η * μ / 8 * q := mul_le_mul_of_nonneg_right (min_le_left _ _) hq0.le
  have x2 : ξ * q ≤ 1 / 8 * q := mul_le_mul_of_nonneg_right (min_le_right _ _) hq0.le
  have hl4 : Real.log 4 ≤ 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  have hl40 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hfit : Fits ⟨q, ⌈η * (q : ℝ)⌉₊, η / 2, 4 * Real.log (2 * n) / (μ * (q : ℝ) ^ 2),
      (4 * Real.log (2 * n) + n * Real.log 4) / (ε * (q : ℝ) ^ 4)⟩ (η / (2 * q)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hq1', ?_, ?_⟩ <;> dsimp only
    · positivity
    · positivity
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc 4 * Real.log (2 * n) * (2 * q) = 8 * Real.log (2 * n) * q := by ring
        _ ≤ 8 * (η * μ / 8 * q) * q := by gcongr; linarith
        _ = _ := by ring
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 4 * Real.log (2 * n) + n * Real.log 4 ≤ 3 / 2 * (q : ℝ) ^ 2 := by nlinarith
      calc _ ≤ 3 / 2 * (q : ℝ) ^ 2 * (2 * q) := by gcongr
        _ = 3 * (q : ℝ) ^ 3 := by ring
        _ ≤ η * ε * q * (q : ℝ) ^ 3 := by gcongr
        _ = _ := by ring
    · positivity
    · linarith
    · have : η / (2 * q) * q = η / 2 := by field_simp
      rw [this]; linarith
    · have : η / 2 * q + η / (2 * q) * q * q = η * q := by field_simp; ring
      rw [this]; exact Nat.le_ceil _
  refine ⟨hn1, (((le_max_left _ _).trans (le_max_left _ _)).trans hMq), hqn, ?_, ?_, hfit,
    fun N S u v h t ht => ⟨fun r => ?_, fun R => ?_⟩⟩
  · nlinarith
  · have := (Nat.ceil_lt_add_one (show 0 ≤ η * q by positivity)).le
    linarith
  · refine (h.row_le hfit (by simpa using hn1) ht r).trans_eq ?_
    rw [Fintype.card_fin]; field_simp
  · refine (h.rect_le hfit (by simpa using hn1) ht R).trans_eq ?_
    rw [Fintype.card_fin]; field_simp

/-- **Theorem PS2.** For `η, ε, c₀ > 0` there are parameters of rule R+D with bias
`q = ⌈√(β n)⌉` such that for large `n`, in every run and for every interval of turns with `c ≥ c₀ q`: the claims
inside a test number at least `(1 - η) Σ c`, summed over Maker's pairs in the test, minus `ε n` for a row and
minus `ε n²` for a rectangle. -/
theorem ps2 {β η ε c₀ : ℝ} (hβ : 2 < β) (hη : 0 < η) (hε : 0 < ε) (hc₀ : 0 < c₀) :
    ∃ p : ℕ → Params, ∃ n₀ : ℕ, ∀ n ≥ n₀, (p n).q = ⌈√(β * n)⌉₊ ∧ 0 < (p n).th ∧
      ∀ (N : ℕ) (S : ℕ → State (Fin n)) (u v : ℕ → Fin n), Run (p n) N S u v → ∀ a b, a ≤ b → b ≤ N →
        (∀ t ∈ Ico a b, c₀ * (p n).q ≤ left (p n) (S t).toPos (u t) (v t)) → ∀ τ,
          (1 - η) * ∑ t ∈ Ico a b, (if Has (S t).free τ (u t) (v t) then
              (left (p n) (S t).toPos (u t) (v t) : ℝ) else 0) ≤
            ∑ t ∈ Ico a b, (claimed (S t) (S (t + 1)) (u t) (v t) τ : ℝ) +
              Sum.elim (fun _ => ε * n) (fun _ => ε * (n : ℝ) ^ 2) τ := by
  have hβ0 : 0 < β := by linarith
  set η' := min (η * c₀ / 2) 1 with hη'
  have hη'0 : 0 < η' := lt_min (by positivity) one_pos
  obtain ⟨n₀, hn₀⟩ := large hβ hη'0 (min_le_right _ _) (show 0 < ε / (2 * β) by positivity)
    (show 0 < ε / (2 * β) ^ 2 by positivity) 1
  refine ⟨par β η' (ε / (2 * β)) (ε / (2 * β) ^ 2), n₀, fun n hn => ⟨rfl, by simp only [par]; positivity, ?_⟩⟩
  obtain ⟨-, q0, -, q2, q3, -, q5⟩ := hn₀ n hn
  generalize par β η' (ε / (2 * β)) (ε / (2 * β) ^ 2) n = p at *
  intro N S u v h a b hab hb hc τ
  have h1 := (Nat.cast_le (α := ℝ)).2 (h.claims_ge τ hab hb)
  push_cast at h1
  have h2 : (1 - η) * ∑ t ∈ Ico a b, (if Has (S t).free τ (u t) (v t) then
      (left p (S t).toPos (u t) (v t) : ℝ) else 0) ≤ ∑ t ∈ Ico a b, (if Has (S t).free τ (u t) (v t) then
        ((left p (S t).toPos (u t) (v t) - p.e : ℕ) : ℝ) else 0) := by
    rw [mul_sum]
    refine sum_le_sum fun t ht => ?_
    split_ifs
    · have h3 := hc t ht
      have h4 : (left p (S t).toPos (u t) (v t) : ℝ) ≤ (left p (S t).toPos (u t) (v t) - p.e : ℕ) + p.e := by
        exact_mod_cast (by omega)
      have h5 : η' * p.q ≤ η * c₀ / 2 * p.q := mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
      have h6 := mul_le_mul_of_nonneg_left h3 hη.le
      linarith
    · simp
  have h3 : ((S b).queue τ : ℝ) ≤ Sum.elim (fun _ => ε * n) (fun _ => ε * (n : ℝ) ^ 2) τ := by
    obtain ⟨r1, r2⟩ := q5 N S u v h b hb
    rcases τ with r | R
    · refine (r1 r).trans ?_
      calc ε / (2 * β) * (p.q : ℝ) ^ 2 ≤ ε / (2 * β) * (2 * β * n) := by gcongr
        _ = ε * n := by field_simp
    · refine (r2 R).trans ?_
      calc ε / (2 * β) ^ 2 * (p.q : ℝ) ^ 4 = ε / (2 * β) ^ 2 * ((p.q : ℝ) ^ 2) ^ 2 := by ring
        _ ≤ ε / (2 * β) ^ 2 * (2 * β * n) ^ 2 := by gcongr
        _ = ε * (n : ℝ) ^ 2 := by field_simp
  linarith

/-- There is a `k` with `C (k + 2)² ≤ 2^k`. -/
lemma exists_pow (C : ℝ) (hC : 0 < C) : ∃ k : ℕ, C * ((k : ℝ) + 2) ^ 2 ≤ 2 ^ k := by
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt 2 (show (1 : ℝ) < 2 by norm_num)
  have h2 := (h1.eventually (gt_mem_nhds (show 0 < 1 / (4 * C) by positivity))).and
    (Filter.eventually_ge_atTop 2)
  obtain ⟨m, h3, h4⟩ := h2.exists
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h4
  refine ⟨k, ?_⟩
  rw [div_lt_div_iff₀ (by positivity) (by positivity), pow_add] at h3
  push_cast at h3
  linarith

/-- **PS1 and SW2 together:** in a run that is tame at all times, no free pair ever has `T > (1 - a / 64) q`. -/
lemma room {n N k g D : ℕ} {S : ℕ → State (Fin n)} {u v : ℕ → Fin n} {p : Params} {κ a K Y Z : ℝ}
    (h : Run p N S u v) (hp : Fits p κ) (hsm : Run.Small p n a K Y Z)
    (hY : ∀ t ≤ N, ∀ r, ((S t).queue (.inl r) : ℝ) ≤ Y)
    (hZ : ∀ t ≤ N, ∀ R, ((S t).queue (.inr R) : ℝ) ≤ Z)
    (hD : D ≤ ⌊p.th * (a / 64 * p.q) / 2⌋₊) (hk : (p.q : ℝ) ^ 3 ≤ 2 ^ k * (g * (g * D)))
    (hg : (3 * k + 7 : ℝ) * g + (k + 2) ≤ 3 / 64 * a * p.q) (hK : K ≤ (g * D : ℝ) / 2)
    (ht : ∀ t ≤ N, Run.RTame S u v ((1 - a / 16) * p.q) K (a / 256) (a / 8 * (p.q : ℝ) ^ 2) (a / 4 * p.q) p t) :
    ∀ t ≤ N, ∀ x y, (S t).free.Adj x y → (numThreats (S t).toPos x y : ℝ) ≤ (1 - a / 64) * p.q := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro htN x y hxy
    by_contra hT
    have q0 : (0 : ℝ) < p.q := by linarith [hsm.q0]
    have a0 := hsm.a0
    have hr := h.prefix_run htN
    have hcl : ∀ r < t, a / 64 * p.q ≤ Run.cl p S u v r := by
      intro r hr'
      have h1 := ih r hr' (by omega) _ _ (h.turn r (by omega)).free_uv
      have h2 : (p.q : ℝ) ≤ Run.cl p S u v r + numThreats (S r).toPos (u r) (v r) := by
        unfold Run.cl left
        exact_mod_cast (by omega)
      linarith
    have hD' : ∀ r < t, D ≤ direct p (Run.cl p S u v r) := by
      intro r hr'
      refine hD.trans (Nat.floor_le_floor ?_)
      have := mul_le_mul_of_nonneg_left (hcl r hr') hp.th0
      linarith
    have hN : t < 2 ^ k * (g * (g * D)) := by
      have h1 := (Nat.cast_le (α := ℝ)).2 (hr.turns_le hp)
      rw [Fintype.card_fin] at h1
      push_cast at h1
      have hn := hsm.hn
      have q1 := hsm.q0
      have h2 : (n : ℝ) ^ 2 ≤ ((p.q : ℝ) ^ 2 / 2) ^ 2 := by
        refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 2
        have : 0 ≤ a * (p.q : ℝ) ^ 2 := by positivity
        linarith
      have h3 : (t : ℝ) * (p.q + 1) < (p.q : ℝ) ^ 3 * (p.q + 1) := by
        have e1 : (p.q : ℝ) ≤ (p.q : ℝ) ^ 3 := le_self_pow₀ q1 (by norm_num)
        have e2 : 0 < (p.q : ℝ) ^ 4 := by positivity
        nlinarith
      have h4 := lt_of_mul_lt_mul_right h3 (by linarith)
      exact_mod_cast h4.trans_le hk
    have a1 := hsm.a1
    obtain ⟨r, hr1, z, hz⟩ := hr.ps1 (l := ⌈(1 - a / 16) * (p.q : ℝ)⌉₊) hD' hN hxy (by
      have h1 := (Nat.ceil_lt_add_one (show 0 ≤ (1 - a / 16) * (p.q : ℝ) from
        mul_nonneg (by linarith) q0.le)).le
      have h2 : ((⌈(1 - a / 16) * (p.q : ℝ)⌉₊ + (k + 1) * (3 * g + 1) + 4 * g : ℕ) : ℝ) ≤ Run.T S t x y := by
        push_cast
        unfold Run.T
        push Not at hT
        nlinarith
      exact_mod_cast h2)
    refine h.sw2_large (hr1.trans htN) (by rwa [Fintype.card_fin]) (fun r' h1 => hcl r' (by omega)) hY hZ z ?_
      (ht r (hr1.trans htN))
    refine hK.trans (le_trans ?_ (Nat.cast_le.2 (hz.trans (card_le_card fun w hw => ?_))))
    · have : g * D ≤ 2 * ((g * D + 1) / 2) := by omega
      have := (Nat.cast_le (α := ℝ)).2 this
      push_cast at this ⊢
      linarith
    · obtain ⟨-, h1, h2⟩ := mem_filter.1 hw
      exact mem_filter.2 ⟨mem_univ _, h1, (Nat.le_ceil _).trans (Nat.cast_le.2 h2)⟩

set_option maxHeartbeats 800000 in
/-- **Theorems PS1 and SW2 (ii) for the plain game, with the strategy written out.** Let `β > 2` and
`a = 1 - 2 / β`. There are `l, η, μ, ε > 0` such that for `n` large the strategy `rule` with the parameters
`par β η μ ε n` (bias `q = ⌈√(β n)⌉`) obeys the rules, and against it Maker has no triangle after any legal
play that was `Tame` after each of his pairs. -/
theorem star_rule {β : ℝ} (hβ : 2 < β) : ∃ l > 0, ∃ η > 0, ∃ μ > 0, ∃ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ p, p = par β η μ ε n → Obeys p.q (rule (V := Fin n) p) ∧ ∀ h, Legal (rule (V := Fin n) p) h →
      (∀ h', h' <:+ h → Tame (rule p) p.q ((1 - (1 - 2 / β) / 16) * p.q) (l * n) ((1 - 2 / β) / 256)
        ((1 - 2 / β) / 8 * (p.q : ℝ) ^ 2) ((1 - 2 / β) / 4 * p.q) h') →
      (after (rule p) h).maker.CliqueFree 3 := by
  have hβ0 : 0 < β := by linarith
  have h2β : 0 < 2 / β := by positivity
  have h2β1 : 2 / β < 1 := (div_lt_one hβ0).2 hβ
  set a := 1 - 2 / β with ha
  have a0 : 0 < a := by linarith
  have a1 : a < 1 := by linarith
  set η := a ^ 2 / 2 ^ 17 with hη
  have hη0 : 0 < η := by positivity
  have haa : a ^ 2 ≤ a := by nlinarith
  have hη1 : η ≤ 1 := by rw [hη]; linarith
  -- the number of direct claims at one end is about `2 δ q`
  set δ := η * a / 512 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨k, hk⟩ := exists_pow (2 ^ 16 / (a ^ 2 * δ)) (by positivity)
  set γ := a / (128 * (k + 2)) with hγ
  have hγ0 : 0 < γ := by positivity
  set l := γ * δ / 2 with hl
  have hl0 : 0 < l := by positivity
  set ε := min (a ^ 2 * l / (2 ^ 17 * β)) (a ^ 4 / 2 ^ 31) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  obtain ⟨n₀, hn₀⟩ := large hβ hη0 hη1 (show 0 < a ^ 2 / 2 ^ 12 by positivity) hε0
    (max (max 1 (8 / a)) (max (max (2 / γ) (1 / δ)) (64 * (k + 2) / a)))
  refine ⟨l, hl0, η, hη0, a ^ 2 / 2 ^ 12, by positivity, ε, hε0, n₀, fun n hn p hp => ?_⟩
  obtain ⟨n1, qM, q1, q2, q3, hfit, q5⟩ := hn₀ n hn
  have hth : p.th = η / 2 := by rw [hp]; rfl
  rw [← hp] at qM q1 q2 q3 hfit q5
  clear hp
  refine ⟨rule_obeys hfit, fun h hl' ht => ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, n1⟩⟩
  set q : ℝ := (p.q : ℝ) with hq
  have b1 : 1 ≤ q := ((le_max_left _ _).trans (le_max_left _ _)).trans qM
  have b2 : 8 / a ≤ q := ((le_max_right _ _).trans (le_max_left _ _)).trans qM
  have b3 : 2 / γ ≤ q := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans qM
  have b4 : 1 / δ ≤ q := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans qM
  have b5 : 64 * (k + 2) / a ≤ q := ((le_max_right _ _).trans (le_max_right _ _)).trans qM
  rw [div_le_iff₀ (by positivity)] at b2 b3 b4 b5
  have q0 : 0 < q := by linarith
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast n1
  set g := ⌊γ * q⌋₊ with hg
  have g1 : (g : ℝ) ≤ γ * q := Nat.floor_le (by positivity)
  have g2 : γ / 2 * q ≤ g := by have := Nat.lt_floor_add_one (γ * q); linarith
  set D := ⌊p.th * (a / 64 * q) / 2⌋₊ with hD
  have e1 : p.th * (a / 64 * q) / 2 = 2 * δ * q := by rw [hth, hδ]; ring
  have D2 : δ * q ≤ D := by
    have := Nat.lt_floor_add_one (p.th * (a / 64 * q) / 2)
    rw [← hD, e1] at this
    linarith
  have hgD : γ / 2 * q * (δ * q) ≤ g * D := by gcongr
  have hsm : Run.Small p n a (l * n) (a ^ 2 / 2 ^ 12 * q ^ 2) (ε * q ^ 4) := by
    refine ⟨a0, a1, by positivity, b1, ?_, ?_, le_rfl, by nlinarith, by positivity, ?_, ?_⟩
    · have : 2 * (n : ℝ) ≤ 2 / β * q ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hβ0]; linarith
      rw [← hq, ha]; linarith
    · rw [hη] at q3; linarith
    · rw [← hq]
      calc ε * q ^ 4 = ε * q ^ 2 * q ^ 2 := by ring
        _ ≤ a ^ 2 * l / (2 ^ 17 * β) * (2 * β * n) * q ^ 2 := by gcongr; exact min_le_left _ _
        _ = _ := by field_simp
    · rw [← hq]; gcongr; exact min_le_right _ _
  refine wins hfit (fun N S u v hrun hA x y hxy => ?_) h hl' ht
  have := room (k := k) (g := g) (D := D) hrun hfit hsm (fun t ht => (q5 N S u v hrun t ht).1)
    (fun t ht => (q5 N S u v hrun t ht).2) le_rfl ?_ ?_ ?_ hA N le_rfl x y hxy
  · have h2 : (numThreats (S N).toPos x y : ℝ) ≤ p.q := this.trans (by nlinarith)
    exact_mod_cast h2
  · rw [← hq]
    have h1 : 1 ≤ 2 ^ k * (γ / 2 * (γ / 2 * δ)) := by
      have : 2 ^ 16 / (a ^ 2 * δ) * ((k : ℝ) + 2) ^ 2 * (γ / 2 * (γ / 2 * δ)) = 1 := by
        rw [hγ]; field_simp; norm_num
      rw [← this]; gcongr
    calc q ^ 3 = 1 * q ^ 3 := (one_mul _).symm
      _ ≤ 2 ^ k * (γ / 2 * (γ / 2 * δ)) * q ^ 3 := by gcongr
      _ = 2 ^ k * (γ / 2 * q * (γ / 2 * q * (δ * q))) := by ring
      _ ≤ _ := by gcongr
  · rw [← hq]
    have h1 : (3 * k + 7 : ℝ) * g ≤ (3 * k + 7) * (γ * q) := by gcongr
    have h2 : (3 * k + 7 : ℝ) * γ ≤ a / 32 := by
      rw [hγ, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have h3 := mul_le_mul_of_nonneg_right h2 q0.le
    linarith
  · have h1 : 2 * (n : ℝ) ≤ q ^ 2 := by nlinarith
    have h2 : l * (2 * n) ≤ l * q ^ 2 := by gcongr
    have : γ / 2 * q * (δ * q) = l * q ^ 2 := by rw [hl]; ring
    linarith

/-- **Theorem SW2 (ii) for the plain game.** For `β > 2` there are `κ, θ', l > 0` such that for `n` large, in the
game on `n` vertices with bias `q = ⌈√(β n)⌉`, Breaker has a strategy that obeys the rules, and against it Maker
has no triangle after any legal play in which at every time every centre `x` was as in `Tame`: if at least `l n`
free partners `w` have `T(x, w) ≥ (1 - θ') q`, then all but a share `κ` of the edges `wz` with `z ∈ F(x)` have
`B_z ≤ (a / 8) q²` and all but a share `κ` of the `w` have `δ_w ≤ (a / 4) q`, where `a = 1 - 2 / β`. -/
theorem star {β : ℝ} (hβ : 2 < β) : ∃ κ > 0, ∃ θ' > 0, ∃ l > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ q : ℕ, q = ⌈√(β * n)⌉₊ →
    ∃ σ : Strategy (Fin n), Obeys q σ ∧ ∀ h, Legal σ h →
      (∀ h', h' <:+ h → Tame σ q ((1 - θ') * q) (l * n) κ ((1 - 2 / β) / 8 * (q : ℝ) ^ 2) ((1 - 2 / β) / 4 * q) h') →
      (after σ h).maker.CliqueFree 3 := by
  have h2 : 2 / β < 1 := (div_lt_one (by linarith)).2 hβ
  obtain ⟨l, hl, η, -, μ, -, ε, -, n₀, h⟩ := star_rule hβ
  refine ⟨(1 - 2 / β) / 256, by linarith, (1 - 2 / β) / 16, by linarith, l, hl, n₀, fun n hn q hq => ?_⟩
  obtain ⟨h1, h2⟩ := h n hn _ rfl
  subst hq
  exact ⟨rule (par β η μ ε n), h1, h2⟩

end StarTwins
