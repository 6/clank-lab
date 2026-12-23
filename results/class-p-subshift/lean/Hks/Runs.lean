import Hks.Language

/-! Bounded repetition. -/

namespace HKS.Proof
open HKS

theorem flatMap_len_ge {α β : Type} {φ : α → List β} {M : ℕ} (hm : ∀ l, M ≤ (φ l).length)
    (v : List α) : M * v.length ≤ (v.flatMap φ).length := by
  induction v with
  | nil => simp
  | cons l v ih =>
    have := hm l
    simp only [List.flatMap_cons, List.length_append, List.length_cons]; nlinarith

theorem flatMap_len_le {α β : Type} {φ : α → List β} {M : ℕ} (hm : ∀ l, (φ l).length ≤ M)
    (v : List α) : (v.flatMap φ).length ≤ M * v.length := by
  induction v with
  | nil => simp
  | cons l v ih =>
    have := hm l
    simp only [List.flatMap_cons, List.length_append, List.length_cons]; nlinarith

/-- A long run inside an image comes from a run of tiles. -/
theorem Local.run {β : Type} {C : List β → Prop} {φ : Y → List β} (L : Local φ C)
    (hM : ∀ l, (φ l).length ≤ 17) (v : List Y) (w : List β) (t : ℕ) (hw : w <:+: v.flatMap φ)
    (ht : 0 < t) (hp : w.HasPeriod t) (hl : t + 60 ≤ w.length) :
    ∃ r w' u t', w = r ++ w'.flatMap φ ++ u ∧ r.length ≤ 20 ∧ u.length ≤ 20 ∧ w' <:+: v ∧
      0 < t' ∧ w'.HasPeriod t' ∧ t' ≤ w'.length ∧
      (w'.take t').flatMap φ = (w.drop r.length).take t := by
  obtain ⟨b⟩ : Nonempty β := ⟨w[0]'(by omega)⟩
  let x : ℤ → β := fun k => w.getD k.toNat b
  have xw : seg x 0 w.length = w := by
    rw [seg_eq_list]; intro k hk; simp [x, hk]
  obtain ⟨y', x', κ, d, I, hx, h0, hy, b1, b2⟩ := embed L.ne x 0 w.length v (by rw [xw]; exact hw)
  rw [zero_add] at b1
  have m := I.strictMono L.ne
  have per : ∀ j, d ≤ j → j + t < d + w.length → x' j = x' (j + t) := by
    intro j h1 h2
    have e1 := hx (j - d) (by omega) (by omega)
    have e2 := hx (j - d + t) (by omega) (by omega)
    rw [show j - d + d = j by ring] at e1
    rw [show j - d + t + d = j + t by ring] at e2
    rw [← e1, ← e2]
    have := (List.hasPeriod_iff_getElem?.1 hp) (j - d).toNat (by omega)
    have q1 : (j - d + t).toNat = (j - d).toNat + t := by omega
    simp only [x, List.getD_eq_getElem?_getD, q1, this]
  have tr : ∀ p, d + 2 ≤ p → p + t + 2 ≤ d + w.length →
      ((∃ k, κ k = p) ↔ ∃ k, κ k = p + t) := by
    intro p h1 h2
    rw [L.cut _ _ _ I, L.cut _ _ _ I]
    have : seg x' (p - 2) 4 = seg x' (p + t - 2) 4 := by
      rw [seg_eq_iff]; intro k hk
      rw [per _ (by omega) (by omega)]; congr 1; ring
    rw [this]
  -- first and last visible cuts
  obtain ⟨k0', a1, a2⟩ := I.tile L.ne (d + 2)
  have s0 := I.step k0'
  have l0 := hM (y' k0')
  obtain ⟨k1, a3, a4⟩ := I.tile L.ne (d + w.length - 2)
  have s1 := I.step k1
  have l1 := hM (y' k1)
  obtain ⟨k0, hk0⟩ : ∃ k0, k0 = k0' + 1 := ⟨_, rfl⟩
  rw [← hk0] at a2 s0
  obtain ⟨k2, hk2⟩ := (tr (κ k0) (by omega) (by omega)).1 ⟨_, rfl⟩
  obtain ⟨k3, hk3⟩ := (tr (κ k1 - t) (by omega) (by omega)).2 ⟨k1, by ring⟩
  have o1 : k0 < k2 := m.lt_iff_lt.1 (by omega)
  have o2 : k0 ≤ k3 := m.le_iff_le.1 (by omega)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k3 - k0 by omega)
  have hk3' : k0 + n = k3 := by omega
  have ag := L.agree I I k0 k2 t n (by
    intro j h1 h2
    rw [hk3'] at h2
    exact per j (by omega) (by omega)) hk2 n le_rfl
  rw [hk3', hk3] at ag
  have e21 : k2 + n = k1 := m.injective (by rw [ag.1]; ring)
  obtain ⟨t', ht'⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k2 - k0 by omega)
  have hk0p : 0 ≤ k0 := by
    by_contra hneg
    have := m (show k0 < 0 by omega)
    omega
  have hk1p : k1 ≤ v.length := by
    by_contra hneg
    have := m (show (v.length : ℤ) < k1 by omega)
    omega
  obtain ⟨win1, win2⟩ := I.window k0 (t' + n)
  have q1 : k0 + ((t' + n : ℕ) : ℤ) = k1 := by push_cast; omega
  rw [q1] at win1
  obtain ⟨win3, win4⟩ := I.window k0 t'
  have q2 : k0 + (t' : ℤ) = k2 := by omega
  rw [q2] at win3
  obtain ⟨c0, hc0⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ κ k0 - d by omega)
  obtain ⟨c1, hc1⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ d + w.length - κ k1 by omega)
  have wx : ∀ (i q : ℕ), i + q ≤ w.length → (w.drop i).take q = seg x' (d + i) q := by
    intro i q hq
    have : seg x' d w.length = w := by
      rw [← xw, seg_length, seg_eq_iff]
      intro k hk
      rw [hx _ (by omega) (by omega)]; congr 1; ring
    conv_lhs => rw [← this]
    exact seg_sub x' d w.length i q hq
  have tl : ((seg y' k0 t').flatMap φ).length = t := by omega
  refine ⟨w.take c0, seg y' k0 (t' + n), w.drop (w.length - c1), t', ?_, ?_, ?_, ?_, by omega,
    ?_, by simp, ?_⟩
  · have hmid : (seg y' k0 (t' + n)).flatMap φ = (w.drop c0).take (w.length - c1 - c0) := by
      rw [wx _ _ (by omega), ← win2]
      congr 1
      · omega
      · omega
    rw [hmid]
    have : w.drop (w.length - c1) = (w.drop c0).drop (w.length - c1 - c0) := by
      rw [List.drop_drop]; congr 1; omega
    rw [this, List.append_assoc, List.take_append_drop, List.take_append_drop]
  · simp; omega
  · simp; omega
  · obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le hk0p
    have := seg_infix y' 0 v.length i (t' + n) (by omega)
    rw [hy, zero_add] at this
    rw [hi]; exact this
  · rw [List.hasPeriod_iff_getElem?]
    intro i hi
    rw [seg_length] at hi
    rw [seg_getElem? _ _ _ _ (by omega), seg_getElem? _ _ _ _ (by omega)]
    have := ag.2 i (by omega)
    rw [show k2 + (i : ℤ) = k0 + ((i + t' : ℕ) : ℤ) by push_cast; omega] at this
    rw [this]
  · have : (seg y' k0 (t' + n)).take t' = seg y' k0 t' := by
      have := seg_sub y' k0 (t' + n) 0 t' (by omega)
      simpa using this
    rw [this, List.length_take, min_eq_left (by omega), wx _ _ (by omega), ← win4, tl]
    congr 1; omega

/-! ### Weights -/

theorem sqrt209 : √209 * √209 = 209 := Real.mul_self_sqrt (by norm_num)
theorem rho_sq : rho ^ 2 = 7 * rho + 40 := by
  unfold rho; nlinarith [sqrt209]
theorem rho_gt : 10 < rho := by
  unfold rho
  have : (13 : ℝ) < √209 := by
    rw [show (13 : ℝ) = √(13 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith
theorem rho_lt : rho < 11 := by
  unfold rho
  have : √209 < 15 := by
    rw [show (15 : ℝ) = √(15 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith
theorem rho_pos : 0 < rho := by linarith [rho_gt]
theorem rho_inv : 1 / rho = (rho - 7) / 40 := by
  have := rho_pos
  field_simp
  nlinarith [rho_sq]

theorem left_vals : left .i = 1 ∧ left .j = 1 ∧ left .a = (rho - 7) / 10 ∧
    left .b = (rho - 7) / 8 := by
  have := rho_inv
  refine ⟨rfl, rfl, ?_, ?_⟩
  · change 4 / rho = _; rw [div_eq_mul_one_div, this]; ring
  · change 5 / rho = _; rw [div_eq_mul_one_div, this]; ring

theorem left_le (l : Y) : left l ≤ 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := left_vals
  have := rho_lt
  cases l
  · rw [h1]
  · rw [h2]
  · rw [h3]; linarith
  · rw [h4]; linarith

theorem left_ge (l : Y) : 1 / 4 ≤ left l := by
  obtain ⟨h1, h2, h3, h4⟩ := left_vals
  have := rho_gt
  cases l
  · rw [h1]; norm_num
  · rw [h2]; norm_num
  · rw [h3]; linarith
  · rw [h4]; linarith

theorem weight_append (u v : List Y) : weight (u ++ v) = weight u + weight v := by
  simp [weight]

theorem weight_le (w : List Y) : weight w ≤ w.length := by
  induction w with
  | nil => simp [weight]
  | cons l w ih =>
    have := left_le l
    simp only [weight, List.map_cons, List.sum_cons, List.length_cons] at *
    push_cast; linarith

theorem weight_ge (w : List Y) : (w.length : ℝ) / 4 ≤ weight w := by
  induction w with
  | nil => simp [weight]
  | cons l w ih =>
    have := left_ge l
    simp only [weight, List.map_cons, List.sum_cons, List.length_cons] at *
    push_cast; linarith

theorem weight_h (w : List Y) : weight (w.flatMap h) = rho * weight w := by
  induction w with
  | nil => simp [weight]
  | cons l w ih =>
    rw [List.flatMap_cons, weight_append, ih]
    have : weight (h l) = rho * left l := by
      obtain ⟨h1, h2, h3, h4⟩ := left_vals
      have q := rho_sq
      cases l <;> simp only [weight, h, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        h1, h2, h3, h4] <;> nlinarith
    rw [this]
    simp only [weight, List.map_cons, List.sum_cons]; ring

/-- Sliding a window by one keeps its weight inside a run. -/
theorem weight_slide (w : List Y) (t : ℕ) (hp : w.HasPeriod t) (d : ℕ) (hd : d + t ≤ w.length) :
    weight ((w.drop d).take t) = weight (w.take t) := by
  let x : ℤ → Y := fun k => w.getD k.toNat .i
  have xw : seg x 0 w.length = w := by
    rw [seg_eq_list]; intro k hk; simp [x, hk]
  have wx : ∀ i : ℕ, i + t ≤ w.length → (w.drop i).take t = seg x i t := by
    intro i hi
    conv_lhs => rw [← xw]
    have := seg_sub x 0 w.length i t hi
    simpa using this
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← ih (by omega), wx _ hd, wx _ (by omega)]
    have e1 := seg_add x d 1 t
    have e2 := seg_add x d t 1
    rw [Nat.add_comm 1 t] at e1
    rw [e1] at e2
    have := congrArg weight e2
    rw [weight_append, weight_append] at this
    have hx : x d = x (d + t) := by
      have := (List.hasPeriod_iff_getElem?.1 hp) d (by omega)
      have q : ((d : ℤ) + t).toNat = d + t := by omega
      simp only [x, List.getD_eq_getElem?_getD, q, Int.toNat_natCast, this]
    have s1 : seg x d 1 = [x d] := by simp [seg]
    have s2 : seg x (d + t) 1 = [x (d + t)] := by simp [seg]
    rw [s1, s2, hx] at this
    push_cast at this ⊢
    linarith

theorem D0_descend :
    ∀ w t, Legal h w → 0 < t → w.HasPeriod t → t + 60 ≤ w.length →
      ∃ w' t', Legal h w' ∧ 0 < t' ∧ t' < t ∧ w'.HasPeriod t' ∧ t' ≤ w'.length ∧
        weight (w.take t) = rho * weight (w'.take t') ∧ weight w ≤ rho * weight w' + 100 := by
  intro w t hw ht hp hl
  obtain ⟨v, hv, hi⟩ := legalH_up w hw
  obtain ⟨r, w', u, t', e, hr, hu, hi', ht', hp', hl', htk⟩ :=
    h_local.run h_le v w t hi ht hp hl
  have h4 : ∀ l : Y, 4 ≤ (h l).length := by intro l; cases l <;> decide
  have len := congrArg List.length htk
  rw [List.length_take, List.length_drop, min_eq_left (by omega)] at len
  have ge := flatMap_len_ge h4 (w'.take t')
  rw [len, List.length_take, min_eq_left hl'] at ge
  refine ⟨w', t', legal_infix hv hi', ht', by omega, hp', hl', ?_, ?_⟩
  · rw [← weight_h, htk, weight_slide w t hp _ (by omega)]
  · rw [e, weight_append, weight_append, weight_h]
    have a1 := weight_le r
    have a2 := weight_le u
    have a3 : (r.length : ℝ) ≤ 20 := by exact_mod_cast hr
    have a4 : (u.length : ℝ) ≤ 20 := by exact_mod_cast hu
    linarith

theorem run_weight : ∀ t w, Legal h w → 0 < t → w.HasPeriod t → t ≤ w.length →
    weight w ≤ 400 * weight (w.take t) - 12 := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro w hw ht hp hl
    by_cases hlong : t + 60 ≤ w.length
    · obtain ⟨w', t', h1, h2, h3, h4, h5, h6, h7⟩ := D0_descend w t hw ht hp hlong
      have := ih t' h3 w' h1 h2 h4 h5
      have g := rho_gt
      rw [h6]
      nlinarith
    · have a1 := weight_le w
      have a2 := weight_ge (w.take t)
      rw [List.length_take, min_eq_left hl] at a2
      have a3 : (w.length : ℝ) ≤ t + 60 := by exact_mod_cast (by omega : w.length ≤ t + 60)
      have a4 : (1 : ℝ) ≤ t := by exact_mod_cast ht
      linarith

theorem D1_runsH : ∃ K : ℕ, 0 < K ∧
    ∀ w t, Legal h w → 0 < t → w.HasPeriod t → w.length ≤ K * t := by
  refine ⟨1600, by norm_num, fun w t hw ht hp => ?_⟩
  by_cases hl : t ≤ w.length
  · have a1 := run_weight t w hw ht hp hl
    have a2 := weight_ge w
    have a3 := weight_le (w.take t)
    rw [List.length_take, min_eq_left hl] at a3
    have : (w.length : ℝ) ≤ 1600 * t := by linarith
    exact_mod_cast this
  · omega

theorem D2_runsS : ∃ K : ℕ, 0 < K ∧
    ∀ w t, legal s w → 0 < t → w.HasPeriod t → w.length ≤ K * t := by
  obtain ⟨K, hK, H⟩ := D1_runsH
  refine ⟨61 + 4 * K, by omega, fun w t hw ht hp => ?_⟩
  by_cases hlong : t + 60 ≤ w.length
  · obtain ⟨v, hv, hi⟩ := legalS_down w hw
    obtain ⟨r, w', u, t', e, hr, hu, hi', ht', hp', hl', htk⟩ :=
      e_local.run (fun l => (e_le l).trans (by decide)) v w t hi ht hp hlong
    have h1 : ∀ l : Y, 1 ≤ (HKS.e l).length := by intro l; cases l <;> decide
    have len := congrArg List.length htk
    rw [List.length_take, List.length_drop, min_eq_left (by omega)] at len
    have ge := flatMap_len_ge h1 (w'.take t')
    rw [len, List.length_take, min_eq_left hl'] at ge
    have b := H w' t' (legal_infix hv hi') ht' hp'
    have c := flatMap_len_le e_le w'
    have := congrArg List.length e
    simp only [List.length_append] at this
    nlinarith
  · nlinarith

end HKS.Proof
