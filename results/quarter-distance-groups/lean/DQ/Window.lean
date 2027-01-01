import DQ.Cross

/-! Theorem 6: the cyclic and dihedral windows. -/
namespace DQ
variable {G : Type*} [Group G] [Finite G] {F : G → ℝ} {z : G}

/-- `F` is the window of length `2M` on a cyclic group `⟨r⟩N/N` of order `4M`, or its extension to a dihedral group of order `8M`. -/
structure Window (F : G → ℝ) (z : G) (N : Subgroup G) (r : G) (M : ℕ) : Prop where
  nor : N.Normal
  M1 : 1 ≤ M
  zN : z ∉ N
  rz : z * r ^ (2 * M) ∈ N
  FN : ∀ n ∈ N, ∀ y, F (n * y) = F y
  win : ∀ k : ℤ, -(3 * M) < k → k < 3 * M → F (r ^ k) = if -(M : ℤ) < k ∧ k ≤ M then 1 else -1
  type : (∀ x, ∃ k : ℤ, ∃ n ∈ N, x = r ^ k * n) ∨
    ∃ ρ, (∀ y, F (ρ * y) = F y) ∧ ρ * ρ ∈ N ∧ ρ * r * ρ⁻¹ * r ∈ N ∧ (∀ k : ℤ, ρ * r ^ k ∉ N) ∧
      ∀ x, ∃ k : ℤ, ∃ n ∈ N, x = r ^ k * n ∨ x = ρ * r ^ k * n

namespace Ext
variable (E : Ext F z)
include E

/-- The subgroup where `ν = 1`. -/
def H : Subgroup G where
  carrier := {x | nu F x = 1}
  one_mem' := nu_one E.sF
  mul_mem' {a b} ha hb := by
    show nu F (a * b) = 1
    rw [E.nu_mul (by rw [show nu F a = 1 from ha, abs_one]), show nu F a = 1 from ha, show nu F b = 1 from hb, one_mul]
  inv_mem' {a} ha := by show nu F a⁻¹ = 1; rw [nu_inv]; exact ha

theorem mem_H {x : G} : x ∈ E.H ↔ nu F x = 1 := Iff.rfl

theorem window_aux {g r : G} (hg : nu F g = 0) (hr : Mx F r) (cr : F (r * g) = -F (r⁻¹ * g)) :
    ∃ N : Subgroup G, ∃ M : ℕ, (∀ s, (s = r ∨ s = r⁻¹) → F (s ^ M) = 1 → Window F z N s M) ∧ nu F (r ^ M) = 0 ∧
      F (r⁻¹ ^ M) = -F (r ^ M) := by
  have one : ∀ {s : G}, nu F s = 1 → |nu F s| = 1 := fun h => by rw [h, abs_one]
  have Zs : ∀ y, nu F y = 0 → ∃ s, |nu F s| = 1 ∧ y = s * g := fun y hy => ⟨y * g⁻¹, E.ZZ hg hy, by group⟩
  have crossZ : ∀ w, nu F w = 0 → F (r * w) = -F (r⁻¹ * w) := by
    intro w hw
    obtain ⟨s, hs, rfl⟩ := Zs w hw
    rw [show r * (s * g) = (r * g) * (g⁻¹ * s * g) by group, show r⁻¹ * (s * g) = (r⁻¹ * g) * (g⁻¹ * s * g) by group,
      E.F_mul' (E.conjS hg hs) (Mx.nz E hr hg), E.F_mul' (E.conjS hg hs) (Mx.nz E (Mx.inv hr) hg), cr]; ring
  -- the least positive power of `r` in `S`
  have exL : ∃ n, 0 < n ∧ |nu F (r ^ n)| = 1 := ⟨orderOf r, orderOf_pos r, by rw [pow_orderOf_eq_one, nu_one E.sF, abs_one]⟩
  classical
  let L := Nat.find exL
  obtain ⟨L0, LS⟩ : 0 < L ∧ |nu F (r ^ L)| = 1 := Nat.find_spec exL
  have Lmin : ∀ n, 0 < n → n < L → |nu F (r ^ n)| ≠ 1 := fun n h0 h1 h => Nat.find_min exL h1 ⟨h0, h⟩
  have L2 : 2 ≤ L := by
    rcases Nat.lt_or_ge 1 L with h | h
    · exact h
    · have : L = 1 := le_antisymm h L0
      rw [this, pow_one] at LS; exact absurd LS hr.1
  -- after a zero the signs are constant for `L - 1` steps
  have away : ∀ w, nu F w = 0 → ∀ j, 0 < j → j < L → nu F (r ^ j * w) ≠ 0 := by
    intro w hw j h0 h1 h
    have := E.mulr hw (r ^ j); rw [h, abs_zero] at this; exact Lmin j h0 h1 (by linarith)
  have walk : ∀ w, nu F w = 0 → ∀ j, 0 < j → j < L → F (r ^ j * w) = F (r * w) := by
    intro w hw j
    induction j with
    | zero => intro h; exact absurd h (lt_irrefl _)
    | succ j ih =>
      intro _ h1
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp
      · have a := away w hw j hj (by omega)
        have b := away w hw (j + 1) (by omega) h1
        rw [pow_succ', mul_assoc] at b ⊢
        rw [E.jump hr.1 hr.2 hg a b, ih hj (by omega)]
  have rL : nu F (r ^ L) = -1 := by
    rcases E.S_cases LS with h | h
    · exfalso
      have a := walk g hg (L - 1) (by omega) (by omega)
      have b := E.F_mul LS (r⁻¹ * g)
      have e : r ^ L * (r⁻¹ * g) = r ^ (L - 1) * g := by
        conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ]
        group
      rw [e, a, h, one_mul, cr] at b
      rcases E.sF (r⁻¹ * g) with k | k <;> rw [k] at b <;> norm_num at b
    · exact h
  -- every orbit meets the zeros
  have hit : ∀ y, ∃ k, k < L ∧ nu F (r ^ k * y) = 0 := by
    intro y
    by_contra hcon
    push Not at hcon
    have h0 : nu F y ≠ 0 := by simpa using hcon 0 L0
    have hL : nu F (r ^ L * y) ≠ 0 := by rw [E.nu_mul LS, rL]; simpa using h0
    have : ∀ k, k ≤ L → F (r ^ k * y) = F y := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have b : nu F (r ^ (k + 1) * y) ≠ 0 := by
          rcases Nat.lt_or_ge (k + 1) L with h | h
          · exact hcon _ h
          · rw [show k + 1 = L by omega]; exact hL
        have a := hcon k (by omega)
        rw [pow_succ', mul_assoc] at b ⊢
        rw [E.jump hr.1 hr.2 hg a b, ih (by omega)]
    have := this L le_rfl
    rw [E.F_mul LS, rL] at this
    rcases E.sF y with k | k <;> rw [k] at this <;> norm_num at this
  obtain ⟨M, ML, M0⟩ := hit 1
  rw [mul_one] at M0
  have M1 : 1 ≤ M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · rw [h, pow_zero, nu_one E.sF] at M0; norm_num at M0
    · exact h
  -- zero powers of `r` differ by multiples of `L`
  have LM : L = 2 * M := by
    have h : nu F (r ^ (L - M)) = 0 := by
      have : r ^ (L - M) = r ^ L * (r ^ M)⁻¹ := by rw [eq_mul_inv_iff_mul_eq, ← pow_add]; congr 1; omega
      rw [this, E.nu_mul LS, nu_inv, M0, mul_zero]
    have k := E.ZZ M0 h
    have k' := E.ZZ h M0
    by_contra hne
    rcases Nat.lt_or_ge (L - M) M with a | a
    · refine Lmin (M - (L - M)) (by omega) (by omega) ?_
      rwa [show r ^ (M - (L - M)) = r ^ M * (r ^ (L - M))⁻¹ by rw [eq_mul_inv_iff_mul_eq, ← pow_add]; congr 1; omega]
    · refine Lmin (L - M - M) (by omega) (by omega) ?_
      rwa [show r ^ (L - M - M) = r ^ (L - M) * (r ^ M)⁻¹ by rw [eq_mul_inv_iff_mul_eq, ← pow_add]; congr 1; omega]
  have pz : ∀ j, j < M → F (r ^ j) = 1 ∧ nu F (r ^ j) ≠ 0 := by
    intro j
    have nz : ∀ j, j < M → nu F (r ^ j) ≠ 0 := by
      intro j hj h
      refine Lmin (M - j) (by omega) (by omega) ?_
      have := E.ZZ h M0
      rwa [show r ^ (M - j) = r ^ M * (r ^ j)⁻¹ by rw [eq_mul_inv_iff_mul_eq, ← pow_add]; congr 1; omega]
    induction j with
    | zero => intro _; rw [pow_zero, nu_one E.sF]; exact ⟨E.F_one, one_ne_zero⟩
    | succ j ih =>
      intro hj
      have a := ih (by omega)
      have b := nz (j + 1) hj
      refine ⟨?_, b⟩
      rw [pow_succ'] at b ⊢
      rw [E.jump hr.1 hr.2 hg a.2 b, a.1]
  have pn : ∀ j, M < j → j < 3 * M → F (r ^ j) = -1 ∧ nu F (r ^ j) ≠ 0 := by
    intro j h1 h2
    have a := walk _ M0 (j - M) (by omega) (by omega)
    have b := away _ M0 (j - M) (by omega) (by omega)
    rw [← pow_add, show j - M + M = j by omega] at a b
    refine ⟨?_, b⟩
    rw [a, crossZ _ M0, show r⁻¹ * r ^ M = r ^ (M - 1) by
      rw [inv_mul_eq_iff_eq_mul, ← pow_succ']; congr 1; omega, (pz (M - 1) (by omega)).1]
  have rLM : nu F (r ^ (2 * M)) = -1 := by rw [← LM]; exact rL
  have rLS : |nu F (r ^ (2 * M))| = 1 := by rw [rLM]; norm_num
  have FM : F (r⁻¹ ^ M) = -F (r ^ M) := by
    have := E.F_mul rLS (r⁻¹ ^ M)
    rw [rLM, show r ^ (2 * M) * r⁻¹ ^ M = r ^ M by rw [two_mul, pow_add]; group] at this
    linarith
  -- multiples of `L`
  have r4 : nu F (r ^ (2 * M) * r ^ (2 * M)) = 1 := by rw [E.nu_mul rLS, rLM]; norm_num
  -- each element is a power of `r` times an element of `H`
  have dec : ∀ x, ∃ k : ℤ, nu F (r ^ k * x) = 1 := by
    intro x
    obtain ⟨k, _, h⟩ := hit (x * r ^ M)
    have s : |nu F (r ^ k * x)| = 1 := by
      have := E.ZZ M0 h; rwa [show r ^ k * (x * r ^ M) * (r ^ M)⁻¹ = r ^ k * x by group] at this
    rcases E.S_cases s with h | h
    · exact ⟨k, by rw [zpow_natCast]; exact h⟩
    · refine ⟨(2 * M + k : ℕ), ?_⟩
      rw [zpow_natCast, pow_add, mul_assoc, E.nu_mul rLS, h, rLM]; norm_num
  -- strictness: only `r^{±1}` has the correlation of `r`
  have mono : ∀ j, 2 ≤ j → j ≤ L → nu F (r ^ j) ≠ nu F r := by
    intro j h2 hj heq
    have fl : ∀ y, F (r * y) ≠ F y → F (r ^ j * y) = F (r * y) := by
      intro y hy
      by_cases a : nu F y = 0
      · rcases Nat.lt_or_ge j L with h | h
        · exact walk y a j (by omega) h
        · rw [show j = L by omega, E.F_mul LS, rL]
          rcases E.sF y with k | k <;> rcases E.sF (r * y) with l | l <;> first | exact absurd (l.trans k.symm) hy | (rw [k, l]; done) | (rw [k, l]; norm_num; done)
      · have b : nu F (r * y) = 0 := by
          by_contra b; exact hy (E.jump hr.1 hr.2 hg a b)
        have k1 := walk _ b (j - 1) (by omega) (by omega)
        have k2 := crossZ _ b
        rw [inv_mul_cancel_left] at k2
        rw [show r ^ j * y = r ^ (j - 1) * (r * y) by
          conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
          rw [mul_assoc], k1, k2]
        rcases E.sF y with k | k <;> rcases E.sF (r * y) with l | l <;> first | exact absurd (l.trans k.symm) hy | (rw [k, l]; done) | (rw [k, l]; norm_num; done)
    have nn : ∀ y, 0 ≤ F y * F (r * y) - F y * F (r ^ j * y) := by
      intro y
      by_cases h : F (r * y) = F y
      · rw [h, E.sF.sq]
        rcases E.sF y with k | k <;> rcases E.sF (r ^ j * y) with l | l <;> rw [k, l] <;> norm_num
      · rw [fl y h]; simp
    have ze := avg_eq_zero nn (by rw [avg_sub]; show nu F r - nu F (r ^ j) = 0; rw [heq, sub_self])
    have : nu F (r ^ (j - 1)) = 1 := by
      apply E.nu_of_F; intro w
      have := ze (r⁻¹ * w)
      rw [show r * (r⁻¹ * w) = w by group, show r ^ j * (r⁻¹ * w) = r ^ (j - 1) * w by
        conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
        group] at this
      have s := E.sF.sq (r⁻¹ * w)
      linear_combination (-(F (r⁻¹ * w))) * this + (F w - F (r ^ (j - 1) * w)) * s
    exact Lmin (j - 1) (by omega) (by omega) (one this)
  -- `H` acts by `±1`
  have act : ∀ h, nu F h = 1 → nu F (r * h * r⁻¹) = 1 ∨ nu F (r * h * r) = 1 := by
    intro h hh
    -- `r h = h' r^j`
    obtain ⟨k0, hk0⟩ := dec (r * h)⁻¹
    -- reduce the exponent modulo `4M`
    have per : ∀ (x : G) (n : ℤ), nu F (r ^ ((4 * M : ℤ) * n) * x) = nu F x := by
      intro x n
      have : r ^ ((4 * M : ℤ) * n) ∈ E.H := by
        rw [zpow_mul]; apply Subgroup.zpow_mem
        show nu F (r ^ (4 * M : ℤ)) = 1
        rw [← r4, ← pow_add, show 2 * M + 2 * M = 4 * M by ring, ← zpow_natCast]; push_cast; rfl
      have h1 : nu F (r ^ ((4 * M : ℤ) * n)) = 1 := this
      rw [E.nu_mul (one h1), h1, one_mul]
    set k := k0 % (4 * M : ℤ) with hk
    have kb : 0 ≤ k ∧ k < 4 * M := ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
    have hk1 : nu F (r ^ k * (r * h)⁻¹) = 1 := by
      have := per (r ^ k * (r * h)⁻¹) (k0 / (4 * M : ℤ))
      rw [← mul_assoc, ← zpow_add, Int.mul_ediv_add_emod] at this
      rw [← this]; exact hk0
    have vr : nu F (r ^ k) = nu F r := by
      have := E.nu_mul (one hk1) (r * h)
      rw [inv_mul_cancel_right, hk1, one_mul, E.nu_mul' (one hh), hh, mul_one] at this; exact this
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le kb.1
    rw [hn] at vr hk1 kb
    rw [zpow_natCast] at vr hk1
    have nb : n < 4 * M := by omega
    have n1 : n = 1 ∨ n + 1 = 4 * M := by
      rcases Nat.lt_or_ge n 2 with a | a
      · left
        rcases Nat.eq_zero_or_pos n with b | b
        · rw [b, pow_zero, nu_one E.sF] at vr; exact absurd (by rw [← vr, abs_one]) hr.1
        · omega
      · right
        rcases Nat.lt_or_ge L n with b | b
        · have e : nu F (r ^ (4 * M - n)) = nu F r := by
            rw [← vr, ← nu_inv (r ^ n)]
            have := per (r ^ n)⁻¹ 1
            rw [← this]; congr 1
            rw [eq_mul_inv_iff_mul_eq, ← pow_add, mul_one, ← zpow_natCast]; congr 1; push_cast; omega
          by_contra hc
          exact mono (4 * M - n) (by omega) (by omega) e
        · exact absurd vr (mono n a b)
    rcases n1 with rfl | hn1
    · left
      rw [← nu_inv, show (r * h * r⁻¹)⁻¹ = r ^ 1 * (r * h)⁻¹ by group]; exact hk1
    · right
      rw [← nu_inv, ← per _ 1, ← hk1]; congr 1
      rw [mul_one, show (r * h * r)⁻¹ = r⁻¹ * (r * h)⁻¹ by group, ← mul_assoc]; congr 1
      rw [mul_inv_eq_iff_eq_mul, ← pow_succ, hn1, ← zpow_natCast]; push_cast; rfl
  -- the kernel
  let N : Subgroup G := E.H ⊓ E.H.comap (MulAut.conj r).toMonoidHom
  have mN : ∀ x, x ∈ N ↔ nu F x = 1 ∧ nu F (r * x * r⁻¹) = 1 := by
    intro x; simp only [N, Subgroup.mem_inf, Subgroup.mem_comap, mem_H]; rfl
  have r2 : nu F (r * r) ≠ 1 := by
    intro h
    rcases Nat.lt_or_ge 2 L with a | a
    · exact Lmin 2 (by omega) a (by rw [pow_two]; exact one h)
    · rw [show L = 2 by omega, pow_two, h] at rL; norm_num at rL
  have rnor : r ∈ Subgroup.normalizer (N : Set G) := by
    apply Subgroup.mem_normalizer_fintype
    intro n hn
    obtain ⟨a, b⟩ := (mN n).1 hn
    refine (mN _).2 ⟨b, ?_⟩
    rcases act _ b with c | c
    · exact c
    · exfalso; apply r2
      rw [show r * (r * n * r⁻¹) * r = r * r * n by group, E.nu_mul' (one a), a, mul_one] at c; exact c
  have Hnor : ∀ h, nu F h = 1 → h ∈ Subgroup.normalizer (N : Set G) := by
    intro h hh
    apply Subgroup.mem_normalizer_fintype
    intro n hn
    obtain ⟨a, b⟩ := (mN n).1 hn
    refine (mN _).2 ⟨E.H.mul_mem (E.H.mul_mem hh a) (E.H.inv_mem hh), ?_⟩
    rcases act h hh with c | c
    · rw [show r * (h * n * h⁻¹) * r⁻¹ = (r * h * r⁻¹) * (r * n * r⁻¹) * (r * h * r⁻¹)⁻¹ by group]
      exact E.H.mul_mem (E.H.mul_mem c b) (E.H.inv_mem c)
    · have d : r⁻¹ * n * r ∈ N := by
        have := (Subgroup.mem_normalizer_iff.1 (Subgroup.inv_mem _ rnor) n).1 hn
        rwa [inv_inv] at this
      rw [show r * (h * n * h⁻¹) * r⁻¹ = (r * h * r) * (r⁻¹ * n * r) * (r * h * r)⁻¹ by group]
      exact E.H.mul_mem (E.H.mul_mem c ((mN _).1 d).1) (E.H.inv_mem c)
  have Nn : N.Normal := by
    rw [← Subgroup.normalizer_eq_top_iff, Subgroup.eq_top_iff']
    intro x
    obtain ⟨k, hk⟩ := dec x
    have : x = (r ^ k)⁻¹ * (r ^ k * x) := by group
    rw [this]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.zpow_mem _ rnor k)) (Hnor _ hk)
  have FN : ∀ n ∈ N, ∀ y, F (n * y) = F y := by
    intro n hn y
    have := ((mN n).1 hn).1
    rw [E.F_mul (one this), this, one_mul]
  have zN : z ∉ N := by
    intro h; have := ((mN z).1 h).1
    have e := nu_z E.oF 1; rw [mul_one, nu_one E.sF] at e; rw [e] at this; norm_num at this
  have rzN : z * r ^ (2 * M) ∈ N := by
    refine (mN _).2 ⟨by rw [nu_z E.oF, rLM]; norm_num, ?_⟩
    rw [show r * (z * r ^ (2 * M)) * r⁻¹ = z * r ^ (2 * M) by
      rw [← mul_assoc, ← E.zc, mul_assoc z, ← pow_succ', pow_succ]; group, nu_z E.oF, rLM]; norm_num
  have decN : ∀ x : G, ∃ k : ℤ, nu F (r ^ k * x) = 1 := dec
  have type : (∀ x, ∃ k : ℤ, ∃ n ∈ N, x = r ^ k * n) ∨
    ∃ ρ, (∀ y, F (ρ * y) = F y) ∧ ρ * ρ ∈ N ∧ ρ * r * ρ⁻¹ * r ∈ N ∧ (∀ k : ℤ, ρ * r ^ k ∉ N) ∧
      ∀ x, ∃ k : ℤ, ∃ n ∈ N, x = r ^ k * n ∨ x = ρ * r ^ k * n := by
    by_cases hH : ∀ h, nu F h = 1 → h ∈ N
    · left; intro x
      obtain ⟨k, hk⟩ := dec x
      exact ⟨-k, _, hH _ hk, by group⟩
    · right
      push Not at hH
      obtain ⟨ρ, h1, h2⟩ := hH
      have two : ∀ a b, nu F a = 1 → a ∉ N → nu F b = 1 → b ∉ N → a * b ∈ N := by
        intro a b ha ha' hb hb'
        refine (mN _).2 ⟨E.H.mul_mem ha hb, ?_⟩
        have c : nu F (r * a * r) = 1 := (act a ha).resolve_left fun k => ha' ((mN a).2 ⟨ha, k⟩)
        have hbi : nu F b⁻¹ = 1 := by rw [nu_inv]; exact hb
        have d : nu F (r * b⁻¹ * r) = 1 := (act b⁻¹ hbi).resolve_left fun k => hb' (by
          have := N.inv_mem ((mN b⁻¹).2 ⟨hbi, k⟩); rwa [inv_inv] at this)
        rw [show r * (a * b) * r⁻¹ = (r * a * r) * (r * b⁻¹ * r)⁻¹ by group]
        exact E.H.mul_mem c (E.H.inv_mem d)
      have r1 : nu F (r * ρ * r) = 1 := (act ρ h1).resolve_left fun k => h2 ((mN ρ).2 ⟨h1, k⟩)
      have h1i : nu F ρ⁻¹ = 1 := by rw [nu_inv]; exact h1
      have h2i : ρ⁻¹ ∉ N := fun k => h2 (by have := N.inv_mem k; rwa [inv_inv] at this)
      have r1i : nu F (r * ρ⁻¹ * r) = 1 := (act _ h1i).resolve_left fun k => h2i ((mN _).2 ⟨h1i, k⟩)
      refine ⟨ρ, fun y => by rw [E.F_mul (one h1), h1, one_mul], two _ _ h1 h2 h1 h2, ?_, ?_, ?_⟩
      · refine (mN _).2 ⟨?_, ?_⟩
        · rw [show ρ * r * ρ⁻¹ * r = ρ * (r * ρ⁻¹ * r) by group]; exact E.H.mul_mem h1 r1i
        · rw [show r * (ρ * r * ρ⁻¹ * r) * r⁻¹ = (r * ρ * r) * ρ⁻¹ by group]; exact E.H.mul_mem r1 h1i
      · intro k hk
        have a : nu F (r ^ k) = 1 := by
          have := E.H.mul_mem h1i ((mN _).1 hk).1
          rwa [inv_mul_cancel_left] at this
        have b : r ^ k ∈ N := (mN _).2 ⟨a, by
          rw [show r * r ^ k * r⁻¹ = r ^ k by rw [← zpow_one_add, add_comm, zpow_add_one]; group]; exact a⟩
        apply h2; have := N.mul_mem hk (N.inv_mem b); rwa [mul_inv_cancel_right] at this
      · intro x
        obtain ⟨k, hk⟩ := dec x⁻¹
        have hx : nu F (x * r ^ (-k)) = 1 := by rw [← nu_inv, show (x * r ^ (-k))⁻¹ = r ^ k * x⁻¹ by group]; exact hk
        refine ⟨k, ?_⟩
        by_cases hc : x * r ^ (-k) ∈ N
        · exact ⟨(r ^ k)⁻¹ * (x * r ^ (-k)) * r ^ k, by simpa using Nn.conj_mem _ hc (r ^ k)⁻¹, Or.inl (by group)⟩
        · have := two _ _ h1i h2i hx hc
          exact ⟨(r ^ k)⁻¹ * (ρ⁻¹ * (x * r ^ (-k))) * r ^ k, by simpa using Nn.conj_mem _ this (r ^ k)⁻¹, Or.inr (by group)⟩
  -- signs of all powers in range, for `r` and for `r⁻¹`
  have natF : ∀ s, (s = r ∨ s = r⁻¹) → ∀ j : ℕ, j ≠ M → j < 3 * M → F (s ^ j) = if j < M then 1 else -1 := by
    rintro s hs j h1 h2
    have : F (r ^ j) = (if j < M then 1 else -1) ∧ nu F (r ^ j) ≠ 0 := by
      rcases Nat.lt_or_ge j M with a | a
      · rw [if_pos a]; exact pz j a
      · rw [if_neg (by omega)]; exact pn j (by omega) h2
    rcases hs with rfl | rfl
    · exact this.1
    · rw [inv_pow, E.F_inv this.2]; exact this.1
  refine ⟨N, M, ?_, M0, FM⟩
  intro s hs hsM
  have hs' : s⁻¹ = r ∨ s⁻¹ = r⁻¹ := by rcases hs with rfl | rfl <;> simp
  have hsM' : F (s⁻¹ ^ M) = -1 := by
    rcases hs with rfl | rfl
    · rw [FM, hsM]
    · rw [inv_inv]; linarith
  refine ⟨Nn, M1, zN, ?_, FN, ?_, ?_⟩
  · rcases hs with rfl | rfl
    · exact rzN
    · have : z * r⁻¹ ^ (2 * M) = (z * z) * (z * r ^ (2 * M))⁻¹ := by
        rw [mul_inv_rev, inv_pow, E.zc];
        rw [show z * z * ((r ^ (2 * M))⁻¹ * z⁻¹) = z * (z * ((r ^ (2 * M))⁻¹ * z⁻¹)) by group, E.zc ((r ^ (2 * M))⁻¹ * z⁻¹), E.zc]; group
      rw [this]
      refine N.mul_mem ((mN _).2 ⟨by rw [nu_z E.oF, ← mul_one z, nu_z E.oF, nu_one E.sF]; norm_num, ?_⟩) (N.inv_mem rzN)
      rw [show r * (z * z) * r⁻¹ = z * z by rw [← mul_assoc, ← E.zc, mul_assoc z, ← E.zc]; group,
        nu_z E.oF, ← mul_one z, nu_z E.oF, nu_one E.sF]; norm_num
  · intro k k1 k2
    rcases Int.eq_nat_or_neg k with ⟨j, rfl | rfl⟩
    · rw [zpow_natCast]
      by_cases hj : j = M
      · rw [hj, hsM, if_pos (by omega)]
      · rw [natF s hs j hj (by omega)]
        by_cases hl : j < M
        · rw [if_pos hl, if_pos (by omega)]
        · rw [if_neg hl, if_neg (by omega)]
    · rw [zpow_neg, zpow_natCast, ← inv_pow]
      by_cases hj : j = M
      · rw [hj, hsM', if_neg (by omega)]
      · rw [natF _ hs' j hj (by omega)]
        by_cases hl : j < M
        · rw [if_pos hl, if_pos (by omega)]
        · rw [if_neg hl, if_neg (by omega)]
  · rcases hs with rfl | rfl
    · exact type
    · rcases type with t | ⟨ρ, a, b, c, d, e⟩
      · left; intro x; obtain ⟨k, n, hn, h⟩ := t x
        exact ⟨-k, n, hn, by rw [h]; group⟩
      · right; refine ⟨ρ, a, b, ?_, ?_, ?_⟩
        · have h1 := N.inv_mem c
          have h2 := Nn.conj_mem _ h1 r
          rwa [show r * (ρ * r * ρ⁻¹ * r)⁻¹ * r⁻¹ = ρ * r⁻¹ * ρ⁻¹ * r⁻¹ by group] at h2
        · intro k; have := d (-k); rwa [inv_zpow']
        · intro x; obtain ⟨k, n, hn, h⟩ := e x
          refine ⟨-k, n, hn, ?_⟩
          rw [inv_zpow', neg_neg]; exact h

end Ext

/-- **Theorem 6.** -/
theorem theorem6 (hF : Sgn F) (oF : Odd' z F) (zc : ∀ x, z * x = x * z) {g : G} (hg : nu F g = 0)
    (ht : tri F F F = 1/2) : ∃ (N : Subgroup G) (r : G) (M : ℕ), Window F z N r M := by
  have E := Ext.mk' hF oF zc hg ht
  obtain ⟨r, hr, cr⟩ := E.crossing hg
  obtain ⟨N, M, h, h0, h1⟩ := E.window_aux hg hr cr
  rcases hF (r ^ M) with k | k
  · exact ⟨N, r, M, h r (Or.inl rfl) k⟩
  · exact ⟨N, r⁻¹, M, h _ (Or.inr rfl) (by rw [h1, k]; norm_num)⟩

theorem Window.asym {N : Subgroup G} {r : G} {M : ℕ} (W : Window F z N r M) : F (r ^ M)⁻¹ ≠ F (r ^ M) := by
  have m := W.M1
  have a := W.win M (by omega) (by omega)
  have b := W.win (-M) (by omega) (by omega)
  rw [if_pos (by omega), zpow_natCast] at a
  rw [if_neg (by omega), zpow_neg, zpow_natCast] at b
  rw [a, b]; norm_num

end DQ
