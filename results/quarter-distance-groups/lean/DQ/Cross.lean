import DQ.Nu

/-! Existence of a crossing element of least distance. -/
namespace DQ
variable {G : Type*} [Group G] [Finite G] {F : G → ℝ} {z : G}

/-- `r` has least nonzero distance from the identity. -/
def Mx (F : G → ℝ) (r : G) : Prop := |nu F r| ≠ 1 ∧ ∀ x, |nu F x| ≠ 1 → |nu F x| ≤ nu F r

/-- Indicator of the zeros of `ν`. -/
noncomputable def iZ (F : G → ℝ) (y : G) : ℝ := by classical exact if nu F y = 0 then 1 else 0

omit [Finite G] in
theorem iZ_def [Finite G] (y : G) : (nu F y = 0 ∧ iZ F y = 1) ∨ (nu F y ≠ 0 ∧ iZ F y = 0) := by
  classical
  unfold iZ; by_cases h : nu F y = 0
  · left; exact ⟨h, by simp [h]⟩
  · right; exact ⟨h, by simp [h]⟩

namespace Ext
variable (E : Ext F z)
include E

theorem Mx_exists {g : G} (hg : nu F g = 0) : ∃ r, Mx F r := by
  obtain ⟨r, h1, h2⟩ := Set.exists_max_image {x | |nu F x| ≠ 1} (nu F) (Set.toFinite _)
    ⟨g, by show |nu F g| ≠ 1; rw [hg]; norm_num⟩
  refine ⟨r, h1, fun x hx => ?_⟩
  rcases abs_cases (nu F x) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · exact h2 x hx
  · rw [← nu_z E.oF]; exact h2 (z * x) (by show |nu F (z * x)| ≠ 1; rwa [nu_z E.oF, abs_neg])

omit E in
theorem Mx.inv {r : G} (h : Mx F r) : Mx F r⁻¹ := ⟨by rw [nu_inv]; exact h.1, by rw [nu_inv]; exact h.2⟩
theorem Mx.mul {r h : G} (hr : Mx F r) (hh : nu F h = 1) : Mx F (r * h) := by
  have : nu F (r * h) = nu F r := by rw [E.nu_mul' (by rw [hh, abs_one]), hh, mul_one]
  exact ⟨by rw [this]; exact hr.1, by rw [this]; exact hr.2⟩
theorem Mx.mul' {r h : G} (hr : Mx F r) (hh : nu F h = 1) : Mx F (h * r) := by
  have : nu F (h * r) = nu F r := by rw [E.nu_mul (by rw [hh, abs_one]), hh, one_mul]
  exact ⟨by rw [this]; exact hr.1, by rw [this]; exact hr.2⟩
omit E in
theorem Mx.eq {r q : G} (hr : Mx F r) (hq : Mx F q) : nu F r = nu F q :=
  le_antisymm ((le_abs_self _).trans (hq.2 r hr.1)) ((le_abs_self _).trans (hr.2 q hq.1))
theorem Mx.nz {r g : G} (hr : Mx F r) (hg : nu F g = 0) : nu F (r * g) ≠ 0 := by
  intro h; have := E.mulr hg r; rw [h, abs_zero] at this; exact hr.1 (by linarith)

/-- **Existence of a crossing element.** -/
theorem crossing {g : G} (hg : nu F g = 0) : ∃ r, Mx F r ∧ F (r * g) = -F (r⁻¹ * g) := by
  by_contra hcon
  push Not at hcon
  have bounce : ∀ r, Mx F r → F (r * g) = F (r⁻¹ * g) := by
    intro r hr; have := hcon r hr
    rcases E.sF (r * g) with a | a <;> rcases E.sF (r⁻¹ * g) with b | b <;> rw [a, b] at this ⊢ <;> norm_num at this
  obtain ⟨r0, hr0⟩ := E.Mx_exists hg
  have one : ∀ {s : G}, nu F s = 1 → |nu F s| = 1 := fun h => by rw [h, abs_one]
  -- the unsplit case
  have uns : ∀ h, nu F h = 1 → nu F (g⁻¹ * h * g) = 1 := by
    intro h hh
    rcases E.S_cases (E.conjS hg (one hh)) with k | k
    · exact k
    · exfalso
      have b1 := bounce r0 hr0
      have b2 := bounce _ (Mx.mul E hr0 hh)
      rw [mul_inv_rev, mul_assoc h⁻¹, E.F_mul (S_inv (one hh)), nu_inv, hh, one_mul, ← b1,
        show r0 * h * g = (r0 * g) * (g⁻¹ * h * g) by group, E.F_mul' (E.conjS hg (one hh)) (Mx.nz E hr0 hg), k] at b2
      rcases E.sF (r0 * g) with a | a <;> rw [a] at b2 <;> norm_num at b2
  have unsS : ∀ s, |nu F s| = 1 → nu F (g⁻¹ * s * g) = nu F s := by
    intro s hs
    rcases E.S_cases hs with k | k
    · rw [k]; exact uns s k
    · have := uns (z * s) (by rw [nu_z E.oF, k]; norm_num)
      rw [show g⁻¹ * (z * s) * g = z * (g⁻¹ * s * g) by rw [← mul_assoc, ← E.zc]; group, nu_z E.oF] at this
      rw [k]; linarith
  -- every zero is `s g`
  have Zs : ∀ y, nu F y = 0 → ∃ s, |nu F s| = 1 ∧ y = s * g := fun y hy => ⟨y * g⁻¹, E.ZZ hg hy, by group⟩
  have shift : ∀ x s, nu F (x * g) ≠ 0 → |nu F s| = 1 → F (x * (s * g)) = nu F s * F (x * g) := by
    intro x s hx hs
    rw [show x * (s * g) = (x * g) * (g⁻¹ * s * g) by group, E.F_mul' (E.conjS hg hs) hx, unsS s hs]
  -- least elements flip the sign on their own cut
  have flipg : ∀ r, Mx F r → F (r * g) = -F g := by
    intro r hr
    by_contra hne
    have eq : F (r * g) = F g := by
      rcases E.sF (r * g) with a | a <;> rcases E.sF g with b | b <;> rw [a, b] at hne ⊢ <;> norm_num at hne
    apply hr.1
    rw [E.nu_of_F (s := r) (c := 1) ?_, abs_one]
    intro y; rw [one_mul]
    by_cases h1 : nu F y = 0
    · obtain ⟨s, hs, rfl⟩ := Zs y h1
      rw [shift r s (Mx.nz E hr hg) hs, eq, E.F_mul hs]
    · by_cases h2 : nu F (r * y) = 0
      · obtain ⟨s, hs, k⟩ := Zs _ h2
        have : y = r⁻¹ * (s * g) := by rw [← k]; group
        rw [k, this, shift r⁻¹ s (Mx.nz E (Mx.inv hr) hg) hs, ← bounce r hr, eq, E.F_mul hs]
      · exact E.jump hr.1 hr.2 hg h1 h2
  have flipZ : ∀ r, Mx F r → ∀ y, nu F y = 0 → F (r * y) = -F y := by
    intro r hr y hy
    obtain ⟨s, hs, rfl⟩ := Zs y hy
    rw [shift r s (Mx.nz E hr hg) hs, flipg r hr, E.F_mul hs]; ring
  have flipZ' : ∀ r, Mx F r → ∀ y, nu F (r * y) = 0 → F (r * y) = -F y := by
    intro r hr y hy
    have := flipZ _ (Mx.inv hr) _ hy
    rw [inv_mul_cancel_left] at this; linarith
  have both : ∀ r, Mx F r → ∀ y, nu F y = 0 → nu F (r * y) = 0 → False := by
    intro r hr y h1 h2
    have := E.mulr h1 r; rw [h2, abs_zero] at this; exact hr.1 (by linarith)
  have row : ∀ r, Mx F r → ∀ y, F (r * y) = F y * (1 - 2 * iZ F y - 2 * iZ F (r * y)) := by
    intro r hr y
    rcases iZ_def (F := F) y with ⟨a, a'⟩ | ⟨a, a'⟩ <;> rcases iZ_def (F := F) (r * y) with ⟨b, b'⟩ | ⟨b, b'⟩ <;> rw [a', b']
    · exact (both r hr y a b).elim
    · rw [flipZ r hr y a]; ring
    · rw [flipZ' r hr y b]; ring
    · rw [E.jump hr.1 hr.2 hg a b]; ring
  set p := avg (iZ F) with hp
  have ps : ∀ r, avg (fun y => iZ F (r * y)) = p := fun r => avg_equiv (Equiv.mulLeft r) (iZ F)
  have mp : ∀ r, Mx F r → nu F r = 1 - 4 * p := by
    intro r hr
    have : ∀ y, F y * F (r * y) = 1 - 2 * iZ F y - 2 * iZ F (r * y) := by
      intro y; rw [row r hr y]; linear_combination (1 - 2 * iZ F y - 2 * iZ F (r * y)) * E.sF.sq y
    unfold nu; simp only [this]; rw [avg_sub, avg_sub, avg_const, avg_mul, avg_mul, ps]
    show 1 - 2 * p - 2 * p = _; ring
  -- products of least elements
  have pr : ∀ r q, Mx F r → Mx F q → nu F r ≤ nu F (r * q⁻¹) := by
    intro r q hr hq
    rw [← nu_pair, mp r hr]
    have : ∀ y, 1 - 2 * iZ F (q * y) - 2 * iZ F (r * y) ≤ F (q * y) * F (r * y) := by
      intro y
      rw [row r hr y, row q hq y]
      have s := E.sF.sq y
      have : F y * (1 - 2 * iZ F y - 2 * iZ F (q * y)) * (F y * (1 - 2 * iZ F y - 2 * iZ F (r * y)))
        = (1 - 2 * iZ F y - 2 * iZ F (q * y)) * (1 - 2 * iZ F y - 2 * iZ F (r * y)) := by
        linear_combination (1 - 2 * iZ F y - 2 * iZ F (q * y)) * (1 - 2 * iZ F y - 2 * iZ F (r * y)) * s
      rw [this]
      rcases iZ_def (F := F) y with ⟨a, a'⟩ | ⟨a, a'⟩ <;> rcases iZ_def (F := F) (r * y) with ⟨b, b'⟩ | ⟨b, b'⟩ <;>
        rcases iZ_def (F := F) (q * y) with ⟨c, c'⟩ | ⟨c, c'⟩ <;> rw [a', b', c'] <;> norm_num
      all_goals first | exact (both r hr y a b).elim | exact (both q hq y a c).elim
    have := avg_mono this
    rw [avg_sub, avg_sub, avg_const, avg_mul, avg_mul, ps, ps] at this
    linarith
  -- positivity of the least correlation
  have m0 : 0 ≤ nu F r0 := (abs_nonneg _).trans (hr0.2 g (by rw [hg]; norm_num))
  have mpos : 0 < nu F r0 := by
    refine lt_of_le_of_ne m0 fun h => ?_
    -- all of `G` is `S` or zeros, and `r0` flips everything
    have : nu F r0 = -1 := by
      apply E.nu_of_F
      intro y
      by_cases hy : nu F y = 0
      · rw [flipZ r0 hr0 y hy]; ring
      · have k : |nu F y| = 1 := by
          by_contra hk
          have := hr0.2 y hk; rw [← h] at this
          exact hy (abs_eq_zero.1 (le_antisymm this (abs_nonneg _)))
        rw [flipZ' r0 hr0 y (by rw [E.nu_mul' k, ← h, zero_mul])]; ring
    rw [this] at h; norm_num at h
  have mposA : ∀ r, Mx F r → 0 < nu F r := fun r hr => by rw [Mx.eq hr hr0]; exact mpos
  -- conjugation by a zero reverses the sign of least elements
  have conjM : ∀ r, Mx F r → |nu F (g * r * g⁻¹)| = nu F r := by
    intro r hr
    rw [E.mulr (by rwa [nu_inv]), E.mull hg, abs_of_pos (mposA r hr)]; ring
  have gg : |nu F (g * g)| = 1 := by rw [E.mulr hg, hg]; norm_num
  have conjN : ∀ r, Mx F r → nu F (g * r * g⁻¹) = -nu F r := by
    intro r hr
    rcases abs_cases (nu F (g * r * g⁻¹)) with ⟨h, _⟩ | ⟨h, _⟩
    swap
    · rw [conjM r hr] at h; linarith
    exfalso
    rw [conjM r hr] at h
    -- `q = g r g⁻¹` is again least, `F(g r) = F(q g) = -F g`
    have hq : Mx F (g * r * g⁻¹) := ⟨by rw [← h]; exact hr.1, by rw [← h]; exact hr.2⟩
    have f1 := flipg _ hq
    rw [inv_mul_cancel_right] at f1
    have nz : nu F (g * r) ≠ 0 := by
      intro k; have := E.mull hg r; rw [k, abs_zero] at this; exact hr.1 (by linarith)
    -- `F(r⁻¹ g⁻¹) = F(g r)` and `g⁻¹ = (g g)⁻¹ g`
    have f2 := E.F_inv nz
    rw [mul_inv_rev, show r⁻¹ * g⁻¹ = r⁻¹ * ((g * g)⁻¹ * g) by group,
      shift _ _ (Mx.nz E (Mx.inv hr) hg) (S_inv gg), flipg _ (Mx.inv hr), f1, nu_inv] at f2
    have e1 : nu F (g * g) = 1 := by
      rcases E.S_cases gg with k | k
      · exact k
      · rw [k] at f2; rcases E.sF g with a | a <;> rw [a] at f2 <;> norm_num at f2
    -- compare the rows of `r` and `1` with the row of `g`
    have d : ∀ y, F (r * y) * F (g * y) = F y * F (g * y) - 2 * F g * iZ F y + 2 * F g * iZ F (r * y) := by
      intro y
      rcases iZ_def (F := F) y with ⟨a, a'⟩ | ⟨a, a'⟩ <;> rcases iZ_def (F := F) (r * y) with ⟨b, b'⟩ | ⟨b, b'⟩ <;> rw [a', b']
      · exact (both r hr y a b).elim
      · rw [flipZ r hr y a]
        obtain ⟨s, hs, rfl⟩ := Zs y a
        have : F (g * (s * g)) = nu F s := by
          rw [show g * (s * g) = (g * g) * (g⁻¹ * s * g) by group, E.F_mul gg, e1, one_mul, E.S_F (E.conjS hg hs), unsS s hs]
        rw [this, E.F_mul hs]
        have := E.S_cases hs
        rcases this with k | k <;> rw [k] <;> ring
      · rw [flipZ' r hr y b]
        obtain ⟨s, hs, k⟩ := Zs _ b
        have ye : y = r⁻¹ * (s * g) := by rw [← k]; group
        have w1 : F y = -(nu F s * F g) := by
          rw [ye, shift _ s (Mx.nz E (Mx.inv hr) hg) hs, flipg _ (Mx.inv hr)]; ring
        have hq' := Mx.inv hq
        have w2 : F (g * y) = nu F s := by
          rw [ye, show g * (r⁻¹ * (s * g)) = (g * r * g⁻¹)⁻¹ * ((g * g) * (g⁻¹ * s * g)) by group,
            E.F_mul' (E.S_mul gg (E.conjS hg hs)) (mposA _ hq').ne', E.nu_mul gg, e1, unsS s hs,
            E.F_eq (mposA _ hq') (Or.inl rfl) (one_mul _).symm]; ring
        rw [w1, w2]; rcases E.S_cases hs with k | k <;> rw [k] <;> ring
      · rw [E.jump hr.1 hr.2 hg a b]; ring
    have z0 : nu F (g * r⁻¹) = 0 := by
      rw [← nu_pair]; simp only [d]
      rw [avg_add, avg_sub, avg_mul, avg_mul, ps]
      show nu F g - 2 * F g * p + 2 * F g * p = 0; rw [hg]; ring
    have := E.mull hg r⁻¹
    rw [z0, abs_zero, nu_inv] at this; exact hr.1 (by linarith)
  -- two least elements differ by an element of `H`
  have uniq : ∀ r q, Mx F r → Mx F q → nu F (r * q⁻¹) = 1 := by
    intro r q hr hq
    have pos := (mposA r hr).trans_le (pr r q hr hq)
    by_contra hne
    have ha : |nu F (r * q⁻¹)| ≠ 1 := by rwa [abs_of_pos pos]
    have hm : Mx F (r * q⁻¹) := by
      have : nu F (r * q⁻¹) = nu F r := le_antisymm ((le_abs_self _).trans (hr.2 _ ha)) (pr r q hr hq)
      exact ⟨ha, by rw [this]; exact hr.2⟩
    have n := conjN _ hm
    have mk : ∀ r, Mx F r → Mx F (z * (g * r * g⁻¹)) := by
      intro r hr
      have : nu F (z * (g * r * g⁻¹)) = nu F r := by rw [nu_z E.oF, conjN r hr, neg_neg]
      exact ⟨by rw [this]; exact hr.1, by rw [this]; exact hr.2⟩
    have := pr _ _ (mk r hr) (mk q hq)
    rw [show z * (g * r * g⁻¹) * (z * (g * q * g⁻¹))⁻¹ = g * (r * q⁻¹) * g⁻¹ by
      rw [mul_inv_rev, ← mul_assoc, mul_assoc z, E.zc]; group, n] at this
    have := mposA _ (mk r hr)
    linarith
  -- fix one least element `r`
  obtain ⟨r, hr⟩ : ∃ r, Mx F r := ⟨r0, hr0⟩
  have rr : nu F (r * r) = 1 := by simpa using uniq r r⁻¹ hr (Mx.inv hr)
  have rS : ∀ s, |nu F s| = 1 → |nu F (r * s * r⁻¹)| = 1 := by
    intro s hs
    rcases E.S_cases hs with k | k
    · rw [uniq _ _ (Mx.mul E hr k) hr, abs_one]
    · have := uniq _ _ (Mx.mul E hr (h := z * s) (by rw [nu_z E.oF, k]; norm_num)) hr
      rw [show r * (z * s) * r⁻¹ = z * (r * s * r⁻¹) by rw [← mul_assoc, ← E.zc]; group, nu_z E.oF] at this
      rw [← abs_neg, this, abs_one]
  have rS' : ∀ s, |nu F s| = 1 → |nu F (r⁻¹ * s * r)| = 1 := by
    intro s hs
    have := E.S_mul (E.S_mul (S_inv (one rr)) (rS s hs)) (one rr)
    rwa [show (r * r)⁻¹ * (r * s * r⁻¹) * (r * r) = r⁻¹ * s * r by group] at this
  let K : G → Prop := fun x => |nu F x| = 1 ∨ |nu F (r * x)| = 1
  let B : G → Prop := fun x => nu F x = 0 ∨ nu F (r * x) = 0
  have comm : ∀ x, |nu F (r * (g * x))| = 1 - |nu F (r * x)| := by
    intro x
    have q : nu F (z * (g⁻¹ * r * g) * r⁻¹) = 1 := by
      have a : nu F (z * (g⁻¹ * r * g)) = nu F r := by
        have := conjN _ hr
        have e : g⁻¹ * r * g = (g * g)⁻¹ * (g * r * g⁻¹) * (g * g) := by group
        rw [nu_z E.oF, e, E.nu_mul' gg, E.nu_mul (S_inv gg), nu_inv, this]
        rcases E.S_cases gg with k | k <;> rw [k] <;> ring
      exact uniq _ _ ⟨by rw [a]; exact hr.1, by rw [a]; exact hr.2⟩ hr
    have e : r * (g * x) = g * ((g⁻¹ * r * g * r⁻¹) * (r * x)) := by group
    have q' : |nu F (g⁻¹ * r * g * r⁻¹)| = 1 := by
      rw [mul_assoc z, nu_z E.oF] at q; rw [← abs_neg, q, abs_one]
    rw [e, E.mull hg, E.nu_mul q', abs_mul, q', one_mul]
  have KB : ∀ x, K (g * x) ↔ B x := by
    intro x
    show (|nu F (g * x)| = 1 ∨ |nu F (r * (g * x))| = 1) ↔ _
    rw [E.mull hg, comm]
    constructor
    · rintro (h | h)
      · left; exact abs_eq_zero.1 (by linarith)
      · right; exact abs_eq_zero.1 (by linarith)
    · rintro (h | h) <;> rw [h] <;> norm_num
  have BK : ∀ x, B (g * x) ↔ K x := by
    intro x
    show (nu F (g * x) = 0 ∨ nu F (r * (g * x)) = 0) ↔ _
    rw [← abs_eq_zero, ← abs_eq_zero (a := nu F (r * (g * x))), E.mull hg, comm]
    constructor
    · rintro (h | h)
      · left; linarith
      · right; linarith
    · rintro (h | h) <;> rw [h] <;> norm_num
  have Bfl : ∀ y, B y → F (r * y) = -F y := by
    rintro y (h | h)
    · exact flipZ r hr y h
    · exact flipZ' r hr y h
  have Bnf : ∀ y, ¬ B y → F (r * y) = F y := by
    intro y h
    exact E.jump hr.1 hr.2 hg (fun k => h (Or.inl k)) (fun k => h (Or.inr k))
  have rrx : ∀ x, nu F (r * (r * x)) = nu F x := by
    intro x; rw [← mul_assoc, E.nu_mul (one rr), rr, one_mul]
  have Br : ∀ y, B (r * y) ↔ B y := by
    intro y; show (nu F (r * y) = 0 ∨ nu F (r * (r * y)) = 0) ↔ _
    rw [rrx]; exact or_comm
  have half : 1 ≤ 2 * nu F r := by
    have a := E.mulr hg r
    have : |nu F (r * g)| ≠ 1 := fun k => by
      rw [k, abs_of_pos (mposA r hr)] at a; linarith [mposA r hr]
    have := hr.2 _ this
    rw [a, abs_of_pos (mposA r hr)] at this; linarith
  have Kbig : ∀ y, K y → nu F r ≤ |nu F y| := by
    rintro y (h | h)
    · rw [h]; exact le_of_abs_le (E.le1 r)
    · have : nu F y = nu F r⁻¹ * nu F (r * y) := by
        rw [← E.nu_mul' h, inv_mul_cancel_left]
      rw [this, abs_mul, h, mul_one, nu_inv]; exact le_abs_self _
  -- not everything lies in `K ∪ B`
  have ex : ∃ x, ¬ K x ∧ ¬ B x := by
    by_contra hall
    push Not at hall
    have : ∀ y, 1 ≤ iZ F y + iZ F (r * y) + iZ F (g * y) + iZ F (r * (g * y)) := by
      intro y
      have nn : ∀ x, 0 ≤ iZ F x := fun x => by rcases iZ_def (F := F) x with ⟨_, k⟩ | ⟨_, k⟩ <;> rw [k] <;> norm_num
      have on : ∀ x, nu F x = 0 → iZ F x = 1 := fun x hx => by
        rcases iZ_def (F := F) x with ⟨_, k⟩ | ⟨k, _⟩
        · exact k
        · exact absurd hx k
      have n1 := nn y; have n2 := nn (r * y); have n3 := nn (g * y); have n4 := nn (r * (g * y))
      by_cases hK : K y
      · rcases (BK y).2 hK with h | h <;> have := on _ h <;> linarith
      · rcases hall y hK with h | h <;> have := on _ h <;> linarith
    have := avg_mono this
    rw [avg_const, avg_add, avg_add, avg_add, ps, ps] at this
    have e : avg (fun y => iZ F (r * (g * y))) = p := by
      have := ps (r * g); simpa only [mul_assoc] using this
    rw [e] at this
    have m := mp r hr
    have := mposA r hr
    have : avg (fun y => iZ F y) = p := rfl
    linarith
  obtain ⟨q, ⟨qK, qB⟩, qm⟩ := Set.exists_max_image {x | ¬ K x ∧ ¬ B x} (nu F) (Set.toFinite _) ex
  have Kz : ∀ x, K (z * x) ↔ K x := by
    intro x; show (|nu F (z * x)| = 1 ∨ |nu F (r * (z * x))| = 1) ↔ _
    rw [show r * (z * x) = z * (r * x) by rw [← mul_assoc, ← E.zc, mul_assoc], nu_z E.oF, nu_z E.oF, abs_neg, abs_neg]
  have Bz : ∀ x, B (z * x) ↔ B x := by
    intro x; show (nu F (z * x) = 0 ∨ nu F (r * (z * x)) = 0) ↔ _
    rw [show r * (z * x) = z * (r * x) by rw [← mul_assoc, ← E.zc, mul_assoc], nu_z E.oF, nu_z E.oF, neg_eq_zero, neg_eq_zero]
  have qm' : ∀ x, ¬ K x → ¬ B x → |nu F x| ≤ nu F q := by
    intro x h1 h2
    rcases abs_cases (nu F x) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · exact qm x ⟨h1, h2⟩
    · rw [← nu_z E.oF]; exact qm (z * x) ⟨by rwa [Kz], by rwa [Bz]⟩
  have qhalf : 1 ≤ 2 * nu F q := by
    have h1 := qm' q qK qB
    have h2 := qm' (g * q) (by rwa [KB]) (by rwa [BK])
    rw [E.mull hg] at h2; linarith
  have q1 : nu F q < 1 := lt_of_le_of_ne (le_of_abs_le (E.le1 q)) fun k => qK (Or.inl (one k))
  -- second jump
  have jump2 : ∀ y, ¬ B y → ¬ B (q * y) → F (q * y) = F y := by
    have key : ∀ y, ¬ B y → 1 - nu F q ≤ |nu F y| := by
      intro y hy
      by_cases hK : K y
      · have := Kbig y hK; linarith
      · have := qm' (g * y) (by rwa [KB]) (by rwa [BK])
        rw [E.mull hg] at this; linarith
    intro y h1 h2
    have k1 := key _ h1
    have k2 := key _ h2
    have t1 := nu_tri E.sF q y
    have t2 := nu_tri' E.sF q y
    have f1 := E.F_abs (x := y)
    have f2 := E.F_abs (x := q * y)
    rcases E.sF y with a | a <;> rcases E.sF (q * y) with b | b <;> rw [a] at f1 <;> rw [b] at f2 <;> rw [a, b] <;> linarith
  -- a translate of `B` by a non-element of `K` misses `B`
  have miss : ∀ x, ¬ K x → ∀ y, B y → ¬ B (x * y) := by
    intro x hx y hy hxy
    apply hx
    have c : ∀ a b, nu F a = 0 → nu F b = 0 → |nu F (b * a⁻¹)| = 1 := fun a b ha hb => E.ZZ ha hb
    rcases hy with h | h <;> rcases hxy with h' | h'
    · left; have := c _ _ h h'; rwa [mul_inv_cancel_right] at this
    · right; have := c _ _ h h'; rwa [show r * (x * y) * y⁻¹ = r * x by group] at this
    · right
      have := E.S_mul (rS _ (c _ _ h h')) (one rr)
      rwa [show r * (x * y * (r * y)⁻¹) * r⁻¹ * (r * r) = r * x * (r⁻¹ * r⁻¹ * r * r) by group,
        show r * x * (r⁻¹ * r⁻¹ * r * r) = r * x by group] at this
    · left; have := rS' _ (c _ _ h h')
      rwa [show r⁻¹ * (r * (x * y) * (r * y)⁻¹) * r = x by group] at this
  -- conjugates of least elements by zeros
  have conjZ : ∀ w, nu F w = 0 → Mx F (z * (w⁻¹ * r * w)) := by
    intro w h
    have a : nu F (w⁻¹ * r * w) = - nu F r := by
      have e : w⁻¹ * r * w = (g * w)⁻¹ * (g * r * g⁻¹) * (g * w) := by group
      have gw : |nu F (g * w)| = 1 := by rw [E.mulr h, hg]; norm_num
      rw [e, E.nu_mul' gw, E.nu_mul (S_inv gw), nu_inv, conjN r hr]
      rcases E.S_cases gw with k | k <;> rw [k] <;> ring
    have : nu F (z * (w⁻¹ * r * w)) = nu F r := by rw [nu_z E.oF, a, neg_neg]
    exact ⟨by rw [this]; exact hr.1, by rw [this]; exact hr.2⟩
  have right : ∀ v, ¬ B v → ∀ t, Mx F t → F (v * t) = F v := by
    intro v hv t ht
    have h1 : nu F v ≠ 0 := fun h => hv (Or.inl h)
    have h2 : nu F (v * t) ≠ 0 := by
      intro h
      have q := uniq _ _ (conjZ _ h) ht
      rw [mul_assoc z, nu_z E.oF] at q
      have q' : |nu F ((v * t)⁻¹ * r * (v * t) * t⁻¹)| = 1 := by rw [← abs_neg, q, abs_one]
      apply hv; right
      rw [show r * v = (v * t) * ((v * t)⁻¹ * r * (v * t) * t⁻¹) by group, E.nu_mul' q', h, zero_mul]
    have it := Mx.inv ht
    rw [← E.F_inv h2, mul_inv_rev, E.jump it.1 it.2 hg (by rwa [nu_inv]) (by rwa [← mul_inv_rev, nu_inv]), E.F_inv h1]
  -- the sign of a translate of `B`
  have sig : ∀ x, ¬ K x → ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ y, B y → F (x * y) = e * F y := by
    intro x hx
    have nzg : nu F (x * g) ≠ 0 := fun h => miss x hx g (Or.inl hg) (Or.inl h)
    have main : ∀ y, nu F y = 0 → F (x * y) = F (x * g) * F g * F y := by
      intro y hy
      obtain ⟨s, hs, rfl⟩ := Zs y hy
      rw [shift x s nzg hs, E.F_mul hs]; linear_combination (-(nu F s * F (x * g))) * E.sF.sq g
    refine ⟨F (x * g) * F g, ?_, ?_⟩
    · rcases E.sF (x * g) with a | a <;> rcases E.sF g with b | b <;> rw [a, b] <;> norm_num
    · rintro y (h | h)
      · exact main y h
      · -- `F(x r y) = -F(x y)`
        have m := main _ h
        have hn : ¬ B (x * y) := miss x hx y (Or.inr h)
        have k := right _ hn _ (conjZ _ h)
        rw [show x * y * (z * ((r * y)⁻¹ * r * (r * y))) = z * (x * (r * y)) by
          rw [← mul_assoc, ← E.zc]; group, E.oF, m, flipZ' r hr y h] at k
        linarith
  have Kinv : ¬ K q⁻¹ := by
    rintro (h | h)
    · exact qK (Or.inl (by rwa [nu_inv] at h))
    · apply qK; right
      have := E.S_mul (rS _ (S_inv h)) (one rr)
      rwa [show r * (r * q⁻¹)⁻¹ * r⁻¹ * (r * r) = r * q * (r⁻¹ * r⁻¹ * r * r) by group,
        show r * q * (r⁻¹ * r⁻¹ * r * r) = r * q by group] at this
  obtain ⟨e, he, s1⟩ := sig q qK
  obtain ⟨e', he', s2'⟩ := sig q⁻¹ Kinv
  have s2 : ∀ y, B (q * y) → F y = e' * F (q * y) := by
    intro y hy; have := s2' _ hy; rwa [inv_mul_cancel_left] at this
  have fin : ∀ x, (∀ y, F (x * y) = F y) → nu F x = 1 := fun x h => E.nu_of_F fun y => by rw [h, one_mul]
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · refine qK (Or.inl (one (fin q fun y => ?_)))
    by_cases h1 : B y
    · rw [s1 y h1, one_mul]
    by_cases h2 : B (q * y)
    · have := s2 y h2; linarith
    · exact jump2 y h1 h2
  · refine qK (Or.inr (one (fin (r * q) fun y => ?_)))
    rw [mul_assoc]
    by_cases h1 : B y
    · rw [Bnf _ (miss q qK y h1), s1 y h1, one_mul]
    by_cases h2 : B (q * y)
    · rw [Bfl _ h2]; have := s2 y h2; linarith
    · rw [Bnf _ h2, jump2 y h1 h2]
  · have a := fin (q * r) fun y => by
      rw [mul_assoc]
      by_cases h1 : B y
      · rw [s1 _ ((Br y).2 h1), Bfl _ h1]; ring
      have h1' : ¬ B (r * y) := by rwa [Br]
      by_cases h2 : B (q * (r * y))
      · have := s2 _ h2; rw [Bnf _ h1] at this; linarith
      · rw [jump2 _ h1' h2, Bnf _ h1]
    have := rS _ (one a)
    exact qK (Or.inr (by rwa [show r * (q * r) * r⁻¹ = r * q by group] at this))
  · have a := fin (r * q * r) fun y => by
      rw [mul_assoc, mul_assoc]
      by_cases h1 : B y
      · have h1' := (Br y).2 h1
        rw [Bnf _ (miss q qK _ h1'), s1 _ h1', Bfl _ h1]; ring
      have h1' : ¬ B (r * y) := by rwa [Br]
      by_cases h2 : B (q * (r * y))
      · rw [Bfl _ h2]; have := s2 _ h2; rw [Bnf _ h1] at this; linarith
      · rw [Bnf _ h2, jump2 _ h1' h2, Bnf _ h1]
    have := rS' _ (E.S_mul (one a) (S_inv (one rr)))
    exact qK (Or.inl (by rwa [show r⁻¹ * (r * q * r * (r * r)⁻¹) * r = q by group] at this))
end Ext
end DQ
