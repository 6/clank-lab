import DQ
import Mathlib.Basic.Real.Sign

/-!
The lemmas and theorems on sign functions in the paper, in the paper's form. `G` is a finite group. In `DQ/Avg.lean`,
`DQ/Three.lean`, `DQ/Nu.lean` and `DQ/Five.lean`: `Sgn f` says that `f` takes the values `1` and `-1`; `Odd' z f` that
`f (z * x) = -f x`; `SHom ψ` that `ψ` is a homomorphism to `{1, -1}`; `avg` is the average, `cor f ψ` the average of `f ψ`,
`tri f g h` the average of `f x * g y * h (x * y)`, and `nu F x` the average over `y` of `F y * F (x * y)`; `Near F z` says that
some odd homomorphism has correlation at least `1/√2` with `F` in absolute value.
-/

namespace Lemmas
open DQ
variable {G : Type*} [Group G] [Finite G]

theorem perm3 : ∀ p : Equiv.Perm (Fin 3), (p 0 = 0 ∧ p 1 = 1 ∧ p 2 = 2) ∨ (p 0 = 0 ∧ p 1 = 2 ∧ p 2 = 1) ∨
    (p 0 = 1 ∧ p 1 = 0 ∧ p 2 = 2) ∨ (p 0 = 1 ∧ p 1 = 2 ∧ p 2 = 0) ∨ (p 0 = 2 ∧ p 1 = 0 ∧ p 2 = 1) ∨
    (p 0 = 2 ∧ p 1 = 1 ∧ p 2 = 0) := by decide

/-- The two bounds on a triple correlation. The permutation `p` puts the three correlations in any order `u, v, w`, and `ε` is a
sign of `u`: either sign if `u = 0`. -/
theorem one {f : Fin 3 → G → ℝ} (hf : ∀ i, Sgn (f i)) {ψ : G → ℝ} (hψ : SHom ψ) (p : Equiv.Perm (Fin 3))
    {u v w ε r s : ℝ} (hu : u = cor (f (p 0)) ψ) (hv : v = cor (f (p 1)) ψ) (hw : w = cor (f (p 2)) ψ)
    (hε : (ε = 1 ∨ ε = -1) ∧ ε * |u| = u) (hr : r = ε * (v * w)) (hs : s = 2 * tri (f 0) (f 1) (f 2) - 1) :
    s ≤ (2 * |u| - 1) * (2 * r - 1) ∧ (r ≤ 0 → s ≤ 1 - 2 * |u| - 2 * |r|) := by
  obtain ⟨T0, T1, T2⟩ := lemma1_tri (hf 0) (hf 1) (hf 2) hψ
  have B : Bd u v w (tri (f 0) (f 1) (f 2)) := by
    rw [hu, hv, hw]
    rcases perm3 p with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rw [a, b, c]
    exacts [T0, T0.swap, T1, T1.swap, T2, T2.swap]
  have u1 : |u| ≤ 1 := by rw [hu]; exact cor_le_one (hf _) hψ.1
  obtain ⟨e, he⟩ := hε
  have er : |r| = |v * w| := by rw [hr, abs_mul]; rcases e with h | h <;> rw [h] <;> simp
  have uv : u * (v * w) = |u| * r := by rw [hr]; nth_rw 1 [← he]; ring
  unfold Bd at B; rw [uv, ← er] at B
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 u1) (sub_nonneg.2 (le_abs_self r))]
  · intro h; rw [abs_of_nonpos h] at B ⊢; nlinarith

/-- One correlation above `1/2` forces all three products above `1/2`, and two homomorphisms share a correlation of `1`. -/
theorem two {f : Fin 3 → G → ℝ} (hf : ∀ i, Sgn (f i)) {ψ : G → ℝ} (hψ : SHom ψ) :
    (1/2 < tri (f 0) (f 1) (f 2) → (∃ i, 1/2 < |cor (f i) ψ|) →
      1/2 < |cor (f 0) ψ * cor (f 1) ψ| ∧ 1/2 < |cor (f 0) ψ * cor (f 2) ψ| ∧ 1/2 < |cor (f 1) ψ * cor (f 2) ψ| ∧
      0 < cor (f 0) ψ * cor (f 1) ψ * cor (f 2) ψ) ∧
    ∀ φ : G → ℝ, SHom φ → ψ ≠ φ → ∀ i, |cor (f i) ψ| + |cor (f i) φ| ≤ 1 := by
  refine ⟨fun ht hi => ?_, fun φ hφ ne i => two_homs (hf i) hψ hφ ne⟩
  have T := lemma1_tri (hf 0) (hf 1) (hf 2) hψ
  have le : ∀ i, |cor (f i) ψ| ≤ 1 := fun i => cor_le_one (hf i) hψ.1
  have h0 : 1/2 < |cor (f 0) ψ| := by
    obtain ⟨i, hi⟩ := hi
    fin_cases i
    · exact hi
    · have := (T.2.1.big ht hi (le 1)).1
      rw [abs_mul] at this; nlinarith [abs_nonneg (cor (f 0) ψ), abs_nonneg (cor (f 2) ψ), le 2]
    · have := (T.2.2.big ht hi (le 2)).1
      rw [abs_mul] at this; nlinarith [abs_nonneg (cor (f 0) ψ), abs_nonneg (cor (f 1) ψ), le 1]
  obtain ⟨-, -, a, b, c, d⟩ := T.big ht h0 (le 0) (le 1) (le 2)
  exact ⟨c, b, a, by rwa [mul_assoc]⟩

theorem sign_of (a : ℝ) : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ e * a = |a| := by
  rcases abs_cases a with ⟨h, _⟩ | ⟨h, _⟩
  · exact ⟨1, .inl rfl, by rw [h, one_mul]⟩
  · exact ⟨-1, .inr rfl, by rw [h]; ring⟩

/-- The index-two step with equality. If no odd homomorphism on `G` has correlation above `1/2` with `f`, `g` or `h`, then one of
the three functions agrees on `M` with `ψ` or `-ψ`. -/
theorem eq_step {M : Subgroup G} {z : G} (hz : z ∈ M) (hM : M.index = 2) {f g h : G → ℝ} (hf : Sgn f) (hg : Sgn g) (hh : Sgn h)
    (ht : tri f g h = 1/2) {ψ : M → ℝ} (hψ : SHom ψ) (oψ : ψ ⟨z, hz⟩ = -1) {a b c : ℝ}
    (ha : a = cor (fun m : M => f m) ψ) (hb : b = cor (fun m : M => g m) ψ) (hc : c = cor (fun m : M => h m) ψ)
    (hab : 1/2 < |a * b| ∧ 1/2 < |a * c| ∧ 1/2 < |b * c| ∧ 0 < a * b * c)
    (hn : ∀ φ : G → ℝ, SHom φ → φ z = -1 → |cor f φ| ≤ 1/2 ∧ |cor g φ| ≤ 1/2 ∧ |cor h φ| ≤ 1/2) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      ((∀ m : M, f m = e * ψ m) ∨ (∀ m : M, g m = e * ψ m) ∨ ∀ m : M, h m = e * ψ m) := by
  obtain ⟨τ, hτ⟩ : ∃ τ, τ ∉ M := by
    by_contra k; push Not at k
    rw [(Subgroup.eq_top_iff' M).2 k, Subgroup.index_top] at hM; omega
  obtain ⟨h1, h2, h3, h4⟩ := hab
  rw [abs_mul] at h1 h2 h3
  have a1 : |a| ≤ 1 := by rw [ha]; exact cor_le_one (fun m => hf _) hψ.1
  have b1 : |b| ≤ 1 := by rw [hb]; exact cor_le_one (fun m => hg _) hψ.1
  have c1 : |c| ≤ 1 := by rw [hc]; exact cor_le_one (fun m => hh _) hψ.1
  have a2 : 1/2 < |a| := by nlinarith [abs_nonneg a, abs_nonneg b]
  have b2 : 1/2 < |b| := by nlinarith [abs_nonneg a, abs_nonneg b]
  have c2 : 1/2 < |c| := by nlinarith [abs_nonneg a, abs_nonneg c]
  rcases eq_or_lt_of_le a1 with a3 | a3
  · obtain ⟨e, he, k⟩ := cor_eq_one (fun m : M => hf m) hψ.1 (ha ▸ a3); exact ⟨e, he, .inl k⟩
  rcases eq_or_lt_of_le b1 with b3 | b3
  · obtain ⟨e, he, k⟩ := cor_eq_one (fun m : M => hg m) hψ.1 (hb ▸ b3); exact ⟨e, he, .inr (.inl k)⟩
  rcases eq_or_lt_of_le c1 with c3 | c3
  · obtain ⟨e, he, k⟩ := cor_eq_one (fun m : M => hh m) hψ.1 (hc ▸ c3); exact ⟨e, he, .inr (.inr k)⟩
  exfalso
  obtain ⟨p, hp, pa⟩ := sign_of a
  obtain ⟨q, hq, qb⟩ := sign_of b
  obtain ⟨r, hr, rc⟩ := sign_of c
  have pqr : p * q * r = 1 := by
    have pos : 0 < |a| * |b| * |c| := by positivity
    have e : p * q * r * (a * b * c) = |a| * |b| * |c| := by rw [← pa, ← qb, ← rc]; ring
    rcases hp with x | x <;> rcases hq with y | y <;> rcases hr with w | w <;> rw [x, y, w] at e ⊢ <;> norm_num at e ⊢ <;> linarith
  have sg : ∀ {k : G → ℝ} {e : ℝ}, Sgn k → (e = 1 ∨ e = -1) → Sgn fun x => e * k x := by
    intro k e hk he x
    rcases he with u | u <;> rcases hk x with v | v <;> simp [u, v]
  have cr : ∀ {H : Type _} [Finite H] (k φ : H → ℝ) (e : ℝ), cor (fun x => e * k x) φ = e * cor k φ := by
    intro H _ k φ e; unfold cor; rw [← avg_mul]; congr 1; funext x; ring
  have ab : ∀ {e x : ℝ}, (e = 1 ∨ e = -1) → |e * x| = |x| := by
    intro e x he; rcases he with u | u <;> simp [u]
  have tr : tri (fun x => p * f x) (fun x => q * g x) (fun x => r * h x) = tri f g h := by
    rw [← one_mul (tri f g h), ← pqr]; unfold tri
    rw [← avg_mul]; congr 1; funext x; rw [← avg_mul]; congr 1; funext y; ring
  refine step_lt hz hM hτ (sg hf hp) (sg hg hq) (sg hh hr) (by rw [tr, ht]) hψ oψ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [cr (fun m : M => f m), ← ha, pa]; exact a2
  · rw [cr (fun m : M => g m), ← hb, qb]; exact b2
  · rw [cr (fun m : M => h m), ← hc, rc]; exact c2
  · rw [cr (fun m : M => f m), ← ha, pa]; exact a3
  · rw [cr (fun m : M => g m), ← hb, qb]; exact b3
  · rw [cr (fun m : M => h m), ← hc, rc]; exact c3
  · intro φ hφ oφ
    rw [cr, cr, cr, ab hp, ab hq, ab hr]; exact hn φ hφ oφ

variable {F : G → ℝ} {z : G}

/-- A function that is not near a homomorphism has `t(F) ≤ 1/2`. With equality, `ν` has a zero and `F` is its sign. -/
theorem five {n : ℕ} (hG : Nat.card G = 2 ^ n) (zz : z * z = 1) (zc : ∀ x, z * x = x * z) (hF : Sgn F) (oF : Odd' z F)
    (hn : ¬ Near F z) : tri F F F ≤ 1/2 ∧ (tri F F F = 1/2 →
      avg (fun x => |nu F x|) = 1/2 ∧ (∃ g, nu F g = 0) ∧ ∀ x, nu F x ≠ 0 → F x = Real.sign (nu F x)) := by
  refine ⟨(extremal hG zz zc hF oF hn).1, fun ht => ?_⟩
  obtain ⟨g, hg⟩ := zero_exists n G hG z zz zc F hF oF hn ht
  have E := Ext.mk' hF oF zc hg ht
  refine ⟨?_, ⟨g, hg⟩, fun x hx => ?_⟩
  · rw [← ht, tri_eq_nu]; congr 1; funext x; exact (E.sg x).symm
  · have := E.sg x
    rcases lt_or_gt_of_ne hx with h | h
    · rw [Real.sign_of_neg h]; rw [abs_of_neg h] at this
      exact mul_right_cancel₀ hx (by linarith)
    · rw [Real.sign_of_pos h]; rw [abs_of_pos h] at this
      exact mul_right_cancel₀ hx (by linarith)

/-- The cyclic case: `G/N` is cyclic of order `4M`, generated by `rN`. -/
def Cyc (N : Subgroup G) [N.Normal] (r : G) (M : ℕ) : Prop :=
  orderOf (r : G ⧸ N) = 4 * M ∧ ∀ x : G ⧸ N, x ∈ Subgroup.zpowers (r : G ⧸ N)

/-- The dihedral case: `G/N` is dihedral of order `8M`. The rotation `rN` has order `4M`, and `ρN` is a reflection. -/
def Dih (N : Subgroup G) [N.Normal] (r ρ : G) (M : ℕ) : Prop :=
  orderOf (r : G ⧸ N) = 4 * M ∧ (ρ : G ⧸ N) ∉ Subgroup.zpowers (r : G ⧸ N) ∧ (ρ : G ⧸ N) * ρ = 1 ∧
    (ρ : G ⧸ N) * r * (ρ : G ⧸ N)⁻¹ = (r : G ⧸ N)⁻¹ ∧
    ∀ x : G ⧸ N, x ∈ Subgroup.zpowers (r : G ⧸ N) ∨ (ρ : G ⧸ N) * x ∈ Subgroup.zpowers (r : G ⧸ N)

/-- If `ν` has a zero then `t(F) ≤ 1/2`. With equality, `F` is a half-circle window on a cyclic or dihedral quotient. -/
theorem six (zz : z * z = 1) (zc : ∀ x, z * x = x * z) (hF : Sgn F) (oF : Odd' z F) (h0 : ∃ g, nu F g = 0) :
    tri F F F ≤ 1/2 ∧ (tri F F F = 1/2 →
      ∃ (N : Subgroup G) (_ : N.Normal) (r : G) (M : ℕ), z ∉ N ∧ (∀ n ∈ N, ∀ y, F (n * y) = F y ∧ F (y * n) = F y) ∧ 1 ≤ M ∧
        ((∃ n, Nat.card G = 2 ^ n) → ∃ j, M = 2 ^ j) ∧ (z : G ⧸ N) = (r : G ⧸ N) ^ (2 * M) ∧
        (∀ k : ℤ, -(2 * M) < k → k ≤ 2 * M → (F (r ^ k) = 1 ↔ -(M : ℤ) < k ∧ k ≤ M)) ∧
        (Cyc N r M ∨ ∃ ρ, Dih N r ρ M ∧ ∀ k : ℤ, F (ρ * r ^ k) = F (r ^ k))) := by
  obtain ⟨g, hg⟩ := h0
  refine ⟨zero_le_half hF oF zc hg, fun ht => ?_⟩
  obtain ⟨N, r, M, W⟩ := theorem6 hF oF zc hg ht
  have := W.nor
  have M1 := W.M1
  have zr : (z : G ⧸ N) = (r : G ⧸ N) ^ (2 * M) := by
    have h : (z : G ⧸ N) * (r : G ⧸ N) ^ (2 * M) = 1 := by
      rw [← QuotientGroup.mk_pow, ← QuotientGroup.mk_mul]; exact (QuotientGroup.eq_one_iff _).2 W.rz
    have h' : (z : G ⧸ N) * z = 1 := by rw [← QuotientGroup.mk_mul, zz]; rfl
    exact mul_left_cancel (h'.trans h.symm)
  have win : ∀ k : ℤ, -(2 * M) < k → k ≤ 2 * M → (F (r ^ k) = 1 ↔ -(M : ℤ) < k ∧ k ≤ M) := by
    intro k k1 k2
    rw [W.win k (by omega) (by omega)]; split_ifs with c <;> simp [c]; norm_num
  have ord : orderOf (r : G ⧸ N) = 4 * M := by
    have r4 : (r : G ⧸ N) ^ (4 * M) = 1 := by
      rw [show 4 * M = 2 * M + 2 * M by ring, pow_add, ← zr, ← QuotientGroup.mk_mul, zz]; rfl
    refine (orderOf_eq_iff (by omega)).2 ⟨r4, fun k k1 k2 hk => ?_⟩
    have key : ∀ j : ℕ, 0 < j → j < 2 * M → (r : G ⧸ N) ^ j ≠ 1 := by
      intro j j1 j2 hj
      rw [← QuotientGroup.mk_pow] at hj
      have a := W.FN _ ((QuotientGroup.eq_one_iff _).1 hj) (r ^ (M : ℤ))
      rw [← zpow_natCast, ← zpow_add, W.win _ (by omega) (by omega), W.win _ (by omega) (by omega),
        ite_eq_right (by omega), ite_eq_left (by omega)] at a
      norm_num at a
    rcases lt_trichotomy k (2 * M) with l | l | l
    · exact key k k2 l hk
    · rw [l, ← zr] at hk; exact W.zN ((QuotientGroup.eq_one_iff _).1 hk)
    · refine key (4 * M - k) (by omega) (by omega) ?_
      have := pow_add (r : G ⧸ N) (4 * M - k) k
      rw [Nat.sub_add_cancel k1.le, r4, hk, mul_one] at this; exact this.symm
  refine ⟨N, W.nor, r, M, W.zN, fun n hn y => ⟨W.FN n hn y, ?_⟩, M1, ?_, zr, win, ?_⟩
  · have := W.FN _ (W.nor.conj_mem n hn y) y
    rwa [inv_mul_cancel_right] at this
  · rintro ⟨n, hn⟩
    have d : 4 * M ∣ 2 ^ n := by
      rw [← ord, ← hn]; exact (orderOf_dvd_natCard _).trans (Subgroup.card_quotient_dvd_card N)
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 ((Dvd.intro_left 4 rfl).trans d)
    exact ⟨j, hj⟩
  · have one : ∀ {n}, n ∈ N → (n : G ⧸ N) = 1 := fun h => (QuotientGroup.eq_one_iff _).2 h
    rcases W.type with c | ⟨ρ, h1, h2, h3, h4, h5⟩
    · refine .inl ⟨ord, fun x => ?_⟩
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨k, n, hn, rfl⟩ := c x
      exact ⟨k, by simp [one hn]⟩
    · refine .inr ⟨ρ, ⟨ord, ?_, ?_, ?_, fun x => ?_⟩, fun k => h1 _⟩
      · rintro ⟨k, hk⟩
        refine h4 (-k) ((QuotientGroup.eq_one_iff _).1 ?_)
        have hk : (r : G ⧸ N) ^ k = ρ := hk
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_zpow, ← hk, zpow_neg, mul_inv_cancel]
      · rw [← QuotientGroup.mk_mul]; exact one h2
      · have := one h3
        rw [eq_inv_iff_mul_eq_one]; exact this
      · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
        obtain ⟨k, n, hn, rfl | rfl⟩ := h5 x
        · exact .inl ⟨k, by simp [one hn]⟩
        · have q : (ρ : G ⧸ N) * ρ = 1 := by rw [← QuotientGroup.mk_mul]; exact one h2
          exact .inr ⟨k, by simp [one hn, ← mul_assoc, q]⟩

/-- `Mx F r` says that `ν(r)` is the largest value of `|ν|` below `1`. Some such `r` is crossing. -/
theorem crossing (zc : ∀ x, z * x = x * z) (hF : Sgn F) (oF : Odd' z F) {g : G} (hg : nu F g = 0) (ht : tri F F F = 1/2) :
    ∃ r, Mx F r ∧ F (r * g) = -F (r⁻¹ * g) := (Ext.mk' hF oF zc hg ht).crossing hg

/-- info: 'Lemmas.six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms six
/-- info: 'Lemmas.eq_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eq_step

end Lemmas
