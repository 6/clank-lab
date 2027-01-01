import DQ.Step

/-! Theorem 3, the three-function theorem. -/
namespace DQ
open Finset
universe u

/-- `f` changes sign under the central involution `z`. -/
def Odd' {G : Type*} [Group G] (z : G) (f : G → ℝ) : Prop := ∀ x, f (z * x) = -f x

section
variable {G : Type*} [Group G] [Finite G]

omit [Group G] in
theorem cor_smul (e : ℝ) (f ψ : G → ℝ) : cor (fun x => e * f x) ψ = e * cor f ψ := by
  unfold cor; rw [← avg_mul]; congr 1; funext x; ring

theorem tri_smul (a b c : ℝ) (f g h : G → ℝ) :
    tri (fun x => a * f x) (fun x => b * g x) (fun x => c * h x) = a * b * c * tri f g h := by
  unfold tri; rw [← avg_mul]; congr 1; funext x; rw [← avg_mul]; congr 1; funext y; ring

theorem tri_shift (p q : G) (f g h : G → ℝ) :
    tri (fun x => f (p * x)) (fun x => g (x * q)) (fun x => h (p * x * q)) = tri f g h := by
  unfold tri
  rw [← avg_equiv (Equiv.mulLeft p) (fun x => avg fun y => f x * g y * h (x * y))]
  congr 1; funext x
  rw [← avg_equiv (Equiv.mulRight q) (fun y => f (Equiv.mulLeft p x) * g y * h (Equiv.mulLeft p x * y))]
  congr 1; funext y; simp [mul_assoc]

omit [Group G] [Finite G] in
theorem sgn_fix {a : ℝ} (_ : 1/2 < |a|) : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ e * a = |a| := by
  rcases abs_cases a with ⟨k, _⟩ | ⟨k, _⟩
  · exact ⟨1, Or.inl rfl, by rw [k, one_mul]⟩
  · exact ⟨-1, Or.inr rfl, by rw [k]; ring⟩

theorem Sgn.smul {α : Type*} {f : α → ℝ} (h : Sgn f) {e : ℝ} (he : e = 1 ∨ e = -1) : Sgn fun x => e * f x := by
  intro x; show e * f x = 1 ∨ e * f x = -1
  rcases he with k | k <;> rcases h x with l | l <;> rw [k, l] <;> norm_num

/-- The step without the sign normalisation. -/
theorem step' {M : Subgroup G} {τ z : G} (hz : z ∈ M) (hM : M.index = 2) (hτ : τ ∉ M) {f g h : G → ℝ}
    (hf : Sgn f) (hg : Sgn g) (hh : Sgn h) (ht : 1/2 < tri f g h)
    (ht0 : 1/2 < tri (fun m : M => f m) (fun m : M => g m) (fun m : M => h m))
    (ih : ∃ ψ : M → ℝ, SHom ψ ∧ ψ ⟨z, hz⟩ = -1 ∧ 1/2 < |cor (fun m : M => f m) ψ|) :
    ∃ φ : G → ℝ, SHom φ ∧ φ z = -1 ∧ 1/2 < |cor f φ| := by
  obtain ⟨ψ, hψ, oψ, ha⟩ := ih
  have sf : Sgn fun m : M => f m := fun m => hf m
  have sg : Sgn fun m : M => g m := fun m => hg m
  have sh : Sgn fun m : M => h m := fun m => hh m
  obtain ⟨hb, hc, -, -, -, pos⟩ := (lemma1_tri sf sg sh hψ).big ht0 ha (cor_le_one sf hψ.1)
    (cor_le_one sg hψ.1) (cor_le_one sh hψ.1)
  obtain ⟨e1, s1, k1⟩ := sgn_fix ha
  obtain ⟨e2, s2, k2⟩ := sgn_fix hb
  obtain ⟨e3, s3, k3⟩ := sgn_fix hc
  have prod : e1 * e2 * e3 = 1 := by
    have : 0 < e1 * e2 * e3 := by
      have q : 0 < (e1 * e2 * e3) * (cor (fun m : M => f m) ψ * (cor (fun m : M => g m) ψ * cor (fun m : M => h m) ψ)) := by
        have : (e1 * e2 * e3) * (cor (fun m : M => f m) ψ * (cor (fun m : M => g m) ψ * cor (fun m : M => h m) ψ))
          = |cor (fun m : M => f m) ψ| * |cor (fun m : M => g m) ψ| * |cor (fun m : M => h m) ψ| := by
          rw [← k1, ← k2, ← k3]; ring
        rw [this]; exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
      exact (pos_iff_pos_of_mul_pos q).2 pos
    rcases s1 with r | r <;> rcases s2 with r' | r' <;> rcases s3 with r'' | r'' <;>
      rw [r, r', r''] at this ⊢ <;> first | (norm_num; done) | (norm_num at this; done)
  obtain ⟨φ, hφ, oφ, k⟩ := step hz hM hτ (hf.smul s1) (hg.smul s2) (hh.smul s3)
    (by rw [tri_smul, prod, one_mul]; exact ht) hψ oψ
    (by have := cor_smul e1 (fun m : M => f m) ψ; rw [this, k1]; exact ha)
    (by have := cor_smul e2 (fun m : M => g m) ψ; rw [this, k2]; exact hb)
    (by have := cor_smul e3 (fun m : M => h m) ψ; rw [this, k3]; exact hc)
  refine ⟨φ, hφ, oφ, ?_⟩
  rw [cor_smul, abs_mul] at k
  have : |e1| = 1 := by rcases s1 with r | r <;> rw [r] <;> norm_num
  rwa [this, one_mul] at k
end

/-- Theorem 3, with one correlation; Lemma 2 gives the rest. -/
theorem three_aux (n : ℕ) : ∀ (G : Type u) [Group G] [Finite G], Nat.card G = 2 ^ n →
    ∀ z : G, z * z = 1 → (∀ x, z * x = x * z) → ∀ f g h : G → ℝ, Sgn f → Sgn g → Sgn h →
    Odd' z f → Odd' z g → Odd' z h → 1/2 < tri f g h →
    ∃ φ : G → ℝ, SHom φ ∧ φ z = -1 ∧ 1/2 < |cor f φ| := by
  induction n with
  | zero =>
    intro G _ _ hG z _ _ f g h hf _ _ of _ _ _
    exfalso
    have : Subsingleton G := (Nat.card_eq_one_iff_unique.1 (by simpa using hG)).1
    have k := of 1
    rw [Subsingleton.elim (z * 1) 1] at k
    have := hf.sq 1
    have : f 1 = 0 := by linarith
    rcases hf 1 with l | l <;> rw [this] at l <;> norm_num at l
  | succ n ih =>
    intro G _ _ hG z zz zc f g h hf hg hh of og oh ht
    have z1 : z ≠ 1 := by
      rintro rfl
      have k := of 1
      rw [one_mul] at k
      rcases hf 1 with l | l <;> rw [l] at k <;> norm_num at k
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · -- `G = {1, z}`
      have two : ∀ x : G, x = 1 ∨ x = z := by
        obtain ⟨y, _, hy⟩ := (Nat.card_eq_two_iff' (1 : G)).1 (by simpa using hG)
        intro x
        by_cases hx : x = 1
        · exact Or.inl hx
        · exact Or.inr ((hy x hx).trans (hy z z1).symm)
      have fz : f z = -f 1 := by simpa using of 1
      have s1 := hf.sq 1
      refine ⟨fun x => f 1 * f x, ⟨hf.smul (hf 1), ?_⟩, by show f 1 * f z = -1; rw [fz]; linarith, ?_⟩
      · intro x y
        rcases two x with rfl | rfl <;> rcases two y with rfl | rfl <;>
          simp only [one_mul, mul_one, zz, fz] <;> nlinarith
      · have : cor f (fun x => f 1 * f x) = f 1 := by
          unfold cor
          have : ∀ x, f x * (f 1 * f x) = f 1 := fun x => by linear_combination (f 1) * hf.sq x
          simp only [this]; exact avg_const _
        rw [this, hf.abs]; norm_num
    · haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have cz : Nat.card (Subgroup.zpowers z) = 2 ^ 1 := by
        rw [Nat.card_zpowers, pow_one]; exact orderOf_eq_prime (by rw [pow_two, zz]) z1
      obtain ⟨M, cM, zM⟩ := Sylow.exists_subgroup_card_pow_prime_le (G := G) 2 (m := n)
        (by rw [hG]; exact pow_dvd_pow 2 (Nat.le_succ n)) (Subgroup.zpowers z) cz hn
      have hz : z ∈ M := zM (Subgroup.mem_zpowers z)
      have hM : M.index = 2 := by
        have := M.card_mul_index
        rw [cM, hG, pow_succ] at this
        exact Nat.eq_of_mul_eq_mul_left (by positivity) this
      obtain ⟨τ, hτ⟩ : ∃ τ, τ ∉ M := by
        by_contra hcon; push Not at hcon
        rw [(Subgroup.eq_top_iff' M).2 hcon, Subgroup.index_top] at hM; norm_num at hM
      -- reduction to the test `00` after shifting by `p`, `q`
      have main : ∀ p q : G, 1/2 < tri (fun m : M => f (p * m)) (fun m : M => g (m * q)) (fun m : M => h (p * m * q)) →
          ∃ φ : G → ℝ, SHom φ ∧ φ z = -1 ∧ 1/2 < |cor f φ| := by
        intro p q ht0
        have ps : ∀ x, p * (z * x) = z * (p * x) := fun x => by rw [← mul_assoc, ← zc p, mul_assoc]
        obtain ⟨φ, hφ, oφ, k⟩ := step' (f := fun x => f (p * x)) (g := fun x => g (x * q)) (h := fun x => h (p * x * q))
          hz hM hτ (fun x => hf _) (fun x => hg _) (fun x => hh _) (by rw [tri_shift]; exact ht) ht0
          (ih M cM ⟨z, hz⟩ (Subtype.ext zz) (fun x => Subtype.ext (zc x)) _ _ _
            (fun x => hf _) (fun x => hg _) (fun x => hh _)
            (fun x => by show f (p * (z * x)) = _; rw [ps, of])
            (fun x => by show g (z * x * q) = _; rw [mul_assoc, og])
            (fun x => by show h (p * (z * x) * q) = _; rw [ps, mul_assoc, oh]) ht0)
        refine ⟨φ, hφ, oφ, ?_⟩
        have : cor (fun x => f (p * x)) φ = φ p * cor f φ := by
          unfold cor
          rw [← avg_equiv (Equiv.mulLeft p) (fun x => f x * φ x), ← avg_mul]
          congr 1; funext x
          simp only [Equiv.coe_mulLeft, hφ.2]
          linear_combination (-(f (p * x) * φ x)) * hφ.1.sq p
        rwa [this, abs_mul, hφ.1.abs, one_mul] at k
      by_contra hcon
      have A := tri_split hM hτ f g h
      have a1 := main 1 1
      have a2 := main 1 τ
      have a3 := main τ 1
      have a4 := main τ τ
      simp only [one_mul, mul_one] at a1 a2 a3 a4
      have b1 := not_lt.1 fun k => hcon (a1 k)
      have b2 := not_lt.1 fun k => hcon (a2 k)
      have b3 := not_lt.1 fun k => hcon (a3 k)
      have b4 := not_lt.1 fun k => hcon (a4 k)
      linarith

/-- **Theorem 3.** If three odd sign functions on a finite 2-group have triple correlation above 1/2, one odd
homomorphism has all three pairwise products of correlations above 1/2 in absolute value. -/
theorem three_functions {G : Type u} [Group G] [Finite G] {n : ℕ} (hG : Nat.card G = 2 ^ n)
    {z : G} (zz : z * z = 1) (zc : ∀ x, z * x = x * z) {f g h : G → ℝ} (hf : Sgn f) (hg : Sgn g) (hh : Sgn h)
    (of : Odd' z f) (og : Odd' z g) (oh : Odd' z h) (ht : 1/2 < tri f g h) :
    ∃ φ : G → ℝ, SHom φ ∧ φ z = -1 ∧ 1/2 < |cor f φ * cor g φ| ∧ 1/2 < |cor f φ * cor h φ| ∧
      1/2 < |cor g φ * cor h φ| ∧ 0 < cor f φ * (cor g φ * cor h φ) := by
  obtain ⟨φ, hφ, oφ, k⟩ := three_aux n G hG z zz zc f g h hf hg hh of og oh ht
  obtain ⟨-, -, p, q, r, s⟩ := (lemma1_tri hf hg hh hφ).big ht k (cor_le_one hf hφ.1)
    (cor_le_one hg hφ.1) (cor_le_one hh hφ.1)
  exact ⟨φ, hφ, oφ, r, q, p, s⟩

end DQ
