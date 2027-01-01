/-
  MasterLemma.lean: the master suffix-indistinguishability lemma for arbitrary finite tuples of
  prime-base automatic sequences, and its reformulation as a collision lemma.
-/
import Automatic
namespace CDM26

/-- A common multiple of given powers that stays coprime to `p`. -/
theorem coprime_common_multiple (p d : Nat) : ∀ l : List Nat,
    (∀ x ∈ l, 0 < x ∧ Nat.Coprime p x) →
    ∃ R, 0 < R ∧ Nat.Coprime p R ∧ ∀ x ∈ l, x ^ d ∣ R
  | [], _ => ⟨1, by decide, Nat.coprime_one_right p, by simp⟩
  | y :: l, h => by
    obtain ⟨R, h1, h2, h3⟩ := coprime_common_multiple p d l fun x hx => h x (by simp [hx])
    obtain ⟨hy, hy'⟩ := h y (by simp)
    refine ⟨y ^ d * R, Nat.mul_pos (Nat.pow_pos hy) h1,
      Nat.Coprime.mul_right (Nat.Coprime.pow_right d hy') h2, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with hx | hx
    · subst hx; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (h3 x hx) (Nat.dvd_mul_left _ _)

/-- **Master suffix-indistinguishability lemma.** Let `u i` be `ℓ i`-automatic for finitely many
primes `ℓ i`, and let `k = p ^ a * q` with `p` prime and `p, q` coprime. There is `M`, depending
only on the `u i`, such that for every `L` and all residues `x 0, …, x (M - 1)` modulo
`p ^ (a * L)` two indices `i < j < M` and integers `ni, nj > k ^ L` in the prescribed residue
classes (and divisible by `q ^ L`) are such that *no* `u t` distinguishes `ni + h` from
`nj + h`, for every `h < k ^ L` divisible by `p ^ (a * L)`. -/
theorem master_suffix_indistinguishability {r : Nat} (ℓ : Fin r → Nat) (Δ : Fin r → Nat)
    (u : ∀ i, Nat → Fin (Δ i)) (hℓ : ∀ i, IsPrime (ℓ i)) (hu : ∀ i, IsAuto (ℓ i) (u i))
    {p a q : Nat} (hp : IsPrime p) (hq : 1 ≤ q) (hc : Nat.Coprime p q) :
    ∃ M, ∀ (L : Nat) (x : Nat → Nat), (∀ μ, μ < M → x μ < p ^ (a * L)) →
      ∃ i j ni nj, i < j ∧ j < M ∧
        (p ^ a * q) ^ L < ni ∧ (p ^ a * q) ^ L < nj ∧
        ni % p ^ (a * L) = x i ∧ nj % p ^ (a * L) = x j ∧
        ni % q ^ L = 0 ∧ nj % q ^ L = 0 ∧
        ∀ h, h < (p ^ a * q) ^ L → p ^ (a * L) ∣ h → ∀ t, u t (ni + h) = u t (nj + h) := by
  -- the kernels
  obtain ⟨F, hF⟩ := Classical.skolem.1 fun i => hu i
  replace hF : ∀ i e r, r < ℓ i ^ e → (fun m => u i (ℓ i ^ e * m + r)) ∈ F i := fun i => by
    obtain ⟨_, _, h⟩ := hF i; exact h
  obtain ⟨V, hV⟩ := Classical.skolem.1 fun i => finite_lists (List.finRange (Δ i)) (F i).length
  -- all possible signatures
  obtain ⟨T, hT⟩ := finite_pi r (fun i => (Nat → Fin (Δ i)) × List (Fin (Δ i)))
    (fun i => (F i).flatMap fun f => (V i).map fun v => (f, v))
  refine ⟨T.length + 1, fun L x hx => ?_⟩
  have hp2 := hp.1
  have hkpos : 0 < (p ^ a * q) ^ L := Nat.pow_pos (Nat.mul_pos (Nat.pow_pos hp.pos) hq)
  have hsplit : (p ^ a * q) ^ L = p ^ (a * L) * q ^ L := by rw [Nat.mul_pow, ← Nat.pow_mul]
  have hPpos : 0 < p ^ (a * L) := Nat.pow_pos hp.pos
  have hPle : p ^ (a * L) ≤ (p ^ a * q) ^ L := by
    rw [hsplit]; exact Nat.le_mul_of_pos_right _ (Nat.pow_pos hq)
  -- a large uniform exponent
  obtain ⟨d, hd⟩ : ∃ d, ∀ b, 2 ≤ b → 2 * (p ^ a * q) ^ L < b ^ d :=
    ⟨2 * (p ^ a * q) ^ L, fun b hb => self_lt_pow hb _⟩
  have hdp := hd p hp2
  have hdL : a * L ≤ d := by
    have : p ^ (a * L) < p ^ d := by omega
    exact Nat.le_of_lt ((Nat.pow_lt_pow_iff_right hp.1).1 this)
  obtain ⟨R0, hR0, hR1, hR2⟩ := coprime_common_multiple p d
    (((List.finRange r).map ℓ).filter fun y => decide (y ≠ p)) (by
      intro y hy
      obtain ⟨h1, h2⟩ := List.mem_filter.1 hy
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 h1
      exact ⟨(hℓ i).pos, hp.coprime_of_ne (hℓ i) fun h => by simp [h] at h2⟩)
  have hR2 : ∀ i, ℓ i ≠ p → ℓ i ^ d ∣ R0 := fun i hi => hR2 _ (List.mem_filter.2
    ⟨List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩, by simpa using hi⟩)
  -- the integers `n μ`
  have hex : ∀ μ, ∃ n, p ^ d ≤ n ∧ n % p ^ d = x μ % p ^ d ∧ n % (q ^ L * R0) = 0 := by
    intro μ
    have hB : 0 < q ^ L * R0 := Nat.mul_pos (Nat.pow_pos hq) hR0
    obtain ⟨n, _, h1, h2⟩ := crt_two (Nat.pow_pos (n := d) hp.pos) hB
      (Nat.Coprime.mul_right (Nat.Coprime.pow d L hc) (Nat.Coprime.pow_left d hR1)) (x μ) 0
    refine ⟨n + p ^ d * (q ^ L * R0), ?_, ?_, ?_⟩
    · exact Nat.le_trans (Nat.le_mul_of_pos_right _ hB) (Nat.le_add_left _ _)
    · rw [Nat.add_mul_mod_self_left, h1]
    · rw [Nat.add_mul_mod_self_right, h2, Nat.zero_mod]
  obtain ⟨n, hn⟩ := Classical.skolem.1 hex
  -- pigeonhole on signatures
  obtain ⟨i, j, hij, hj, hs⟩ := pigeonhole_list
    (fun μ => fun t => ((if ℓ t = p then fun m => u t (p ^ (a * L) * m + x μ) else u t :
        Nat → Fin (Δ t)), (F t).map fun f => f (n μ / ℓ t ^ d))) T (by
      intro μ hμ
      refine hT _ fun t => List.mem_flatMap.2 ⟨_, ?_, List.mem_map.2 ⟨_, hV t _
        (by rw [List.length_map]) (fun _ _ => List.mem_finRange _), rfl⟩⟩
      by_cases ht : ℓ t = p
      · simp only [ht, ite_true]
        have := hF t (a * L) (x μ) (by rw [ht]; exact hx μ (by omega))
        rwa [ht] at this
      · simp only [ht, ite_false]
        simpa using hF t 0 0 (by simp))
  have hxd : ∀ μ, μ < T.length + 1 → n μ % p ^ d = x μ := fun μ hμ => by
    rw [(hn μ).2.1, Nat.mod_eq_of_lt]
    have := hx μ hμ
    omega
  have hres : ∀ μ, μ < T.length + 1 → n μ % p ^ (a * L) = x μ := fun μ hμ => by
    rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p hdL), hxd μ hμ, Nat.mod_eq_of_lt (hx μ hμ)]
  have hqz : ∀ μ, n μ % q ^ L = 0 := fun μ => Nat.mod_eq_zero_of_dvd
    (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_of_mod_eq_zero (hn μ).2.2))
  have hi : i < T.length + 1 := by omega
  refine ⟨i, j, n i, n j, hij, hj, ?_, ?_, hres i hi, hres j hj, hqz i, hqz j, ?_⟩
  · have := (hn i).1; omega
  · have := (hn j).1; omega
  intro h hh hdvd t
  have hst := congrFun hs t
  simp only [Prod.mk.injEq] at hst
  obtain ⟨hg, hev⟩ := hst
  have hev : ∀ f ∈ F t, f (n i / ℓ t ^ d) = f (n j / ℓ t ^ d) := List.map_inj_left.1 hev
  by_cases ht : ℓ t = p
  · -- the base `p` itself
    simp only [ht, ite_true] at hg
    rw [ht] at hev
    obtain ⟨H, rfl⟩ := hdvd
    have hF' := hF t d
    rw [ht] at hF'
    have hxi := hx i hi
    have hf := hF' (x i + p ^ (a * L) * H) (by omega)
    have hpd : p ^ d = p ^ (a * L) * p ^ (d - a * L) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' hdL]
    have e1 : ∀ μ m, p ^ d * m + (x μ + p ^ (a * L) * H)
        = p ^ (a * L) * (p ^ (d - a * L) * m + H) + x μ := by
      intro μ m
      rw [hpd, Nat.mul_add, Nat.mul_assoc]; omega
    have h1 := hev _ hf
    have hni : n i + p ^ (a * L) * H = p ^ d * (n i / p ^ d) + (x i + p ^ (a * L) * H) := by
      have := Nat.div_add_mod (n i) (p ^ d)
      rw [hxd i hi] at this
      omega
    have hnj : n j + p ^ (a * L) * H = p ^ d * (n j / p ^ d) + (x j + p ^ (a * L) * H) := by
      have := Nat.div_add_mod (n j) (p ^ d)
      rw [hxd j hj] at this
      omega
    rw [hni, hnj]
    refine h1.trans ?_
    rw [e1, e1]
    exact congrFun hg _
  · -- all other bases
    have hlt := hd (ℓ t) (hℓ t).1
    have h1 := hev _ (hF t d h (by omega))
    have hz : ∀ μ, n μ + h = ℓ t ^ d * (n μ / ℓ t ^ d) + h := fun μ => by
      rw [Nat.mul_div_cancel']
      exact Nat.dvd_trans (hR2 t ht) (Nat.dvd_trans (Nat.dvd_mul_left _ _)
        (Nat.dvd_of_mod_eq_zero (hn μ).2.2))
    rw [hz i, hz j]
    exact h1

/-- Solving a linear congruence. -/
theorem solve_linear {D P : Nat} (hP : 0 < P) (hD : Nat.Coprime D P) (W y : Nat) :
    ∃ x, x < P ∧ (D * x + W) % P = y % P := by
  obtain ⟨i, hi⟩ := exists_inv hP hD
  refine ⟨(i * (y + (P - 1) * W)) % P, Nat.mod_lt _ hP, ?_⟩
  have h1 : (D * ((i * (y + (P - 1) * W)) % P)) % P = (y + (P - 1) * W) % P := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc]
    have := mod_mul_congr hi (rfl : (y + (P - 1) * W) % P = _)
    simpa using this
  rw [mod_add_congr h1 rfl]
  have h2 : y + (P - 1) * W + W = y + P * W := by
    obtain ⟨C, rfl⟩ : ∃ C, P = C + 1 := ⟨P - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    grind
  rw [h2, Nat.add_mul_mod_self_left]

/-- **Collision lemma.** For `s ∈ 𝒢`, `k = p ^ a * q` and `D` coprime to `k`: given arbitrary
targets `y 0, y 1, …`, two of them (`i < j < M`) cannot be told apart by `s`, whatever residue `z`
modulo `q ^ L` is prescribed for `D * N + W`. -/
theorem collision {α : Type} {s : Nat → α} (hs : InG s) {p a q : Nat} (hp : IsPrime p)
    (hq : 2 ≤ q) (hc : Nat.Coprime p q) (D W : Nat) (hD : Nat.Coprime D (p ^ a * q)) :
    ∃ M, ∀ (L : Nat) (y : Nat → Nat), ∃ i j, i < j ∧ j < M ∧ ∀ z, ∃ N1 N2, s N1 = s N2 ∧
      (p ^ a * q) ^ L < D * N1 + W ∧ (p ^ a * q) ^ L < D * N2 + W ∧
      (D * N1 + W) % p ^ (a * L) = y i % p ^ (a * L) ∧ (D * N1 + W) % q ^ L = z % q ^ L ∧
      (D * N2 + W) % p ^ (a * L) = y j % p ^ (a * L) ∧ (D * N2 + W) % q ^ L = z % q ^ L := by
  obtain ⟨r, ℓ, Δ, u, φ, h1, _, h3, h4⟩ := hs
  obtain ⟨M, hM⟩ := master_suffix_indistinguishability ℓ Δ u h1 h3 (a := a) hp
    (show 1 ≤ q by omega) hc
  have hD1 : 1 ≤ D := by
    rcases Nat.eq_zero_or_pos D with h | h
    · subst h
      have h5 : p ^ a * q = 1 := by simpa [Nat.Coprime] using hD
      have h6 := Nat.mul_le_mul (show 1 ≤ p ^ a from Nat.pow_pos hp.pos) hq
      omega
    · exact h
  refine ⟨M, fun L y => ?_⟩
  have hP : 0 < p ^ (a * L) := Nat.pow_pos hp.pos
  have hQ : 0 < q ^ L := Nat.pow_pos (by omega)
  have hDP : Nat.Coprime D (p ^ (a * L)) := by
    rw [Nat.pow_mul]
    exact Nat.Coprime.pow_right L (Nat.Coprime.coprime_dvd_right (Nat.dvd_mul_right _ _) hD)
  have hDQ : Nat.Coprime D (q ^ L) :=
    Nat.Coprime.pow_right L (Nat.Coprime.coprime_dvd_right (Nat.dvd_mul_left _ _) hD)
  obtain ⟨x, hx⟩ := Classical.skolem.1 fun μ => solve_linear hP hDP W (y μ)
  obtain ⟨i, j, ni, nj, hij, hj, hi1, hj1, hi2, hj2, hi3, hj3, hh⟩ := hM L x fun μ _ => (hx μ).1
  refine ⟨i, j, hij, hj, fun z => ?_⟩
  obtain ⟨h0, _, hh0⟩ := solve_linear hQ hDQ W z
  obtain ⟨h, hlt, e1, e2⟩ := crt_two hP hQ (Nat.Coprime.pow _ L hc) 0 h0
  have hdvd : p ^ (a * L) ∣ h := Nat.dvd_of_mod_eq_zero (by rw [e1, Nat.zero_mod])
  have hlt' : h < (p ^ a * q) ^ L := by rwa [Nat.mul_pow, ← Nat.pow_mul]
  have big : ∀ n, (p ^ a * q) ^ L < n → (p ^ a * q) ^ L < D * (n + h) + W := fun n hn => by
    have := Nat.mul_le_mul hD1 (Nat.le_refl (n + h))
    omega
  have modp : ∀ n v, n % p ^ (a * L) = x v →
      (D * (n + h) + W) % p ^ (a * L) = y v % p ^ (a * L) := fun n v hn => by
    rw [← (hx v).2]
    refine mod_add_congr (mod_mul_congr rfl ?_) rfl
    rw [mod_add_congr (c := h) (d := 0) rfl e1, Nat.add_zero, hn, Nat.mod_eq_of_lt (hx v).1]
  have modq : ∀ n, n % q ^ L = 0 → (D * (n + h) + W) % q ^ L = z % q ^ L := fun n hn => by
    rw [← hh0]
    refine mod_add_congr (mod_mul_congr rfl ?_) rfl
    rw [mod_add_congr (a := n) (b := 0) (hn.trans (Nat.zero_mod _).symm) e2, Nat.zero_add]
  refine ⟨ni + h, nj + h, ?_, big _ hi1, big _ hj1, modp _ i hi2, modq _ hi3,
    modp _ j hj2, modq _ hj3⟩
  rw [h4, h4]
  congr 1
  funext t
  exact hh h hlt' hdvd t

end CDM26
