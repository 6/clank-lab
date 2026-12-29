import Et0l.Geometry.JunctionA.Connections
import Et0l.Geometry.JunctionA.Ends

/-!
# Junctions in Case A

Five families with the generators as steps give five rays. Four of them form a chain, and a vertex
of degree `d` uses the first `d + 1` of these.
-/

namespace Et0l.JunctionA

open Et0l.Families Et0l.Edge Et0l.Junction

variable {G : Type} [Group G] {k : ℕ} {φ : Fin k → G}

theorem le_sum {n : ℕ} (f : Fin n → ℕ) (j : Fin n) : f j ≤ ∑ i, f i :=
  Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

/-- The chain for the first `e + 2` rays. -/
theorem exists_chain' {ω : Fin 5 → ℕ → G} (hφ : IsSymmGen φ) (h1 : OneEnded φ) (h : Rays φ ω)
    (F : ℕ) {e : ℕ} (he : e ≤ 2) : ∃ v : Fin (e + 2) → Fin 5, Function.Injective v ∧
      ∀ q : Fin (e + 1), Lk φ (fun m => ω (v m)) F (fun m => m ≠ q.castSucc ∧ m ≠ q.succ)
        q.castSucc q.succ := by
  obtain ⟨v, hv, hL⟩ := exists_chain hφ h1 h F
  have hf : Function.Injective (Fin.castLE (show e + 2 ≤ 4 by omega)) := Fin.castLE_injective _
  refine ⟨fun m => v (Fin.castLE (by omega) m), hv.comp hf, fun q t => ?_⟩
  obtain ⟨i, i', L⟩ := hL (Fin.castLE (by omega) q) t
  exact ⟨i, i', L.mono fun y hy => ⟨hy.1, fun m hm => hy.2 (Fin.castLE (by omega) m)
    ⟨fun h2 => hm.1 (hf h2), fun h2 => hm.2 (hf h2)⟩⟩⟩

theorem statement : StatementA := by
  intro G _ k φ hφ h1 hG Δ₀ T d hT hd hd3
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  let st : Fin (k + 1) → G := Fin.cons 1 φ
  have hst : ∀ c, wlen φ (st c) ≤ 1 := Fin.cases (by simp [st, wlen_one]) fun c => by
    simpa [st, eval] using wlen_le_of_eval (φ := φ) [c]
  refine ⟨⊤, le_rfl, rfl, k + 1, 5, st, Or.inl ⟨by simp [st, Fin.range_cons], hG⟩, ?_⟩
  intro P M Fm N hN hF b hb w ω hw hω
  have hρ := rays_of_good hN hF hst hb hw hω
  set ρ : Fin 5 → ℕ → G := fun j => val st (ω j)
  obtain ⟨E, hE, hs, hI⟩ := exists_ends hφ h1 hF hst hw hρ hT Δ₀
  refine ⟨E, hE, hI, fun m R i₀ => ?_⟩
  -- the constants
  set R₁ := ∑ j, R j
  obtain ⟨J, hJ⟩ := hρ.self (2 * R₁ + 1)
  set F := 2 * R₁ + J + 1000 * T
  obtain ⟨C₀, hC₀⟩ := hρ.disj hφ F
  obtain ⟨v, hv, hL⟩ := exists_chain' hφ h1 hρ F (e := e) (by omega)
  have hρv := hρ.comp hv
  obtain ⟨c, hc⟩ := exists_cfg hφ h1 hρv (E := R₁ + J) (F := F) (by omega) F hL (C₀ + R₁)
  set Q := c.a (Fin.last _) + c.r (e + 2) + 11 * T
  refine ⟨fun p => v p.castSucc, fun _ => 1, fun p => i₀ _, Q,
    hv.comp (Fin.castSucc_injective _), fun p g _ => ⟨Iff.rfl, fun _ => Iff.rfl⟩,
    fun _ => by simp [dst_self], fun t => ?_⟩
  set t' := t + 11 * T + c.r (e + 2) + F + 1 + ∑ p, c.a p + ∑ q, c.b q
  -- the words agree with the infinite words as far as they matter
  obtain ⟨C, e', h2, -⟩ := exists_long hF
  set I := C * (t' + R₁ + 1) ^ e'
  choose n₀ hn₀ using fun j => hω j I
  refine ⟨t', ∑ j, n₀ j, fun n hn hn' x σ S a hS => ?_⟩
  refine Setup.connect (J := J) (R := R₁) (c := c) (S := S) (b := a) (t := t') ⟨hφ, hρv,
    fun j => hJ _, fun m m' hm y h3 h4 => ?_, hT, by omega, le_rfl, fun p => ?_, fun q => ?_,
    by omega, fun p τ => ?_, hS.far, fun p τ g hg hg' => ?_, hS.apart⟩ (by omega) le_rfl
  · have := hC₀ _ _ (hv.ne hm) y h3 h4
    omega
  · have := le_sum c.a p
    omega
  · have := le_sum c.b q
    omega
  · obtain ⟨a', -, h3, h4⟩ := hS.link p τ
    rw [one_mul] at h4
    exact ⟨a', h3.trans (le_sum R _), h4⟩
  · obtain ⟨i, hi, h3⟩ := hS.tube p τ g hg hg'
    have h4 := le_sum R (v p.castSucc)
    replace h3 : dst φ ((Fm (b (v p.castSucc))).U n (x p) i) g ≤ R₁ := by
      rw [one_mul] at h3; exact h3.trans h4
    have h5 := h2 (b (v p.castSucc)) n hn (x p) 0 i (Nat.zero_le _) hi
    have h6 := dst_tri hφ 1 g ((Fm (b (v p.castSucc))).U n (x p) i)
    rw [dst_comm hφ g] at h6
    rw [show (Fm (b (v p.castSucc))).U n (x p) 0 = 1 by simp [Fam.U]] at h5
    have h7 : i ≤ I := by
      have := Nat.mul_le_mul_left C (Nat.pow_le_pow_left
        (show dst φ 1 ((Fm (b (v p.castSucc))).U n (x p) i) + 1 ≤ t' + R₁ + 1 by omega) e')
      omega
    refine ⟨i, ?_⟩
    have h8 : (Fm (b (v p.castSucc))).U n (x p) i = ρ (v p.castSucc) i := by
      rw [Fam.U_eq, hw]
      exact val_congr st fun r hr => hn₀ _ n hn ((le_sum n₀ _).trans hn') _ r (by omega)
    rw [← h8]
    omega

end Et0l.JunctionA

/-- info: 'Et0l.JunctionA.statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Et0l.JunctionA.statement
