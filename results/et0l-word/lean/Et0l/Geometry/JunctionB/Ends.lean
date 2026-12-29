import Et0l.Geometry.JunctionB.Seg

/-!
# The ends of Case B

The line with its two terminals satisfies `IsEnd`, and the words in the two steps give `IsHalf`
(Appendix H.1 and H.2 of the paper for Case B).
-/

namespace Et0l.JunctionB

open Et0l.Families Et0l.Edge

variable {G : Type} [Group G] {k : ℕ} {φ : Fin k → G}

/-- The indices of the two terminals. -/
def Ti (A : ℕ) : Bool → Set ℤ
  | true => Set.Ici (A : ℤ)
  | false => Set.Iio (-(A : ℤ))

theorem Ti_ord (A : ℕ) (b : Bool) : (Ti A b).OrdConnected := by
  cases b
  · exact Set.ordConnected_Iio
  · exact Set.ordConnected_Ici

variable (hφ : IsSymmGen φ) {p : ℤ → G} {μ C A : ℕ} {H : Subgroup G} {β : Bd}

/-- The radius that controls the points `x` whose ball meets both rays. -/
def farB (β : Bd) (μ C : ℕ) : ℕ := C * (8000 * β.s + 2 * μ + 1) * μ + μ + 4000 * β.s + β.Δ

/-- The index of a point of the line far from all these `x`. -/
def farM (β : Bd) (μ C A : ℕ) : ℕ := A + C * (farB β μ C + β.Δ + 1) + 1

theorem isEnd_line (h0 : p 0 = 1) (hp : Steps φ p μ) (hq : Qg φ p Set.univ C)
    (hH : ∀ m, p m ∈ H) (hA : C * (10000 * β.s + 2 * μ + 1) < A)
    (hc : ∀ t, (μ + 1) * (2 * (C * (2 * μ + 3)) + 1) * (t + 1) ≤ β.c * (t + 1) ^ β.e)
    (hΔ : 4000 * β.s ≤ β.Δ) (hqr : (farM β μ C A + 1) * μ ≤ β.q) :
    IsEnd φ H β (Seg hφ p Set.univ) fun b => Seg hφ p (Ti A b) := by
  have gap : ∀ r ≤ 10000 * β.s, ∀ m m' g h, g ∈ sg hφ p m → h ∈ sg hφ p m' → dst φ g h ≤ r →
      (m - m').natAbs < A := by
    intro r hr m m' g h hg hh hgh
    refine lt_of_le_of_lt ((hq.gap hφ hp trivial trivial hg hh hgh).trans ?_) hA
    exact Nat.mul_le_mul_left _ (by omega)
  have near : ∀ m g, g ∈ sg hφ p m → dst φ 1 g ≤ (m.natAbs + 1) * μ := by
    intro m g hg
    have h1 := hp.dst_abs hφ 0 m
    have h2 := sg_near hφ hp hg
    have h3 := dst_tri hφ 1 (p m) g
    rw [h0, show (0 - m).natAbs = m.natAbs by omega] at h1
    rw [Nat.succ_mul]; omega
  have zero : (1 : G) ∈ sg hφ p 0 := h0 ▸ sg_left hφ p 0
  refine ⟨⟨0, trivial, zero⟩, fun g hg => seg_conn hφ Set.ordConnected_univ ⟨0, trivial, zero⟩ hg,
    fun b => Seg.mono hφ (Set.subset_univ _), ?_, fun b g hg h hh => seg_conn hφ (Ti_ord A b) hg hh,
    fun x t => (hq.poly hφ hp x t).trans (by exact_mod_cast hc t), ?_, ?_, ?_⟩
  · rintro (_ | _)
    · exact ⟨_, -(A : ℤ) - 1, by simp [Ti], sg_left hφ p _⟩
    · exact ⟨_, A, by simp [Ti], sg_left hφ p _⟩
  · rintro g ⟨m, hm, hg⟩ h ⟨m', hm', hh⟩
    by_contra hcon
    have := gap _ le_rfl m m' g h hg hh (by omega)
    simp only [Ti, Set.mem_Ici, Set.mem_Iio] at hm hm'
    omega
  · intro x
    by_cases hx : farB β μ C < dst φ x 1
    · -- the ball about `x` misses one of the two rays
      have hx' : β.Δ < dst φ x 1 := by unfold farB at hx; omega
      have key : (∀ m, 0 ≤ m → ∀ g ∈ sg hφ p m, 4000 * β.s < dst φ x g) ∨
          ∀ m, m < 0 → ∀ g ∈ sg hφ p m, 4000 * β.s < dst φ x g := by
        by_contra hcon
        push Not at hcon
        obtain ⟨⟨m, hm, g, hg, hxg⟩, m', hm', h, hh, hxh⟩ := hcon
        have h1 : dst φ g h ≤ 8000 * β.s := by
          have := dst_tri hφ g x h
          have := dst_comm hφ g x
          omega
        have h2 := hq.gap hφ hp trivial trivial hg hh h1
        have h3 := near m g hg
        have h4 : (m.natAbs + 1) * μ ≤ (C * (8000 * β.s + 2 * μ + 1) + 1) * μ :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul (C * _)] at h4
        have h5 := dst_tri hφ x g 1
        have h6 := dst_comm hφ g 1
        unfold farB at hx
        omega
      refine ⟨1, H.one_mem, .refl ⟨⟨0, trivial, zero⟩, by simp [dst_self]⟩, hx', ?_⟩
      have h1 : (1 : G) ∈ {g | g ∈ Seg hφ p Set.univ ∧ 4000 * β.s < dst φ x g} :=
        ⟨⟨0, trivial, zero⟩, by omega⟩
      rcases key with key | key
      · refine ⟨true, p A, ⟨A, by simp [Ti], sg_left hφ p _⟩, ?_⟩
        have := link_le hφ (p := p) (m := 0) (m' := A)
          (S := {g | g ∈ Seg hφ p Set.univ ∧ 4000 * β.s < dst φ x g}) (by omega) (by rwa [h0])
          fun i h1 _ g hg => ⟨⟨i, trivial, hg⟩, key i h1 g hg⟩
        rwa [h0] at this
      · refine ⟨false, p (-(A : ℤ) - 1), ⟨_, by simp [Ti], sg_left hφ p _⟩, ?_⟩
        have := link_le hφ (p := p) (m := -(A : ℤ) - 1) (m' := 0)
          (S := {g | g ∈ Seg hφ p Set.univ ∧ 4000 * β.s < dst φ x g}) (by omega)
          ⟨⟨_, trivial, sg_left hφ p _⟩, key _ (by omega) _ (sg_left hφ p _)⟩
          fun i _ h1 g hg => ⟨⟨i, trivial, hg⟩, key i h1 g hg⟩
        rw [h0] at this
        exact this.symm
    · -- a point far out on the line
      set M := farM β μ C A with hM
      have h1 : β.Δ + farB β μ C < dst φ 1 (p M) := by
        have h2 := hq 0 trivial M trivial
        rw [h0] at h2
        by_contra hcon
        have h3 : C * (dst φ 1 (p M) + 1) ≤ C * (farB β μ C + β.Δ + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        unfold farM at hM
        omega
      have h2 : β.Δ < dst φ x (p M) := by
        have := dst_tri hφ 1 x (p M)
        have := dst_comm hφ 1 x
        omega
      refine ⟨p M, hH _, ?_, h2, true, p M, ⟨M, ?_, sg_left hφ p _⟩,
        .refl ⟨⟨M, trivial, sg_left hφ p _⟩, by omega⟩⟩
      · have := link_le hφ (p := p) (m := 0) (m' := M)
          (S := {g | g ∈ Seg hφ p Set.univ ∧ dst φ 1 g ≤ β.q}) (by omega)
          (by rw [h0]; exact ⟨⟨0, trivial, zero⟩, by simp [dst_self]⟩)
          fun i h1 h2 g hg => ⟨⟨i, trivial, hg⟩, (near i g hg).trans
            ((Nat.mul_le_mul_right _ (by omega)).trans hqr)⟩
        rwa [h0] at this
      · simp only [Ti, Set.mem_Ici]; unfold farM at hM; omega
  · intro b
    right
    have mk : ∀ (m m' : ℤ), m ≤ m' → (∀ i, m ≤ i → i ≤ m' → ∀ j ∈ Ti A b, A ≤ (j - i).natAbs) →
        Link (cay φ) {g | g ∈ Seg hφ p Set.univ ∧ ∀ d ∈ Seg hφ p (Ti A b), 4000 * β.s < dst φ d g}
          (p m) (p m') := by
      intro m m' hle hd
      have h1 : ∀ i, m ≤ i → i ≤ m' → ∀ g ∈ sg hφ p i, g ∈ {g | g ∈ Seg hφ p Set.univ ∧
          ∀ d ∈ Seg hφ p (Ti A b), 4000 * β.s < dst φ d g} := by
        rintro i hi hi' g hg
        refine ⟨⟨i, trivial, hg⟩, ?_⟩
        rintro d ⟨j, hj, hd'⟩
        by_contra hcon
        have := gap (4000 * β.s) (by omega) j i d g hd' hg (by omega)
        have := hd i hi hi' j hj
        omega
      exact link_le hφ hle (h1 m le_rfl hle _ (sg_left hφ p m)) fun i h2 h3 g hg =>
        h1 i h2 h3.le g hg
    cases b
    · refine ⟨p A, ⟨A, by simp [Ti], sg_left hφ p _⟩, ?_⟩
      have := mk 0 A (by omega) fun i h1 h2 j hj => by
        simp only [Ti, Set.mem_Iio] at hj; omega
      rw [h0] at this
      exact this.symm
    · refine ⟨p (-(A : ℤ) - 1), ⟨_, by simp [Ti], sg_left hφ p _⟩, ?_⟩
      have := mk (-(A : ℤ) - 1) 0 (by omega) fun i h1 h2 j hj => by
        simp only [Ti, Set.mem_Ici] at hj; omega
      rwa [h0] at this

/-- A set of numbers with bounded differences. -/
theorem encard_le_of_diff {S : Set ℕ} {M : ℕ} (h : ∀ i ∈ S, ∀ j ∈ S, i ≤ j → j - i ≤ M) :
    S.encard ≤ (M + 1 : ℕ) := by
  classical
  by_cases hne : S.Nonempty
  · have h1 : S ⊆ (Finset.Icc (sInf S) (sInf S + M) : Set ℕ) := by
      intro j hj
      have h2 := h _ (Nat.sInf_mem hne) j hj (Nat.sInf_le hj)
      have h3 := Nat.sInf_le hj
      rw [Finset.coe_Icc]
      exact ⟨h3, by omega⟩
    refine (Set.encard_le_encard h1).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard, Nat.card_Icc]
    exact_mod_cast (by omega)
  · rw [Set.not_nonempty_iff_eq_empty.1 hne]; simp

/-- What a word in the steps gives. The numbers `C₁`, `e` come from `Good.long`, and `C₂` from
`Exits.escape`. -/
theorem isHalf_line {n : ℕ} {u : ℕ → G} {J : Subgroup G} {C₁ e C₂ : ℕ} (hp : Steps φ p μ)
    (hq : Qg φ p Set.univ C) (hJ : ∀ m, p m ∈ J) (h0 : p 0 = 1) (hu : u 0 = 1) (hun : u n ∈ H)
    (step : ∀ i < n, dst φ (u i) (u (i + 1)) ≤ β.l)
    (long : ∀ i j, i ≤ j → j ≤ n → j - i ≤ C₁ * (dst φ (u i) (u j) + 1) ^ e)
    (esc : ∀ y ∈ J, ∀ i ≤ n, i ≤ C₂ * (dst φ y (u i) + 1))
    (hc : ∀ t, C₁ * (2 * t + 1) ^ e + 1 ≤ β.c * (t + 1) ^ β.e)
    (hfar : ∀ r, C₂ * (r + μ + 1) ≤ β.far r)
    (hA : C * (β.far (4000 * β.s + β.l) * β.l + 4000 * β.s + β.l + 2 * μ + 1) < A) :
    IsHalf φ H β (Seg hφ p Set.univ) (fun b => Seg hφ p (Ti A b)) n u := by
  have far : ∀ r, ∀ i ≤ n, ∀ g ∈ Seg hφ p Set.univ, dst φ g (u i) ≤ r → i ≤ β.far r := by
    rintro r i hi g ⟨m, -, hg⟩ hr
    refine ((esc _ (hJ m) i hi).trans (Nat.mul_le_mul_left _ ?_)).trans (hfar r)
    have := sg_near hφ hp hg
    have := dst_tri hφ (p m) g (u i)
    omega
  refine ⟨hu, hun, step, fun x t => ?_, far, fun b => .inr ?_⟩
  · refine (encard_le_of_diff (M := C₁ * (2 * t + 1) ^ e) ?_).trans (by exact_mod_cast hc t)
    rintro i ⟨hi, hxi⟩ j ⟨hj, hxj⟩ hij
    refine (long i j hij hj).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
    have := dst_tri hφ (u i) x (u j)
    have := dst_comm hφ (u i) x
    omega
  · rintro i hi d ⟨m, hm, hd⟩
    by_contra hcon
    have h1 := far _ i hi d ⟨m, trivial, hd⟩ (not_lt.1 hcon)
    have h2 : ∀ i ≤ n, dst φ 1 (u i) ≤ i * β.l := by
      intro i
      induction i with
      | zero => intro _; simp [hu, dst_self]
      | succ i ih =>
        intro hi
        have := ih (by omega)
        have := step i (by omega)
        have := dst_tri hφ 1 (u i) (u (i + 1))
        rw [Nat.succ_mul]; omega
    have h3 := (h2 i hi).trans (Nat.mul_le_mul_right β.l h1)
    have h4 : dst φ (p 0) d ≤ β.far (4000 * β.s + β.l) * β.l + 4000 * β.s + β.l := by
      have := dst_tri hφ 1 (u i) d
      have := dst_comm hφ (u i) d
      rw [h0]; omega
    have h5 := hq.gap' hφ hp trivial trivial hd h4
    have h6 : m.natAbs < A := lt_of_le_of_lt (by simpa [← Nat.add_assoc] using h5) hA
    cases b <;> simp only [Ti, Set.mem_Ici, Set.mem_Iio] at hm <;> omega

end Et0l.JunctionB
