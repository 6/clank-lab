import Stability

/-!
# Nearby equilibria

For every pair of strategies near `(p, q)` there is a game near `(A, B)` with that pair as its
equilibrium, for which the exact conditions `Fit` hold. The durations `φ, ρ, s3, s4` of the
repeating lap are read off from the equilibrium, all payoffs but one from the durations, and the
last one, `a`, from the intermediate value theorem.
-/

open Set Filter Topology

namespace HofbauerBR

/-- The payoffs with given durations of the repeating lap and given `a`. -/
noncomputable def fam (φ ρ s3 s4 a : ℝ) : Payoffs :=
  let C := 5 * ρ * (1 + φ) / (s3 - φ * s4)
  let h := 210 * ρ * (1 - s3) / (1 + ρ)
  let L := (h + 210 * s3) / φ
  let α := (h - a) / φ
  { a := a, α := α, L := L, C := C, f := C * s4, e := C * s4 + 5 * ρ
    β := ((L - α) * ρ * φ + 210 * s3 - a * s4) / (ρ + s3) }

section Coefficients
variable (g : Payoffs) (φ ρ : ℝ)
noncomputable def cK : ℝ :=
  (g.C * (g.L - g.α) * ρ + (210 - g.β) * g.e) / (210 * ρ * (g.L - g.α))
noncomputable def cB : ℝ := g.e * g.a / (g.C * ρ * (g.L - g.α))
noncomputable def cJ : ℝ := cK g ρ * φ * (g.L - g.α) / g.a
noncomputable def cB' : ℝ :=
  cB g ρ - cK g ρ * (g.a * (g.β - g.a) + φ * (g.L - g.α) * (210 - g.β + g.a)) / (g.a * g.f)
noncomputable def cm : ℝ := cB' g φ ρ - (210 - g.β) / g.a
/-- The one remaining equation, cleared of denominators. -/
noncomputable def psi : ℝ :=
  210 * g.e ^ 2 * g.a ^ 2 - (210 - g.β) * g.e * (210 * g.C * ρ * (g.L - g.α)) +
    g.C * (g.C * (g.L - g.α) * ρ + (210 - g.β) * g.e) *
      (g.a * (g.a + g.L - g.α) - φ * (g.L - g.α) * (g.a - g.α)) -
    g.a * g.e * (210 * g.C * ρ * (g.L - g.α))
end Coefficients

/-- The inequalities needed; all of them hold strictly at the explicit game. -/
structure Good (ε φ ρ s3 s4 a : ℝ) : Prop where
  φ0 : 0 < φ
  ρ0 : 0 < ρ
  s30 : 0 < s3
  d0 : 0 < s3 - φ * s4
  near : Near (fam φ ρ s3 s4 a)
  close : |(fam φ ρ s3 s4 a).a - 70| < ε ∧ |(fam φ ρ s3 s4 a).α - 35| < ε ∧
    |(fam φ ρ s3 s4 a).L - 1400| < ε ∧ |(fam φ ρ s3 s4 a).β - 128| < ε ∧
    |(fam φ ρ s3 s4 a).e - 480| < ε ∧ |(fam φ ρ s3 s4 a).f - 464| < ε ∧
    |(fam φ ρ s3 s4 a).C - 150| < ε
  hm : -(19 / 10) ≤ cm (fam φ ρ s3 s4 a) φ ρ ∧ cm (fam φ ρ s3 s4 a) φ ρ ≤ 0
  hK : 0 ≤ cK (fam φ ρ s3 s4 a) ρ ∧ cK (fam φ ρ s3 s4 a) ρ ≤ 1
  hJ : 0 ≤ cJ (fam φ ρ s3 s4 a) φ ρ ∧ cJ (fam φ ρ s3 s4 a) φ ρ ≤ 3
  hB : 0 ≤ cB (fam φ ρ s3 s4 a) ρ ∧ cB (fam φ ρ s3 s4 a) ρ ≤ 1
  hB' : -1 ≤ cB' (fam φ ρ s3 s4 a) φ ρ ∧ cB' (fam φ ρ s3 s4 a) φ ρ ≤ 0

section Relations
variable {φ ρ s3 s4 a : ℝ} (hφ : 0 < φ) (hρ : 0 < ρ) (hs : 0 < s3) (hd : 0 < s3 - φ * s4)
include hφ hρ hs hd

lemma fam_rel : 5 * ρ = (fam φ ρ s3 s4 a).e - (fam φ ρ s3 s4 a).f ∧
    (fam φ ρ s3 s4 a).C * s4 = (fam φ ρ s3 s4 a).f ∧
    (fam φ ρ s3 s4 a).C * s3 = (fam φ ρ s3 s4 a).e * φ + 5 * ρ ∧
    φ * ((fam φ ρ s3 s4 a).L - (fam φ ρ s3 s4 a).α) = 210 * s3 + (fam φ ρ s3 s4 a).a ∧
    210 * ρ = (fam φ ρ s3 s4 a).a + φ * ((fam φ ρ s3 s4 a).α + (fam φ ρ s3 s4 a).L * ρ) ∧
    (fam φ ρ s3 s4 a).a * s4 = ((fam φ ρ s3 s4 a).L - (fam φ ρ s3 s4 a).α) * ρ * φ -
      (fam φ ρ s3 s4 a).β * ρ + (210 - (fam φ ρ s3 s4 a).β) * s3 := by
  have h1 : 1 + ρ ≠ 0 := by positivity
  have h2 : ρ + s3 ≠ 0 := by positivity
  have h3 := hd.ne'
  have h4 := hφ.ne'
  have hC : (fam φ ρ s3 s4 a).C * (s3 - φ * s4) = 5 * ρ * (1 + φ) := by
    simp only [fam]; exact div_mul_cancel₀ _ h3
  have hL : (fam φ ρ s3 s4 a).L * φ = 210 * ρ * (1 - s3) / (1 + ρ) + 210 * s3 := by
    simp only [fam]; exact div_mul_cancel₀ _ h4
  have hα : (fam φ ρ s3 s4 a).α * φ = 210 * ρ * (1 - s3) / (1 + ρ) - a := by
    simp only [fam]; exact div_mul_cancel₀ _ h4
  have hh : 210 * ρ * (1 - s3) / (1 + ρ) * (1 + ρ) = 210 * ρ * (1 - s3) := div_mul_cancel₀ _ h1
  have hβ : (fam φ ρ s3 s4 a).β * (ρ + s3) =
      ((fam φ ρ s3 s4 a).L - (fam φ ρ s3 s4 a).α) * ρ * φ + 210 * s3 - a * s4 := by
    simp only [fam]; exact div_mul_cancel₀ _ h2
  have ha : (fam φ ρ s3 s4 a).a = a := rfl
  have hf : (fam φ ρ s3 s4 a).f = (fam φ ρ s3 s4 a).C * s4 := rfl
  have he : (fam φ ρ s3 s4 a).e = (fam φ ρ s3 s4 a).C * s4 + 5 * ρ := rfl
  refine ⟨by rw [he, hf]; ring, hf.symm, ?_, ?_, ?_, ?_⟩
  · rw [he]; linear_combination hC
  · rw [ha]; linear_combination hL - hα
  · rw [ha]; linear_combination -hα - ρ * hL - hh
  · rw [ha]; linear_combination hβ
end Relations

/-- Where the inequalities and the remaining equation hold, all the exact conditions do. -/
@[instance_reducible] noncomputable def Good.fit {ε φ ρ s3 s4 a : ℝ} (h : Good ε φ ρ s3 s4 a)
    (h0 : psi (fam φ ρ s3 s4 a) φ ρ = 0) : Fit (fam φ ρ s3 s4 a) :=
  have := h.near
  have P := Near.pos (fam φ ρ s3 s4 a)
  have R := fam_rel (a := a) h.φ0 h.ρ0 h.s30 h.d0
  have a0 := P.1.ne'
  have f0 := P.2.2.2.2.2.1.ne'
  have C0 := P.2.2.2.2.2.2.1.ne'
  have l0 := P.2.2.2.2.2.2.2.1.ne'
  have ρ0 := h.ρ0.ne'
  have eK : cK (fam φ ρ s3 s4 a) ρ * (210 * ρ * ((fam φ ρ s3 s4 a).L - (fam φ ρ s3 s4 a).α)) =
      (fam φ ρ s3 s4 a).C * ((fam φ ρ s3 s4 a).L - (fam φ ρ s3 s4 a).α) * ρ +
      (210 - (fam φ ρ s3 s4 a).β) * (fam φ ρ s3 s4 a).e := div_mul_cancel₀ _ (by positivity)
  have eB : cB (fam φ ρ s3 s4 a) ρ * ((fam φ ρ s3 s4 a).C * ρ *
      ((fam φ ρ s3 s4 a).L - (fam φ ρ s3 s4 a).α)) = (fam φ ρ s3 s4 a).e * (fam φ ρ s3 s4 a).a :=
    div_mul_cancel₀ _ (by positivity)
  have eB' : cB' (fam φ ρ s3 s4 a) φ ρ * ((fam φ ρ s3 s4 a).a * (fam φ ρ s3 s4 a).f) =
      cB (fam φ ρ s3 s4 a) ρ * ((fam φ ρ s3 s4 a).a * (fam φ ρ s3 s4 a).f) -
      cK (fam φ ρ s3 s4 a) ρ * ((fam φ ρ s3 s4 a).a * ((fam φ ρ s3 s4 a).β - (fam φ ρ s3 s4 a).a) +
        φ * ((fam φ ρ s3 s4 a).L - (fam φ ρ s3 s4 a).α) *
          (210 - (fam φ ρ s3 s4 a).β + (fam φ ρ s3 s4 a).a)) := by
    unfold cB'; rw [sub_mul, div_mul_cancel₀ _ (by positivity)]
  have em : (fam φ ρ s3 s4 a).a * cB' (fam φ ρ s3 s4 a) φ ρ =
      (fam φ ρ s3 s4 a).a * cm (fam φ ρ s3 s4 a) φ ρ + (210 - (fam φ ρ s3 s4 a).β) := by
    unfold cm; rw [mul_sub, mul_div_cancel₀ _ a0]; ring
  { φ := φ, ρ := ρ, s3 := s3, s4 := s4, m := cm (fam φ ρ s3 s4 a) φ ρ, K := cK (fam φ ρ s3 s4 a) ρ
    J := cJ (fam φ ρ s3 s4 a) φ ρ, B := cB (fam φ ρ s3 s4 a) ρ, B' := cB' (fam φ ρ s3 s4 a) φ ρ
    eρ := R.1, es4 := R.2.1, es3 := R.2.2.1, r1 := R.2.2.2.1, r2 := R.2.2.2.2.1
    r3 := R.2.2.2.2.2, eK := eK, eJ := div_mul_cancel₀ _ a0, eB := eB, eB' := em
    one := by
      refine mul_left_cancel₀ (a := 210 * (fam φ ρ s3 s4 a).C * ρ *
        ((fam φ ρ s3 s4 a).L - (fam φ ρ s3 s4 a).α)) (by positivity) ?_
      unfold psi at h0
      linear_combination -h0 - 210 * (fam φ ρ s3 s4 a).a * (fam φ ρ s3 s4 a).e * eB -
        (fam φ ρ s3 s4 a).C * ((fam φ ρ s3 s4 a).a * ((fam φ ρ s3 s4 a).a + (fam φ ρ s3 s4 a).L -
          (fam φ ρ s3 s4 a).α) - φ * ((fam φ ρ s3 s4 a).L - (fam φ ρ s3 s4 a).α) *
          ((fam φ ρ s3 s4 a).a - (fam φ ρ s3 s4 a).α)) * eK
    em := by linear_combination eB' - (fam φ ρ s3 s4 a).f * em
    hm := h.hm, hK := h.hK, hJ := h.hJ, hB := h.hB, hB' := h.hB' }

/-- The inequalities hold near the explicit game. -/
lemma good_near {X : Type*} {F : Filter X} {φ ρ s3 s4 a : X → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hφ : Tendsto φ F (𝓝 (2 / 15))) (hρ : Tendsto ρ F (𝓝 (16 / 5)))
    (hs3 : Tendsto s3 F (𝓝 (8 / 15))) (hs4 : Tendsto s4 F (𝓝 (232 / 75)))
    (ha : Tendsto a F (𝓝 70)) : ∀ᶠ x in F, Good ε (φ x) (ρ x) (s3 x) (s4 x) (a x) := by
  have lim : ∀ {f : X → ℝ} {y z : ℝ}, Tendsto f F (𝓝 y) → y = z → Tendsto f F (𝓝 z) :=
    fun h e => e ▸ h
  let G := fun x => fam (φ x) (ρ x) (s3 x) (s4 x) (a x)
  have hd : Tendsto (fun x => s3 x - φ x * s4 x) F (𝓝 (136 / 1125)) :=
    lim (hs3.sub (hφ.mul hs4)) (by norm_num)
  have tC : Tendsto (fun x => (G x).C) F (𝓝 150) :=
    lim (((hρ.const_mul 5).mul (hφ.const_add 1)).div hd (by norm_num)) (by norm_num)
  have tf : Tendsto (fun x => (G x).f) F (𝓝 464) := lim (tC.mul hs4) (by norm_num)
  have te : Tendsto (fun x => (G x).e) F (𝓝 480) := lim (tf.add (hρ.const_mul 5)) (by norm_num)
  have th : Tendsto (fun x => 210 * ρ x * (1 - s3 x) / (1 + ρ x)) F (𝓝 (224 / 3)) :=
    lim (((hρ.const_mul 210).mul (hs3.const_sub 1)).div (hρ.const_add 1) (by norm_num)) (by norm_num)
  have tL : Tendsto (fun x => (G x).L) F (𝓝 1400) :=
    lim ((th.add (hs3.const_mul 210)).div hφ (by norm_num)) (by norm_num)
  have tα : Tendsto (fun x => (G x).α) F (𝓝 35) :=
    lim ((th.sub ha).div hφ (by norm_num)) (by norm_num)
  have tl : Tendsto (fun x => (G x).L - (G x).α) F (𝓝 1365) := lim (tL.sub tα) (by norm_num)
  have tβ : Tendsto (fun x => (G x).β) F (𝓝 128) :=
    lim (((((tl.mul hρ).mul hφ).add (hs3.const_mul 210)).sub (ha.mul hs4)).div (hρ.add hs3)
      (by norm_num)) (by norm_num)
  have tK : Tendsto (fun x => cK (G x) (ρ x)) F (𝓝 (1447 / 1911)) :=
    lim ((((tC.mul tl).mul hρ).add ((tβ.const_sub 210).mul te)).div ((hρ.const_mul 210).mul tl)
      (by norm_num)) (by norm_num)
  have tB : Tendsto (fun x => cB (G x) (ρ x)) F (𝓝 (2 / 39)) :=
    lim ((te.mul ha).div ((tC.mul hρ).mul tl) (by norm_num)) (by norm_num)
  have tJ : Tendsto (fun x => cJ (G x) (φ x) (ρ x)) F (𝓝 (1447 / 735)) :=
    lim (((tK.mul hφ).mul tl).div ha (by norm_num)) (by norm_num)
  have tB' : Tendsto (fun x => cB' (G x) (φ x) (ρ x)) F (𝓝 (-(117367 / 170520))) :=
    lim (tB.sub ((tK.mul ((ha.mul (tβ.sub ha)).add ((hφ.mul tl).mul
      ((tβ.const_sub 210).add ha)))).div (ha.mul tf) (by norm_num))) (by norm_num)
  have tm : Tendsto (fun x => cm (G x) (φ x) (ρ x)) F (𝓝 (-(317119 / 170520))) :=
    lim (tB'.sub ((tβ.const_sub 210).div ha (by norm_num))) (by norm_num)
  have cl : ∀ {f : X → ℝ} {y r : ℝ}, 0 < r → Tendsto f F (𝓝 y) → ∀ᶠ x in F, |f x - y| < r :=
    fun hr h => by simpa only [Real.dist_eq] using Metric.tendsto_nhds.1 h _ hr
  have c := fun {f : X → ℝ} {y : ℝ} (h : Tendsto f F (𝓝 y)) =>
    cl (lt_min hε (by norm_num : (0:ℝ) < 1 / 1000)) h
  have I := fun {f : X → ℝ} {y u v : ℝ} (h : Tendsto f F (𝓝 y)) (h1 : u < y) (h2 : y < v) =>
    (h.eventually_const_lt h1).and (h.eventually_lt_const h2)
  filter_upwards [hφ.eventually_const_lt (by norm_num : (0:ℝ) < 2 / 15),
    hρ.eventually_const_lt (by norm_num : (0:ℝ) < 16 / 5),
    hs3.eventually_const_lt (by norm_num : (0:ℝ) < 8 / 15),
    hd.eventually_const_lt (by norm_num : (0:ℝ) < 136 / 1125),
    c ha, c tα, c tL, c tβ, c te, c tf, c tC,
    I tm (by norm_num : -(19 / 10) < -(317119 / 170520 : ℝ)) (by norm_num : _ < (0:ℝ)),
    I tK (by norm_num : (0:ℝ) < _) (by norm_num : _ < (1:ℝ)),
    I tJ (by norm_num : (0:ℝ) < _) (by norm_num : _ < (3:ℝ)),
    I tB (by norm_num : (0:ℝ) < _) (by norm_num : _ < (1:ℝ)),
    I tB' (by norm_num : (-1:ℝ) < -(117367 / 170520 : ℝ)) (by norm_num : -(117367 / 170520 : ℝ) < 0)]
    with x h1 h2 h3 h4 a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5
  have l := fun {y : ℝ} (h : y < min ε (1 / 1000)) => h.trans_le (min_le_left _ _)
  have r := fun {y : ℝ} (h : y < min ε (1 / 1000)) => (h.trans_le (min_le_right _ _)).le
  exact ⟨h1, h2, h3, h4, ⟨r a1, r a2, r a3, r a4, r a5, r a6, r a7⟩,
    ⟨l a1, l a2, l a3, l a4, l a5, l a6, l a7⟩, ⟨b1.1.le, b1.2.le⟩, ⟨b2.1.le, b2.2.le⟩,
    ⟨b3.1.le, b3.2.le⟩, ⟨b4.1.le, b4.2.le⟩, ⟨b5.1.le, b5.2.le⟩⟩

/-- The remaining equation depends continuously on the durations and on `a`. -/
lemma psi_tendsto {X : Type*} {F : Filter X} {φ ρ s3 s4 a : X → ℝ} {φ₀ ρ₀ s₃ s₄ a₀ : ℝ}
    (h1 : φ₀ ≠ 0) (h2 : 1 + ρ₀ ≠ 0) (h3 : ρ₀ + s₃ ≠ 0) (h4 : s₃ - φ₀ * s₄ ≠ 0)
    (hφ : Tendsto φ F (𝓝 φ₀)) (hρ : Tendsto ρ F (𝓝 ρ₀))
    (hs3 : Tendsto s3 F (𝓝 s₃)) (hs4 : Tendsto s4 F (𝓝 s₄)) (ha : Tendsto a F (𝓝 a₀)) :
    Tendsto (fun x => psi (fam (φ x) (ρ x) (s3 x) (s4 x) (a x)) (φ x) (ρ x)) F
      (𝓝 (psi (fam φ₀ ρ₀ s₃ s₄ a₀) φ₀ ρ₀)) := by
  let G := fun x => fam (φ x) (ρ x) (s3 x) (s4 x) (a x)
  let G₀ := fam φ₀ ρ₀ s₃ s₄ a₀
  have tC : Tendsto (fun x => (G x).C) F (𝓝 G₀.C) :=
    ((hρ.const_mul 5).mul (hφ.const_add 1)).div (hs3.sub (hφ.mul hs4)) h4
  have te : Tendsto (fun x => (G x).e) F (𝓝 G₀.e) := (tC.mul hs4).add (hρ.const_mul 5)
  have th : Tendsto (fun x => 210 * ρ x * (1 - s3 x) / (1 + ρ x)) F
      (𝓝 (210 * ρ₀ * (1 - s₃) / (1 + ρ₀))) :=
    ((hρ.const_mul 210).mul (hs3.const_sub 1)).div (hρ.const_add 1) h2
  have tL : Tendsto (fun x => (G x).L) F (𝓝 G₀.L) := (th.add (hs3.const_mul 210)).div hφ h1
  have tα : Tendsto (fun x => (G x).α) F (𝓝 G₀.α) := (th.sub ha).div hφ h1
  have tl := tL.sub tα
  have tβ : Tendsto (fun x => (G x).β) F (𝓝 G₀.β) :=
    ((((tl.mul hρ).mul hφ).add (hs3.const_mul 210)).sub (ha.mul hs4)).div (hρ.add hs3) h3
  have tN := ((tC.mul tl).mul hρ).add ((tβ.const_sub 210).mul te)
  have tD := ((tC.const_mul 210).mul hρ).mul tl
  exact ((((((te.pow 2).const_mul 210).mul (ha.pow 2)).sub (((tβ.const_sub 210).mul te).mul tD)).add
    ((tC.mul tN).mul ((ha.mul ((ha.add tL).sub tα)).sub ((hφ.mul tl).mul (ha.sub tα))))).sub
    ((ha.mul te).mul tD))

/-- The equilibrium of the explicit game. -/
noncomputable def eqP : Fin 3 → ℝ := ![5/37, 16/37, 16/37]
noncomputable def eqQ : Fin 3 → ℝ := ![307/629, 42/629, 280/629]

lemma psi_base (a : ℝ) : psi (fam (2 / 15) (16 / 5) (8 / 15) (232 / 75) a) (2 / 15) (16 / 5) =
    -460800 * (a - 70) * (137 * a + 23520) := by
  simp only [psi, fam]; norm_num; ring

/-- **Existence.** Every pair of mixed strategies near the equilibrium of the explicit game is the
centre of a nearby game for which the exact conditions hold. -/
theorem exists_fit {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ p q : Fin 3 → ℝ, IsMixed p → IsMixed q →
    dist p eqP < δ → dist q eqQ < δ → ∃ φ ρ s3 s4 a : ℝ, Good ε φ ρ s3 s4 a ∧
      psi (fam φ ρ s3 s4 a) φ ρ = 0 ∧ Centre (fam φ ρ s3 s4 a) p q := by
  -- the durations as functions of the equilibrium
  let ρ : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ := fun x => x.1 1 / x.1 0
  let N : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ := fun x => (1 + ρ x) / (x.1 0 + x.1 1 - x.2 1)
  let φ : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ := fun x => x.1 0 * N x - 1
  let s4 : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ := fun x => x.2 0 * N x - 1
  let s3 : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ := fun x => x.2 2 * N x - ρ x
  have lim : ∀ {f : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ} {y z : ℝ}, Tendsto f (𝓝 (eqP, eqQ)) (𝓝 y) →
    y = z → Tendsto f (𝓝 (eqP, eqQ)) (𝓝 z) := fun h e => e ▸ h
  have tp : ∀ i, Tendsto (fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) => x.1 i) (𝓝 (eqP, eqQ)) (𝓝 (eqP i)) :=
    fun i => ((continuous_apply i).comp continuous_fst).tendsto _
  have tq : ∀ i, Tendsto (fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) => x.2 i) (𝓝 (eqP, eqQ)) (𝓝 (eqQ i)) :=
    fun i => ((continuous_apply i).comp continuous_snd).tendsto _
  have p0 := lim (tp 0) (show _ = (5/37 : ℝ) by simp [eqP])
  have p1 := lim (tp 1) (show _ = (16/37 : ℝ) by simp [eqP])
  have q0 := lim (tq 0) (show _ = (307/629 : ℝ) by simp [eqQ])
  have q1 := lim (tq 1) (show _ = (42/629 : ℝ) by simp [eqQ])
  have q2 := lim (tq 2) (show _ = (280/629 : ℝ) by simp [eqQ])
  have dD : Tendsto (fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) => x.1 0 + x.1 1 - x.2 1) (𝓝 (eqP, eqQ))
    (𝓝 (315 / 629)) := lim ((p0.add p1).sub q1) (by norm_num)
  have tρ : Tendsto ρ (𝓝 (eqP, eqQ)) (𝓝 (16 / 5)) := lim (p1.div p0 (by norm_num)) (by norm_num)
  have tN : Tendsto N (𝓝 (eqP, eqQ)) (𝓝 (629 / 75)) :=
    lim ((tρ.const_add 1).div dD (by norm_num)) (by norm_num)
  have tφ : Tendsto φ (𝓝 (eqP, eqQ)) (𝓝 (2 / 15)) := lim ((p0.mul tN).sub_const 1) (by norm_num)
  have t4 : Tendsto s4 (𝓝 (eqP, eqQ)) (𝓝 (232 / 75)) :=
    lim ((q0.mul tN).sub_const 1) (by norm_num)
  have t3 : Tendsto s3 (𝓝 (eqP, eqQ)) (𝓝 (8 / 15)) := lim ((q2.mul tN).sub tρ) (by norm_num)
  -- a neighbourhood on which all inequalities hold
  have fs : Tendsto (Prod.fst : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × ℝ → _) (𝓝 ((eqP, eqQ), (70:ℝ)))
    (𝓝 (eqP, eqQ)) := continuous_fst.tendsto _
  have good := good_near hε (tφ.comp fs) (tρ.comp fs) (t3.comp fs) (t4.comp fs)
    ((continuous_snd.tendsto _ : Tendsto Prod.snd (𝓝 ((eqP, eqQ), (70:ℝ))) (𝓝 70)))
  obtain ⟨r, hr, hgood⟩ := Metric.eventually_nhds_iff.1 good
  obtain ⟨η, hη, hηr, hη1⟩ : ∃ η > 0, η < r ∧ η < 1 :=
    ⟨min r 1 / 2, by positivity, by linarith [min_le_left r 1], by linarith [min_le_right r 1]⟩
  -- the remaining equation changes sign between `70 - η` and `70 + η`
  have ps := fun a₀ : ℝ => psi_tendsto (a := fun _ => a₀) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) tφ tρ t3 t4 tendsto_const_nhds
  simp only [psi_base] at ps
  have e1 := (ps (70 - η)).eventually_const_lt (show (0:ℝ) < _ by nlinarith)
  have e2 := (ps (70 + η)).eventually_lt_const (show _ < (0:ℝ) by nlinarith)
  obtain ⟨δ, hδ, hs⟩ := Metric.eventually_nhds_iff.1
    ((e1.and e2).and ((p0.eventually_const_lt (by norm_num : (0:ℝ) < _)).and
      (dD.eventually_const_lt (by norm_num : (0:ℝ) < _))))
  refine ⟨min δ r, lt_min hδ hr, fun p q hp hq dp dq => ?_⟩
  have hx : dist (p, q) (eqP, eqQ) < min δ r := max_lt dp dq
  obtain ⟨⟨s1, s2⟩, p00, hD⟩ := hs (hx.trans_le (min_le_left _ _))
  have G : ∀ a ∈ Icc (70 - η) (70 + η), Good ε (φ (p, q)) (ρ (p, q)) (s3 (p, q)) (s4 (p, q)) a :=
    fun a ha => hgood (y := ((p, q), a)) (max_lt (hx.trans_le (min_le_right _ _))
      ((abs_le.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩ : |a - 70| ≤ η).trans_lt hηr))
  have G0 := G (70 - η) ⟨le_rfl, by linarith⟩
  have cont : ContinuousOn (fun a => psi (fam (φ (p, q)) (ρ (p, q)) (s3 (p, q)) (s4 (p, q)) a)
      (φ (p, q)) (ρ (p, q))) (Icc (70 - η) (70 + η)) := fun a _ =>
    ContinuousAt.continuousWithinAt (psi_tendsto (φ := fun _ => φ (p, q)) (ρ := fun _ => ρ (p, q))
      (s3 := fun _ => s3 (p, q)) (s4 := fun _ => s4 (p, q)) (a := fun a => a) G0.φ0.ne'
      (add_pos one_pos G0.ρ0).ne' (add_pos G0.ρ0 G0.s30).ne' G0.d0.ne'
      tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds tendsto_id)
  obtain ⟨a, ha, h0⟩ := intermediate_value_Icc' (by linarith) cont ⟨s2.le, s1.le⟩
  refine ⟨_, _, _, _, a, G a ha, h0, ?_⟩
  -- the strategies are the proportions of the repeating lap
  obtain ⟨-, r2, r3, r4, r5, r6⟩ := fam_rel (a := a) G0.φ0 G0.ρ0 G0.s30 G0.d0
  have r1 := (fam_rel (a := a) G0.φ0 G0.ρ0 G0.s30 G0.d0).1
  have sp := hp.2; have sq := hq.2
  rw [Fin.sum_univ_three] at sp sq
  have hρ : ρ (p, q) * p 0 = p 1 := div_mul_cancel₀ _ p00.ne'
  have hN : N (p, q) * (p 0 + p 1 - q 1) = 1 + ρ (p, q) := div_mul_cancel₀ _ hD.ne'
  have N0 : 0 < N (p, q) := by
    have : 0 < N (p, q) * (p 0 + p 1 - q 1) := by rw [hN]; linarith [G0.ρ0]
    exact pos_of_mul_pos_left this hD.le
  have n0 : p 0 * N (p, q) = 1 + φ (p, q) := by simp only [φ]; ring
  have n1 : p 1 * N (p, q) = ρ (p, q) * (1 + φ (p, q)) := by rw [← hρ, ← n0]; ring
  have k0 : q 0 * N (p, q) = 1 + s4 (p, q) := by simp only [s4]; ring
  have k2 : q 2 * N (p, q) = ρ (p, q) + s3 (p, q) := by simp only [s3]; ring
  have k1 : q 1 * N (p, q) = φ (p, q) * (1 + ρ (p, q)) := by linear_combination n0 + n1 - hN
  have n2 : p 2 * N (p, q) = s3 (p, q) + s4 (p, q) := by
    linear_combination N (p, q) * (sp - sq) - n0 - n1 + k0 + k1 + k2
  refine ⟨hp, hq, ?_, ?_, ?_, ?_⟩ <;> refine mul_right_cancel₀ N0.ne' ?_
  · linear_combination (fam _ _ _ _ a).C * n2 - (fam _ _ _ _ a).e * n0 + r2 + r3 + r1
  · linear_combination (fam _ _ _ _ a).e * n0 - (fam _ _ _ _ a).f * n0 - 5 * n1 -
      (1 + φ (p, q)) * r1
  · linear_combination (fam _ _ _ _ a).a * k0 + (fam _ _ _ _ a).α * k1 + (fam _ _ _ _ a).β * k2 -
      (fam _ _ _ _ a).L * k1 + r6 - r4
  · linear_combination (fam _ _ _ _ a).L * k1 - 210 * k2 + r4 - r5

end HofbauerBR
