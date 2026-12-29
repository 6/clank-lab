import Scottish115.Order

/-! A finite mesh, with no irrational limit. First set the horizon by
sampling at multiples of the old denominator. Approximate the new angle
with a much larger prime denominator only after fixing that horizon. -/

noncomputable section
open Set
namespace Scottish115.Motion

private theorem floor_mesh {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) {m : ℕ} (hm : 0 < (m:ℝ)) :
    ∃ j : ℕ, j ≤ m ∧ |(j:ℝ)/m - u| < 1/(m:ℝ) := by
  refine ⟨⌊u*m⌋₊, Nat.floor_le_of_le (mul_le_of_le_one_left hm.le hu.2), ?_⟩
  rw [div_sub' hm.ne', abs_div, abs_of_pos hm, div_lt_div_iff_of_pos_right hm, abs_lt]
  constructor <;> linarith [Nat.floor_le (mul_nonneg hu.1 hm.le), Nat.lt_floor_add_one (u*m)]

private theorem prime_approx {u δ : ℝ} (hu : 0 < u) (hu' : u < 1) (hδ : 0 < δ) (B : ℝ) :
    ∃ (Q a : ℕ), B < Q ∧ Q.Prime ∧ 0 < a ∧ a < Q ∧ |(a:ℝ)/Q - u| < δ := by
  have hd := lt_min hu (lt_min (sub_pos.mpr hu') hδ)
  obtain ⟨b, hb⟩ := exists_nat_gt (max B (1 / min u (min (1-u) δ)))
  obtain ⟨Q, hQ, hp⟩ := Nat.exists_infinite_primes b
  have hq : (0:ℝ) < Q := by exact_mod_cast hp.pos
  obtain ⟨hl, hr⟩ := max_lt_iff.mp (hb.trans_le (by exact_mod_cast hQ : (b:ℝ) ≤ Q))
  have hsmall := (div_lt_iff₀' hq).mpr ((div_lt_iff₀ hd).mp hr)
  obtain ⟨a, _, ha⟩ := floor_mesh (u := u) ⟨hu.le, hu'.le⟩ hq
  obtain ⟨hv, hw⟩ := abs_lt.mp (ha.trans hsmall)
  have hpos : (0:ℝ) < a / (Q:ℝ) := by linarith [min_le_left u (min (1-u) δ)]
  have hlt : (a:ℝ) / Q < 1 := by
    linarith [(min_le_right u (min (1-u) δ)).trans (min_le_left _ _)]
  refine ⟨Q, a, hl, hp, ?_, ?_, (ha.trans hsmall).trans_le
    ((min_le_right _ _).trans (min_le_right _ _))⟩
  · exact_mod_cast (div_pos_iff_of_pos_right hq).mp hpos
  · exact_mod_cast (div_lt_one hq).mp hlt

private theorem signed_rep (b : Bool) (t : ℝ) :
    ∃ u ∈ Icc (0:ℝ) 1, Modulo 1 (sign b * u) t := by
  obtain ⟨u, hu, he⟩ := modulo_rep zero_lt_one (sign b * t) 0
  refine ⟨u, by simpa using hu, ?_⟩
  cases b
  · simpa [sign] using he.symm.neg
  · simpa [sign] using he.symm

private theorem grid {a k m : ℕ} (hk : 0 < (k:ℝ)) (hm : 0 < (m:ℝ)) (j : ℕ) (b : Bool) :
    Modulo 1 (sign b * (((k*j : ℕ):ℝ) * (a/(k:ℝ) + 1/(k*m:ℝ)))) (sign b * (j/(m:ℝ))) := by
  have h : Modulo 1 (((k*j : ℕ):ℝ) * (a/(k:ℝ) + 1/(k*m:ℝ))) (j/(m:ℝ)) := by
    refine ⟨(a:ℤ)*j, ?_⟩
    push_cast
    field_simp
    ring
  cases b
  · simpa [sign] using h.neg
  · simpa [sign] using h

variable (U : Motion)

private theorem sample {a k m : ℕ} (hk : 0 < (k:ℝ)) (hm : 0 < (m:ℝ))
    {d : ℝ} (hsmall : 1/(m:ℝ) < d/2) {θ : ℝ}
    (hθ : |θ - (a/(k:ℝ) + 1/(k*m:ℝ))| < d/2 / ((k*m:ℝ)+1))
    (t : ℝ) (b : Bool) (x : S3) :
    ∃ (n : ℕ) (s : ℝ), n ≤ k*m ∧ |sign b * (n*θ) - s| < d ∧ U.R s x = U.R t x := by
  obtain ⟨u, hu, he⟩ := signed_rep b t
  obtain ⟨j, hj, ha⟩ := floor_mesh hu hm
  let α := a/(k:ℝ) + 1/(k*m:ℝ)
  let n := k*j
  let e := sign b * (n * α)
  refine ⟨n, e + sign b * (u - j/(m:ℝ)), Nat.mul_le_mul_left _ hj, ?_, ?_⟩
  · have h1 : |sign b * (n*θ) - e| < d/2 := by
      rw [show sign b * (n*θ) - e = sign b * (n*(θ-α)) by unfold e; ring,
        abs_mul, abs_sign, one_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
      have hn : (n:ℝ) ≤ (k*m:ℝ) := by exact_mod_cast Nat.mul_le_mul_left k hj
      exact (mul_le_mul_of_nonneg_right (hn.trans (by linarith)) (abs_nonneg _)).trans_lt
        ((lt_div_iff₀' (by positivity : 0 < (k*m:ℝ)+1)).mp hθ)
    have h2 : |sign b * (u - j/(m:ℝ))| < d/2 := by
      rw [abs_mul, abs_sign, one_mul, abs_sub_comm]
      exact ha.trans hsmall
    rw [abs_lt]
    constructor <;> linarith [(abs_lt.mp h1).1, (abs_lt.mp h1).2,
      (abs_lt.mp h2).1, (abs_lt.mp h2).2]
  · have hm' : Modulo 1 (e + sign b * (u - j/(m:ℝ))) (sign b * u) := by
      convert (grid (a := a) hk hm j b).add (sign b * (u - j/(m:ℝ))) using 1
      ring
    exact (U.eq_mod hm' x).trans (U.eq_mod he x)

/-- Once an action has dense fibres at a fixed scale, a *fixed* finite
horizon works along arbitrarily high prime orders near the old angle. -/
theorem long_segments (p q : S3) {a k : ℕ} (hk : 0 < k) (ha : a < k)
    {ε ξ : ℝ} (hε : 0 < ε) (hξ : 0 < ξ)
    (dense : ∀ x y, ∃ t ∈ Icc (0:ℝ) 1, dist (U.R t x) y < ε/8) :
    ∃ N : ℕ, ∀ B : ℝ, ∃ (Q : ℕ) (θ : ℝ), B < Q ∧ Q.Prime ∧ |θ - a/(k:ℝ)| < ξ ∧
      Model (U.R θ) ∧ Primitive (U.R θ) Q ∧ Separated (U.R θ) p q ∧
      ∀ x b, Hits (U.R θ) x b N (ε/4) := by
  obtain ⟨d, hd, hmod⟩ := U.modulus (by linarith : 0 < ε/8)
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have ha' : a/(k:ℝ) < 1 := (div_lt_one hk').mpr (by exact_mod_cast ha)
  obtain ⟨l, hl⟩ := exists_nat_one_div_lt
    (lt_min (by linarith : 0 < d/2) (lt_min (by linarith : 0 < ξ/2) (sub_pos.mpr ha')))
  let m := l+1
  have hm : (0:ℝ) < m := by unfold m; positivity
  rw [← Nat.cast_succ] at hl
  obtain ⟨hmd, hm'⟩ := lt_min_iff.mp hl
  obtain ⟨hmξ, hma⟩ := lt_min_iff.mp hm'
  have hkm : 1/(k*m:ℝ) ≤ 1/(m:ℝ) :=
    one_div_le_one_div_of_le hm (le_mul_of_one_le_left hm.le (by exact_mod_cast hk))
  let α := a/(k:ℝ) + 1/(k*m:ℝ)
  have hα : 0 < α := by unfold α; positivity
  have hα' : α < 1 := by unfold α; linarith
  obtain ⟨b₀, hsep⟩ := U.separated_after p q
  refine ⟨k*m, fun B => ?_⟩
  obtain ⟨Q, c, hQ, hp, hc, hc', hθ⟩ := prime_approx hα hα'
    (lt_min (by positivity : 0 < d/2 / ((k*m:ℝ)+1)) (by positivity : 0 < ξ/2)) (max B b₀)
  obtain ⟨hB, hb⟩ := max_lt_iff.mp hQ
  have ho := U.prime_order hp hc hc'
  refine ⟨Q, c/(Q:ℝ), hB, hp, ?_, U.model _ _ hp.pos, ho, hsep Q _
    (by exact_mod_cast hb) hp ho, fun x b y => ?_⟩
  · obtain ⟨h₁, h₂⟩ := abs_lt.mp (lt_min_iff.mp hθ).2
    unfold α at *
    rw [abs_lt]
    constructor <;> linarith [show 0 < 1/(k*m:ℝ) by positivity]
  · obtain ⟨t, _, ht⟩ := dense x y
    obtain ⟨n, s, hn, hst, he⟩ := U.sample hk' hm hmd (lt_min_iff.mp hθ).1 t b x
    refine ⟨n, hn, ?_⟩
    rw [U.signed_powers]
    have hv := hmod _ _ x x hst (by simpa using hd)
    rw [he] at hv
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add hv ht).trans_eq (by ring))

end Scottish115.Motion
