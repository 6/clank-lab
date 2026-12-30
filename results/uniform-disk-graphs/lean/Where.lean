/-
Copyright (c) 2026. Released under the Apache 2.0 license.

Where the curve of a region runs: which places of the curve are left, and what the curve looks
like inside the strip.
-/
import Lift

open Set Topology

namespace DiskGraphs

variable {V Λ S : Type*} [TopologicalSpace S] {d : Drawing V Λ} {C : Finset (ℕ × ℕ)} {v : V}
  {Φ : ℝ × ℝ → S} {ξ : ℕ → ℝ} {γ : ℝ → S} {L : ℝ} {z : ℕ}

/-- The place `s` keeps the distance `k` from all ends of chords. -/
def Away (d : Drawing V Λ) (C : Finset (ℕ × ℕ)) (v : V) (s k : ℕ) : Prop :=
  ∀ e, On d C v e → (d.lo e + k ≤ s ∨ s + k ≤ d.lo e) ∧ (d.hi e + k ≤ s ∨ s + k ≤ d.hi e)

omit [TopologicalSpace S] in
theorem far_hit (P : Places d v) (h : d.Ok C v) {u : ℕ} (hu : d.Hit v u) (sv : d.Surv C u) :
    Away d C v (d.pl u) 4 := by
  intro e he
  obtain ⟨l1, l2, l3, l4⟩ := lo_hi P h he
  obtain ⟨h1, h2, h3, -⟩ := h.chord e he.1 he.2
  have m := (P.mod u hu).1
  have n := sv e he.1 (he.2.trans hu.2.symm)
  have a : d.pl u ≠ d.pl e.1 := fun w => n.1 (P.inj _ _ hu h2 w)
  have b : d.pl u ≠ d.pl e.2 := fun w => n.2 (P.inj _ _ hu h3 w)
  have q : (d.lo e = d.pl e.1 ∧ d.hi e = d.pl e.2) ∨ (d.lo e = d.pl e.2 ∧ d.hi e = d.pl e.1) := by
    unfold Drawing.lo Drawing.hi; omega
  constructor <;> omega

omit [TopologicalSpace S] in
theorem far_two (P : Places d v) (h : d.Ok C v) {s : ℕ} (hs : s % 4 = 2) : Away d C v s 2 := by
  intro e he
  obtain ⟨l1, l2, l3, l4⟩ := lo_hi P h he
  constructor <;> omega

omit [TopologicalSpace S] in
/-- The curve of the region is left near the places of the region. -/
theorem same_off {s k : ℕ} (hk : 1 ≤ k) (f : Away d C v s k) (hs : d.Same C v z s) {t : ℝ}
    (ht : |t - s| < k - 1) : ∀ e, d.Cap C v z e → t ∉ CutC d z e := by
  intro e he m
  have oe : On d C v e := ⟨he.1, he.2.1⟩
  have q := hs e he.1 he.2.1
  obtain ⟨f1, f2⟩ := f e oe
  have t' := abs_lt.1 ht
  rw [ins_iff, ins_iff] at q
  unfold CutC at m
  simp only [Set.mem_setOf_eq, ins_iff] at m
  have c1 : (d.lo e : ℝ) + k ≤ s ∨ (s : ℝ) + k ≤ d.lo e := by exact_mod_cast f1
  have c2 : (d.hi e : ℝ) + k ≤ s ∨ (s : ℝ) + k ≤ d.hi e := by exact_mod_cast f2
  rcases m with ⟨a, b⟩ | ⟨a, b, b'⟩
  · obtain ⟨w1, w2⟩ := q.1 a
    have w1' : (d.lo e : ℝ) < s := by exact_mod_cast w1
    have w2' : (s : ℝ) < d.hi e := by exact_mod_cast w2
    have k1 := c1.resolve_right (by intro w; linarith [(Nat.one_le_cast (α := ℝ)).2 hk])
    have k2 := c2.resolve_left (by intro w; linarith [(Nat.one_le_cast (α := ℝ)).2 hk])
    rcases b with b | b <;> linarith [t'.1, t'.2]
  · have w : ¬ (d.lo e < s ∧ s < d.hi e) := fun w => a (q.2 w)
    have hk' := (Nat.one_le_cast (α := ℝ)).2 hk
    rcases c1 with c1 | c1
    · rcases c2 with c2 | c2
      · linarith [t'.1, t'.2]
      · refine w ⟨?_, ?_⟩
        · have : (d.lo e : ℝ) < s := by linarith
          exact_mod_cast this
        · have : (s : ℝ) < d.hi e := by linarith
          exact_mod_cast this
    · linarith [t'.1, t'.2]

omit [TopologicalSpace S] in
/-- Near the places of other regions the curve is cut off. -/
theorem other_on (P : Places d v) (h : d.Ok C v) {s : ℕ} (f : Away d C v s 2)
    (hs : ¬ d.Same C v z s) {t : ℝ} (ht : |t - s| ≤ 1) :
    ∃ e, d.Cap C v z e ∧ t ∈ CutC d z e := by
  obtain ⟨c, hc, hv, w⟩ : ∃ c ∈ C, d.own c.1 = v ∧ ¬ (d.Ins c z ↔ d.Ins c s) := by
    unfold Drawing.Same at hs; push Not at hs
    obtain ⟨c, h1, h2, h3⟩ := hs
    exact ⟨c, h1, h2, by tauto⟩
  have oc : On d C v c := ⟨hc, hv⟩
  have t' := abs_le.1 ht
  -- a cap that separates the place from the region is enough
  have fin : ∀ e, d.Cap C v z e → ¬ (d.Ins e z ↔ d.Ins e s) → t ∈ CutC d z e := by
    intro e he q
    have oe : On d C v e := ⟨he.1, he.2.1⟩
    obtain ⟨f1, f2⟩ := f e oe
    have c1 : (d.lo e : ℝ) + 2 ≤ s ∨ (s : ℝ) + 2 ≤ d.lo e := by exact_mod_cast f1
    have c2 : (d.hi e : ℝ) + 2 ≤ s ∨ (s : ℝ) + 2 ≤ d.hi e := by exact_mod_cast f2
    rw [ins_iff, ins_iff] at q
    unfold CutC
    simp only [Set.mem_setOf_eq, ins_iff]
    by_cases i : d.lo e < z ∧ z < d.hi e
    · refine Or.inl ⟨i, ?_⟩
      have w : ¬ (d.lo e < s ∧ s < d.hi e) := fun w => q (iff_of_true i w)
      rcases c1 with c1 | c1
      · rcases c2 with c2 | c2
        · right; linarith [t'.1, t'.2]
        · exact absurd ⟨by exact_mod_cast (by linarith : (d.lo e : ℝ) < s),
            by exact_mod_cast (by linarith : (s : ℝ) < d.hi e)⟩ w
      · left; linarith [t'.1, t'.2]
    · refine Or.inr ⟨i, ?_⟩
      have w : d.lo e < s ∧ s < d.hi e := by by_contra w; exact q (iff_of_false i w)
      have w1 : (d.lo e : ℝ) < s := by exact_mod_cast w.1
      have w2 : (s : ℝ) < d.hi e := by exact_mod_cast w.2
      have k1 := c1.resolve_right (by intro w; linarith)
      have k2 := c2.resolve_left (by intro w; linarith)
      constructor <;> linarith [t'.1, t'.2]
  by_cases hcap : d.Cap C v z c
  · exact ⟨c, hcap, fin c hcap w⟩
  · obtain ⟨e, he, he', n, q⟩ := exists_cap_sep P h z oc hcap
    refine ⟨e, he, fin e he ?_⟩
    have g := nested_or P h oc he' n.symm
    obtain ⟨l1, l2, l3, l4⟩ := lo_hi P h oc
    obtain ⟨m1, m2, m3, m4⟩ := lo_hi P h he'
    have pc := pl_or (d := d) c
    rw [ins_iff, ins_iff] at q w ⊢
    omega

/-- **The curve of a region in the strip.** A point of the curve in the strip lies on a cap, or on
a fiber. If it is on a fiber not further than one from the guide, the hit is one of the region,
and no chord ends there. -/
theorem drawn_strip (P : Places d v) (Q : Position d v Φ ξ γ L) (h : d.Ok C v) {t : ℝ}
    (ht : t ∈ Icc 0 L) {q : ℝ × ℝ} (hq : q ∈ Strip)
    (e : drawn d (fun _ => Φ) ξ γ L C v z t = Φ q) :
    (∃ c, d.Cap C v z c ∧ t ∈ CutC d z c ∧ ξ c.1 ≤ q.1 ∧ q.1 ≤ ξ c.2 ∧
      q.2 = sg (d.Above c z) * (1 - dep (ξ c.1) (ξ c.2) q.1) ∧ 1 / 2 < |q.2| ∧ |q.2| ≤ 1) ∨
    ((∀ c, d.Cap C v z c → t ∉ CutC d z c) ∧ ∃ u, d.Hit v u ∧ |t - d.pl u| < 2 ∧
      q = (ξ u, sg (d.up u) * (t - d.pl u)) ∧
      (|q.2| ≤ 1 → d.Surv C u ∧ d.Same C v z (d.pl u))) := by
  by_cases k : ∃ c, d.Cap C v z c ∧ t ∈ CutC d z c
  · obtain ⟨c, hc, mt⟩ := k
    left
    refine ⟨c, hc, mt, ?_⟩
    rw [drawn_cap P h hc mt] at e
    obtain ⟨x, e', a, b, y0, y1, x0, x1⟩ := capPath_spec P Q.toTrack h ⟨hc.1, hc.2.1⟩ mt ht
    rw [e'] at e
    have := Q.strip_inj (strip_mem _ y0 y1 x0 x1) hq e
    subst this
    refine ⟨a, b, rfl, ?_⟩
    simp only [abs_mul]
    have o : |sg (d.Above c z)| = 1 := by
      rcases sg_cases (d.Above c z) with ⟨-, r⟩ | ⟨-, r⟩ <;> rw [r] <;> norm_num
    rw [o, one_mul, abs_of_pos (by linarith)]
    constructor <;> linarith
  · push Not at k
    right
    refine ⟨k, ?_⟩
    rw [drawn_off k] at e
    obtain ⟨u, hu, au⟩ := Q.only t ht q hq e
    have au' := abs_lt.1 au
    have f := Q.fiber u hu (t - d.pl u) au'
    rw [add_sub_cancel] at f
    have mem : (ξ u, sg (d.up u) * (t - d.pl u)) ∈ Strip := by
      refine ⟨Q.coord _ hu.1, ?_⟩
      rcases sg_cases (d.up u) with ⟨-, r⟩ | ⟨-, r⟩ <;> rw [r] <;> constructor <;> simp only <;>
        linarith [au'.1, au'.2]
    have qe : q = (ξ u, sg (d.up u) * (t - d.pl u)) := Q.strip_inj hq mem (e.symm.trans f)
    refine ⟨u, hu, au, qe, fun small => ?_⟩
    have o : |sg (d.up u)| = 1 := by
      rcases sg_cases (d.up u) with ⟨-, r⟩ | ⟨-, r⟩ <;> rw [r] <;> norm_num
    have small' : |t - d.pl u| ≤ 1 := by
      rw [qe] at small; simp only [abs_mul, o, one_mul] at small; exact small
    have sv : d.Surv C u := by
      intro c hc hv
      by_contra w
      have w' : u = c.1 ∨ u = c.2 := by tauto
      have s' := abs_le.1 small'
      obtain ⟨e, he, m⟩ := near_endC P h (z := z) ⟨hc, hv.trans hu.2⟩ w'
        (by linarith [s'.1] : (d.pl u : ℝ) - 1 ≤ t) (by linarith [s'.2])
      exact k e he m
    refine ⟨sv, ?_⟩
    by_contra w
    have f := far_hit P h hu sv
    obtain ⟨e, he, m⟩ := other_on P h (fun e he => by have := f e he; omega) w small'
    exact k e he m

/-- Near a hit of the region the curve runs along the fiber. -/
theorem drawn_hit (P : Places d v) (h : d.Ok C v) {u : ℕ} (hu : d.Hit v u)
    (sv : d.Surv C u) (hs : d.Same C v z (d.pl u)) {t : ℝ} (ht : |t - d.pl u| < 3) :
    drawn d (fun _ => Φ) ξ γ L C v z t = γ t :=
  drawn_off (same_off (by norm_num) (far_hit P h hu sv) hs (by push_cast; linarith))

/-- The same for any strips. -/
theorem drawn_hit' {Ψ : ℕ → ℝ × ℝ → S} (P : Places d v) (h : d.Ok C v) {u : ℕ}
    (hu : d.Hit v u) (sv : d.Surv C u) (hs : d.Same C v z (d.pl u)) {t : ℝ}
    (ht : |t - d.pl u| < 3) : drawn d Ψ ξ γ L C v z t = γ t :=
  drawn_off (same_off (by norm_num) (far_hit P h hu sv) hs (by push_cast; linarith))

end DiskGraphs
