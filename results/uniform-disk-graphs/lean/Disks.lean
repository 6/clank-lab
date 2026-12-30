/-
Copyright (c) 2026. Released under the Apache 2.0 license.

How a strand of `B` leaves the disk bounded by a trivial piece of `E`.
-/
import Leaves

namespace DiskGraphs

open Drawing

variable {V : Type*} {Λ : Type*} {G : SimpleGraph V} {d : Drawing V Λ}
variable {D : Finset (ℕ × ℕ)} [Group Λ] {x : V} {A : Finset V} {E M B : V}

/-- The situation for one trivial piece `z` of `E` and a stretch of `B` that meets no
strand of the piece. -/
structure Stretch (d : Drawing V Λ) (D : Finset (ℕ × ℕ)) (J : ℕ × ℕ) (E B : V) (z lo hi : ℕ) :
    Prop where
  cross : ∀ s t, d.Cr E B s t → lo < t → t < hi → ¬ d.Same D E z s
  free : ∀ y, d.Hit E y → Und J y → ¬ d.Surv D y
  caps : ∀ c, d.Cap D E z c → J.1 ≤ c.1 ∧ c.2 ≤ J.2

omit [Group Λ] in
/-- Between two consecutive strands in `J`, the curve `B` stays on one side of the disk. -/
theorem Drawing.Disk.walk {X : ℕ → Prop} {W : V → ℕ → Prop} {z lo hi : ℕ} {J : ℕ × ℕ}
    (K : d.Disk D E z X W) (hEB : E ≠ B) (S : Stretch d D J E B z lo hi)
    (hno : ∀ u, d.Hit B u → lo < d.pl u → d.pl u < hi → ¬ Und J u) (hlo : lo % 4 = 0) :
    ∀ n, lo + 1 + 2 * n < hi → (W B (lo + 1) ↔ W B (lo + 1 + 2 * n)) := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    rw [ih (by omega)]
    have e : lo + 1 + 2 * (n + 1) = lo + 1 + 2 * n + 2 := by ring
    rw [e]
    by_cases hu : ∃ u, d.Hit B u ∧ d.pl u = lo + 1 + 2 * n + 1
    · obtain ⟨u, hu, hpl⟩ := hu
      have hnJ := hno u hu (by omega) (by omega)
      have nocap : ∀ c, d.Cap D E z c → ¬ Und c u := fun c hc hcu =>
        hnJ (und_of_inside (S.caps c hc) hcu)
      have f1 := K.free_up B u hEB.symm hu (fun c hc hcu => (nocap c hc hcu).elim)
      have f2 := K.free_down B u hEB.symm hu (fun c hc hcu => (nocap c hc hcu).elim)
      rw [hpl] at f1 f2
      rw [show lo + 1 + 2 * n + 1 - 1 = lo + 1 + 2 * n by omega] at f1 f2
      by_cases hup : d.up u
      · exact (f2.1 hup).trans (f1.1 hup).symm
      · exact (f1.2 hup).trans (f2.2 hup).symm
    · push Not at hu
      exact K.move B _ hEB.symm (by omega) hu
        (fun s hs => S.cross s _ hs (by omega) (by omega))

omit [Group Λ] in
/-- No stretch of `B` between consecutive strands in `J` runs inside the disk, when its ends
can only lie under one of the caps. -/
theorem Drawing.Disk.no_stretch {X : ℕ → Prop} {W : V → ℕ → Prop} {z : ℕ} {J c' : ℕ × ℕ}
    (K : d.Disk D E z X W) (hEB : E ≠ B) {p q : ℕ} (hp : d.Hit B p) (hq : d.Hit B q)
    (mp : d.pl p % 4 = 0) (mq : d.pl q % 4 = 0) (hpq : d.pl p < d.pl q)
    (S : Stretch d D J E B z (d.pl p) (d.pl q)) (hJp : Und J p) (hJq : Und J q)
    (hno : ∀ u, d.Hit B u → d.pl p < d.pl u → d.pl u < d.pl q → ¬ Und J u)
    (hc' : d.Cap D E z c') (hpc : ∀ c, d.Cap D E z c → Und c p → c = c')
    (hqc : ∀ c, d.Cap D E z c → Und c q → c = c') : ¬ W B (d.pl p + 1) := by
  intro hW
  have hBE := hEB.symm
  have walk := K.walk hEB S hno mp
  have all : ∀ t, d.pl p < t → t < d.pl q → t % 2 = 1 → W B t := by
    intro t h1 h2 h3
    have := walk ((t - (d.pl p + 1)) / 2) (by omega)
    rw [show d.pl p + 1 + 2 * ((t - (d.pl p + 1)) / 2) = t by omega] at this
    exact this.1 hW
  have hW' : W B (d.pl q - 1) := all _ (by omega) (by omega) (by omega)
  have none : ∀ u, d.Hit B u → d.pl p < d.pl u → d.pl u < d.pl q →
      ∀ c, d.Cap D E z c → ¬ Und c u := fun u hu h1 h2 c hc hcu =>
    hno u hu h1 h2 (und_of_inside (S.caps c hc) hcu)
  have inJ : ∀ y, Mid p y q → Und J y := by
    intro y hy; simp only [Mid, Und] at *; omega
  have clearE : ∀ y, Mid p y q → d.Hit E y → d.Surv D y → ¬ d.Same D E z (d.pl y) :=
    fun y hy hy' hs => (S.free y hy' (inJ y hy) hs).elim
  have hpne : p ≠ q := fun k => by rw [k] at hpq; omega
  have hX : X p ↔ X q := by
    rcases Nat.lt_or_gt_of_ne hpne with k | k
    · exact K.guide p q hp.1 hq.1 (by rw [hp.2]; exact hBE) (by rw [hq.2]; exact hBE) k
        (fun y h1 h2 => clearE y (Or.inl ⟨h1, h2⟩))
    · exact (K.guide q p hq.1 hp.1 (by rw [hq.2]; exact hBE) (by rw [hp.2]; exact hBE) k
        (fun y h1 h2 => clearE y (Or.inr ⟨h1, h2⟩))).symm
  -- the strand at `p`, on the side where the stretch begins
  have p0 : (∀ c, d.Cap D E z c → Und c p → ¬ (d.Above c z ↔ d.up p)) →
      (W B (d.pl p + 1) ↔ X p) := by
    intro h
    by_cases hup : d.up p
    · exact (K.free_up B p hBE hp (fun c hc hcu ha => h c hc hcu (iff_of_true ha hup))).1 hup
    · exact (K.free_down B p hBE hp (fun c hc hcu => by
        by_contra ha; exact h c hc hcu (iff_of_false ha hup))).2 hup
  have p1 : Und c' p → (d.Above c' z ↔ d.up p) → (W B (d.pl p + 1) ↔ ¬ X p) := by
    intro hu hs
    by_cases hup : d.up p
    · exact (K.one_up B p c' hBE hp hc' hu (hs.2 hup) (fun c hc hcu _ => hpc c hc hcu)).1 hup
    · exact (K.one_down B p c' hBE hp hc' hu (fun k => hup (hs.1 k))
        (fun c hc hcu _ => hpc c hc hcu)).2 hup
  have q0 : (∀ c, d.Cap D E z c → Und c q → (d.Above c z ↔ d.up q)) →
      (W B (d.pl q - 1) ↔ X q) := by
    intro h
    by_cases hup : d.up q
    · exact (K.free_down B q hBE hq (fun c hc hcu => (h c hc hcu).2 hup)).1 hup
    · exact (K.free_up B q hBE hq (fun c hc hcu ha => hup ((h c hc hcu).1 ha))).2 hup
  have q1 : Und c' q → ¬ (d.Above c' z ↔ d.up q) → (W B (d.pl q - 1) ↔ ¬ X q) := by
    intro hu hs
    by_cases hup : d.up q
    · exact (K.one_down B q c' hBE hq hc' hu (fun k => hs (iff_of_true k hup))
        (fun c hc hcu _ => hqc c hc hcu)).1 hup
    · exact (K.one_up B q c' hBE hq hc' hu (by
        by_contra k; exact hs (iff_of_false k hup)) (fun c hc hcu _ => hqc c hc hcu)).2 hup
  by_cases hXp : X p
  · have hXq := hX.1 hXp
    refine K.noGuide B p q hBE hp hq hpq all none S.cross ?_ ?_ hXp hXq ?_
    · intro c hc hcu hs
      obtain rfl := hpc c hc hcu
      exact (p1 hcu hs).1 hW hXp
    · intro c hc hcu
      obtain rfl := hqc c hc hcu
      by_contra hs
      exact (q1 hcu hs).1 hW' hXq
    · exact fun y hy h1 h2 => clearE y hy h1 h2
  · have hXq : ¬ X q := fun k => hXp (hX.2 k)
    have ap : Und c' p ∧ (d.Above c' z ↔ d.up p) := by
      by_contra hcon
      refine hXp ((p0 fun c hc hcu hs => hcon ?_).1 hW)
      obtain rfl := hpc c hc hcu
      exact ⟨hcu, hs⟩
    have aq : Und c' q ∧ ¬ (d.Above c' z ↔ d.up q) := by
      by_contra hcon
      refine hXq ((q0 fun c hc hcu => ?_).1 hW')
      obtain rfl := hqc c hc hcu
      by_contra hs
      exact hcon ⟨hcu, hs⟩
    exact K.noCap B p q c' hBE hp hq hpq all none S.cross hc' ap.1 aq.1 ap.2 aq.2
      (fun c hc hcu _ => hpc c hc hcu) (fun c hc hcu _ => hqc c hc hcu)

/-- **The rule for marks under caps.** A strand `p` of `B` lies strictly between the ends of
the cut `k'`, and no strand of `B` on or between those ends lies under a cap of the trivial
piece `z` other than `c'`. Then `p` does not lie under `c'` either. -/
theorem propagate (P : Picture G x A d) (hD : Inv G d D) {J : ℕ × ℕ} (hJ : J ∈ D)
    (hJM : d.own J.1 = M) (hin : ∀ c ∈ D, J.1 ≤ c.1 ∧ c.2 ≤ J.2) (hME : G.Adj M E)
    (hMB : G.Adj M B) (hEB : E ≠ B) {z : ℕ} (hz : z % 4 ≠ 0) (h0 : d.cls E D z = none)
    {c' k' : ℕ × ℕ} (hc' : d.Cap D E z c') (hk' : k' ∈ D) (hkB : d.own k'.1 = B)
    (hX : ∀ s t, d.Cr E B s t → d.Ins k' t → ¬ d.Same D E z s)
    (hq : ∀ u, d.Hit B u → d.Ins k' (d.pl u) ∨ u = k'.1 ∨ u = k'.2 →
      ∀ c, d.Cap D E z c → Und c u → c = c')
    {p : ℕ} (hp : d.Hit B p) (hpk : d.Ins k' (d.pl p)) : ¬ Und c' p := by
  intro hcp
  obtain ⟨X, W, K⟩ := P.disk E D z (hD.ok E) hz h0
  have ck := (hD.ok B).chord k' hk' hkB
  have pk := P.chord_pl (hD.ok B) hk' hkB
  have cJ := (hD.ok M).chord J hJ hJM
  have jk := hin k' hk'
  have hJp : Und J p := und_of_inside (hin c' hc'.1) hcp
  have mod : ∀ u, d.Hit B u → d.pl u % 4 = 0 ∧ 0 < d.pl u := fun u hu => P.pl_mod u hu.1
  have hBM : B ≠ M := hMB.ne.symm
  have endsJ : Und J k'.1 ∧ Und J k'.2 := by
    have n1 : J.1 ≠ k'.1 := fun m => hBM (by rw [← hkB, ← m, hJM])
    have n2 : J.2 ≠ k'.2 := fun m => hBM (by rw [← ck.2.2.1.2, ← m, cJ.2.2.1.2])
    have := ck.1
    simp only [Und]; omega
  have closed : ∀ u, d.Hit B u → min (d.pl k'.1) (d.pl k'.2) ≤ d.pl u →
      d.pl u ≤ max (d.pl k'.1) (d.pl k'.2) → d.Ins k' (d.pl u) ∨ u = k'.1 ∨ u = k'.2 := by
    intro u hu h1 h2
    by_cases e1 : d.pl u = d.pl k'.1
    · exact Or.inr (Or.inl (P.pl_inj _ _ hu.1 ck.2.1.1 (hu.2.trans ck.2.1.2.symm) e1))
    by_cases e2 : d.pl u = d.pl k'.2
    · exact Or.inr (Or.inr (P.pl_inj _ _ hu.1 ck.2.2.1.1 (hu.2.trans ck.2.2.1.2.symm) e2))
    refine Or.inl ?_
    simp only [Drawing.Ins]; omega
  have stretch : ∀ lo hi, min (d.pl k'.1) (d.pl k'.2) ≤ lo → hi ≤ max (d.pl k'.1) (d.pl k'.2) →
      Stretch d D J E B z lo hi := by
    intro lo hi h1 h2
    refine ⟨fun s t hs h3 h4 => hX s t hs ?_, fun y hy hJy => not_surv hD hJ hME hJM hy hJy,
      fun c hc => hin c hc.1⟩
    simp only [Drawing.Ins]; omega
  have mp := mod p hp
  -- the next strand in `J` after `p`
  have hexq : ∃ n, ∃ q, d.Hit B q ∧ Und J q ∧ d.pl p < d.pl q ∧ d.pl q = n := by
    rcases le_total (d.pl k'.1) (d.pl k'.2) with k | k
    · exact ⟨_, k'.2, ck.2.2.1, endsJ.2, by simp only [Drawing.Ins] at hpk; omega, rfl⟩
    · exact ⟨_, k'.1, ck.2.1, endsJ.1, by simp only [Drawing.Ins] at hpk; omega, rfl⟩
  -- the last strand in `J` before `p`
  have hexr : ∃ n, ∃ r, d.Hit B r ∧ Und J r ∧ d.pl r < d.pl p ∧ d.pl p - d.pl r = n := by
    rcases le_total (d.pl k'.1) (d.pl k'.2) with k | k
    · exact ⟨_, k'.1, ck.2.1, endsJ.1, by simp only [Drawing.Ins] at hpk; omega, rfl⟩
    · exact ⟨_, k'.2, ck.2.2.1, endsJ.2, by simp only [Drawing.Ins] at hpk; omega, rfl⟩
  classical
  obtain ⟨q, hqB, hqJ, hpq, hqn⟩ := Nat.find_spec hexq
  obtain ⟨r, hrB, hrJ, hrp, hrn⟩ := Nat.find_spec hexr
  have qmin : ∀ u, d.Hit B u → d.pl p < d.pl u → Und J u → d.pl q ≤ d.pl u := by
    intro u hu h1 h2
    have := Nat.find_min' hexq ⟨u, hu, h2, h1, rfl⟩
    omega
  have rmax : ∀ u, d.Hit B u → d.pl u < d.pl p → Und J u → d.pl u ≤ d.pl r := by
    intro u hu h1 h2
    have := Nat.find_min' hexr ⟨u, hu, h2, h1, rfl⟩
    omega
  have q1 := qmin k'.1 ck.2.1
  have q2 := qmin k'.2 ck.2.2.1
  have r1 := rmax k'.1 ck.2.1
  have r2 := rmax k'.2 ck.2.2.1
  have qhi : d.pl q ≤ max (d.pl k'.1) (d.pl k'.2) := by
    simp only [Drawing.Ins] at hpk
    rcases le_total (d.pl k'.1) (d.pl k'.2) with k | k
    · exact (q2 (by omega) endsJ.2).trans (le_max_right _ _)
    · exact (q1 (by omega) endsJ.1).trans (le_max_left _ _)
  have rlo : min (d.pl k'.1) (d.pl k'.2) ≤ d.pl r := by
    simp only [Drawing.Ins] at hpk
    rcases le_total (d.pl k'.1) (d.pl k'.2) with k | k
    · exact (min_le_left _ _).trans (r1 (by omega) endsJ.1)
    · exact (min_le_right _ _).trans (r2 (by omega) endsJ.2)
  have plo : min (d.pl k'.1) (d.pl k'.2) ≤ d.pl p := by omega
  have phi : d.pl p ≤ max (d.pl k'.1) (d.pl k'.2) := by omega
  have hpc := hq p hp (Or.inl hpk)
  have hqc := hq q hqB (closed q hqB (by omega) qhi)
  have hrc := hq r hrB (closed r hrB rlo (by omega))
  have after := K.no_stretch hEB hp hqB mp.1 (mod q hqB).1 hpq (stretch _ _ plo qhi) hJp hqJ
    (fun u hu h1 h2 h3 => by have := qmin u hu h1 h3; omega) hc' hpc hqc
  have before' := K.no_stretch hEB hrB hp (mod r hrB).1 mp.1 hrp (stretch _ _ rlo phi) hrJ hJp
    (fun u hu h1 h2 h3 => by have := rmax u hu h2 h3; omega) hc' hrc hpc
  have before : ¬ W B (d.pl p - 1) := by
    have m := (mod r hrB).1
    have := K.walk hEB (stretch _ _ rlo phi)
      (fun u hu h1 h2 h3 => by have := rmax u hu h2 h3; omega) m
      ((d.pl p - 1 - (d.pl r + 1)) / 2) (by omega)
    rw [show d.pl r + 1 + 2 * ((d.pl p - 1 - (d.pl r + 1)) / 2) = d.pl p - 1 by omega] at this
    rwa [← this]
  -- the strand at `p` crosses the disk's boundary exactly once
  have hBE := hEB.symm
  have uniq : ∀ c, d.Cap D E z c → Und c p → c = c' := hpc
  by_cases hs : d.Above c' z <;> by_cases hup : d.up p
  · have a := (K.one_up B p c' hBE hp hc' hcp hs (fun c hc hu _ => uniq c hc hu)).1 hup
    have b := (K.free_down B p hBE hp (fun c hc hu => by rw [uniq c hc hu]; exact hs)).1 hup
    rw [a, not_not] at after; rw [b] at before; exact before after
  · have a := (K.one_up B p c' hBE hp hc' hcp hs (fun c hc hu _ => uniq c hc hu)).2 hup
    have b := (K.free_down B p hBE hp (fun c hc hu => by rw [uniq c hc hu]; exact hs)).2 hup
    rw [a, not_not] at before; rw [b] at after; exact after before
  · have a := (K.one_down B p c' hBE hp hc' hcp hs (fun c hc hu _ => uniq c hc hu)).1 hup
    have b := (K.free_up B p hBE hp (fun c hc hu => by rw [uniq c hc hu]; exact hs)).1 hup
    rw [a, not_not] at before; rw [b] at after; exact after before
  · have a := (K.one_down B p c' hBE hp hc' hcp hs (fun c hc hu _ => uniq c hc hu)).2 hup
    have b := (K.free_up B p hBE hp (fun c hc hu => by rw [uniq c hc hu]; exact hs)).2 hup
    rw [a, not_not] at after; rw [b] at before; exact before after

end DiskGraphs
