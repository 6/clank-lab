import Diagram
import Collar
import Contacts
import Enumerate

/-!
Combinatorial bridge for the 17-crossing alternating 4-strand closed braid `K`
and all 12 of its single crossing swaps:
1. General transport of `IsFlype` along `IsIso` and global `turnover`.
2. Explicit construction of `stdDiagram : Diagram` (for `Knot.braid`) and
   `swapDiagram (s : Choice) : Diagram` (for each `Knot.changed s`), with kernel-checked
   connectivity, sphericity, complexity (`stdDiagram.cpx = 4`), reducedness, and primeness
   (`stdDiagram.IsPrimeDiagram`).
3. Flype rigidity on `stdDiagram`: every combinatorial flype (small or complementary
   big side) from any view of `stdDiagram` yields another view of `stdDiagram`.
4. Exact classification of Figure 11 swaps on `stdDiagram`: the swaps of `stdDiagram`
   are up to `IsIso` precisely the 12 diagrams `swapDiagram s`.
-/
namespace Diag
open Ribbon Swaps Knot Maps Diagram

/-! ### Part 1: General `IsIso`, `IsView`, and `IsFlype` transport -/

theorem Diagram.IsIso.turn_k {D1 D2 : Diagram} {φ : Nat → Nat}
    (_ : ∀ d < 4 * D1.n, φ d < 4 * D2.n)
    (hrot : ∀ d < 4 * D1.n, φ (turn d 1) = turn (φ d) 1)
    (k : Nat) {d : Nat} (hd : d < 4 * D1.n) :
    φ (turn d k) = turn (φ d) k := by
  induction k generalizing d with
  | zero => rw [turn_zero, turn_zero]
  | succ k ih =>
    rw [show turn d (k + 1) = turn (turn d 1) k by rw [turn_add]; congr 1; omega]
    rw [ih (turn_lt hd), hrot d hd, turn_add]
    congr 1; omega

theorem Diagram.IsIso.div_eq {D1 : Diagram} {φ : Nat → Nat}
    (hrot : ∀ d < 4 * D1.n, φ (turn d 1) = turn (φ d) 1)
    {d1 d2 : Nat} (h1 : d1 < 4 * D1.n) (hdiv : d1 / 4 = d2 / 4) :
    φ d1 / 4 = φ d2 / 4 := by
  have hk : d2 = turn d1 ((4 + d2 % 4 - d1 % 4) % 4) := by
    unfold turn; omega
  have htk : ∀ k d, d < 4 * D1.n → φ (turn d k) = turn (φ d) k := by
    intro k; induction k with
    | zero => intro d _; rw [turn_zero, turn_zero]
    | succ k ih =>
      intro d hd
      rw [show turn d (k + 1) = turn (turn d 1) k by rw [turn_add]; congr 1; omega]
      rw [ih _ (turn_lt hd), hrot d hd, turn_add]; congr 1; omega
  rw [hk, htk _ _ h1, turn_div]

theorem Diagram.IsView.turnover_iff {D1 D2 : Diagram} :
    D1.IsView D2.turnover ↔ D1.IsView D2 := by
  constructor
  · rintro (h | h)
    · exact .inr (h.turnover.trans D2.turnover_turnover_iso)
    · exact .inl ((D1.turnover_turnover_iso.symm.trans h.turnover).trans D2.turnover_turnover_iso)
  · rintro (h | h)
    · exact .inr h.turnover
    · exact .inl (D1.turnover_turnover_iso.symm.trans h.turnover)

theorem Diagram.IsIso.turn3 {D1 D2 : Diagram} {φ : Nat → Nat}
    (hφ : ∀ d < 4 * D1.n, φ d < 4 * D2.n)
    (hrot : ∀ d < 4 * D1.n, φ (turn d 1) = turn (φ d) 1)
    {d : Nat} (hd : d < 4 * D1.n) :
    φ (turn d 3) = turn (φ d) 3 :=
  Diagram.IsIso.turn_k hφ hrot 3 hd

theorem Diagram.IsIso.sameOrbit_faceNext {D1 D2 : Diagram} {φ : Nat → Nat}
    (hφ : ∀ d < 4 * D1.n, φ d < 4 * D2.n)
    (hmate : ∀ d < 4 * D1.n, φ (D1.mate d) = D2.mate (φ d))
    (hrot : ∀ d < 4 * D1.n, φ (turn d 1) = turn (φ d) 1)
    {x y : Nat} (hx : x < 4 * D1.n) (h : SameOrbit (faceNext D1.mate) x y) :
    SameOrbit (faceNext D2.mate) (φ x) (φ y) := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨k, ?_⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    have hlt : Nat.repeat (faceNext D1.mate) k x < 4 * D1.n :=
      List.mem_range.mp (repeat_mem (S := List.range (4 * D1.n))
        (fun z hz => List.mem_range.mpr (turn_lt (D1.mate_lt z (List.mem_range.mp hz))))
        (List.mem_range.mpr hx) k)
    show Nat.repeat (faceNext D2.mate) (k + 1) (φ x) =
         φ (turn (D1.mate (Nat.repeat (faceNext D1.mate) k x)) 3)
    rw [show Nat.repeat (faceNext D2.mate) (k + 1) (φ x) =
        turn (D2.mate (Nat.repeat (faceNext D2.mate) k (φ x))) 3 from rfl, ih]
    rw [Diagram.IsIso.turn3 hφ hrot (D1.mate_lt _ hlt), hmate _ hlt]

theorem Diagram.IsIso.joinPair_conj {φ ψ : Nat → Nat} {m1 m2 : Nat → Nat} {N1 : Nat}
    (hφψ : ∀ d < N1, ψ (φ d) = d)
    (hm : ∀ d < N1, φ (m1 d) = m2 (φ d))
    {u v d : Nat} (hu : u < N1) (hv : v < N1) (hd : d < N1) :
    φ (joinPair u v m1 d) = joinPair (φ u) (φ v) m2 (φ d) := by
  unfold joinPair
  by_cases hdu : d = u
  · subst hdu; simp
  · have hφu : φ d ≠ φ u := fun h => hdu (by have := congrArg ψ h; rwa [hφψ d hd, hφψ u hu] at this)
    by_cases hdv : d = v
    · subst hdv; simp [beq_false_of_ne hdu, beq_false_of_ne hφu]
    · have hφv : φ d ≠ φ v := fun h => hdv (by have := congrArg ψ h; rwa [hφψ d hd, hφψ v hv] at this)
      simp [beq_false_of_ne hdu, beq_false_of_ne hdv, beq_false_of_ne hφu, beq_false_of_ne hφv, hm d hd]

/-- Pre-composing a flype with a spherical isomorphism yields a flype. -/
theorem Diagram.IsIso.flype_left {D0 D1 D2 : Diagram}
    (hiso : D0.IsIso D1) (hfl : D1.IsFlype D2) : D0.IsFlype D2 := by
  rcases hfl with h12 | ⟨v, f, p, ur, a, b, hv, ⟨u1, hu1, hu1v, hfu1⟩, ⟨u2, hu2, hu2v, hfu2⟩,
      hcut, hur_v, hur_in, hlr_in, hul_out, hll_out, ha_lt, hb_lt, hab, ha_in, hma_nv, hma_out,
      hb_in, hmb_nv, hmb_out, hfa, hfb, hn12, φ, ψ, hφ, hψ, hφψ, hψφ, hfm, hrot, hpar, hin⟩
  · rcases h12 with h | h
    · exact .inl (.inl (hiso.trans h))
    · exact .inl (.inr (hiso.turnover.trans h))
  · right
    obtain ⟨hn01, α, β, hα, hβ, hαβ, hβα, hmate01, hrot01, hpar01, hin01⟩ := hiso
    have hrot10 : ∀ d < 4 * D1.n, β (turn d 1) = turn (β d) 1 := by
      intro d hd
      have h1 := congrArg β (hrot01 (β d) (hβ d hd))
      rw [hαβ _ (turn_lt (hβ d hd)), hβα d hd] at h1
      exact h1.symm
    have hmate10 : ∀ d < 4 * D1.n, β (D1.mate d) = D0.mate (β d) := by
      intro d hd
      have h1 := congrArg β (hmate01 (β d) (hβ d hd))
      rw [hαβ _ (D0.mate_lt _ (hβ d hd)), hβα d hd] at h1
      exact h1.symm
    have hα_div : ∀ d1 d2, d1 < 4 * D0.n → d1 / 4 = d2 / 4 → α d1 / 4 = α d2 / 4 :=
      fun _ _ h1 h => Diagram.IsIso.div_eq hrot01 h1 h
    have hβ_div : ∀ d1 d2, d1 < 4 * D1.n → d1 / 4 = d2 / 4 → β d1 / 4 = β d2 / 4 :=
      fun _ _ h1 h => Diagram.IsIso.div_eq hrot10 h1 h
    let v0 := β (4 * v) / 4
    let f0 : Nat → Bool := fun u => f (α (4 * u) / 4)
    let ur0 := β ur
    let a0 := β a
    let b0 := β b
    have hv0_lt : v0 < D0.n := by have := hβ (4 * v) (by omega); omega
    have hα_v : ∀ d < 4 * D0.n, α d / 4 = v ↔ d / 4 = v0 := by
      intro d hd; constructor
      · intro h
        have h1 := hβ_div (α d) (4 * v) (hα d hd) (by omega)
        rw [hαβ d hd] at h1; exact h1
      · intro h
        have h1 := hα_div d (β (4 * v)) hd (by omega)
        rw [hβα (4 * v) (by omega)] at h1; omega
    have hβ_v : ∀ d < 4 * D1.n, β d / 4 = v0 ↔ d / 4 = v := by
      intro d hd
      have := (hα_v (β d) (hβ d hd)).symm
      rwa [hβα d hd] at this
    have hf0_eq : ∀ d < 4 * D0.n, f0 (d / 4) = f (α d / 4) := fun d hd => by
      dsimp only [f0]; rw [hα_div (4 * (d / 4)) d (by omega) (by omega)]
    have hf0_β : ∀ d < 4 * D1.n, f0 (β d / 4) = f (d / 4) := fun d hd => by
      rw [hf0_eq (β d) (hβ d hd), hβα d hd]
    have hinS_eq : ∀ d < 4 * D0.n,
        (d / 4 != v0 && (f0 (d / 4) ^^ p)) = (α d / 4 != v && (f (α d / 4) ^^ p)) := fun d hd => by
      rw [hf0_eq d hd]
      by_cases hdv : d / 4 = v0
      · have hαv := (hα_v d hd).mpr hdv; simp [hdv, hαv]
      · have hαv : α d / 4 ≠ v := fun h => hdv ((hα_v d hd).mp h)
        have h1 : (d / 4 != v0) = true := bne_iff_ne.mpr hdv
        have h2 : (α d / 4 != v) = true := bne_iff_ne.mpr hαv
        rw [h1, h2]
    have hinS_β : ∀ d < 4 * D1.n,
        (β d / 4 != v0 && (f0 (β d / 4) ^^ p)) = (d / 4 != v && (f (d / 4) ^^ p)) := fun d hd => by
      have := hinS_eq (β d) (hβ d hd)
      rwa [hβα d hd] at this
    have hur_lt : ur < 4 * D1.n := by omega
    have hur0_lt : ur0 < 4 * D0.n := hβ ur hur_lt
    have ha0_lt : a0 < 4 * D0.n := hβ a ha_lt
    have hb0_lt : b0 < 4 * D0.n := hβ b hb_lt
    have hcut0 : (D0.darts.filter fun d =>
        d / 4 ≠ v0 && D0.mate d / 4 ≠ v0 && (f0 (d / 4) != f0 (D0.mate d / 4))).length =
      (D1.darts.filter fun d =>
        d / 4 ≠ v && D1.mate d / 4 ≠ v && (f (d / 4) != f (D1.mate d / 4))).length := by
      let p0 := fun d => decide (d / 4 ≠ v0) && decide (D0.mate d / 4 ≠ v0) && (f0 (d / 4) != f0 (D0.mate d / 4))
      let p1 := fun d => decide (d / 4 ≠ v) && decide (D1.mate d / 4 ≠ v) && (f (d / 4) != f (D1.mate d / 4))
      have hnd0 : (D0.darts.filter p0).Nodup := List.nodup_range.filter p0
      have hnd1 : (D1.darts.filter p1).Nodup := List.nodup_range.filter p1
      have hsum := Diagram.sum_bijection_eq hnd0 hnd1
        α β (fun _ => 1) (fun _ => 1)
        (fun d hd => by
          simp only [Diagram.darts, p0, p1, List.mem_filter, List.mem_range, Bool.and_eq_true,
            decide_eq_true_eq] at hd ⊢
          have hdm := D0.mate_lt d hd.1
          have h1 : α d / 4 ≠ v := fun h => hd.2.1.1 ((hα_v d hd.1).mp h)
          have h2 : D1.mate (α d) / 4 ≠ v := fun h => by
            rw [← hmate01 d hd.1] at h; exact hd.2.1.2 ((hα_v _ hdm).mp h)
          have h3 : (f (α d / 4) != f (D1.mate (α d) / 4)) = true := by
            rw [← hmate01 d hd.1, ← hf0_eq d hd.1, ← hf0_eq _ hdm]; exact hd.2.2
          exact ⟨hα d hd.1, ⟨h1, h2⟩, h3⟩)
        (fun d hd => by
          simp only [Diagram.darts, p0, p1, List.mem_filter, List.mem_range, Bool.and_eq_true,
            decide_eq_true_eq] at hd ⊢
          have hdm := D1.mate_lt d hd.1
          have h1 : β d / 4 ≠ v0 := fun h => hd.2.1.1 ((hβ_v d hd.1).mp h)
          have h2 : D0.mate (β d) / 4 ≠ v0 := fun h => by
            rw [← hmate10 d hd.1] at h; exact hd.2.1.2 ((hβ_v _ hdm).mp h)
          have h3 : (f0 (β d / 4) != f0 (D0.mate (β d) / 4)) = true := by
            rw [← hmate10 d hd.1, hf0_β d hd.1, hf0_β _ hdm]; exact hd.2.2
          exact ⟨hβ d hd.1, ⟨h1, h2⟩, h3⟩)
        (fun d hd => hαβ d (List.mem_range.mp (List.mem_filter.mp hd).1))
        (fun d hd => hβα d (List.mem_range.mp (List.mem_filter.mp hd).1))
        (fun _ _ => rfl)
      have sum_ones : ∀ L : List Nat, (L.map (fun _ => 1)).sum = L.length := by
        intro L; induction L with | nil => rfl | cons _ t iht => simp [iht]; omega
      simpa [Diagram.darts, p0, p1, sum_ones] using hsum
    refine ⟨v0, f0, p, ur0, a0, b0, hv0_lt,
      ⟨β (4 * u1) / 4, by have := hβ (4 * u1) (by omega); omega,
       fun h => hu1v (by have := (hβ_v (4 * u1) (by omega)).mp h; omega),
       by rw [hf0_β (4 * u1) (by omega)]; simpa [show (4 * u1) / 4 = u1 by omega] using hfu1⟩,
      ⟨β (4 * u2) / 4, by have := hβ (4 * u2) (by omega); omega,
       fun h => hu2v (by have := (hβ_v (4 * u2) (by omega)).mp h; omega),
       by rw [hf0_β (4 * u2) (by omega)]; simpa [show (4 * u2) / 4 = u2 by omega] using hfu2⟩,
      by omega,
      (hβ_v ur hur_lt).mpr hur_v,
      by dsimp only; rw [← hmate10 ur hur_lt, hinS_β _ (D1.mate_lt ur hur_lt)]; exact hur_in,
      by dsimp only; rw [← Diagram.IsIso.turn_k hβ hrot10 3 hur_lt, ← hmate10 _ (turn_lt hur_lt),
             hinS_β _ (D1.mate_lt _ (turn_lt hur_lt))]; exact hlr_in,
      by dsimp only; rw [← hrot10 ur hur_lt, ← hmate10 _ (turn_lt hur_lt),
             hinS_β _ (D1.mate_lt _ (turn_lt hur_lt))]; exact hul_out,
      by dsimp only; rw [← Diagram.IsIso.turn_k hβ hrot10 2 hur_lt, ← hmate10 _ (turn_lt hur_lt),
             hinS_β _ (D1.mate_lt _ (turn_lt hur_lt))]; exact hll_out,
      ha0_lt, hb0_lt, fun h => hab (by have := congrArg α h; rwa [hβα a ha_lt, hβα b hb_lt] at this),
      by dsimp only; rw [hinS_β a ha_lt]; exact ha_in,
      by rw [← hmate10 a ha_lt]; intro h; exact hma_nv ((hβ_v _ (D1.mate_lt a ha_lt)).mp h),
      by dsimp only; rw [← hmate10 a ha_lt, hinS_β _ (D1.mate_lt a ha_lt)]; exact hma_out,
      by dsimp only; rw [hinS_β b hb_lt]; exact hb_in,
      by rw [← hmate10 b hb_lt]; intro h; exact hmb_nv ((hβ_v _ (D1.mate_lt b hb_lt)).mp h),
      by dsimp only; rw [← hmate10 b hb_lt, hinS_β _ (D1.mate_lt b hb_lt)]; exact hmb_out,
      Diagram.IsIso.sameOrbit_faceNext hβ hmate10 hrot10 hur_lt hfa,
      by rw [← Diagram.IsIso.turn_k hβ hrot10 2 hur_lt, ← hmate10 b hb_lt]
         exact Diagram.IsIso.sameOrbit_faceNext hβ hmate10 hrot10 (turn_lt hur_lt) hfb,
      hn01.trans hn12,
      fun d => φ (α d), fun d => β (ψ d),
      fun d hd => hφ _ (hα d hd), fun d hd => hβ _ (hψ d hd),
      fun d hd => by dsimp only; rw [hφψ _ (hα d hd), hαβ d hd],
      fun d hd => by dsimp only; rw [hβα _ (hψ d hd), hψφ d hd],
      ?_, ?_, ?_, ?_⟩
    · intro d hd
      dsimp only
      have hfm_conj : α (flypeMate D0.mate ur0 a0 b0 d) = flypeMate D1.mate ur a b (α d) := by
        unfold flypeMate
        have h1 := Diagram.IsIso.turn_k hβ hrot10 1 hur_lt
        have h2 := Diagram.IsIso.turn_k hβ hrot10 2 hur_lt
        have h3 := Diagram.IsIso.turn_k hβ hrot10 3 hur_lt
        have hα1 : α (turn ur0 1) = turn ur 1 := by rw [← h1, hβα _ (turn_lt hur_lt)]
        have hα2 : α (turn ur0 2) = turn ur 2 := by rw [← h2, hβα _ (turn_lt hur_lt)]
        have hα3 : α (turn ur0 3) = turn ur 3 := by rw [← h3, hβα _ (turn_lt hur_lt)]
        have hαu : α ur0 = ur := hβα ur hur_lt
        have hαa : α a0 = a := hβα a ha_lt
        have hαb : α b0 = b := hβα b hb_lt
        have hm1 : ∀ x < 4 * D0.n, α (joinPair (D0.mate (turn ur0 1)) (D0.mate (turn ur0 3)) D0.mate x) =
            joinPair (D1.mate (turn ur 1)) (D1.mate (turn ur 3)) D1.mate (α x) := fun x hx => by
          have := Diagram.IsIso.joinPair_conj (u := D0.mate (turn ur0 1)) (v := D0.mate (turn ur0 3))
            hαβ hmate01 (D0.mate_lt _ (turn_lt hur0_lt)) (D0.mate_lt _ (turn_lt hur0_lt)) hx
          rwa [hmate01 _ (turn_lt hur0_lt), hmate01 _ (turn_lt hur0_lt), hα1, hα3] at this
        have hm2 : ∀ x < 4 * D0.n, α (joinPair (D0.mate (turn ur0 2)) (D0.mate ur0)
              (joinPair (D0.mate (turn ur0 1)) (D0.mate (turn ur0 3)) D0.mate) x) =
            joinPair (D1.mate (turn ur 2)) (D1.mate ur)
              (joinPair (D1.mate (turn ur 1)) (D1.mate (turn ur 3)) D1.mate) (α x) := fun x hx => by
          have := Diagram.IsIso.joinPair_conj (u := D0.mate (turn ur0 2)) (v := D0.mate ur0)
            hαβ hm1 (D0.mate_lt _ (turn_lt hur0_lt)) (D0.mate_lt _ hur0_lt) hx
          rwa [hmate01 _ (turn_lt hur0_lt), hmate01 _ hur0_lt, hα2, hαu] at this
        have hm3 : ∀ x < 4 * D0.n, α (joinPair b0 (turn ur0 1)
              (joinPair (D0.mate (turn ur0 2)) (D0.mate ur0)
                (joinPair (D0.mate (turn ur0 1)) (D0.mate (turn ur0 3)) D0.mate)) x) =
            joinPair b (turn ur 1)
              (joinPair (D1.mate (turn ur 2)) (D1.mate ur)
                (joinPair (D1.mate (turn ur 1)) (D1.mate (turn ur 3)) D1.mate)) (α x) := fun x hx => by
          have := Diagram.IsIso.joinPair_conj (u := b0) (v := turn ur0 1)
            hαβ hm2 hb0_lt (turn_lt hur0_lt) hx
          rwa [hαb, hα1] at this
        have hm4 : ∀ x < 4 * D0.n, α (joinPair a0 (turn ur0 2)
              (joinPair b0 (turn ur0 1)
                (joinPair (D0.mate (turn ur0 2)) (D0.mate ur0)
                  (joinPair (D0.mate (turn ur0 1)) (D0.mate (turn ur0 3)) D0.mate))) x) =
            joinPair a (turn ur 2)
              (joinPair b (turn ur 1)
                (joinPair (D1.mate (turn ur 2)) (D1.mate ur)
                  (joinPair (D1.mate (turn ur 1)) (D1.mate (turn ur 3)) D1.mate))) (α x) := fun x hx => by
          have := Diagram.IsIso.joinPair_conj (u := a0) (v := turn ur0 2)
            hαβ hm3 ha0_lt (turn_lt hur0_lt) hx
          rwa [hαa, hα2] at this
        have hm5 : ∀ x < 4 * D0.n, α (joinPair ur0 (D0.mate a0)
              (joinPair a0 (turn ur0 2)
                (joinPair b0 (turn ur0 1)
                  (joinPair (D0.mate (turn ur0 2)) (D0.mate ur0)
                    (joinPair (D0.mate (turn ur0 1)) (D0.mate (turn ur0 3)) D0.mate)))) x) =
            joinPair ur (D1.mate a)
              (joinPair a (turn ur 2)
                (joinPair b (turn ur 1)
                  (joinPair (D1.mate (turn ur 2)) (D1.mate ur)
                    (joinPair (D1.mate (turn ur 1)) (D1.mate (turn ur 3)) D1.mate)))) (α x) := fun x hx => by
          have := Diagram.IsIso.joinPair_conj (u := ur0) (v := D0.mate a0)
            hαβ hm4 hur0_lt (D0.mate_lt _ ha0_lt) hx
          rwa [hαu, hmate01 _ ha0_lt, hαa] at this
        have hm6 := Diagram.IsIso.joinPair_conj (u := turn ur0 3) (v := D0.mate b0)
          hαβ hm5 (turn_lt hur0_lt) (D0.mate_lt _ hb0_lt) hd
        rwa [hα3, hmate01 _ hb0_lt, hαb] at hm6
      rw [hfm_conj, hfm _ (hα d hd)]
    · intro d hd
      dsimp only
      simp only [hinS_eq d hd]
      cases h : (α d / 4 != v && (f (α d / 4) ^^ p))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hrot01 d hd]
        have h1' := hrot (α d) (hα d hd)
        dsimp only at h1'
        simp only [h, Bool.false_eq_true, ↓reduceIte] at h1'
        exact h1'
      · simp only [↓reduceIte]
        rw [Diagram.IsIso.turn3 hα hrot01 hd]
        have h1' := hrot (α d) (hα d hd)
        dsimp only at h1'
        simp only [h, ↓reduceIte] at h1'
        exact h1'
    · intro d hd
      dsimp only
      simp only [hinS_eq d hd]
      have hp1 := hpar01 d hd
      have hp2 := hpar (α d) (hα d hd)
      dsimp only at hp2
      cases h : (α d / 4 != v && (f (α d / 4) ^^ p))
      · simp only [h, Bool.false_eq_true, ↓reduceIte] at hp2 ⊢; exact hp1.trans hp2
      · simp only [h, ↓reduceIte] at hp2 ⊢; omega
    · intro d hd
      exact (hin01 d hd).trans (hin (α d) (hα d hd))

/-- Global turnover reverses a combinatorial flype: if `D1.turnover.IsFlype D2`,
then `D1.IsFlype D2.turnover`. -/
theorem Diagram.turnover_flype_rev {D1 D2 : Diagram}
    (hfl : D1.turnover.IsFlype D2) : D1.IsFlype D2.turnover := by
  rcases hfl with h12 | ⟨v, f, p, ur, a, b, hv, h1, h2, hcut, hur_v, hur_in, hlr_in, hul_out, hll_out,
      ha_lt, hb_lt, hab, ha_in, hma_nv, hma_out, hb_in, hmb_nv, hmb_out, hfa, hfb, hn12,
      φ, ψ, hφ, hψ, hφψ, hψφ, hfm, hrot, hpar, hin⟩
  · rcases h12 with h | h
    · exact .inl (.inl (D1.turnover_turnover_iso.symm.trans h.turnover))
    · exact .inl (.inr (D1.turnover.turnover_turnover_iso.symm.trans h.turnover))
  · right
    let fl1 := flipDart D1.sign
    let fl2 := flipDart D2.sign
    have hfl1_lt : ∀ d < 4 * D1.n, fl1 d < 4 * D1.n := fun _ hd => flipDart_lt D1.sign hd
    have hfl1_div : ∀ d, fl1 d / 4 = d / 4 := flipDart_div D1.sign
    have hfl1_inv : ∀ d, fl1 (fl1 d) = d := flipDart_inv D1.sign
    have hfl2_lt : ∀ d < 4 * D2.n, fl2 d < 4 * D2.n := fun _ hd => flipDart_lt D2.sign hd
    have hfl2_inv : ∀ d, fl2 (fl2 d) = d := flipDart_inv D2.sign
    have hmT : ∀ d, D1.turnover.mate d = fl1 (D1.mate (fl1 d)) := fun _ => rfl
    have hm1 : ∀ d, D1.mate (fl1 d) = fl1 (D1.turnover.mate d) := fun d => by
      rw [hmT, hfl1_inv]
    let ur' := fl1 (turn ur 3)
    let a' := fl1 b
    let b' := fl1 a
    have hv' : v < D1.n := hv
    have hur_lt : ur < 4 * D1.n := by omega
    have hur'_lt : ur' < 4 * D1.n := hfl1_lt _ (turn_lt hur_lt)
    have ha'_lt : a' < 4 * D1.n := hfl1_lt b hb_lt
    have hb'_lt : b' < 4 * D1.n := hfl1_lt a ha_lt
    have hturn_ur'1 : turn ur' 1 = fl1 (turn ur 2) := by
      dsimp only [ur']; rw [← flipDart_turn3, turn_add]; congr 1; unfold turn; omega
    have hturn_ur'2 : turn ur' 2 = fl1 (turn ur 1) := by
      rw [show turn ur' 2 = turn (turn ur' 1) 1 by rw [turn_add], hturn_ur'1, ← flipDart_turn3, turn_add]
      congr 1; unfold turn; omega
    have hturn_ur'3 : turn ur' 3 = fl1 ur := by
      dsimp only [ur']; rw [← flipDart_turn1, turn_3_1]
    -- Residual cut equality via fl1 bijection
    have hcut1 : (D1.darts.filter fun d =>
        d / 4 ≠ v && D1.mate d / 4 ≠ v && (f (d / 4) != f (D1.mate d / 4))).length =
      (D1.turnover.darts.filter fun d =>
        d / 4 ≠ v && D1.turnover.mate d / 4 ≠ v && (f (d / 4) != f (D1.turnover.mate d / 4))).length := by
      let p1 := fun d => decide (d / 4 ≠ v) && decide (D1.mate d / 4 ≠ v) && (f (d / 4) != f (D1.mate d / 4))
      let pT := fun d => decide (d / 4 ≠ v) && decide (D1.turnover.mate d / 4 ≠ v) && (f (d / 4) != f (D1.turnover.mate d / 4))
      have hnd1 : (D1.darts.filter p1).Nodup := List.nodup_range.filter p1
      have hndT : (D1.turnover.darts.filter pT).Nodup := List.nodup_range.filter pT
      have hsum := Diagram.sum_bijection_eq hnd1 hndT
        fl1 fl1 (fun _ => 1) (fun _ => 1)
        (fun d hd => by
          simp only [Diagram.darts, p1, pT, List.mem_filter, List.mem_range] at hd ⊢
          refine ⟨hfl1_lt d hd.1, ?_⟩
          have h1' : fl1 d / 4 = d / 4 := hfl1_div d
          have h2' : D1.turnover.mate (fl1 d) / 4 = D1.mate d / 4 := by
            rw [hmT, hfl1_inv, hfl1_div]
          simp only [h1', h2']; exact hd.2)
        (fun d hd => by
          simp only [Diagram.darts, p1, pT, List.mem_filter, List.mem_range] at hd ⊢
          refine ⟨hfl1_lt d hd.1, ?_⟩
          have h1' : fl1 d / 4 = d / 4 := hfl1_div d
          have h2' : D1.mate (fl1 d) / 4 = D1.turnover.mate d / 4 := by
            rw [hm1, hfl1_div]
          simp only [h1', h2']; exact hd.2)
        (fun d _ => hfl1_inv d) (fun d _ => hfl1_inv d) (fun _ _ => rfl)
      have sum_ones : ∀ L : List Nat, (L.map (fun _ => 1)).sum = L.length := by
        intro L; induction L with | nil => rfl | cons _ t iht => simp [iht]; omega
      simpa [Diagram.darts, p1, pT, sum_ones] using hsum
    -- Face orbit conjugacy α(x) = fl1 (turn x 1) between facePrev D1.turnover.mate and faceNext D1.mate
    let α := fun x => fl1 (turn x 1)
    have hα_step : ∀ x < 4 * D1.n,
        faceNext D1.mate (α x) = α (facePrev D1.turnover.mate x) := fun x _ => by
      dsimp only [α, faceNext, facePrev]
      rw [hm1 (turn x 1)]
      exact (flipDart_turn1 D1.sign _).symm
    have hα_orb : ∀ x y, x < 4 * D1.n → SameOrbit (faceNext D1.turnover.mate) x y →
        SameOrbit (faceNext D1.mate) (α x) (α y) := by
      intro x y hx hxy
      have hy_lt : y < 4 * D1.n := by
        obtain ⟨k, rfl⟩ := hxy
        exact List.mem_range.mp (repeat_mem (S := List.range (4 * D1.n)) (f := faceNext D1.turnover.mate)
          (fun z hz => List.mem_range.mpr (turn_lt (D1.turnover.mate_lt z (List.mem_range.mp hz))))
          (List.mem_range.mpr hx) k)
      have hprev : SameOrbit (facePrev D1.turnover.mate) x y :=
        (sameOrbit_inv_iff (S := List.range (4 * D1.n))
          (f := faceNext D1.turnover.mate) (g := facePrev D1.turnover.mate)
          (fun z hz => List.mem_range.mpr (turn_lt (D1.turnover.mate_lt z (List.mem_range.mp hz))))
          (fun z hz => List.mem_range.mpr (D1.turnover.mate_lt _ (turn_lt (List.mem_range.mp hz))))
          (fun z hz => by simp only [facePrev, faceNext]; rw [turn_3_1, D1.turnover.mate_inv z (List.mem_range.mp hz)])
          (fun z hz => by simp only [facePrev, faceNext]; rw [D1.turnover.mate_inv _ (turn_lt (List.mem_range.mp hz)), turn_1_3])
          (List.mem_range.mpr hx) (List.mem_range.mpr hy_lt)).mpr hxy
      clear hxy hy_lt
      obtain ⟨k, rfl⟩ := hprev
      refine ⟨k, ?_⟩
      induction k with
      | zero => rfl
      | succ k ih =>
        have hlt : Nat.repeat (facePrev D1.turnover.mate) k x < 4 * D1.n :=
          List.mem_range.mp (repeat_mem (S := List.range (4 * D1.n)) (f := facePrev D1.turnover.mate)
            (fun z hz => List.mem_range.mpr (D1.turnover.mate_lt _ (turn_lt (List.mem_range.mp hz))))
            (List.mem_range.mpr hx) k)
        show Nat.repeat (faceNext D1.mate) (k + 1) (α x) = α (facePrev D1.turnover.mate (Nat.repeat (facePrev D1.turnover.mate) k x))
        rw [show Nat.repeat (faceNext D1.mate) (k + 1) (α x) =
            faceNext D1.mate (Nat.repeat (faceNext D1.mate) k (α x)) from rfl, ih, hα_step _ hlt]
    have hface_sym : ∀ u < 4 * D1.n, ∀ w < 4 * D1.n,
        SameOrbit (faceNext D1.mate) u w → SameOrbit (faceNext D1.mate) w u :=
      fun u hu _ _ h => sameOrbit_symm (S := List.range (4 * D1.n)) (g := facePrev D1.mate)
        (fun z hz => List.mem_range.mpr (turn_lt (D1.mate_lt z (List.mem_range.mp hz))))
        (fun z hz => by simp only [facePrev]; rw [turn_3_1, D1.mate_inv z (List.mem_range.mp hz)])
        (List.mem_range.mpr hu) h
    have hfa' : SameOrbit (faceNext D1.mate) ur' a' := by
      have ho := hα_orb (turn ur 2) (D1.turnover.mate b) (turn_lt hur_lt) hfb
      have h1' : α (turn ur 2) = ur' := by
        dsimp only [α, ur']; rw [turn_add]
      have h2' : α (D1.turnover.mate b) = faceNext D1.mate a' := by
        dsimp only [α, faceNext, a']; rw [hm1 b]; exact flipDart_turn1 D1.sign _
      rw [h1', h2'] at ho
      exact sameOrbit_trans ho (hface_sym a' ha'_lt _ (turn_lt (D1.mate_lt _ ha'_lt)) ⟨1, rfl⟩)
    have hfb' : SameOrbit (faceNext D1.mate) (turn ur' 2) (D1.mate b') := by
      have ho := hα_orb ur a hur_lt hfa
      have h1' : α ur = turn ur' 2 := hturn_ur'2.symm
      have h2' : α a = faceNext D1.mate (D1.mate b') := by
        dsimp only [α, faceNext, b']; rw [D1.mate_inv _ hb'_lt]; exact flipDart_turn1 D1.sign _
      rw [h1', h2'] at ho
      exact sameOrbit_trans ho (hface_sym _ (D1.mate_lt _ hb'_lt) _ (turn_lt (D1.mate_lt _ (D1.mate_lt _ hb'_lt))) ⟨1, rfl⟩)
    refine ⟨v, f, p, ur', a', b', hv', h1, h2, by omega,
      by dsimp only [ur']; rw [hfl1_div, turn_div]; exact hur_v,
      by dsimp only [ur']; rw [hm1, hfl1_div]; exact hlr_in,
      by dsimp only; rw [hturn_ur'3, hm1, hfl1_div]; exact hur_in,
      by dsimp only; rw [hturn_ur'1, hm1, hfl1_div]; exact hll_out,
      by dsimp only; rw [hturn_ur'2, hm1, hfl1_div]; exact hul_out,
      ha'_lt, hb'_lt, fun h => hab (by have := congrArg fl1 h; simp only [a', b', hfl1_inv] at this; exact this.symm),
      by dsimp only [a']; rw [hfl1_div]; exact hb_in,
      by dsimp only [a']; rw [hm1, hfl1_div]; exact hmb_nv,
      by dsimp only [a']; rw [hm1, hfl1_div]; exact hmb_out,
      by dsimp only [b']; rw [hfl1_div]; exact ha_in,
      by dsimp only [b']; rw [hm1, hfl1_div]; exact hma_nv,
      by dsimp only [b']; rw [hm1, hfl1_div]; exact hma_out,
      hfa', hfb', hn12,
      fun d => fl2 (φ (fl1 d)), fun d => fl1 (ψ (fl2 d)),
      fun d hd => hfl2_lt _ (hφ _ (hfl1_lt d hd)),
      fun d hd => hfl1_lt _ (hψ _ (hfl2_lt d hd)),
      fun d hd => by dsimp only; rw [hfl2_inv, hφψ _ (hfl1_lt d hd), hfl1_inv],
      fun d hd => by dsimp only; rw [hfl1_inv, hψφ _ (hfl2_lt d hd), hfl2_inv],
      ?_, ?_, ?_, ?_⟩
    · intro d hd
      have hfm_conj : fl1 (flypeMate D1.mate ur' a' b' d) = flypeMate D1.turnover.mate ur a b (fl1 d) := by
        unfold flypeMate
        let mT := D1.turnover.mate
        let mA1 := joinPair (D1.mate (turn ur' 1)) (D1.mate (turn ur' 3)) D1.mate
        let mA2 := joinPair (D1.mate (turn ur' 2)) (D1.mate ur') mA1
        let mA3 := joinPair b' (turn ur' 1) mA2
        let mA4 := joinPair a' (turn ur' 2) mA3
        let mA5 := joinPair ur' (D1.mate a') mA4
        let mB1 := joinPair (mT (turn ur 1)) (mT (turn ur 3)) mT
        let mB2 := joinPair (mT (turn ur 2)) (mT ur) mB1
        let mB3 := joinPair b (turn ur 1) mB2
        let mB4 := joinPair a (turn ur 2) mB3
        let mB5 := joinPair ur (mT a) mB4
        have hjoin_fl : ∀ (mA mB : Nat → Nat) (u w x : Nat),
            (∀ z < 4 * D1.n, fl1 (mA z) = mB (fl1 z)) →
            u < 4 * D1.n → w < 4 * D1.n → x < 4 * D1.n →
            fl1 (joinPair u w mA x) = joinPair (fl1 u) (fl1 w) mB (fl1 x) := fun mA mB u w x hm hu hw hx =>
          Diagram.IsIso.joinPair_conj (fun z _ => hfl1_inv z) hm hu hw hx
        have hm0 : ∀ z < 4 * D1.n, fl1 (D1.mate z) = mT (fl1 z) := fun z _ => by
          dsimp only [mT]; rw [hmT, hfl1_inv]
        have h1' : ∀ z < 4 * D1.n,
            fl1 (mA1 z) = joinPair (mT (turn ur 2)) (mT ur) mT (fl1 z) := fun z hz => by
          dsimp only [mA1, mT]
          rw [hjoin_fl D1.mate D1.turnover.mate (D1.mate (turn ur' 1)) (D1.mate (turn ur' 3)) z hm0
            (D1.mate_lt _ (turn_lt hur'_lt)) (D1.mate_lt _ (turn_lt hur'_lt)) hz,
            hturn_ur'1, hturn_ur'3, hm1, hm1, hfl1_inv, hfl1_inv]
        have h2' : ∀ z < 4 * D1.n, fl1 (mA2 z) = mB2 (fl1 z) := by
          intro z hz
          have hstep : fl1 (mA2 z) = joinPair (mT (turn ur 1)) (mT (turn ur 3))
              (joinPair (mT (turn ur 2)) (mT ur) mT) (fl1 z) := by
            dsimp only [mA2, mT]
            rw [hjoin_fl mA1 (joinPair (mT (turn ur 2)) (mT ur) mT)
              (D1.mate (turn ur' 2)) (D1.mate ur') z h1' (D1.mate_lt _ (turn_lt hur'_lt)) (D1.mate_lt _ hur'_lt) hz,
              hturn_ur'2, show ur' = fl1 (turn ur 3) from rfl, hm1, hm1, hfl1_inv, hfl1_inv]
          rw [hstep]
          have hdisj : ∀ (p1 p2 q1 q2 : Nat) (m : Nat → Nat) (y : Nat),
              p1 ≠ q1 → p1 ≠ q2 → p2 ≠ q1 → p2 ≠ q2 →
              joinPair p1 p2 (joinPair q1 q2 m) y = joinPair q1 q2 (joinPair p1 p2 m) y := by
            intro p1 p2 q1 q2 m y h11 h12 h21 h22
            unfold joinPair
            by_cases y1 : y = p1
            · subst y1; simp [beq_false_of_ne h11, beq_false_of_ne h12]
            · by_cases y2 : y = p2
              · subst y2; simp [beq_false_of_ne y1, beq_false_of_ne h21, beq_false_of_ne h22]
              · simp [beq_false_of_ne y1, beq_false_of_ne y2]
          have h4ne : ∀ i j, i < 4 → j < 4 → i ≠ j →
              mT (turn ur i) ≠ mT (turn ur j) := by
            intro i j hi hj hij heq
            have hinv := congrArg mT heq
            dsimp only [mT] at hinv
            rw [D1.turnover.mate_inv _ (turn_lt hur_lt), D1.turnover.mate_inv _ (turn_lt hur_lt)] at hinv
            unfold turn at hinv; omega
          exact hdisj _ _ _ _ _ _
            (h4ne 1 2 (by omega) (by omega) (by omega))
            (by simpa [turn_zero] using h4ne 1 0 (by omega) (by omega) (by omega))
            (h4ne 3 2 (by omega) (by omega) (by omega))
            (by simpa [turn_zero] using h4ne 3 0 (by omega) (by omega) (by omega))
        have h3' : ∀ z < 4 * D1.n, fl1 (mA3 z) = joinPair a (turn ur 2) mB2 (fl1 z) := fun z hz => by
          dsimp only [mA3]
          rw [hjoin_fl mA2 mB2 b' (turn ur' 1) z h2' hb'_lt (turn_lt hur'_lt) hz,
            show b' = fl1 a from rfl, hturn_ur'1, hfl1_inv, hfl1_inv]
        have h4' : ∀ z < 4 * D1.n, fl1 (mA4 z) = mB4 (fl1 z) := by
          intro z hz
          have hstep : fl1 (mA4 z) = joinPair b (turn ur 1) (joinPair a (turn ur 2) mB2) (fl1 z) := by
            dsimp only [mA4]
            rw [hjoin_fl mA3 (joinPair a (turn ur 2) mB2) a' (turn ur' 2) z h3' ha'_lt (turn_lt hur'_lt) hz,
              show a' = fl1 b from rfl, hturn_ur'2, hfl1_inv, hfl1_inv]
          rw [hstep]
          have hne_a_ul : a ≠ turn ur 1 := fun h => by
            have := congrArg (· / 4) h; rw [turn_div, hur_v] at this
            have : (a / 4 != v && (f (a / 4) ^^ p)) = false := by simp [this]
            dsimp only at ha_in; rw [ha_in] at this; cases this
          have hne_b_ll : b ≠ turn ur 2 := fun h => by
            have := congrArg (· / 4) h; rw [turn_div, hur_v] at this
            have : (b / 4 != v && (f (b / 4) ^^ p)) = false := by simp [this]
            dsimp only at hb_in; rw [hb_in] at this; cases this
          have hne_ul_ll : turn ur 1 ≠ turn ur 2 := by unfold turn; omega
          dsimp only [mB4, mB3]; unfold joinPair
          by_cases y1 : fl1 z = b
          · rw [y1]; simp [beq_false_of_ne (Ne.symm hab), beq_false_of_ne hne_b_ll]
          · by_cases y2 : fl1 z = turn ur 1
            · rw [y2]; simp [beq_false_of_ne (Ne.symm hne_a_ul), beq_false_of_ne hne_ul_ll]
            · simp [y1, y2]
        have h5' : ∀ z < 4 * D1.n, fl1 (mA5 z) = joinPair (turn ur 3) (mT b) mB4 (fl1 z) := fun z hz => by
          dsimp only [mA5, mT]
          rw [hjoin_fl mA4 mB4 ur' (D1.mate a') z h4' hur'_lt (D1.mate_lt _ ha'_lt) hz,
            show ur' = fl1 (turn ur 3) from rfl, show a' = fl1 b from rfl, hm1, hfl1_inv, hfl1_inv]
        have h6'' : fl1 (joinPair (turn ur' 3) (D1.mate b') mA5 d) =
            joinPair ur (mT a) (joinPair (turn ur 3) (mT b) mB4) (fl1 d) := by
          dsimp only [mT]
          rw [hjoin_fl mA5 (joinPair (turn ur 3) (mT b) mB4) (turn ur' 3) (D1.mate b') d h5'
            (turn_lt hur'_lt) (D1.mate_lt _ hb'_lt) hd,
            hturn_ur'3, show b' = fl1 a from rfl, hm1, hfl1_inv, hfl1_inv]
        rw [h6'']
        have hne_ur_lr : ur ≠ turn ur 3 := by unfold turn; omega
        have hne_ur_mb : ur ≠ D1.turnover.mate b := fun h => hmb_nv (by rw [← h]; exact hur_v)
        have hne_ma_lr : D1.turnover.mate a ≠ turn ur 3 := fun h => hma_nv (by rw [h, turn_div]; exact hur_v)
        have hne_ma_mb : D1.turnover.mate a ≠ D1.turnover.mate b := fun h => hab (by
          have := congrArg D1.turnover.mate h
          rwa [D1.turnover.mate_inv a ha_lt, D1.turnover.mate_inv b hb_lt] at this)
        dsimp only [mB5, mT]; unfold joinPair
        by_cases y1 : fl1 d = ur
        · rw [y1]; simp [beq_false_of_ne hne_ur_lr, beq_false_of_ne hne_ur_mb]
        · by_cases y2 : fl1 d = D1.turnover.mate a
          · rw [y2]; simp [beq_false_of_ne hne_ma_lr, beq_false_of_ne hne_ma_mb]
          · simp [y1, y2, mB4, mB3, mB2, mB1, mT, joinPair]
      show fl2 (φ (fl1 (flypeMate D1.mate ur' a' b' d))) =
           fl2 (D2.mate (fl2 (fl2 (φ (fl1 d)))))
      rw [hfm_conj, hfl2_inv, hfm _ (hfl1_lt d hd)]
    · intro d hd
      dsimp only
      rcases Bool.eq_false_or_eq_true (d / 4 != v && (f (d / 4) ^^ p)) with hc | hc
      · simp only [hc, ↓reduceIte]
        have hc' : (fl1 d / 4 != v && (f (fl1 d / 4) ^^ p)) = true := by rwa [hfl1_div]
        have h1' := hrot (turn (fl1 d) 1) (turn_lt (hfl1_lt d hd))
        dsimp only at h1'; simp only [turn_div, hc', ↓reduceIte, turn_1_3] at h1'
        have h2' := congrArg (fun z => turn z 3) h1'
        rw [turn_1_3] at h2'
        dsimp only [fl1, fl2] at h2' ⊢
        rw [flipDart_turn3, h2'.symm, flipDart_turn3]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        have hc' : (fl1 d / 4 != v && (f (fl1 d / 4) ^^ p)) = false := by rwa [hfl1_div]
        have h1' := hrot (turn (fl1 d) 3) (turn_lt (hfl1_lt d hd))
        dsimp only at h1'; simp only [turn_div, hc', Bool.false_eq_true, ↓reduceIte, turn_3_1] at h1'
        have h2' := congrArg (fun z => turn z 3) h1'
        rw [turn_1_3] at h2'
        dsimp only [fl1, fl2] at h2' ⊢
        rw [flipDart_turn1, h2'.symm, flipDart_turn3]
    · intro d hd
      dsimp only
      have h1' := flipDart_mod2 D1.sign d
      have h2' := hpar (fl1 d) (hfl1_lt d hd)
      have h3' := flipDart_mod2 D2.sign (φ (fl1 d))
      dsimp only [fl1, fl2] at h2' h3' ⊢
      simp only [flipDart_div] at h2'
      rcases Bool.eq_false_or_eq_true (d / 4 != v && (f (d / 4) ^^ p)) with hc | hc <;>
        simp only [hc, Bool.false_eq_true, ↓reduceIte] at h2' ⊢ <;> omega
    · intro d hd
      show isInBool D1.sign d = isInBool D2.sign (fl2 (φ (fl1 d)))
      rw [flipDart_isIn, ← hin (fl1 d) (hfl1_lt d hd)]
      exact (flipDart_isIn D1.sign d).symm

/-! ### Part 2: Constructing `Diagram`s from 4-strand alternating braid words -/

/-- The 34 undirected dart pairs of a 4-strand alternating closed braid word `w`. -/
def braidArcs (w : Word) : List (Nat × Nat) :=
  let overOf (v : Nat) : Nat := if (w[v]?.getD 0) > 0 then 3 else 1
  (List.range 4).flatMap fun p =>
    let ps := (List.range w.length).filter fun j =>
      let x := (w[j]?.getD 0).natAbs
      x == p || x == p + 1
    (circuit ps).map fun (v, u) =>
      if p % 2 == 0 then (4 * v + 2, 4 * u + overOf u)
      else (4 * v + (overOf v + 2) % 4, 4 * u)

def findArcMate (arcs : List (Nat × Nat)) (d : Nat) : Nat :=
  match arcs.find? (fun e => e.1 == d || e.2 == d) with
  | some (a, b) => if a == d then b else a
  | none => 0

def braidPairs (w : Word) : List Nat :=
  let arcs := braidArcs w
  (List.range (4 * w.length)).map (findArcMate arcs)

/-- Walk `k` steps of `f` starting from `d`. -/
def orbitWalk (f : Nat → Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, d => d :: orbitWalk f k (f d)

theorem mem_orbitWalk_sameOrbit {f : Nat → Nat} {k d x : Nat}
    (hx : x ∈ orbitWalk f k d) : SameOrbit f d x := by
  induction k generalizing d with
  | zero => cases hx
  | succ k ih =>
    simp only [orbitWalk, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨0, rfl⟩
    · obtain ⟨m, hm⟩ := ih hx
      exact ⟨m + 1, by
        have hrep : ∀ n u, Nat.repeat f (n + 1) u = Nat.repeat f n (f u) := by
          intro n; induction n with
          | zero => intro _; rfl
          | succ n ihn => intro u; show f (Nat.repeat f (n + 1) u) = f (Nat.repeat f n (f u)); rw [ihn]
        rw [hrep m d]; exact hm⟩

/-- Iterated vertex reachability in a 4-regular matching `m` on `n` vertices. -/
def reachStep (n : Nat) (m : Nat → Nat) (seen : List Nat) : List Nat :=
  (List.range n).filter fun v =>
    seen.contains v || (List.range 4).any fun r => seen.contains (m (4 * v + r) / 4)

def reachIter (n : Nat) (m : Nat → Nat) : Nat → List Nat → List Nat
  | 0, seen => seen
  | k + 1, seen => reachIter n m k (reachStep n m seen)

theorem mem_reachIter_reachable {n : Nat} {m : Nat → Nat}
    (hm_lt : ∀ d < 4 * n, m d < 4 * n) (hm_inv : ∀ d < 4 * n, m (m d) = d)
    {k : Nat} {seen : List Nat}
    (hinit : ∀ u ∈ seen, Reachable n m 0 u) :
    ∀ u ∈ reachIter n m k seen, Reachable n m 0 u := by
  induction k generalizing seen with
  | zero => exact hinit
  | succ k ih =>
    apply ih
    intro u hu
    simp only [reachStep, List.mem_filter, List.mem_range, Bool.or_eq_true,
      List.contains_iff_mem, List.any_eq_true] at hu
    rcases hu.2 with hs | ⟨r, hr4, hrm⟩
    · exact hinit u hs
    · have hd : 4 * u + r < 4 * n := by omega
      have hmd : m (4 * u + r) < 4 * n := hm_lt _ hd
      have hrc := hinit _ hrm
      exact rtc_trans hrc (RTC.step ⟨m (4 * u + r), hmd, rfl, by rw [hm_inv _ hd]; omega⟩ (RTC.refl u))

theorem reachable_symm {n : Nat} {m : Nat → Nat}
    (hm_lt : ∀ d < 4 * n, m d < 4 * n) (hm_inv : ∀ d < 4 * n, m (m d) = d)
    {a b : Nat} (h : Reachable n m a b) : Reachable n m b a := by
  induction h with
  | refl _ => exact RTC.refl _
  | @step x y _ hst _ ih =>
    obtain ⟨d, hd, hdx, hmy⟩ := hst
    exact rtc_trans ih (RTC.step ⟨m d, hm_lt d hd, hmy, by rw [hm_inv d hd]; exact hdx⟩ (RTC.refl x))

/-- Greedily compute face color table (length 68) and representatives (length 19) for `faceNext`. -/
def computeFaceTableGo (f : Nat → Nat) : Nat → Nat → List Nat → List Nat → List Nat × List Nat
  | 0, _, cols, reps => (cols, reps)
  | fuel + 1, d, cols, reps =>
    if cols[d]?.getD 99 < 99 then computeFaceTableGo f fuel (d + 1) cols reps
    else
      let c := reps.length
      let orb := orbitWalk f 10 d
      let cols' := (List.range 68).map fun x => if orb.contains x then c else cols[x]?.getD 99
      computeFaceTableGo f fuel (d + 1) cols' (reps ++ [d])

def computeFaceTable (pairs : List Nat) : List Nat × List Nat :=
  computeFaceTableGo (faceNext (fun (d : Nat) => pairs[d]?.getD 0)) 68 0 (List.replicate 68 99) []

/-- Complete kernel-decidable validity check for a 17-crossing 4-strand alternating braid diagram. -/
def checkBraidDiagramPairs (w : Word) (pairs : List Nat) : Bool :=
  let m := fun (d : Nat) => pairs[d]?.getD 0
  let sgn := fun (v : Nat) => decide ((w[v]?.getD 0) > 0)
  let f := faceNext m
  let (cols, reps) := computeFaceTable pairs
  let col := fun (d : Nat) => cols[d]?.getD 99
  let rep := fun (j : Nat) => reps[j]?.getD 68
  w.length == 17 &&
  pairs.length == 68 &&
  cols.length == 68 &&
  reps.length == 19 &&
  (List.range 68).all (fun d =>
    m d < 68 && m (m d) == d && m d != d &&
    (isOutBool sgn d == isInBool sgn (m d)) && (d % 2 != m d % 2)) &&
  (List.range 17).all (fun u => (reachIter 17 m 5 [0]).contains u) &&
  (List.range 68).all (fun d => col d < 19 && col d == col (f d)) &&
  (List.range 19).all (fun j => rep j < 68 && col (rep j) == j) &&
  (List.range 68).all (fun d => (orbitWalk f 10 (rep (col d))).contains d)

def checkBraidDiagram (w : Word) : Bool :=
  checkBraidDiagramPairs w (braidPairs w)

/-- Extract all diagram invariants from `checkBraidDiagramPairs`. -/
private theorem braidDiagram_props {w : Word} {pairs : List Nat}
    (hcert : checkBraidDiagramPairs w pairs = true) :
    let m := fun (d : Nat) => pairs[d]?.getD 0
    let sgn := fun (v : Nat) => decide ((w[v]?.getD 0) > 0)
    (∀ d < 4 * 17, m d < 4 * 17) ∧
    (∀ d < 4 * 17, m (m d) = d) ∧
    (∀ d < 4 * 17, m d ≠ d) ∧
    (∀ d < 4 * 17, (isOutBool sgn d = true ↔ isInBool sgn (m d) = true) ∧ d % 2 ≠ m d % 2) ∧
    (∀ a < 17, ∀ b < 17, Reachable 17 m a b) ∧
    Spherical 17 m := by
  let m := fun (d : Nat) => pairs[d]?.getD 0
  let sgn := fun (v : Nat) => decide ((w[v]?.getD 0) > 0)
  let f := faceNext m
  let tbl := computeFaceTable pairs
  let cols := tbl.1
  let reps := tbl.2
  let col := fun (d : Nat) => cols[d]?.getD 99
  let rep := fun (j : Nat) => reps[j]?.getD 68
  have hc := hcert
  simp only [checkBraidDiagramPairs, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range, decide_eq_true_eq, bne_iff_ne, List.contains_iff_mem] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hwlen, hplen⟩, hclen⟩, hrlen⟩, hmate⟩, hconn⟩, hcol⟩, hrep⟩, horb⟩ := hc
  have hm_lt : ∀ d < 4 * 17, m d < 4 * 17 := fun d hd => (hmate d hd).1.1.1.1
  have hm_inv : ∀ d < 4 * 17, m (m d) = d := fun d hd => (hmate d hd).1.1.1.2
  have hm_ne : ∀ d < 4 * 17, m d ≠ d := fun d hd => (hmate d hd).1.1.2
  have hm_alt : ∀ d < 4 * 17, (isOutBool sgn d = true ↔ isInBool sgn (m d) = true) ∧ d % 2 ≠ m d % 2 :=
    fun d hd => ⟨by rw [(hmate d hd).1.2], (hmate d hd).2⟩
  have hreach : ∀ a < 17, ∀ b < 17, Reachable 17 m a b := by
    have h0 : ∀ u < 17, Reachable 17 m 0 u := fun u hu =>
      mem_reachIter_reachable hm_lt hm_inv (fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; exact RTC.refl 0) u (hconn u hu)
    intro a ha b hb
    exact rtc_trans (reachable_symm hm_lt hm_inv (h0 a ha)) (h0 b hb)
  have hsph : Spherical 17 m := by
    refine ⟨col, fun x hx => (hcol x (List.mem_range.mp hx)).1,
      fun j hj => ⟨rep j, List.mem_range.mpr (hrep j hj).1, (hrep j hj).2⟩, ?_⟩
    intro x hx y hy
    have hxlt := List.mem_range.mp hx
    have hylt := List.mem_range.mp hy
    have hsym : ∀ u < 68, ∀ z < 68, SameOrbit f u z → SameOrbit f z u :=
      fun u hu _ _ h => sameOrbit_symm (S := List.range 68) (g := facePrev m)
        (fun z hz => List.mem_range.mpr (turn_lt (hm_lt z (List.mem_range.mp hz))))
        (fun z hz => by simp only [facePrev]; rw [turn_3_1, hm_inv z (List.mem_range.mp hz)])
        (List.mem_range.mpr hu) h
    constructor
    · intro heq
      have hx_orb : SameOrbit f (rep (col x)) x := mem_orbitWalk_sameOrbit (horb x hxlt)
      have hy_orb : SameOrbit f (rep (col y)) y := mem_orbitWalk_sameOrbit (horb y hylt)
      rw [← heq] at hy_orb
      exact sameOrbit_trans (hsym _ (hrep _ (hcol x hxlt).1).1 _ hxlt hx_orb) hy_orb
    · rintro ⟨k, rfl⟩
      clear hy hylt
      induction k with
      | zero => rfl
      | succ k ih =>
        have hlt : Nat.repeat f k x < 68 :=
          List.mem_range.mp (repeat_mem (S := List.range 68) (f := f)
            (fun z hz => List.mem_range.mpr (turn_lt (hm_lt z (List.mem_range.mp hz)))) hx k)
        exact ih.trans (hcol _ hlt).2
  exact ⟨hm_lt, hm_inv, hm_ne, hm_alt, hreach, hsph⟩

/-- Construct a verified `Diagram` with definitional `n = 17`, `sign`, and `mate`. -/
def mkBraidDiagramPairs (w : Word) (pairs : List Nat) (hcert : checkBraidDiagramPairs w pairs = true) : Diagram where
  n := 17
  pos := by decide
  sign := fun (v : Nat) => decide ((w[v]?.getD 0) > 0)
  mate := fun (d : Nat) => pairs[d]?.getD 0
  mate_lt := (braidDiagram_props hcert).1
  mate_inv := (braidDiagram_props hcert).2.1
  mate_ne := (braidDiagram_props hcert).2.2.1
  mate_alt := (braidDiagram_props hcert).2.2.2.1
  connected := (braidDiagram_props hcert).2.2.2.2.1
  spherical := (braidDiagram_props hcert).2.2.2.2.2

def mkBraidDiagram (w : Word) (hcert : checkBraidDiagram w = true) : Diagram :=
  mkBraidDiagramPairs w (braidPairs w) hcert

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

theorem braidPairs_eq_collar : braidPairs braid = Collar.pairs := by decide +kernel

theorem std_cert_pairs : checkBraidDiagramPairs braid Collar.pairs = true := by decide +kernel

theorem std_cert : checkBraidDiagram braid = true := by
  unfold checkBraidDiagram; rw [braidPairs_eq_collar]; exact std_cert_pairs

theorem swap_cert : ∀ s : Choice, checkBraidDiagram (changed s) = true := by
  rintro ⟨a, b, c⟩; revert a b c; decide +kernel

/-- The standard 17-crossing alternating closed-braid diagram of `K`. -/
def stdDiagram : Diagram := mkBraidDiagramPairs braid Collar.pairs std_cert_pairs

theorem stdDiagram_eq_mkBraid : stdDiagram.IsIso (mkBraidDiagram braid std_cert) := by
  refine ⟨rfl, id, id, fun _ h => h, fun _ h => h, fun _ _ => rfl, fun _ _ => rfl,
    ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  intro d _
  show Collar.pairs[d]?.getD 0 = (braidPairs braid)[d]?.getD 0
  rw [braidPairs_eq_collar]

/-- The 12 17-crossing alternating closed-braid diagrams obtained by crossing swaps. -/
def swapDiagram (s : Choice) : Diagram := mkBraidDiagram (changed s) (swap_cert s)

theorem stdDiagram_n : stdDiagram.n = 17 := rfl

theorem stdDiagram_mate_eq : ∀ d < 68, stdDiagram.mate d = Collar.mate d := by
  intro d hd
  show Collar.pairs[d]?.getD 0 = Collar.pairs[d]?.getD 68
  have hlen : Collar.pairs.length = 68 := by decide
  rw [List.getElem?_eq_getElem (by omega), Option.getD_some, Option.getD_some]

theorem stdDiagram_cpx : stdDiagram.cpx = 4 := by decide +kernel

/-- Number of link components of a 4-strand closed braid word `w` equals 1. -/
def isOneComponent (w : Word) : Bool :=
  let perm := fun p => w.foldl Knot.changeStrand p
  let cyc := (List.range 4).map fun k => Nat.repeat perm k 0
  (List.range 4).all fun k => cyc.count k == 1

theorem stdDiagram_one_comp : isOneComponent braid = true := by decide +kernel

theorem swapDiagram_one_comp : ∀ s : Choice, isOneComponent (changed s) = true := by
  rintro ⟨a, b, c⟩; revert a b c; decide +kernel

/-- `stdDiagram` is reduced: at every crossing, the two opposite separating corners
lie in distinct faces. -/
theorem stdDiagram_reduced : stdDiagram.Reduced := by
  have hface_inv : ∀ d < 68, Collar.face d = Collar.face (faceNext stdDiagram.mate d) := by
    have h : (List.range 68).all (fun d =>
        Collar.face d == Collar.face (faceNext (fun (x : Nat) => Collar.pairs[x]?.getD 0) d)) = true := by
      decide +kernel
    intro d hd
    have := List.all_eq_true.mp h d (List.mem_range.mpr hd)
    simpa [stdDiagram, mkBraidDiagramPairs] using this
  have hsep_ne : ∀ v < 17,
      Collar.face (Diagram.sepCorner1 stdDiagram.sign v) ≠
      Collar.face (Diagram.sepCorner2 stdDiagram.sign v) := by
    have h : (List.range 17).all (fun v =>
        Collar.face (Diagram.sepCorner1 (fun (u : Nat) => decide ((braid[u]?.getD 0) > 0)) v) !=
        Collar.face (Diagram.sepCorner2 (fun (u : Nat) => decide ((braid[u]?.getD 0) > 0)) v)) = true := by
      decide +kernel
    intro v hv
    have := List.all_eq_true.mp h v (List.mem_range.mpr hv)
    simpa [stdDiagram, mkBraidDiagramPairs] using this
  intro v hv hnug
  have hv17 : v < 17 := hv
  obtain ⟨_, _, _, _, _, _, _, k, hk⟩ := hnug
  have hsc1_lt : Diagram.sepCorner1 stdDiagram.sign v < 68 := by
    unfold Diagram.sepCorner1; split <;> omega
  have hconst : ∀ m, Collar.face (Diagram.sepCorner1 stdDiagram.sign v) =
      Collar.face (Nat.repeat (faceNext stdDiagram.mate) m (Diagram.sepCorner1 stdDiagram.sign v)) := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      have hlt : Nat.repeat (faceNext stdDiagram.mate) m (Diagram.sepCorner1 stdDiagram.sign v) < 68 :=
        List.mem_range.mp (repeat_mem (S := List.range 68)
          (fun z hz => List.mem_range.mpr (turn_lt (stdDiagram.mate_lt z (List.mem_range.mp hz))))
          (List.mem_range.mpr hsc1_lt) m)
      exact ih.trans (hface_inv _ hlt)
  exact hsep_ne v hv ((hconst k).trans (congrArg Collar.face hk))

/-- Every edge of `Knot.edges` corresponds to an unordered pair `{a, b}` of matched darts
in `stdDiagram`, so dart cuts equal twice `Maps.cut`. -/
theorem stdDiagram_cut_eq (p : Nat → Nat → Bool) (hsym : ∀ u v, p u v = p v u) :
    (stdDiagram.darts.filter fun d => p (d / 4) (stdDiagram.mate d / 4)).length =
    2 * (Knot.edges.filter fun e => p e.1 e.2).length := by
  -- Use Collar.arcs (length 34) which maps 1-to-1 to Knot.edges and 2-to-1 to List.range 68!
  have harcs_len : Collar.arcs.length = Knot.edges.length := by decide +kernel
  have harcs_vert : (List.range Collar.arcs.length).all (fun i =>
      let a := Collar.arcs[i]?.getD (0, 0)
      let e := Knot.edges[i]?.getD (0, 0)
      a.1 / 4 == e.1 && a.2 / 4 == e.2 &&
      stdDiagram.mate a.1 == a.2 && stdDiagram.mate a.2 == a.1) = true := by
    decide +kernel
  have hdart_split :
      (Collar.arcs.flatMap fun e => [e.1, e.2]).Nodup ∧
      (∀ d, d ∈ (Collar.arcs.flatMap fun e => [e.1, e.2]) ↔ d ∈ List.range 68) := by
    have hnd : (Collar.arcs.flatMap fun e => [e.1, e.2]).Nodup := by decide +kernel
    have h2 : (List.range 68).all (fun d => (Collar.arcs.flatMap fun e => [e.1, e.2]).contains d) = true := by
      decide +kernel
    have h3 : (Collar.arcs.flatMap fun e => [e.1, e.2]).all (· < 68) = true := by decide +kernel
    refine ⟨hnd, fun d => ⟨fun hm => List.mem_range.mpr (by simpa using List.all_eq_true.mp h3 d hm),
      fun hm => List.contains_iff_mem.mp (List.all_eq_true.mp h2 d hm)⟩⟩
  -- Filter length on `List.range 68` equals filter length on `Collar.arcs.flatMap [e.1, e.2]`
  have hfl_eq : (stdDiagram.darts.filter fun d => p (d / 4) (stdDiagram.mate d / 4)).length =
      ((Collar.arcs.flatMap fun e => [e.1, e.2]).filter fun d => p (d / 4) (stdDiagram.mate d / 4)).length := by
    let pf : Nat → Bool := fun d => p (d / 4) (stdDiagram.mate d / 4)
    have hnd1 : (stdDiagram.darts.filter pf).Nodup := List.nodup_range.filter pf
    have hnd2 : ((Collar.arcs.flatMap fun e => [e.1, e.2]).filter pf).Nodup := hdart_split.1.filter pf
    have hsum := Diagram.sum_bijection_eq
      hnd1 hnd2
      id id (fun _ => 1) (fun _ => 1)
      (fun d hd => by
        simp only [Diagram.darts, List.mem_filter] at hd ⊢
        exact ⟨(hdart_split.2 d).mpr hd.1, hd.2⟩)
      (fun d hd => by
        simp only [Diagram.darts, List.mem_filter] at hd ⊢
        exact ⟨(hdart_split.2 d).mp hd.1, hd.2⟩)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    have sum_ones : ∀ L : List Nat, (L.map (fun _ => 1)).sum = L.length := by
      intro L; induction L with | nil => rfl | cons _ t iht => simp [iht]; omega
    simpa [pf, Diagram.darts, sum_ones] using hsum
  rw [hfl_eq]
  -- Now compare index-by-index over `i < 34`!
  have hsum_idx : ∀ (L1 L2 : List (Nat × Nat)),
      L1.length = L2.length →
      (∀ i < L1.length,
        let a := L1[i]?.getD (0, 0)
        let e := L2[i]?.getD (0, 0)
        a.1 / 4 = e.1 ∧ a.2 / 4 = e.2 ∧ stdDiagram.mate a.1 = a.2 ∧ stdDiagram.mate a.2 = a.1) →
      ((L1.flatMap fun a => [a.1, a.2]).filter fun d => p (d / 4) (stdDiagram.mate d / 4)).length =
      2 * (L2.filter fun e => p e.1 e.2).length := by
    intro L1
    induction L1 with
    | nil =>
      intro L2 hlen _; cases L2 with | nil => rfl | cons _ _ => simp at hlen
    | cons a t1 ih =>
      intro L2 hlen hall
      cases L2 with
      | nil => simp at hlen
      | cons e t2 =>
        have h0 := hall 0 (by simp)
        simp only [List.getElem?_cons_zero, Option.getD_some] at h0
        have htail := ih t2 (by simpa using hlen) (fun i hi => by
          have := hall (i + 1) (by simp; omega)
          simpa using this)
        simp only [List.flatMap_cons, List.filter_append, List.length_append, List.filter_cons,
          List.filter_nil, htail, h0.2.2.1, h0.2.2.2, h0.1, h0.2.1]
        rw [hsym e.2 e.1]
        cases p e.1 e.2 <;> simp <;> omega
  exact hsum_idx Collar.arcs Knot.edges harcs_len (fun i hi => by
    have := List.all_eq_true.mp harcs_vert i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩)

theorem stdDiagram_edgeCut_eq (f : Nat → Bool) :
    stdDiagram.edgeCut f = Maps.cut f Knot.edges := by
  unfold Diagram.edgeCut Maps.cut Maps.cross
  have h := stdDiagram_cut_eq (fun u v => f u != f v) (fun u v => by cases f u <;> cases f v <;> rfl)
  have hb : (fun e : Nat × Nat => f e.1 != f e.2) = (fun e : Nat × Nat => f e.1 ^^ f e.2) := by
    funext e; cases f e.1 <;> cases f e.2 <;> rfl
  rw [h, hb]; omega

theorem stdDiagram_resCut_eq (v : Nat) (f : Nat → Bool) :
    ((stdDiagram.darts.filter fun d =>
      d / 4 ≠ v && stdDiagram.mate d / 4 ≠ v && (f (d / 4) != f (stdDiagram.mate d / 4))).length) / 2 =
    Maps.cut f (Knot.residual v) := by
  have h := stdDiagram_cut_eq
    (fun u w => u != v && w != v && (f u != f w))
    (fun u w => by
      by_cases hu : u = v <;> by_cases hw : w = v <;> cases f u <;> cases f w <;> simp [hu, hw, Bool.and_comm])
  have hlhs : (stdDiagram.darts.filter fun d =>
      d / 4 ≠ v && stdDiagram.mate d / 4 ≠ v && (f (d / 4) != f (stdDiagram.mate d / 4))) =
      (stdDiagram.darts.filter fun d =>
      (d / 4 != v) && (stdDiagram.mate d / 4 != v) && (f (d / 4) != f (stdDiagram.mate d / 4))) := by
    congr 1; funext d
    by_cases h1 : d / 4 = v <;> by_cases h2 : stdDiagram.mate d / 4 = v <;> simp [h1, h2, bne]
  rw [hlhs, h]
  have hfilt : (Knot.edges.filter fun e => e.1 != v && e.2 != v && (f e.1 != f e.2)) =
      ((Knot.residual v).filter (Maps.cross f)) := by
    unfold Knot.residual Maps.cross
    rw [List.filter_filter]
    congr 1; funext e
    by_cases h1 : e.1 = v <;> by_cases h2 : e.2 = v <;> cases f e.1 <;> cases f e.2 <;> simp [h1, h2]
  rw [hfilt]; unfold Maps.cut; omega

/-- `stdDiagram` is a prime alternating diagram. -/
theorem stdDiagram_prime : stdDiagram.IsPrimeDiagram := by
  refine ⟨stdDiagram_reduced, fun f hf => ?_⟩
  rw [stdDiagram_edgeCut_eq] at hf
  obtain ⟨b, hb⟩ := Knot.primeCut f hf
  exact ⟨b, fun u hu => hb u (List.mem_range.mpr hu)⟩

/-! ### Part 3: Flype rigidity on `stdDiagram` (small and complementary big sides) -/

def bigSide (v : Nat) (xs : List Nat) : List Nat :=
  (Knot.vertices v).filter fun u => !xs.contains u

def bigProposal (v : Nat) (s : Collar.Side) (back : Bool) (x : Nat) : Nat :=
  let sgn := fun (u : Nat) => decide ((braid[u]?.getD 0) > 0)
  if back then
    let z := Collar.proposal v s false (flipDart sgn x)
    if z / 4 == v then flipDart sgn z else z
  else
    let y := if x / 4 == v then flipDart sgn x else x
    flipDart sgn (Collar.proposal v s true y)

/-- Kernel check certifying both small-side (`IsIso stdDiagram`) and complementary big-side
(`IsIso stdDiagram.turnover`) flypes for every `(v, xs)` in `Knot.little v`, including `isInBool`. -/
def checkFlypeBoth (v : Nat) (xs : List Nat) : Bool :=
  let sgn := fun (u : Nat) => decide ((braid[u]?.getD 0) > 0)
  let mt := Collar.mate
  let mtT := fun d => flipDart sgn (mt (flipDart sgn d))
  let sSmall := Collar.chosen v xs
  let sBig := bigSide v xs
  let frS := Collar.frames v sSmall
  let frB := Collar.frames v sBig
  let φS := Collar.proposal v sSmall true
  let ψS := Collar.proposal v sSmall false
  let φB := bigProposal v sSmall false
  let ψB := bigProposal v sSmall true
  frS.length == 1 && frB.length == 1 &&
  frS.all (fun c =>
    (List.range 68).all fun d =>
      let inS := sSmall.contains (d / 4)
      φS d < 68 && ψS d < 68 && ψS (φS d) == d && φS (ψS d) == d &&
      flypeMate mt c.d c.a c.b d < 68 &&
      φS (flypeMate mt c.d c.a c.b d) == mt (φS d) &&
      φS (turn d (if inS then 3 else 1)) == turn (φS d) 1 &&
      (if inS then 1 - d % 2 else d % 2) == φS d % 2 &&
      isInBool sgn d == isInBool sgn (φS d)) &&
  frB.all (fun c =>
    (List.range 68).all fun d =>
      let inB := sBig.contains (d / 4)
      φB d < 68 && ψB d < 68 && ψB (φB d) == d && φB (ψB d) == d &&
      flypeMate mt c.d c.a c.b d < 68 &&
      φB (flypeMate mt c.d c.a c.b d) == mtT (φB d) &&
      φB (turn d (if inB then 3 else 1)) == turn (φB d) 1 &&
      (if inB then 1 - d % 2 else d % 2) == φB d % 2 &&
      isInBool sgn d == isInBool sgn (φB d))

theorem flype_both_checked : ∀ v : Fin 17,
    (Knot.little v.val).all (checkFlypeBoth v.val) = true := by decide +kernel

/-- Every combinatorial flype on `stdDiagram` produces a view of `stdDiagram`. -/
theorem stdDiagram_flype_view {E : Diagram} (hfl : stdDiagram.IsFlype E) :
    stdDiagram.IsView E := by
  rcases hfl with hview | ⟨v, f, p, ur, a, b, hv, ⟨u1, hu1, hu1v, hfu1⟩, ⟨u2, hu2, hu2v, hfu2⟩,
      hcut, hur_v, hur_in, hlr_in, hul_out, hll_out, ha_lt, hb_lt, hab, ha_in, hma_nv, hma_out,
      hb_in, hmb_nv, hmb_out, hfa, hfb, hnE, φ, ψ, hφ, hψ, hφψ, hψφ, hfm, hrot, hpar, hin⟩
  · exact hview
  · have hv17 : v < 17 := hv
    have hu1' : u1 < 17 := hu1
    have hu2' : u2 < 17 := hu2
    have hEn : E.n = 17 := hnE.symm
    have ha_lt68 : a < 68 := ha_lt
    have hb_lt68 : b < 68 := hb_lt
    rw [stdDiagram_resCut_eq] at hcut
    obtain ⟨xs, hxs, q, hq⟩ := Knot.cuts ⟨v, by omega⟩ f hcut
    change xs ∈ [] :: Knot.little v at hxs
    rcases List.mem_cons.mp hxs with rfl | hxs_lit
    · -- Contradiction: f would be constant on V \ {v}
      have h1 := hq u1 (by simp [Knot.vertices, List.mem_erase_of_ne hu1v, List.mem_range.mpr hu1'])
      have h2 := hq u2 (by simp [Knot.vertices, List.mem_erase_of_ne hu2v, List.mem_range.mpr hu2'])
      simp [hfu1] at h1; simp [hfu2] at h2; cases q <;> simp at h1 h2
    · -- Nonempty xs ∈ Knot.little v!
      have hcheck := List.all_eq_true.mp (flype_both_checked ⟨v, hv17⟩) xs hxs_lit
      simp only [checkFlypeBoth, Bool.and_eq_true, beq_iff_eq] at hcheck
      obtain ⟨⟨⟨_, _⟩, hsmall_ok⟩, hbig_ok⟩ := hcheck
      -- Face constancy of Collar.face under faceNext stdDiagram.mate
      have hface_eq : ∀ x y, x < 68 → SameOrbit (faceNext stdDiagram.mate) x y → Collar.face x = Collar.face y := by
        have hstep : ∀ d < 68, Collar.face d = Collar.face (faceNext stdDiagram.mate d) := by
          have h : (List.range 68).all (fun d =>
              Collar.face d == Collar.face (faceNext (fun (x : Nat) => Collar.pairs[x]?.getD 0) d)) = true := by
            decide +kernel
          intro d hd; simpa [stdDiagram, mkBraidDiagramPairs] using List.all_eq_true.mp h d (List.mem_range.mpr hd)
        rintro x _ hx ⟨k, rfl⟩
        induction k with
        | zero => rfl
        | succ k ih =>
          have hlt : Nat.repeat (faceNext stdDiagram.mate) k x < 68 :=
            List.mem_range.mp (repeat_mem (S := List.range 68) (f := faceNext stdDiagram.mate)
              (fun z hz => List.mem_range.mpr (turn_lt (n := 17) (stdDiagram.mate_lt z (List.mem_range.mp hz))))
              (List.mem_range.mpr hx) k)
          exact ih.trans (hstep _ hlt)
      -- Helper to prove ⟨ur, a, b⟩ ∈ Collar.frames v S whenever inS matches S.contains (·/4)
      have hmem_frames : ∀ (S : Collar.Side),
          (∀ d < 68, (d / 4 != v && (f (d / 4) ^^ p)) = S.contains (d / 4)) →
          (∀ u ∈ S, u < 17) →
          (⟨ur, a, b⟩ : Collar.Frame) ∈ Collar.frames v S := by
        intro S hS hSlt
        have hmt : ∀ d < 68, stdDiagram.mate d = Collar.mate d := stdDiagram_mate_eq
        have hur_lt : ur < 68 := by omega
        have hur_ar : ur ∈ Collar.around v := by
          unfold Collar.around; rw [List.mem_map]; exact ⟨ur % 4, List.mem_range.mpr (by omega), by omega⟩
        have hmem_ex : ∀ x, x < 68 → S.contains (x / 4) = true →
            stdDiagram.mate x / 4 ≠ v → S.contains (stdDiagram.mate x / 4) = false →
            x ∈ Collar.exits v S := by
          intro x hx hxin hmnv hmout
          unfold Collar.exits; rw [List.mem_filter]; refine ⟨?_, ?_⟩
          · rw [List.mem_flatMap]
            refine ⟨x / 4, List.contains_iff_mem.mp hxin, ?_⟩
            unfold Collar.around; rw [List.mem_map]; exact ⟨x % 4, List.mem_range.mpr (by omega), by omega⟩
          · rw [← hmt x hx]
            simp only [Collar.inside, bne_iff_ne, Bool.and_eq_true, Bool.not_eq_true']
            exact ⟨hmnv, hmout⟩
        have ha_ex : a ∈ Collar.exits v S :=
          hmem_ex a ha_lt68 (by rw [← hS a ha_lt68]; exact ha_in) hma_nv
            (by rw [← hS _ (stdDiagram.mate_lt a ha_lt68)]; exact hma_out)
        have hb_ex : b ∈ Collar.exits v S :=
          hmem_ex b hb_lt68 (by rw [← hS b hb_lt68]; exact hb_in) hmb_nv
            (by rw [← hS _ (stdDiagram.mate_lt b hb_lt68)]; exact hmb_out)
        unfold Collar.frames
        rw [List.mem_flatMap]; refine ⟨ur, hur_ar, ?_⟩
        have hc1 : Collar.inside S (Collar.mate ur) = true := by
          unfold Collar.inside; rw [← hmt ur hur_lt, ← hS _ (stdDiagram.mate_lt ur hur_lt)]; exact hur_in
        have hc2 : Collar.inside S (Collar.mate (Collar.turn ur 3)) = true := by
          unfold Collar.inside
          have ht : Collar.turn ur 3 = turn ur 3 := rfl
          have hlt3 : turn ur 3 < 68 := turn_lt (n := 17) hur_lt
          rw [ht, ← hmt _ hlt3, ← hS _ (stdDiagram.mate_lt _ hlt3)]; exact hlr_in
        have hc3 : Collar.inside S (Collar.mate (Collar.turn ur 1)) = false := by
          unfold Collar.inside
          have ht : Collar.turn ur 1 = turn ur 1 := rfl
          have hlt1 : turn ur 1 < 68 := turn_lt (n := 17) hur_lt
          rw [ht, ← hmt _ hlt1, ← hS _ (stdDiagram.mate_lt _ hlt1)]; exact hul_out
        have hc4 : Collar.inside S (Collar.mate (Collar.turn ur 2)) = false := by
          unfold Collar.inside
          have ht : Collar.turn ur 2 = turn ur 2 := rfl
          have hlt2 : turn ur 2 < 68 := turn_lt (n := 17) hur_lt
          rw [ht, ← hmt _ hlt2, ← hS _ (stdDiagram.mate_lt _ hlt2)]; exact hll_out
        simp only [hc1, hc2, hc3, hc4, Bool.not_false, Bool.and_self, ↓reduceIte]
        rw [List.mem_flatMap]; refine ⟨a, ha_ex, ?_⟩
        rw [List.mem_filterMap]; refine ⟨b, hb_ex, ?_⟩
        have hf1 : Collar.face ur = Collar.face a := hface_eq ur a hur_lt hfa
        have hf2 : Collar.face (Collar.turn ur 2) = Collar.face (Collar.mate b) := by
          rw [← hmt b hb_lt68]; exact hface_eq (turn ur 2) (stdDiagram.mate b) (turn_lt (n := 17) hur_lt) hfb
        simp [hab, hf1, hf2]
      -- Helper to compose two bijections (φ0 : post -> target) and (φ : post -> E) into (target.IsIso E)
      have hcompose : ∀ (target : Diagram) (S : Collar.Side) (φ0 ψ0 : Nat → Nat),
          target.n = 17 →
          (∀ d < 68, (d / 4 != v && (f (d / 4) ^^ p)) = S.contains (d / 4)) →
          (∀ d < 68,
            φ0 d < 68 ∧ ψ0 d < 68 ∧ ψ0 (φ0 d) = d ∧ φ0 (ψ0 d) = d ∧
            flypeMate Collar.mate ur a b d < 68 ∧
            φ0 (flypeMate Collar.mate ur a b d) = target.mate (φ0 d) ∧
            φ0 (turn d (if S.contains (d / 4) then 3 else 1)) = turn (φ0 d) 1 ∧
            (if S.contains (d / 4) then 1 - d % 2 else d % 2) = φ0 d % 2 ∧
            isInBool stdDiagram.sign d = isInBool target.sign (φ0 d)) →
          target.IsIso E := by
        intro target S φ0 ψ0 htn hS hcert0
        have hfm_eq : ∀ d < 68, flypeMate stdDiagram.mate ur a b d = flypeMate Collar.mate ur a b d := by
          intro d hd
          have hur_lt : ur < 68 := by omega
          unfold flypeMate
          rw [stdDiagram_mate_eq (turn ur 1) (turn_lt (n := 17) hur_lt),
              stdDiagram_mate_eq (turn ur 3) (turn_lt (n := 17) hur_lt),
              stdDiagram_mate_eq (turn ur 2) (turn_lt (n := 17) hur_lt),
              stdDiagram_mate_eq ur hur_lt,
              stdDiagram_mate_eq a ha_lt68,
              stdDiagram_mate_eq b hb_lt68]
          have hjp : ∀ (x y : Nat) (f g : Nat → Nat), f d = g d → joinPair x y f d = joinPair x y g d := by
            intro x y f g h; unfold joinPair
            split; · rfl
            · split; · rfl
              · exact h
          apply hjp; apply hjp; apply hjp; apply hjp; apply hjp; apply hjp
          exact stdDiagram_mate_eq d hd
        refine ⟨htn.trans hnE, fun x => φ (ψ0 x), fun y => φ0 (ψ y),
          fun x hx => hφ _ (hcert0 x (by omega)).2.1,
          fun y hy => by have h1 : φ0 (ψ y) < 68 := (hcert0 _ (hψ y hy)).1; rw [htn]; exact h1,
          fun x hx => by dsimp only; rw [hφψ _ (hcert0 x (by omega)).2.1, (hcert0 x (by omega)).2.2.2.1],
          fun y hy => by dsimp only; rw [(hcert0 _ (hψ y hy)).2.2.1, hψφ y hy],
          ?_, ?_, ?_, ?_⟩
        · intro x hx
          dsimp only
          have hx68 : x < 68 := by omega
          have hψx := (hcert0 x hx68).2.1
          have h1' := (hcert0 (ψ0 x) hψx).2.2.2.2.2.1
          rw [(hcert0 x hx68).2.2.2.1] at h1'
          have h2' := congrArg ψ0 h1'
          rw [(hcert0 _ (hcert0 (ψ0 x) hψx).2.2.2.2.1).2.2.1] at h2'
          rw [← h2', ← hfm_eq _ hψx, hfm _ hψx]
        · intro x hx
          dsimp only
          have hx68 : x < 68 := by omega
          have hψx := (hcert0 x hx68).2.1
          have h1' := (hcert0 (ψ0 x) hψx).2.2.2.2.2.2.1
          rw [(hcert0 x hx68).2.2.2.1] at h1'
          have h2' := congrArg ψ0 h1'
          rw [(hcert0 _ (turn_lt (n := 17) hψx)).2.2.1] at h2'
          rw [← h2']
          have hrot' := hrot (ψ0 x) hψx
          dsimp only at hrot'
          simp only [hS _ hψx] at hrot'
          exact hrot'
        · intro x hx
          dsimp only
          have hx68 : x < 68 := by omega
          have hψx := (hcert0 x hx68).2.1
          have h1' := (hcert0 (ψ0 x) hψx).2.2.2.2.2.2.2.1
          rw [(hcert0 x hx68).2.2.2.1] at h1'
          have h2' := hpar (ψ0 x) hψx
          dsimp only at h2'
          simp only [hS _ hψx] at h2'
          exact h1'.symm.trans h2'
        · intro x hx
          dsimp only
          have hx68 : x < 68 := by omega
          have hψx := (hcert0 x hx68).2.1
          have h1' := (hcert0 (ψ0 x) hψx).2.2.2.2.2.2.2.2
          rw [(hcert0 x hx68).2.2.2.1] at h1'
          exact h1'.symm.trans (hin (ψ0 x) hψx)
      -- Split on whether `p == q` (small side) or `p != q` (complementary big side)!
      by_cases hpq : p = q
      · subst hpq
        left
        let S := Collar.chosen v xs
        have hS_eq : ∀ d < 68, (d / 4 != v && (f (d / 4) ^^ p)) = S.contains (d / 4) := by
          intro d hd
          by_cases hdv : d / 4 = v
          · have hnm : d / 4 ∉ S := by
              intro hm; simp only [S, Collar.chosen, List.mem_filter, Knot.vertices] at hm
              exact (List.nodup_range.not_mem_erase) (hdv ▸ hm.1)
            simp [hdv]; exact hdv ▸ hnm
          · have hmemV : d / 4 ∈ Knot.vertices v := by
              unfold Knot.vertices; rw [List.mem_erase_of_ne hdv]; exact List.mem_range.mpr (by omega)
            have hfd := hq (d / 4) hmemV
            have hSmem : S.contains (d / 4) = xs.contains (d / 4) := by
              simp only [S, Collar.chosen]
              cases hxsc : xs.contains (d / 4)
              · rw [Bool.eq_false_iff]; intro hc
                have hm := List.mem_filter.mp (List.contains_iff_mem.mp hc)
                rw [hxsc] at hm; exact Bool.false_ne_true hm.2
              · exact List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨hmemV, hxsc⟩)
            have hne_b : (d / 4 != v) = true := bne_iff_ne.mpr hdv
            rw [hfd, hSmem, hne_b]; simp only [Bool.true_and]
            cases xs.contains (d / 4) <;> cases p <;> rfl
        have hS_lt : ∀ u ∈ S, u < 17 := fun u hu =>
          List.mem_range.mp (List.mem_of_mem_erase (List.mem_filter.mp hu).1)
        have hfr := hmem_frames S hS_eq hS_lt
        have hpass := List.all_eq_true.mp hsmall_ok ⟨ur, a, b⟩ hfr
        apply hcompose stdDiagram S (Collar.proposal v S true) (Collar.proposal v S false) rfl hS_eq
        intro d hd
        have hd_ok := List.all_eq_true.mp hpass d (List.mem_range.mpr hd)
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd_ok
        refine ⟨hd_ok.1.1.1.1.1.1.1.1, hd_ok.1.1.1.1.1.1.1.2, hd_ok.1.1.1.1.1.1.2,
          hd_ok.1.1.1.1.1.2, hd_ok.1.1.1.1.2, ?_, hd_ok.1.1.2, hd_ok.1.2, hd_ok.2⟩
        rw [hd_ok.1.1.1.2, stdDiagram_mate_eq _ hd_ok.1.1.1.1.1.1.1.1]
      · right
        let S := Collar.chosen v xs
        let SB := bigSide v xs
        have hS_eq : ∀ d < 68, (d / 4 != v && (f (d / 4) ^^ p)) = SB.contains (d / 4) := by
          intro d hd
          by_cases hdv : d / 4 = v
          · have hnm : d / 4 ∉ SB := by
              intro hm; simp only [SB, bigSide, List.mem_filter, Knot.vertices] at hm
              exact (List.nodup_range.not_mem_erase) (hdv ▸ hm.1)
            simp [hdv]; exact hdv ▸ hnm
          · have hmemV : d / 4 ∈ Knot.vertices v := by
              unfold Knot.vertices; rw [List.mem_erase_of_ne hdv]; exact List.mem_range.mpr (by omega)
            have hfd := hq (d / 4) hmemV
            have hSmem : SB.contains (d / 4) = !xs.contains (d / 4) := by
              simp only [SB, bigSide]
              cases hxsc : xs.contains (d / 4)
              · exact List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨hmemV, by rw [hxsc]; rfl⟩)
              · show (List.filter (fun u => !xs.contains u) (vertices v)).contains (d / 4) = false
                rw [Bool.eq_false_iff]; intro hc
                have hm := List.mem_filter.mp (List.contains_iff_mem.mp hc)
                have h2 := hm.2
                rw [hxsc] at h2
                exact Bool.false_ne_true h2
            have hne_b : (d / 4 != v) = true := bne_iff_ne.mpr hdv
            rw [hfd, hSmem, hne_b]; simp only [Bool.true_and]
            cases xs.contains (d / 4) <;> cases p <;> cases q <;> simp_all
        have hS_lt : ∀ u ∈ SB, u < 17 := fun u hu =>
          List.mem_range.mp (List.mem_of_mem_erase (List.mem_filter.mp hu).1)
        have hfr := hmem_frames SB hS_eq hS_lt
        have hpass := List.all_eq_true.mp hbig_ok ⟨ur, a, b⟩ hfr
        apply hcompose stdDiagram.turnover SB (bigProposal v S false) (bigProposal v S true) rfl hS_eq
        intro d hd
        have hd_ok := List.all_eq_true.mp hpass d (List.mem_range.mpr hd)
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd_ok
        refine ⟨hd_ok.1.1.1.1.1.1.1.1, hd_ok.1.1.1.1.1.1.1.2, hd_ok.1.1.1.1.1.1.2,
          hd_ok.1.1.1.1.1.2, hd_ok.1.1.1.1.2, ?_, hd_ok.1.1.2, hd_ok.1.2, hd_ok.2⟩
        rw [hd_ok.1.1.1.2]
        show flipDart stdDiagram.sign (Collar.mate (flipDart stdDiagram.sign (bigProposal v S false d))) =
             flipDart stdDiagram.sign (stdDiagram.mate (flipDart stdDiagram.sign (bigProposal v S false d)))
        rw [stdDiagram_mate_eq _ (flipDart_lt stdDiagram.sign (n := 17) hd_ok.1.1.1.1.1.1.1.1)]

/-- **Flype rigidity on `stdDiagram`**: any combinatorial flype from any view of
`stdDiagram` yields another view of `stdDiagram`. -/
theorem stdDiagram_flype_rigid {D E : Diagram}
    (hv : stdDiagram.IsView D) (hfl : D.IsFlype E) : stdDiagram.IsView E := by
  rcases hv with hiso | hturn
  · exact stdDiagram_flype_view (hiso.flype_left hfl)
  · exact Diagram.IsView.turnover_iff.mp (stdDiagram_flype_view (Diagram.turnover_flype_rev (hturn.flype_left hfl)))

/-! ### Part 4: Exact classification of Figure 11 crossing swaps on `stdDiagram` -/

/-- Pull back a `Diagram` structure along an explicit dart bijection `(φ, ψ)` preserving
matching, rotation, parity, and incoming darts. -/
def Diagram.pullback (T : Diagram) (sign' : Nat → Bool) (m' : Nat → Nat) (φ ψ : Nat → Nat)
    (hφ : ∀ d < 4 * T.n, φ d < 4 * T.n)
    (hψ : ∀ d < 4 * T.n, ψ d < 4 * T.n)
    (hφψ : ∀ d < 4 * T.n, ψ (φ d) = d)
    (hψφ : ∀ d < 4 * T.n, φ (ψ d) = d)
    (hm : ∀ d < 4 * T.n, φ (m' d) = T.mate (φ d))
    (hm_lt : ∀ d < 4 * T.n, m' d < 4 * T.n)
    (hrot : ∀ d < 4 * T.n, φ (turn d 1) = turn (φ d) 1)
    (hpar : ∀ d < 4 * T.n, d % 2 = φ d % 2)
    (hin : ∀ d < 4 * T.n, isInBool sign' d = isInBool T.sign (φ d)) :
    { D : Diagram // D.n = T.n ∧ D.sign = sign' ∧ D.mate = m' ∧ D.IsIso T } := by
  have hm_inv : ∀ d < 4 * T.n, m' (m' d) = d := fun d hd => by
    have h1 := hm (m' d) (hm_lt d hd)
    rw [hm d hd, T.mate_inv _ (hφ d hd)] at h1
    have := congrArg ψ h1
    rwa [hφψ _ (hm_lt _ (hm_lt d hd)), hφψ d hd] at this
  have hm_ne : ∀ d < 4 * T.n, m' d ≠ d := fun d hd heq => by
    have h1 := hm d hd; rw [heq] at h1
    exact T.mate_ne _ (hφ d hd) h1.symm
  have hm_alt : ∀ d < 4 * T.n, (isOutBool sign' d = true ↔ isInBool sign' (m' d) = true) ∧ d % 2 ≠ m' d % 2 := by
    intro d hd
    have halt := T.mate_alt (φ d) (hφ d hd)
    have hout : isOutBool sign' d = isOutBool T.sign (φ d) := by
      have h1 := isIn_iff_not_isOut sign' d
      have h2 := isIn_iff_not_isOut T.sign (φ d)
      rw [hin d hd] at h1
      cases ho1 : isOutBool sign' d <;> cases ho2 : isOutBool T.sign (φ d) <;> simp_all
    refine ⟨?_, ?_⟩
    · rw [hout, hin _ (hm_lt d hd), hm d hd]; exact halt.1
    · rw [hpar d hd, hpar _ (hm_lt d hd), hm d hd]; exact halt.2
  have hrot_inv : ∀ d < 4 * T.n, ψ (turn d 1) = turn (ψ d) 1 := fun d hd => by
    have h1 := congrArg ψ (hrot (ψ d) (hψ d hd))
    rw [hφψ _ (turn_lt (hψ d hd)), hψφ d hd] at h1; exact h1.symm
  have hm_inv_conj : ∀ d < 4 * T.n, ψ (T.mate d) = m' (ψ d) := fun d hd => by
    have h1 := congrArg ψ (hm (ψ d) (hψ d hd))
    rw [hφψ _ (hm_lt _ (hψ d hd)), hψφ d hd] at h1; exact h1.symm
  have hconn : ∀ a < T.n, ∀ b < T.n, Reachable T.n m' a b := by
    have hmap : ∀ x y, Reachable T.n T.mate x y → Reachable T.n m' (ψ (4 * x) / 4) (ψ (4 * y) / 4) := by
      intro x y hrc; induction hrc with
      | refl _ => exact RTC.refl _
      | @step x y _ hst _ ih =>
        obtain ⟨d, hd, hdx, hmy⟩ := hst
        refine RTC.step ⟨ψ d, hψ d hd, ?_, ?_⟩ ih
        · exact Diagram.IsIso.div_eq hrot_inv hd (d2 := 4 * x) (by omega)
        · rw [← hm_inv_conj d hd]
          exact Diagram.IsIso.div_eq hrot_inv (T.mate_lt d hd) (d2 := 4 * y) (by omega)
    intro a ha b hb
    have h1 := hmap (φ (4 * a) / 4) (φ (4 * b) / 4)
      (T.connected _ (by have := hφ (4 * a) (by omega); omega) _ (by have := hφ (4 * b) (by omega); omega))
    have hpa : ψ (4 * (φ (4 * a) / 4)) / 4 = a := by
      have hdiv := Diagram.IsIso.div_eq hrot_inv (hφ (4 * a) (by omega)) (d2 := 4 * (φ (4 * a) / 4)) (by omega)
      rw [hφψ _ (by omega)] at hdiv; omega
    have hpb : ψ (4 * (φ (4 * b) / 4)) / 4 = b := by
      have hdiv := Diagram.IsIso.div_eq hrot_inv (hφ (4 * b) (by omega)) (d2 := 4 * (φ (4 * b) / 4)) (by omega)
      rw [hφψ _ (by omega)] at hdiv; omega
    rwa [hpa, hpb] at h1
  have hsph : Spherical T.n m' := by
    obtain ⟨c, hcb, hcs, hce⟩ := T.spherical
    have hfn_φ : ∀ d < 4 * T.n, φ (faceNext m' d) = faceNext T.mate (φ d) := fun d hd => by
      unfold faceNext; rw [Diagram.IsIso.turn3 hφ hrot (hm_lt d hd), hm d hd]
    have hfn_ψ : ∀ d < 4 * T.n, ψ (faceNext T.mate d) = faceNext m' (ψ d) := fun d hd => by
      unfold faceNext; rw [Diagram.IsIso.turn3 hψ hrot_inv (T.mate_lt d hd), hm_inv_conj d hd]
    refine ⟨fun d => c (φ d),
      fun d hd => hcb _ (List.mem_range.mpr (hφ d (List.mem_range.mp hd))),
      fun j hj => by
        obtain ⟨y, hy, hcy⟩ := hcs j hj
        exact ⟨ψ y, List.mem_range.mpr (hψ y (List.mem_range.mp hy)), by dsimp only; rw [hψφ y (List.mem_range.mp hy), hcy]⟩,
      ?_⟩
    intro x hx y hy
    have hxlt := List.mem_range.mp hx
    have hylt := List.mem_range.mp hy
    rw [hce _ (List.mem_range.mpr (hφ x hxlt)) _ (List.mem_range.mpr (hφ y hylt))]
    constructor
    · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩
      have hrep : ∀ k z, z < 4 * T.n → ψ (Nat.repeat (faceNext T.mate) k z) = Nat.repeat (faceNext m') k (ψ z) := by
        intro k; induction k with
        | zero => intro _ _; rfl
        | succ k ih =>
          intro z hz
          have hlt := List.mem_range.mp (repeat_mem (S := List.range (4 * T.n)) (f := faceNext T.mate)
            (fun u hu => List.mem_range.mpr (turn_lt (T.mate_lt u (List.mem_range.mp hu))))
            (List.mem_range.mpr hz) k)
          show ψ (faceNext T.mate (Nat.repeat (faceNext T.mate) k z)) = faceNext m' (Nat.repeat (faceNext m') k (ψ z))
          rw [hfn_ψ _ hlt, ih z hz]
      have := congrArg ψ hk
      rw [hrep k (φ x) (hφ x hxlt), hφψ x hxlt, hφψ y hylt] at this
      exact this
    · rintro ⟨k, rfl⟩; refine ⟨k, ?_⟩
      clear hy hylt
      induction k with
      | zero => rfl
      | succ k ih =>
        have hlt := List.mem_range.mp (repeat_mem (S := List.range (4 * T.n)) (f := faceNext m')
          (fun u hu => List.mem_range.mpr (turn_lt (hm_lt u (List.mem_range.mp hu)))) hx k)
        show Nat.repeat (faceNext T.mate) (k + 1) (φ x) = φ (faceNext m' (Nat.repeat (faceNext m') k x))
        rw [show Nat.repeat (faceNext T.mate) (k + 1) (φ x) =
            faceNext T.mate (Nat.repeat (faceNext T.mate) k (φ x)) from rfl, ih, hfn_φ _ hlt]
  let D : Diagram := {
    n := T.n, pos := T.pos, sign := sign', mate := m',
    mate_lt := hm_lt, mate_inv := hm_inv, mate_ne := hm_ne, mate_alt := hm_alt,
    connected := hconn, spherical := hsph }
  exact ⟨D, rfl, rfl, rfl, ⟨rfl, φ, ψ, hφ, hψ, hφψ, hψφ, hm, hrot, hpar, hin⟩⟩

/-- Run length (number of steps before `side` flips) from incoming dart `d` in `stdDiagram`. -/
def stdRunLen (d : Nat) (s : Bool) : Nat → Nat
  | 0 => 0
  | fuel + 1 =>
    if side stdDiagram.sign (stdDiagram.seifertNext d) == s then
      1 + stdRunLen (stdDiagram.seifertNext d) s fuel
    else 0

/-- All 12 valid `Choice` values. -/
def allChoices : List Choice :=
  gaps.flatMap fun i => [false, true].flatMap fun side =>
    [false, true].map fun dir => (i, side, dir)

/-- Vertex relabeling isomorphism from `stdDiagram` to `swapDiagram s` induced by `Knot.labels s`. -/
def swapMapFwd (s : Choice) (d : Nat) : Nat :=
  4 * (Knot.labels s).idxOf (d / 4) + d % 4

def swapMapBwd (s : Choice) (d : Nat) : Nat :=
  4 * (Knot.labels s)[d / 4]?.getD 0 + d % 4

/-- Exact 1-to-1 bijection between the 12 swap starting darts on `stdDiagram` and `Choice`. -/
def choiceOfStart : Nat → Choice
  | 0  => (0, false, true)
  | 11 => (0, true, true)
  | 16 => (1, false, false)
  | 17 => (1, true, false)
  | 20 => (1, false, true)
  | 31 => (1, true, true)
  | 36 => (2, false, false)
  | 37 => (2, true, false)
  | 40 => (2, false, true)
  | 55 => (2, true, true)
  | 64 => (0, false, false)
  | _  => (0, true, false)

def startOfChoice : Choice → Nat
  | (⟨0, _⟩, false, true)  => 0
  | (⟨0, _⟩, true,  true)  => 11
  | (⟨1, _⟩, false, false) => 16
  | (⟨1, _⟩, true,  false) => 17
  | (⟨1, _⟩, false, true)  => 20
  | (⟨1, _⟩, true,  true)  => 31
  | (⟨2, _⟩, false, false) => 36
  | (⟨2, _⟩, true,  false) => 37
  | (⟨2, _⟩, false, true)  => 40
  | (⟨2, _⟩, true,  true)  => 55
  | (⟨0, _⟩, false, false) => 64
  | _                      => 65

/-- Test whether `d1` is a valid Figure 11 run-pair start on `stdDiagram`, and check that
its swap matches `swapDiagram s` via `swapMapFwd s / swapMapBwd s`. -/
def checkSwapStartMatch (d1 : Nat) (s : Choice) : Bool :=
  let sgn := stdDiagram.sign
  let s0 := side sgn d1
  let k1 := stdRunLen d1 s0 5
  let d_a := Nat.repeat stdDiagram.seifertNext k1 d1
  let e1 := stdDiagram.seifertNext d_a
  let k2 := stdRunLen e1 (!s0) 5
  let e_b := Nat.repeat stdDiagram.seifertNext k2 e1
  let p_out := smoothOut sgn (stdDiagram.seifertPrev d1)
  let a_out := smoothOut sgn d_a
  let b_out := smoothOut sgn e_b
  let q := stdDiagram.seifertNext e_b
  let m' := swapMate stdDiagram.mate p_out d1 a_out e1 b_out q
  let wT := changed s
  let pairsT := braidPairs wT
  let mT := fun (d : Nat) => pairsT[d]?.getD 0
  let sgnT := fun (v : Nat) => decide ((wT[v]?.getD 0) > 0)
  let φ := swapMapFwd s
  let ψ := swapMapBwd s
  isInBool sgn d1 &&
  decide (4 ≤ stdDiagram.circleTrans d1) &&
  (side sgn (stdDiagram.seifertPrev d1) == !s0) &&
  ((List.range (k1 + 1)).all fun i => side sgn (Nat.repeat stdDiagram.seifertNext i d1) == s0) &&
  (side sgn e1 == !s0) &&
  ((List.range (k2 + 1)).all fun j => side sgn (Nat.repeat stdDiagram.seifertNext j e1) == !s0) &&
  (side sgn q == s0) &&
  (List.range 68).all fun d =>
    φ d < 68 && ψ d < 68 && ψ (φ d) == d && φ (ψ d) == d &&
    m' d < 68 &&
    φ (m' d) == mT (φ d) &&
    φ (turn d 1) == turn (φ d) 1 &&
    (d % 2 == φ d % 2) &&
    (isInBool sgn d == isInBool sgnT (φ d))

def isSwapStart (d1 : Nat) : Bool :=
  isInBool stdDiagram.sign d1 &&
  decide (4 ≤ stdDiagram.circleTrans d1) &&
  (side stdDiagram.sign (stdDiagram.seifertPrev d1) != side stdDiagram.sign d1)

theorem swap_starts_classified :
    (List.range 68).all (fun d1 =>
      !isSwapStart d1 || checkSwapStartMatch d1 (choiceOfStart d1)) = true := by
  decide +kernel

theorem choices_realized_by_swaps :
    allChoices.all (fun s => startOfChoice s < 68 && checkSwapStartMatch (startOfChoice s) s) = true := by
  decide +kernel

/-- Uniqueness of maximal constant-side run length along a Seifert circle. -/
theorem run_len_unique {f : Nat → Nat} {g : Nat → Bool} {d : Nat} {s : Bool} {k k0 : Nat}
    (hk : ∀ i ≤ k, g (Nat.repeat f i d) = s)
    (hk_end : g (Nat.repeat f (k + 1) d) = !s)
    (hk0 : ∀ i ≤ k0, g (Nat.repeat f i d) = s)
    (hk0_end : g (Nat.repeat f (k0 + 1) d) = !s) : k = k0 := by
  by_cases hlt : k < k0
  · have := hk0 (k + 1) (by omega); rw [hk_end] at this; cases s <;> simp at this
  · by_cases hgt : k0 < k
    · have := hk (k0 + 1) (by omega); rw [hk0_end] at this; cases s <;> simp at this
    · omega

/-- Every Figure 11 crossing swap on `stdDiagram` is isomorphic to `swapDiagram s`
for one of the 12 `Choice` values `s`. -/
theorem stdDiagram_swap_imp {D' : Diagram} (hsw : stdDiagram.Fig11Swap D') :
    ∃ s : Choice, D'.IsIso (swapDiagram s) := by
  obtain ⟨hn', hsign', d1, d_a, e1, e_b, s0, k1, k2, hd1, htr, hprev, hk1, hall1, he1,
    hk2, hall2, hq, hmate'⟩ := hsw
  have hd1_mem := (Diagram.mem_inDarts_iff stdDiagram).mp hd1
  have hd1_lt : d1 < 68 := hd1_mem.1
  have hdn : D'.n = 17 := hn'
  have hs0_eq : side stdDiagram.sign d1 = s0 := hall1 0 (Nat.zero_le k1)
  have his : isSwapStart d1 = true := by
    unfold isSwapStart
    simp only [Bool.and_eq_true, hd1_mem.2, decide_eq_true_eq, bne_iff_ne]
    refine ⟨⟨trivial, htr⟩, ?_⟩
    rw [hprev, hs0_eq]; cases s0 <;> decide
  have hall := List.all_eq_true.mp swap_starts_classified d1 (List.mem_range.mpr hd1_mem.1)
  simp only [his, Bool.not_true, Bool.false_or] at hall
  let s := choiceOfStart d1
  refine ⟨s, ?_⟩
  simp only [checkSwapStartMatch, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, List.mem_range] at hall
  obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hall1_0⟩, he1_0⟩, hall2_0⟩, hq_0⟩, hiso_chk⟩ := hall
  have hk1_eq : k1 = stdRunLen d1 (side stdDiagram.sign d1) 5 := by
    apply run_len_unique (f := stdDiagram.seifertNext) (g := side stdDiagram.sign) (d := d1) (s := s0)
    · exact hall1
    · show side stdDiagram.sign (stdDiagram.seifertNext (Nat.repeat stdDiagram.seifertNext k1 d1)) = !s0
      rw [hk1, he1]; exact hall2 0 (Nat.zero_le k2)
    · intro i hi; rw [← hs0_eq]; exact hall1_0 i (by omega)
    · show side stdDiagram.sign (stdDiagram.seifertNext (Nat.repeat stdDiagram.seifertNext (stdRunLen d1 (side stdDiagram.sign d1) 5) d1)) = !s0
      rw [← hs0_eq]; exact he1_0
  have hda_eq : d_a = Nat.repeat stdDiagram.seifertNext (stdRunLen d1 (side stdDiagram.sign d1) 5) d1 := by
    rw [← hk1, hk1_eq]
  have he1_eq : e1 = stdDiagram.seifertNext (Nat.repeat stdDiagram.seifertNext (stdRunLen d1 (side stdDiagram.sign d1) 5) d1) := by
    rw [← he1, hda_eq]
  have hk2_eq : k2 = stdRunLen e1 (!side stdDiagram.sign d1) 5 := by
    apply run_len_unique (f := stdDiagram.seifertNext) (g := side stdDiagram.sign) (d := e1) (s := !s0)
    · exact hall2
    · show side stdDiagram.sign (stdDiagram.seifertNext (Nat.repeat stdDiagram.seifertNext k2 e1)) = !(!s0)
      rw [hk2, Bool.not_not]; exact hq
    · intro j hj; rw [← hs0_eq, he1_eq]; rw [he1_eq] at hj; exact hall2_0 j (by omega)
    · show side stdDiagram.sign (stdDiagram.seifertNext (Nat.repeat stdDiagram.seifertNext (stdRunLen e1 (!side stdDiagram.sign d1) 5) e1)) = !(!s0)
      rw [Bool.not_not, ← hs0_eq, he1_eq]; exact hq_0
  have heb_eq : e_b = Nat.repeat stdDiagram.seifertNext (stdRunLen e1 (!side stdDiagram.sign d1) 5) e1 := by
    rw [← hk2, hk2_eq]
  refine ⟨hn', swapMapFwd s, swapMapBwd s,
    fun d hd => (hiso_chk d (by omega)).1.1.1.1.1.1.1.1,
    fun d hd => by have hlt : swapMapBwd s d < 68 := (hiso_chk d hd).1.1.1.1.1.1.1.2; rw [hdn]; exact hlt,
    fun d hd => (hiso_chk d (by omega)).1.1.1.1.1.1.2,
    fun d hd => (hiso_chk d hd).1.1.1.1.1.2,
    ?_,
    fun d hd => (hiso_chk d (by omega)).1.1.2,
    fun d hd => (hiso_chk d (by omega)).1.2,
    ?_⟩
  · intro d hd
    have hd68 : d < 68 := by omega
    rw [hmate' d hd68, hda_eq, heb_eq, he1_eq]
    exact (hiso_chk d hd68).1.1.1.2
  · intro d hd
    have hd68 : d < 68 := by omega
    have hsg : isInBool D'.sign d = isInBool stdDiagram.sign d := by
      unfold isInBool overIn; rw [hsign' (d / 4) (by omega)]
    rw [hsg]; exact (hiso_chk d hd68).2

/-- Conversely, every `s : Choice` is realized by an actual Figure 11 crossing swap
on `stdDiagram`. -/
theorem stdDiagram_swap_of_choice (s : Choice) :
    ∃ D' : Diagram, stdDiagram.Fig11Swap D' ∧ D'.IsIso (swapDiagram s) := by
  have hs_mem : s ∈ allChoices := by
    rcases s with ⟨i, a, b⟩
    revert i a b; decide
  have hall := List.all_eq_true.mp choices_realized_by_swaps s hs_mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  let d1 := startOfChoice s
  have hd1_lt : d1 < 68 := hall.1
  have hmatch := hall.2
  simp only [checkSwapStartMatch, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, List.mem_range] at hmatch
  obtain ⟨⟨⟨⟨⟨⟨⟨hd1_in, htr⟩, hprev⟩, hall1⟩, he1⟩, hall2⟩, hq⟩, hiso_chk⟩ := hmatch
  let s0 := side stdDiagram.sign d1
  let k1 := stdRunLen d1 s0 5
  let d_a := Nat.repeat stdDiagram.seifertNext k1 d1
  let e1 := stdDiagram.seifertNext d_a
  let k2 := stdRunLen e1 (!s0) 5
  let e_b := Nat.repeat stdDiagram.seifertNext k2 e1
  let p_out := smoothOut stdDiagram.sign (stdDiagram.seifertPrev d1)
  let a_out := smoothOut stdDiagram.sign d_a
  let b_out := smoothOut stdDiagram.sign e_b
  let q := stdDiagram.seifertNext e_b
  let m' := swapMate stdDiagram.mate p_out d1 a_out e1 b_out q
  obtain ⟨D', hn', hsign', hmate', hiso'⟩ := Diagram.pullback (swapDiagram s) stdDiagram.sign m'
    (swapMapFwd s) (swapMapBwd s)
    (fun d hd => (hiso_chk d hd).1.1.1.1.1.1.1.1)
    (fun d hd => (hiso_chk d hd).1.1.1.1.1.1.1.2)
    (fun d hd => (hiso_chk d hd).1.1.1.1.1.1.2)
    (fun d hd => (hiso_chk d hd).1.1.1.1.1.2)
    (fun d hd => (hiso_chk d hd).1.1.1.2)
    (fun d hd => (hiso_chk d hd).1.1.1.1.2)
    (fun d hd => (hiso_chk d hd).1.1.2)
    (fun d hd => (hiso_chk d hd).1.2)
    (fun d hd => (hiso_chk d hd).2)
  refine ⟨D', ?_, hiso'⟩
  refine ⟨hn', fun v _ => by rw [hsign'], d1, d_a, e1, e_b, s0, k1, k2,
    (Diagram.mem_inDarts_iff stdDiagram).mpr ⟨hd1_lt, hd1_in⟩, htr, hprev, rfl,
    fun i hi => by dsimp only [k1, s0, d1] at hi; exact hall1 i (by omega), rfl, rfl,
    fun j hj => by dsimp only [k2, e1, d_a, k1, s0, d1] at hj; exact hall2 j (by omega), hq, fun d _ => by rw [hmate']⟩

end Diag

