import Griggs.Theorem1
import Griggs.Theorem2
import Griggs.Theorem3
import Griggs.N123
import Griggs.AppendixB
import Griggs.Unpadded
import Griggs.Sharpness

/-!
# Checked-Step Declarations for Griggs's Nesting Conjecture

This module exports Lean 4 formalizations of all eleven formal statements in
the accompanying paper (`lem:uniform`, `thm:Fq`, `cor:Fq`, `thm:N012`,
`cor:N012`, `thm:higher`, `prop:unpadded`, `lem:matroid`, `thm:N123`,
`thm:twoflow`, `thm:eulerian`), together with Remark 1 (`rem_sharpness`) and
the Section 1 prior-open and window bounds (`sec1_prior_bounds`,
`sec1_window_bounds`), built purely on Lean 4 core with zero external
packages, zero `sorry`, zero `native_decide`, and zero added
axioms beyond `propext`, `Classical.choice`, and `Quot.sound`.

Every cited external result (`AndersonGriggsHyp`, `WangRank2Hyp`, `HLS09Hyp`,
`ENSST11Hyp`, `EdmondsPartitionHyp`, `EdmondsPackingHyp`) is stated in the needed
case and direction — no stronger than the published theorem — for strictly graded
posets (`IsGraded`) or arbitrary finite matroids (`FinMatroid`) and passed
explicitly as a named hypothesis only to the declarations that rely on it (see
`lean/README.md` for per-input restrictions):
- `lem_uniform`, `thm_Fq`, `thm_N012`, `thm_higher`, `lem_matroid_a`, `lem_matroid_b`,
  `thm_N123`, `rem_sharpness`, `sec1_prior_bounds`, `sec1_window_bounds`: zero external hypotheses.
- `cor_Fq`: `AndersonGriggsHyp`, `HLS09Hyp`, `ENSST11Hyp`.
- `cor_N012_ab`: no external hypotheses.
- `cor_N012_finite`: the finite bound uses
  `AndersonGriggsHyp`, `WangRank2Hyp`, `HLS09Hyp`, `ENSST11Hyp`.
- `prop_unpadded`: `AndersonGriggsHyp`, `WangRank2Hyp` (finite Mendelsohn–Dulmage proved in Lean).
- `lem_matroid_c`, `thm_eulerian`: `EdmondsPartitionHyp`, `EdmondsPackingHyp`.
- `thm_twoflow`: `EdmondsPackingHyp`.
-/

namespace Challenge

open Griggs

/-- **Lemma 1 (`lem:uniform`):** A bipartite graph `E : BipGraph a b` (`0 < a`, `0 < b`)
    has NMP (`BipHasNMP E`) if and only if there exists a non-negative integer flow
    `w : Fin a → Fin b → Nat` supported on `E` with row sums `b` and column sums `a`. -/
theorem lem_uniform {a b : Nat} (ha : 0 < a) (hb : 0 < b) (E : BipGraph a b) :
    BipHasNMP E ↔
      ∃ w : Fin a → Fin b → Nat,
        (∀ u v, 0 < w u v → E u v) ∧
        (∀ u, sumFin (fun v => w u v) = b) ∧
        (∀ v, sumFin (fun u => w u v) = a) :=
  Griggs.uniform_nmp_flow_iff ha hb E

/-- **Theorem 1 (`thm:Fq`):** Let `P ∈ NM(r0, r1, r2, r0)` with `r0 < r1 < r2`.
    If there exists an integer `q` such that `r1 ≤ q * r0 ≤ r2`, then `P` is nested. -/
theorem thm_Fq {r0 r1 r2 : Nat} (P : GradedPoset 3 (rank3Vec r0 r1 r2 r0))
    (hNMP : HasNMP P) (hr01 : r0 < r1) (hr12 : r1 < r2)
    (q : Nat) (hq_lo : r1 ≤ q * r0) (hq_hi : q * r0 ≤ r2) :
    HasNesting P :=
  Griggs.thm_Fq P hNMP hr01 hr12 q hq_lo hq_hi

/-- **Corollary 1 (`cor:Fq`):** Let `P ∈ NM(r0, r1, r2, r3)` be a rank-unimodal
    rank-3 NMP poset with `max r0 r3 < min r1 r2`. Then `P` is nested whenever
    (a) `max r1 r2 - min r1 r2 ≥ max r0 r3 - 1`, or (b) `max r0 r3 ∣ max r1 r2`, or
    (c) `max r1 r2 ≤ 13` (together with Anderson–Griggs, `[HLS09]`, and `[ENSST11]`). -/
theorem cor_Fq {r0 r1 r2 r3 : Nat} (P : GradedPoset 3 (rank3Vec r0 r1 r2 r3))
    (hNMP : HasNMP P) (hU : IsRankUnimodal (rank3Vec r0 r1 r2 r3))
    (hmax : max r0 r3 < min r1 r2)
    (hcond : max r1 r2 - min r1 r2 ≥ max r0 r3 - 1 ∨ max r0 r3 ∣ max r1 r2 ∨ max r1 r2 ≤ 13)
    (hAG : AndersonGriggsHyp) (hHLS : HLS09Hyp) (hENSST : ENSST11Hyp) :
    HasNesting P :=
  Griggs.cor_Fq P hNMP hU hmax hcond hAG hHLS hENSST

/-- **Theorem 2 (`thm:N012`):** Balanced star-partition Menger criterion on
    `P ∈ NM(r0, r1, r2, r0)` (`r0 < r1 < r2`). -/
theorem thm_N012 {r0 r1 r2 : Nat} (P : GradedPoset 3 (rank3Vec r0 r1 r2 r0))
    (hNMP : HasNMP P) (hr01 : r0 < r1) (hr12 : r1 < r2)
    (hcond : ∀ a b : Nat, 1 ≤ a → a ≤ r0 → r0 + 1 ≤ a + b → b ≤ r0 - 1 →
      r2 + ((r2 / r1) * (a + b - r0 - 1) + min (a + b - r0 - 1) (r2 % r1)) <
      ((r2 / r0) * a + (a + r2 % r0 - r0)) + ((r2 * b + r0 - 1) / r0)) :
    HasNesting P :=
  Griggs.thm_N012 P hNMP hr01 hr12 hcond

/-- **Corollary 2, criteria (a)–(b) (`cor:N012(i)`):** Either criterion suffices on a reduced
    rank-3 NMP poset, without any external theorem. -/
theorem cor_N012_ab {r0 r1 r2 : Nat} (P : GradedPoset 3 (rank3Vec r0 r1 r2 r0))
    (hNMP : HasNMP P) (hr01 : r0 < r1) (hr12 : r1 < r2)
    (hcond : r2 ≥ (r1 / r0 + 1) * (r0 - 1) ∨
      (r2 ≥ (r2 / r1 + 1) * r0 ∧ (r2 % r0) * (r0 - r2 % r0) < r2)) :
    HasNesting P :=
  Griggs.cor_N012_ab P hNMP hr01 hr12 hcond

/-- **Corollary 2, finite bound (`cor:N012(ii)`):** Every rank-unimodal rank-3 NMP
    poset with `max r0 r3 ≤ 8` or `max r1 r2 ≤ 14` is nested using the four cited results. -/
theorem cor_N012_finite {r0 r1 r2 r3 : Nat} (P : GradedPoset 3 (rank3Vec r0 r1 r2 r3))
    (hNMP : HasNMP P) (hU : IsRankUnimodal (rank3Vec r0 r1 r2 r3))
    (hbound : max r0 r3 ≤ 8 ∨ max r1 r2 ≤ 14)
    (hAG : AndersonGriggsHyp) (hWang : WangRank2Hyp)
    (hHLS : HLS09Hyp) (hENSST : ENSST11Hyp) :
    HasNesting P :=
  Griggs.cor_N012_finite P hNMP hU hbound hAG hWang hHLS hENSST

/-- **Theorem 3 (`thm:higher`):** Higher-rank coupled-flow theorem on
    `P ∈ NM(r_0, r_1, ..., r_{h-1}, r_0)` (`h ≥ 3`, `r_0 < r_i` for `1 ≤ i ≤ h - 1`)
    covering cases (a), (b), (c) and their poset duals. -/
theorem thm_higher {h : Nat} {r : Fin (h + 1) → Nat} (P : GradedPoset h r)
    (hNMP : HasNMP P) (hU : IsRankUnimodal r) (hh : 3 ≤ h)
    (h0h : r 0 = r ⟨h, by omega⟩)
    (hstrict : ∀ i : Fin (h + 1), 1 ≤ i.val → i.val ≤ h - 1 → r 0 < r i)
    (hcond : HigherRankCond r ∨ HigherRankCond (revRanks r)) :
    HasNesting P :=
  Griggs.thm_higher P hNMP hU hh h0h hstrict hcond

/-- **Theorem 4 (`thm:N123`):** For `P ∈ NM(r0, r1, r2, r0)` (`r0 < r1 < r2`),
    writing `t = r1 % r0`, if `t * (r0 - t) < r1`, then `P` is nested. -/
theorem thm_N123 {r0 r1 r2 : Nat} (P : GradedPoset 3 (rank3Vec r0 r1 r2 r0))
    (hNMP : HasNMP P) (hr01 : r0 < r1) (hr12 : r1 < r2)
    (ht : (r1 % r0) * (r0 - r1 % r0) < r1) :
    HasNesting P :=
  Griggs.thm_N123 P hNMP hr01 hr12 ht

/-- **Theorem 5 (`thm:twoflow`):** For `P ∈ NM(r0, r1, r2, r0)` (`r0 < r1 < r2`)
    with `r1 = k * r0 + (k + 1)`, `k ≥ 1`, and `(k + 1)(k + 2) ≤ r0 < (k + 1)(k + 3)`,
    `P` is nested (assuming Edmonds's 1965 matroid packing theorem, `EdmondsPackingHyp`). -/
theorem thm_twoflow {r0 r1 r2 k : Nat} (P : GradedPoset 3 (rank3Vec r0 r1 r2 r0))
    (hNMP : HasNMP P) (hr01 : r0 < r1) (hr12 : r1 < r2)
    (hk : 1 ≤ k) (hr1 : r1 = k * r0 + (k + 1))
    (hlo : (k + 1) * (k + 2) ≤ r0) (hhi : r0 < (k + 1) * (k + 3))
    (hEdmPack : EdmondsPackingHyp) :
    HasNesting P :=
  Griggs.thm_twoflow P hNMP hr01 hr12 hk hr1 hlo hhi hEdmPack

/-- **Theorem 6 (`thm:eulerian`):** For `P ∈ NM(r0, r1, r2, r0)` (`r0 < r1 < r2`),
    writing `t = r1 % r0` and `t' = min t (r0 - t)`, if
    `2 * t' * (r0 - 2 * t') + r0 * (r2 - r1) < 2 * r1`, then `P` is nested
    (assuming Edmonds's 1965 matroid partitioning and packing theorems). -/
theorem thm_eulerian {r0 r1 r2 : Nat} (P : GradedPoset 3 (rank3Vec r0 r1 r2 r0))
    (hNMP : HasNMP P) (hr01 : r0 < r1) (hr12 : r1 < r2)
    (hbound : 2 * min (r1 % r0) (r0 - r1 % r0) * (r0 - 2 * min (r1 % r0) (r0 - r1 % r0)) +
      r0 * (r2 - r1) < 2 * r1)
    (hEdmPart : EdmondsPartitionHyp) (hEdmPack : EdmondsPackingHyp) :
    HasNesting P :=
  Griggs.thm_eulerian P hNMP hr01 hr12 hbound hEdmPart hEdmPack

/-- **Proposition 1 (`prop:unpadded`):** Every finite graded, rank-unimodal rank-3 NMP
    poset `P ∈ NM(r0, r1, r2, r3)` with `r0 ≠ r3` and `min r0 r3 ≤ 7` is nested
    (using Anderson–Griggs and Wang for degenerate/equal-middle profiles; finite bipartite
    Mendelsohn–Dulmage is proved from first principles in Lean). -/
theorem prop_unpadded {r0 r1 r2 r3 : Nat}
    (P : GradedPoset 3 (rank3Vec r0 r1 r2 r3))
    (hNMP : HasNMP P) (hU : IsRankUnimodal (rank3Vec r0 r1 r2 r3))
    (hne : r0 ≠ r3) (hmin7 : min r0 r3 ≤ 7)
    (hAG : AndersonGriggsHyp) (hWang : WangRank2Hyp) :
    HasNesting P :=
  Griggs.prop_unpadded P hNMP hU hne hmin7 hAG hWang

/-- **Lemma 2(a) (`lem:matroid`(a)):** For `P ∈ NM(r0, r1, r2, r3)` with `r3 < r1 < r2`,
    `ℱ(N_123)` is non-empty, and each integral circulation `ic ∈ ℱ(N_123)` defines an
    `N123Flow P` whose matching `F.M` and partition `F.pi` are the unit-flow edges of `ic`,
    with fiber sizes `ic.F (v3 y, t)` and `r1 % r3` big vertices. Zero external hypotheses. -/
theorem lem_matroid_a {r0 r1 r2 r3 : Nat}
    (P : GradedPoset 3 (rank3Vec r0 r1 r2 r3))
    (hNMP : HasNMP P) (hr31 : r3 < r1) (hr12 : r1 < r2) :
    Nonempty (IntCirc (n123Size r3 r1 r2) (n123Lo r3 r1 r2) (n123Hi P)) ∧
    (∀ ic : IntCirc (n123Size r3 r1 r2) (n123Lo r3 r1 r2) (n123Hi P),
      ∃ F : N123Flow P,
        (∀ u, ic.F (n123Enc (.v1 u)) (n123Enc (.v2i (F.M u))) = 1) ∧
        (∀ u, ic.F (n123Enc (.v2o (F.M u))) (n123Enc (.v3 (F.pi u))) = 1) ∧
        (∀ y, cardPred r1 (fun u => F.pi u = y) = ic.F (n123Enc (.v3 y)) (n123Enc .t)) ∧
        cardPred r3 F.bigSet = r1 % r3) := by
  refine ⟨N123_exists_circ P hNMP hr31 hr12, ?_⟩
  intro ic
  rcases N123Flow.ofCirc ic with ⟨F, hM, hpi, hF⟩
  exact ⟨F, hM, hpi, hF, F.card_bigSet (P.pos 3)⟩

/-- **Lemma 2(b) (`lem:matroid`(b)):** The family `{B(F) : F ∈ ℱ(N_123)}` is the set of bases
    of the matroid `𝒢 = n123_matroid P hNMP hr31 hr12` of rank `t = r1 % r3` on `L_3 = Fin r3`
    satisfying `t * |Y| ≤ r3 * rk_𝒢(Y)` for every `Y ⊆ L_3`. Zero external hypotheses. -/
theorem lem_matroid_b {r0 r1 r2 r3 : Nat}
    (P : GradedPoset 3 (rank3Vec r0 r1 r2 r3))
    (hNMP : HasNMP P) (hr31 : r3 < r1) (hr12 : r1 < r2) :
    let G := n123_matroid P hNMP hr31 hr12
    (∀ B, G.IsBasis B ↔
      ∃ ic : IntCirc (n123Size r3 r1 r2) (n123Lo r3 r1 r2) (n123Hi P),
        ∀ y, B y ↔ ic.F (n123Enc (.v3 y)) (n123Enc .t) = r1 / r3 + 1) ∧
    (∀ B, G.IsBasis B → cardPred r3 B = r1 % r3) ∧
    G.HasLinearRankLowerBound (r1 % r3) :=
  ⟨fun _ => Iff.rfl,
   n123_matroid_card P hNMP hr31 hr12,
   n123_matroid_rank_lb P hNMP hr31 hr12⟩

/-- **Lemma 2(c) (`lem:matroid`(c)):** For `t = r1 % r3 ≥ 1`, assuming Edmonds's 1965 matroid
    partitioning and packing theorems (`EdmondsPartitionHyp`, `EdmondsPackingHyp`), the matroid
    `𝒢 = n123_matroid P hNMP hr31 hr12` has `⌊r3 / t⌋` pairwise disjoint bases, two disjoint
    bases when `2 * t ≤ r3`, and two covering bases when `2 * t ≥ r3`. -/
theorem lem_matroid_c {r0 r1 r2 r3 : Nat}
    (P : GradedPoset 3 (rank3Vec r0 r1 r2 r3))
    (hNMP : HasNMP P) (hr31 : r3 < r1) (hr12 : r1 < r2)
    (ht : 1 ≤ r1 % r3)
    (hEdmPart : EdmondsPartitionHyp) (hEdmPack : EdmondsPackingHyp) :
    let G := n123_matroid P hNMP hr31 hr12
    (∃ Bs : Fin (r3 / (r1 % r3)) → (Fin r3 → Prop),
      (∀ j, G.IsBasis (Bs j)) ∧
      (∀ j₁ j₂ y, Bs j₁ y → Bs j₂ y → j₁ = j₂)) ∧
    (2 * (r1 % r3) ≤ r3 →
      ∃ B₀ B₁, G.IsBasis B₀ ∧ G.IsBasis B₁ ∧ ∀ y, ¬ (B₀ y ∧ B₁ y)) ∧
    (r3 ≤ 2 * (r1 % r3) →
      ∃ B₀ B₁, G.IsBasis B₀ ∧ G.IsBasis B₁ ∧ ∀ y, B₀ y ∨ B₁ y) :=
  let hpack := n123_edmonds_pack_bases P hNMP hr31 hr12 ht hEdmPack
  ⟨hpack.1, hpack.2, fun h2t => n123_edmonds_cover_bases P hNMP hr31 hr12 ht h2t hEdmPart⟩

/-- **Remark 1 (Sharpness among `G_01`-blind methods when `r_0 ∣ r_2`):**
    When `r_2 = d * r_0` and `t * (r_0 - t) ≥ r_1`, there is an NMP graph `G_23`
    such that for every `L_1`-saturating matching `M`, some NMP graph `G_01` admits
    no `r_0` vertex-disjoint 4-chains using `M`. Zero external hypotheses. -/
theorem rem_sharpness {r0 r1 r2 d : Nat} (hr0 : 0 < r0) (hr01 : r0 < r1) (hr12 : r1 < r2)
    (hr2 : r2 = d * r0) (ht : r1 ≤ (r1 % r0) * (r0 - r1 % r0)) :
    ∃ G23 : BipGraph r2 r0, BipHasNMP G23 ∧
      ∀ (M : Fin r1 → Fin r2), (∀ u₁ u₂, M u₁ = M u₂ → u₁ = u₂) →
        ∃ G01 : BipGraph r0 r1, BipHasNMP G01 ∧
          ¬ ∃ (uOf : Fin r0 → Fin r1) (yOf : Fin r0 → Fin r0),
              (∀ x₁ x₂, yOf x₁ = yOf x₂ → x₁ = x₂) ∧
              (∀ x, G01 x (uOf x) ∧ G23 (M (uOf x)) (yOf x)) :=
  Griggs.rem_sharpness hr0 hr01 hr12 hr2 ht

/-- **Section 1 Prior-Work Bounds:** Any reduced profile failing `[CL18, Thms. 2.3(b)–(c), 2.4(c), 2.6]`
    satisfies `4 ≤ r_0`, `r_1 < r_0^2 - r_0`, and `r_2 ≤ r_0 r_1`. Zero external hypotheses. -/
theorem sec1_prior_bounds {r0 r1 r2 : Nat} (hr0 : 0 < r0) (hr01 : r0 < r1) (hr12 : r1 < r2)
    (h_no_cl26 : ∀ k : Nat, 1 ≤ k → ¬ (k * r0 ≤ r1 ∧ r1 ≤ k * (r0 + 1)))
    (h_no_r1eq : r1 ≠ r0 + 1)
    (h_no_prod : ¬ (r2 > r0 * r1))
    (h_no_ensst14c : ∃ i : Nat, 1 ≤ i ∧ i ≤ r1 - r0 - 1 ∧
      (r0 * (1 + i) + (r2 - r0) - 1) / (r2 - r0) < (r0 * i) / (r1 - r0)) :
    4 ≤ r0 ∧ r1 < r0 * r0 - r0 ∧ r2 ≤ r0 * r1 :=
  Griggs.sec1_prior_bounds hr0 hr01 hr12 h_no_cl26 h_no_r1eq h_no_prod h_no_ensst14c

/-- **Section 1 Post-Theorem-1 Window Bounds:** Any reduced profile failing Theorem 1 and
    `[CL18, Thm. 2.3(a)]` lies in a narrow window `k r_0 < r_1 < r_2 < (k + 1) r_0` with
    `1 ≤ k ≤ r_0 - 3` and `k + 1 ≤ r_2 - r_1 ≤ r_0 - 2`. Zero external hypotheses. -/
theorem sec1_window_bounds {r0 r1 r2 : Nat} (hr0 : 0 < r0) (hr01 : r0 < r1) (hr12 : r1 < r2)
    (h_no_thm1 : ∀ q : Nat, ¬ (r1 ≤ q * r0 ∧ q * r0 ≤ r2))
    (h_no_hls23a : ¬ (r1 + (r2 + r0 - 1) / r0 ≥ r2 + 1)) :
    let k := r1 / r0
    1 ≤ k ∧ k + 3 ≤ r0 ∧
    k * r0 < r1 ∧ r1 + (k + 1) ≤ r2 ∧ r2 < (k + 1) * r0 ∧ r2 - r1 ≤ r0 - 2 :=
  Griggs.sec1_window_bounds hr0 hr01 hr12 h_no_thm1 h_no_hls23a

/-! ## Axiom Audit -/

/-- info: 'Challenge.lem_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.lem_uniform

/-- info: 'Challenge.thm_Fq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.thm_Fq

/-- info: 'Challenge.cor_Fq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.cor_Fq

/-- info: 'Challenge.thm_N012' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.thm_N012

/-- info: 'Challenge.cor_N012_ab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.cor_N012_ab

/-- info: 'Challenge.cor_N012_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.cor_N012_finite

/-- info: 'Challenge.thm_higher' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.thm_higher

/-- info: 'Challenge.prop_unpadded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.prop_unpadded

/-- info: 'Challenge.lem_matroid_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.lem_matroid_a

/-- info: 'Challenge.lem_matroid_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.lem_matroid_b

/-- info: 'Challenge.lem_matroid_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.lem_matroid_c

/-- info: 'Challenge.thm_N123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.thm_N123

/-- info: 'Challenge.thm_twoflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.thm_twoflow

/-- info: 'Challenge.thm_eulerian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.thm_eulerian

/-- info: 'Challenge.rem_sharpness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.rem_sharpness

/-- info: 'Challenge.sec1_prior_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.sec1_prior_bounds

/-- info: 'Challenge.sec1_window_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.sec1_window_bounds

end Challenge
