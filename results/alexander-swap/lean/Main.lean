import CurlSplit
import BraidBridge
import MortonBridge
import Bridge

/-!
Unconditional assembly of Theorem 1 from the combinatorial diagram theory
(`RibbonEuler`, `Diagram`, `CurlBridge`, `CurlSplit`, `BraidBridge`, `MortonBridge`)
and explicitly separated external topological hypotheses:
1. `IsotopyInvariance`: basic diagram-to-link semantics (ambient isotopy invariance
   under spherical isomorphism, global turnover, flypes, and Reidemeister I curl removal,
   together with `Δ_unknot = 1` and normalization of knot Alexander polynomials).
2. `MenascoPrime`: Menasco's prime alternating diagram theorem (Menasco 1984, Thm. 1(b);
   Kindred [K], footnote 25).
3. `FlypingTheorem`: the Menasco–Thistlethwaite flyping theorem (Menasco–Thistlethwaite 1993;
   Kindred [K], Thm. 5.5).
4. `BankwitzUnknot`: Bankwitz's alternating unknot theorem (Bankwitz 1930;
   Donald–McCoy–Vafaee [D], p. 15).
5. `MortonClosedBraid`: Morton's closed-braid Alexander formula (Morton [M], §1 & §2.1).

No `axiom` declarations are introduced; all external theorems are explicit `Prop` binders.
-/
namespace Knot.Main
open Ribbon Swaps Knot Maps Diag Diag.Diagram Knot.Morton

/-- Reflexive-transitive closure of combinatorial flypes on diagrams. -/
inductive FlypeChain : Diagram → Diagram → Prop
  | refl (D : Diagram) : FlypeChain D D
  | step {A B C : Diagram} : A.IsFlype B → FlypeChain B C → FlypeChain A C

/-- Global turnover (Kindred [K], Definition 2.11, "entire flype") is a single `FlypeChain`
step for every diagram `D`, so `FlypingTheorem` and `IsotopyInvariance` do not conflict
on chiral prime diagrams (such as the octahedral Borromean diagram). -/
theorem flypeChain_turnover (D : Diagram) : FlypeChain D D.turnover :=
  FlypeChain.step (.inl (.inr (Diagram.IsIso.refl D.turnover))) (FlypeChain.refl D.turnover)

/-- Pure data attaching an oriented link class `linkOf D : L`, the unknot `unknot : L`,
and a normalized Alexander polynomial `alexPoly : L → Poly` to combinatorial diagrams. -/
structure LinkSemantics (L : Type) where
  linkOf : Diagram → L
  unknot : L
  alexPoly : L → Poly

/-- Standard diagrammatic isotopy invariance and basic knot Alexander polynomial properties
(Reidemeister moves, spherical/turnover isotopy, `Δ_unknot = 1`, `Δ_K(1) = ±1 ≠ 0`). -/
def IsotopyInvariance {L : Type} (T : LinkSemantics L) : Prop :=
  T.alexPoly T.unknot = [1] ∧
  (∀ D : Diagram, D.n = 1 → T.linkOf D = T.unknot) ∧
  (∀ (w : Word) (hcert : checkBraidDiagram w = true),
    isOneComponent w = true → Normalized (T.alexPoly (T.linkOf (mkBraidDiagram w hcert)))) ∧
  (∀ {D1 D2 : Diagram}, D1.IsIso D2 → T.linkOf D1 = T.linkOf D2) ∧
  (∀ D : Diagram, T.linkOf D.turnover = T.linkOf D) ∧
  (∀ {D1 D2 : Diagram}, D1.IsFlype D2 → T.linkOf D1 = T.linkOf D2) ∧
  (∀ (D : Diagram) (v : Nat) (hn : 1 < D.n) (h : D.IsCurl v),
    T.linkOf (D.deleteCurl v hn h) = T.linkOf D)

/-- Menasco's prime alternating diagram theorem (Menasco 1984, Thm. 1(b); Kindred [K], footnote 25):
a prime alternating diagram represents a prime link, so in any connected sum decomposition
`D = D0 # D1` representing that link, one summand represents the unknot. -/
def MenascoPrime {L : Type} (T : LinkSemantics L) : Prop :=
  ∀ {P D D0 D1 : Diagram} {v : Nat},
    P.IsPrimeDiagram → T.linkOf D = T.linkOf P → IsConnectedSumAt D v D0 D1 →
    T.linkOf D0 = T.unknot ∨ T.linkOf D1 = T.unknot

/-- Menasco–Thistlethwaite flyping theorem (Menasco–Thistlethwaite 1993;
Kindred [K], Definitions 2.9, 2.11 and Theorem 5.5):
any two reduced alternating diagrams of the same prime link are related by a finite
sequence of combinatorial flypes (including planar isotopies and entire flypes / global turnovers). -/
def FlypingTheorem {L : Type} (T : LinkSemantics L) : Prop :=
  ∀ {P D : Diagram},
    P.IsPrimeDiagram → D.Reduced → T.linkOf D = T.linkOf P → FlypeChain P D

/-- Bankwitz's theorem on alternating unknot diagrams (Bankwitz 1930; Donald–McCoy–Vafaee [D], p. 15):
every crossing in a connected alternating diagram of the unknot is nugatory. -/
def BankwitzUnknot {L : Type} (T : LinkSemantics L) : Prop :=
  ∀ {U : Diagram}, T.linkOf U = T.unknot → ∀ v < U.n, U.IsNugatory v

/-- Morton's closed-braid Alexander formula (Morton [M], §1 & §2.1):
for a 1-component 4-strand alternating braid word `w` with three `σ₂⁻¹` crossings,
clearing denominators at `t = -x` gives
`(1 - x + x² - x³) · x^k · Δ_{ŵ}(-x) = ± det(x³ I₃ - x³ B_w(-x))`. -/
def MortonClosedBraid {L : Type} (T : LinkSemantics L) : Prop :=
  ∀ (w : Word) (hcert : checkBraidDiagram w = true),
    regular w = true → isOneComponent w = true →
    ∃ (k : Nat) (sgn : Bool),
      polyTrim (Knot.mul cycl4 (List.replicate k 0 ++ evalNegX (T.alexPoly (T.linkOf (mkBraidDiagram w hcert))))) =
      if sgn then mortonDet w else (mortonDet w).map Neg.neg

/-- The subtype of all connected alternating diagrams representing the knot `K`. -/
abbrev KnotDiagram {L : Type} (T : LinkSemantics L) :=
  { D : Diagram // T.linkOf D = T.linkOf stdDiagram }

/-- The `Swaps.Model` of all connected alternating diagrams of `K`. -/
def knotModel {L : Type} (T : LinkSemantics L) : Swaps.Model (KnotDiagram T) where
  std := ⟨stdDiagram, rfl⟩
  reduced d := d.val.Reduced
  view d1 d2 := d1.val.IsView d2.val
  flype d1 d2 := d1.val.IsFlype d2.val
  crossings d := d.val.n
  cpx d := d.val.cpx
  alex := absCoeffs (T.alexPoly (T.linkOf stdDiagram))
  move d b := ∃ D' : Diagram, d.val.Fig11Swap D' ∧ absCoeffs (T.alexPoly (T.linkOf D')) = b

theorem view_link {L : Type} {T : LinkSemantics L} (hInv : IsotopyInvariance T)
    {D1 D2 : Diagram} (hv : D1.IsView D2) :
    T.linkOf D1 = T.linkOf D2 := by
  rcases hv with h | h
  · exact hInv.2.2.2.1 h
  · exact (hInv.2.2.2.2.1 D1).symm.trans (hInv.2.2.2.1 h)

private theorem map_neg_neg (p : Poly) : (p.map Neg.neg).map Neg.neg = p := by
  induction p with
  | nil => rfl
  | cons a t ih => simp [ih]

theorem alex_std {L : Type} {T : LinkSemantics L}
    (hInv : IsotopyInvariance T) (hMorton : MortonClosedBraid T) :
    absCoeffs (T.alexPoly (T.linkOf stdDiagram)) = original := by
  have hlink_eq : T.linkOf stdDiagram = T.linkOf (mkBraidDiagram braid std_cert) :=
    hInv.2.2.2.1 stdDiagram_eq_mkBraid
  rw [hlink_eq]
  obtain ⟨k, sgn, hm⟩ := hMorton braid std_cert base.2.1 stdDiagram_one_comp
  have hnorm := hInv.2.2.1 braid std_cert stdDiagram_one_comp
  rw [morton_braid] at hm
  have hm' : polyTrim (Knot.mul cycl4 (List.replicate k 0 ++ evalNegX (T.alexPoly (T.linkOf (mkBraidDiagram braid std_cert))))) =
      if (!sgn) then polyTrim (Knot.mul cycl4 (List.replicate 6 0 ++ original))
      else (polyTrim (Knot.mul cycl4 (List.replicate 6 0 ++ original))).map Neg.neg := by
    cases sgn
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hm ⊢
      rw [hm, map_neg_neg]
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true] at hm ⊢
      exact hm
  exact absCoeffs_of_morton_eq hnorm pos_original.1 pos_original.2 hm'

theorem alex_swap {L : Type} {T : LinkSemantics L}
    (hInv : IsotopyInvariance T) (hMorton : MortonClosedBraid T) (s : Choice) :
    absCoeffs (T.alexPoly (T.linkOf (swapDiagram s))) = prediction s := by
  unfold swapDiagram
  obtain ⟨k, sgn, hm⟩ := hMorton (changed s) (swap_cert s) (products s).1 (swapDiagram_one_comp s)
  have hnorm := hInv.2.2.1 (changed s) (swap_cert s) (swapDiagram_one_comp s)
  rw [morton_swaps s] at hm
  have hm' : polyTrim (Knot.mul cycl4 (List.replicate k 0 ++ evalNegX (T.alexPoly (T.linkOf (mkBraidDiagram (changed s) (swap_cert s)))))) =
      if (!sgn) then polyTrim (Knot.mul cycl4 (List.replicate 6 0 ++ prediction s))
      else (polyTrim (Knot.mul cycl4 (List.replicate 6 0 ++ prediction s))).map Neg.neg := by
    cases sgn
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hm ⊢
      rw [hm, map_neg_neg]
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true] at hm ⊢
      exact hm
  exact absCoeffs_of_morton_eq hnorm (pos_predictions s).1 (pos_predictions s).2 hm'

/-- Every diagram of `K` has at least two crossings (since `K` is nontrivial:
its Alexander polynomial has 15 coefficients, whereas the unknot has 1). -/
theorem crossings_gt_one {L : Type} {T : LinkSemantics L}
    (hInv : IsotopyInvariance T) (hMorton : MortonClosedBraid T) (d : KnotDiagram T) :
    1 < d.val.n := by
  have hpos := d.val.pos
  by_cases h1 : d.val.n = 1
  · have hunk : T.linkOf d.val = T.unknot := hInv.2.1 d.val h1
    rw [d.property] at hunk
    have h15 : (absCoeffs (T.alexPoly (T.linkOf stdDiagram))).length = 15 := by
      rw [alex_std hInv hMorton]; rfl
    rw [hunk, hInv.1] at h15
    simp [absCoeffs] at h15
  · omega

/-- Lift a chain of `Diagram.IsFlype` steps starting at `stdDiagram` to `Swaps.Reached`. -/
theorem reached_of_flype_chain {L : Type} {T : LinkSemantics L} (hInv : IsotopyInvariance T)
    {D : Diagram} (h : FlypeChain stdDiagram D) :
    ∀ (hK : T.linkOf D = T.linkOf stdDiagram), Swaps.Reached (knotModel T) ⟨D, hK⟩ := by
  have hrev : ∀ A B, FlypeChain A B →
      ∀ (hA : T.linkOf A = T.linkOf stdDiagram),
      Swaps.Reached (knotModel T) ⟨A, hA⟩ →
      ∀ (hB : T.linkOf B = T.linkOf stdDiagram),
      Swaps.Reached (knotModel T) ⟨B, hB⟩ := by
    intro A B hrc
    induction hrc with
    | refl _ => intro _ hR _; exact hR
    | @step X Y Z hXY _ ih =>
      intro hX hRX hZ
      have hY : T.linkOf Y = T.linkOf stdDiagram := (hInv.2.2.2.2.2.1 hXY).symm.trans hX
      exact ih hY (Swaps.Reached.step hRX hXY) hZ
  exact fun hK => hrev stdDiagram D h rfl Swaps.Reached.base hK

/-- Every nonreduced connected alternating diagram of `K` contains a curl crossing `w`
whose removal by a first Reidemeister move yields a connected alternating diagram `eD`
of `K` with exactly one fewer crossing and `eD.cpx ≤ d.val.cpx`; moreover, if
`eD.cpx = d.val.cpx`, then every Figure 11 crossing swap of `d.val` produces a diagram
with the same Alexander polynomial as some Figure 11 crossing swap of `eD`. -/
theorem curl_deletion_step {L : Type} (T : LinkSemantics L)
    (hInv : IsotopyInvariance T)
    (hMenasco : MenascoPrime T)
    (hBankwitz : BankwitzUnknot T)
    (hMorton : MortonClosedBraid T)
    (d : KnotDiagram T) (hnotred : ¬ d.val.Reduced) :
    ∃ (w : Nat) (hn : 1 < d.val.n) (hcurl : d.val.IsCurl w),
      let eD := d.val.deleteCurl w hn hcurl
      T.linkOf eD = T.linkOf stdDiagram ∧
      eD.n + 1 = d.val.n ∧
      eD.cpx ≤ d.val.cpx ∧
      (eD.cpx = d.val.cpx →
        ∀ D1 : Diagram, d.val.Fig11Swap D1 →
          ∃ D2 : Diagram, eD.Fig11Swap D2 ∧ T.alexPoly (T.linkOf D1) = T.alexPoly (T.linkOf D2)) := by
  have hex_nug : ∃ v < d.val.n, d.val.IsNugatory v := by
    apply Classical.byContradiction
    intro hno
    exact hnotred (fun v hv hnug => hno ⟨v, hv, hnug⟩)
  obtain ⟨v, _, hnug⟩ := hex_nug
  obtain ⟨w, _, hcurl⟩ := exists_curl_of_nugatory hnug (fun D0 D1 hcs => by
    rcases hMenasco stdDiagram_prime d.property hcs with h0 | h1
    · exact Or.inl (hBankwitz h0)
    · exact Or.inr (hBankwitz h1))
  have hgt1 := crossings_gt_one hInv hMorton d
  let eD := d.val.deleteCurl w hgt1 hcurl
  have heK : T.linkOf eD = T.linkOf stdDiagram :=
    (hInv.2.2.2.2.2.2 d.val w hgt1 hcurl).trans d.property
  refine ⟨w, hgt1, hcurl, heK, ?_, Diagram.deleteCurl_cpx_le hgt1 hcurl, ?_⟩
  · show eD.n + 1 = d.val.n
    rw [Diagram.deleteCurl_n d.val w hgt1 hcurl]; omega
  · intro hcpx D1 hsw
    obtain ⟨hcurl', hsw''⟩ := Diagram.deleteCurl_swap_commute hgt1 hcurl hcpx hsw
    have hn' : 1 < D1.n := by rw [hsw.1]; exact hgt1
    refine ⟨D1.deleteCurl w hn' hcurl', hsw'', ?_⟩
    rw [hInv.2.2.2.2.2.2 D1 w hn' hcurl']

/-- Complete verification of all `Swaps.Inputs` hypotheses for the concrete model `knotModel T`
of all connected alternating diagrams of `K`. -/
theorem knotModel_inputs {L : Type} (T : LinkSemantics L)
    (hInv : IsotopyInvariance T)
    (hMenasco : MenascoPrime T)
    (hFlyping : FlypingTheorem T)
    (hBankwitz : BankwitzUnknot T)
    (hMorton : MortonClosedBraid T) :
    Swaps.Inputs (knotModel T) original choices where
  stdCpx := by dsimp [knotModel]; exact stdDiagram_cpx
  original := alex_std hInv hMorton
  images := by
    rintro b ⟨D', hsw, rfl⟩
    obtain ⟨s, hiso⟩ := stdDiagram_swap_imp hsw
    rw [hInv.2.2.2.1 hiso, alex_swap hInv hMorton s]
    unfold prediction; split
    · simp [choices]
    · split <;> simp [choices]
  obstruction := Swaps.valley
  flyping := by
    intro d hred
    exact reached_of_flype_chain hInv (hFlyping stdDiagram_prime hred d.property) d.property
  refl := Diagram.IsView.refl stdDiagram
  rigid := fun _ _ hv hfl => stdDiagram_flype_rigid hv hfl
  viewCpx := fun d hv => (Diagram.IsView.cpx_eq hv).symm
  viewMoves := by
    rintro d b hv ⟨D', hsw, rfl⟩
    obtain ⟨D1', hsw1, hv1⟩ := Diagram.IsView.fig11Swap_transport (Diagram.IsView.symm hv) hsw
    exact ⟨D1', hsw1, by rw [← view_link hInv hv1]⟩
  smooth := by
    intro d hnotred
    obtain ⟨w, hn, hcurl, heK, hn_eq, hcpx_le, htrans⟩ :=
      curl_deletion_step T hInv hMenasco hBankwitz hMorton d hnotred
    refine ⟨⟨d.val.deleteCurl w hn hcurl, heK⟩, by show (d.val.deleteCurl w hn hcurl).n < d.val.n; omega,
      hcpx_le, ?_⟩
    intro hcpx b ⟨D1, hsw1, hb1⟩
    obtain ⟨D2, hsw2, halex⟩ := htrans hcpx D1 hsw1
    exact ⟨D2, hsw2, by rw [← halex, hb1]⟩

/-- Every reduced alternating diagram of `K` is a spherical view (isomorphism or
global turnover) of the standard closed-braid diagram `stdDiagram`. -/
theorem reduced_diagram_view {L : Type} (T : LinkSemantics L)
    (hFlyping : FlypingTheorem T)
    (d : KnotDiagram T) (hred : d.val.Reduced) :
    stdDiagram.IsView d.val := by
  have hrc := hFlyping stdDiagram_prime hred d.property
  have hrev : ∀ A B, FlypeChain A B → stdDiagram.IsView A → stdDiagram.IsView B := by
    intro A B h
    induction h with
    | refl _ => exact id
    | @step X Y Z hXY _ ih => exact fun hX => ih (stdDiagram_flype_rigid hX hXY)
  exact hrev stdDiagram d.val hrc (Diagram.IsView.refl stdDiagram)

/-- Exact characterization of the swap outcomes on `stdDiagram`. -/
theorem stdDiagram_moves_iff {L : Type} (T : LinkSemantics L)
    (hInv : IsotopyInvariance T) (hMorton : MortonClosedBraid T) (b : Coeffs) :
    (knotModel T).move (knotModel T).std b ↔ b ∈ choices := by
  constructor
  · rintro ⟨D', hsw, rfl⟩
    obtain ⟨s, hiso⟩ := stdDiagram_swap_imp hsw
    rw [hInv.2.2.2.1 hiso, alex_swap hInv hMorton s]
    unfold prediction; split
    · simp [choices]
    · split <;> simp [choices]
  · intro hb
    have hfind : ∀ c ∈ choices, ∃ s : Choice, prediction s = c := by
      intro c hc
      simp only [choices, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact ⟨(0, false, false), by decide⟩
      · exact ⟨(0, false, true), by decide⟩
      · exact ⟨(2, false, false), by decide⟩
    obtain ⟨s, rfl⟩ := hfind b hb
    obtain ⟨D', hsw, hiso⟩ := stdDiagram_swap_of_choice s
    exact ⟨D', hsw, by rw [hInv.2.2.2.1 hiso, alex_swap hInv hMorton s]⟩

end Knot.Main
