import Instance
import Main

/-! Formal statements used in the paper, including the full combinatorial-diagram
proof of Theorem 1 (`Challenge.main`) from explicitly stated published topological
theorems (`IsotopyInvariance`, `MenascoPrime`, `FlypingTheorem`, `BankwitzUnknot`,
`MortonClosedBraid`). -/
namespace Challenge
open Maps Swaps Knot Diag Diag.Diagram Knot.Morton Knot.Main

theorem cuts :
    (∀ f, cut f edges ≤ 2 → Constant (List.range 17) f) ∧
    (∀ (v : Fin 17) f, cut f (residual v) ≤ 2 → ¬ Constant (vertices v) f →
      ∃ xs, Twist v xs = true ∧ ∃ p : Bool,
        ∀ u ∈ vertices v, f u = (xs.contains u ^^ p)) :=
  ⟨primeCut, twistCut⟩

theorem deletion : ∀ p : Curl.Leaf,
    p.new.cpx ≤ p.old.cpx ∧ (p.new.cpx = p.old.cpx → ∀ w, p.old.move w → p.new.move w) :=
  Curl.descent

def dips (b : Coeffs) := ((interior original b).drop 5).take 3

def transfers : List Choice :=
  gaps.flatMap fun i => [false,true].flatMap fun side =>
    [false,true].map fun dir => (i,side,dir)

theorem rows :
    transfers.length = 12 ∧ transfers.eraseDups.length = 12 ∧
    (∀ s : Choice, s ∈ transfers) ∧
    (choices.map fun b => (transfers.map prediction).count b) = [4,4,4] ∧
    scaled braid = List.replicate 6 0 ++ original ∧
    (∀ s : Choice, scaled (changed s) = List.replicate 6 0 ++ prediction s) ∧
    choices.map dips = [[31,30,31],[23,22,23],[27,26,27]] ∧
    (∀ b ∈ choices, ¬ Rises (interior original b)) :=
  ⟨by decide, by decide, by rintro ⟨i,a,b⟩; revert i a b; decide, by decide,
    base.2.2, fun s => (products s).2, by decide, valley⟩

/-- The full aligned difference has a single zero at each end, with
thirteen positive entries in between. Its central triple is recorded. -/
def pattern (b : Coeffs) : Prop :=
  b ∈ choices ∧ (List.zipWith (· - ·) original b = [0] ++ interior original b ++ [0]) ∧
  (interior original b).length = 13 ∧ (interior original b).all (· > 0) = true ∧
  dips b ∈ [[31,30,31],[23,22,23],[27,26,27]]

theorem patterns : ∀ b ∈ choices, pattern b := by
  intro b hb
  simp only [choices, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;> unfold pattern <;> decide

theorem reduction :
    ∀ {D : Type} (m : Model D), Geometry m →
      (∀ d, 4 ≤ m.cpx d) ∧ m.cpx m.std = 4 ∧
      (∀ w, m.move m.std w ↔ w ∈ choices) ∧ m.alex = original ∧
      (∀ d, m.cpx d = 4 → ∀ b, m.move d b → pattern b) ∧ Claim m := by
  intro D m geom
  obtain ⟨low, std, moves, claim⟩ := Knot.Instance.verified.2 m geom
  refine ⟨low, std, moves, (inputs geom).original, ?_, claim⟩
  intro d eq b move
  exact patterns b ((normalize (inputs geom) d).2 eq b move)

/-- Lemma (reduced diagram rigidity): the displayed 17-crossing closed-braid diagram
is a prime alternating knot diagram of complexity 4, and every reduced alternating
diagram of `K` is a spherical view (isomorphism or global turnover) of it. -/
theorem reduced_unique {L : Type} (T : LinkSemantics L)
    (hFlyping : FlypingTheorem T) :
    isOneComponent braid = true ∧
    stdDiagram.IsPrimeDiagram ∧
    stdDiagram.cpx = 4 ∧
    (∀ d : KnotDiagram T, d.val.Reduced → stdDiagram.IsView d.val) :=
  ⟨stdDiagram_one_comp, stdDiagram_prime, stdDiagram_cpx,
   fun d hred => reduced_diagram_view T hFlyping d hred⟩

/-- Lemma 5 (curl removal and swap transport): every nonreduced connected alternating
diagram of `K` contains a curl crossing `w` whose removal by a first Reidemeister move
yields a connected alternating diagram `eD` of `K` with exactly one fewer crossing and
`eD.cpx ≤ d.val.cpx`, and at equal complexity every Figure 11 swap of `d.val` produces a
diagram with the same Alexander polynomial as some Figure 11 swap of `eD`. -/
theorem curl_step {L : Type} (T : LinkSemantics L)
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
          ∃ D2 : Diagram, eD.Fig11Swap D2 ∧ T.alexPoly (T.linkOf D1) = T.alexPoly (T.linkOf D2)) :=
  curl_deletion_step T hInv hMenasco hBankwitz hMorton d hnotred

/-- Exact combinatorial classification of the 12 Figure 11 crossing swaps on `stdDiagram`
and their normalized absolute Alexander coefficients from Morton's formula. -/
theorem swaps_and_morton {L : Type} (T : LinkSemantics L)
    (hInv : IsotopyInvariance T)
    (hMorton : MortonClosedBraid T) :
    (∀ D' : Diagram, stdDiagram.Fig11Swap D' → ∃ s : Choice, D'.IsIso (swapDiagram s)) ∧
    (∀ s : Choice, ∃ D' : Diagram, stdDiagram.Fig11Swap D' ∧ D'.IsIso (swapDiagram s)) ∧
    absCoeffs (T.alexPoly (T.linkOf stdDiagram)) = original ∧
    (∀ s : Choice, absCoeffs (T.alexPoly (T.linkOf (swapDiagram s))) = prediction s) :=
  ⟨fun _ hsw => stdDiagram_swap_imp hsw, stdDiagram_swap_of_choice,
   alex_std hInv hMorton, alex_swap hInv hMorton⟩

/-- **Theorem 1**: Let `K` be the oriented closure of `(σ₁² σ₃² σ₂⁻¹)² σ₁³ σ₃³ σ₂⁻¹`.
Then `K` is a prime alternating knot (prime both diagrammatically at `stdDiagram` and
under connected-sum splittings by Menasco's criterion) of complexity 4 and Alexander span 14
(`original`), and for every Figure 11 crossing swap on every connected alternating diagram
of `K` of minimum complexity 4, the difference `|Δ_K| - |Δ_{K'}|` has interior span 12 with
central triple `(31, 30, 31)`, `(23, 22, 23)` or `(27, 26, 27)`, violating weak unimodality. -/
theorem main {L : Type} (T : LinkSemantics L)
    (hInv : IsotopyInvariance T)
    (hMenasco : MenascoPrime T)
    (hFlyping : FlypingTheorem T)
    (hBankwitz : BankwitzUnknot T)
    (hMorton : MortonClosedBraid T) :
    isOneComponent braid = true ∧
    stdDiagram.IsPrimeDiagram ∧
    (∀ D D0 D1 v, T.linkOf D = T.linkOf stdDiagram → IsConnectedSumAt D v D0 D1 →
      T.linkOf D0 = T.unknot ∨ T.linkOf D1 = T.unknot) ∧
    (∀ d : KnotDiagram T, 4 ≤ (knotModel T).cpx d) ∧
    (knotModel T).cpx (knotModel T).std = 4 ∧
    (∀ w, (knotModel T).move (knotModel T).std w ↔ w ∈ choices) ∧
    (knotModel T).alex = original ∧
    (∀ d : KnotDiagram T, (knotModel T).cpx d = 4 → ∀ b, (knotModel T).move d b → pattern b) ∧
    Claim (knotModel T) := by
  have hinp := knotModel_inputs T hInv hMenasco hFlyping hBankwitz hMorton
  refine ⟨stdDiagram_one_comp, stdDiagram_prime,
    fun _ _ _ _ hK hcs => hMenasco stdDiagram_prime hK hcs,
    fun d => (normalize hinp d).1,
    hinp.stdCpx,
    stdDiagram_moves_iff T hInv hMorton,
    hinp.original,
    fun d eq b mv => patterns b ((normalize hinp d).2 eq b mv),
    main_of_inputs hinp⟩

/-- info: 'Challenge.cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cuts
/-- info: 'Challenge.deletion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms deletion
/-- info: 'Challenge.rows' depends on axioms: [propext] -/
#guard_msgs in
#print axioms rows
/-- info: 'Challenge.reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reduction
/-- info: 'Challenge.reduced_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reduced_unique
/-- info: 'Challenge.curl_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms curl_step
/-- info: 'Challenge.swaps_and_morton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms swaps_and_morton
/-- info: 'Challenge.main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms main
end Challenge
