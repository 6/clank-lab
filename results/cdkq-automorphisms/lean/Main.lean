/-
  Main.lean — Entry point exposing:
  1. The faithful graph-level statement `ErskineGraph.ErskineConjecture` on the
     actual Lazebnik–Ustimenko component `CD(k, q)` and its automorphism group
     `Aut(CD(k, q))` (`GraphDef.lean`), together with the proved graph lemmas
     `dkq_unique_line`, `dkq_unique_point`, `dkq_c4_free`, and `cd_c4_free`.
  2. The arithmetic, divisibility, binomial-mod-p, LTE, Burnside, Hamming-dimension,
     base-p monomial, and W_2(q) distance-6 side lemmas (`ErskineCore.lean`).

  IMPORTANT SCOPE NOTE:
  This Lean package does NOT prove `ErskineConjecture`. It checks only the graph
  definition, neighbor uniqueness, C_4-freeness, and the arithmetic,
  combinatorial, and W_2(q) distance-6 side lemmas. The group-theoretic and
  graph-action arguments are written proofs in the paper.
-/

import ErskineCore
import GraphDef

namespace ErskineMain

export ErskineGraph (
  Bijection
  HasCard
  OddFiniteFieldGe5
  Point
  Line
  DkqAdj
  DkqVert
  DkqEdge
  Reachable
  CDVert
  CDEdge
  GraphAut
  CDAut
  ErskineConjecture
  IsSidePreserving
  IsSideSwapping
  IsFieldAut
  SidePreservingOrder
  BasePathRigidity
  SideSwapCriterion
  shift0Point
  shift0Line
  shift1Point
  shift1Line
  scaleFactor
  scaleVert
  shift0Vert
  shift1Vert
  IsKGenerator
  composeAll
  KGeneratorsAct
  SidePreservingGeneration
  zeroPoint_adj_zeroLine
  dkq_unique_line
  dkq_unique_point
  dkq_c4_free
  cd_c4_free
)

export ErskineCore (
  NatPrime
  dvd_prime_pow
  burnside_fixed_point_divisibility
  no_polarity_congruence
  hamming_dimension_contradiction
  not_dvd_choose_pred_pow
  lte_prime_power_quotient_impossible
  div_prime_power_quotient_impossible
  monomial_no_double_collision
  two_distinct_pows_ne_double
  digitSum_four_pow
  base3_two_twos_digitSum
  base3_one_two_digitSum_lt
  base3_one_two_digitSum_gt
  base3_four_pow_red
)

end ErskineMain
