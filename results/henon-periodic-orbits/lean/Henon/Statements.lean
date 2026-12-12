import Henon.Defs
import Henon.Saddle
import Henon.Block
import Henon.Chain
import Henon.Transfer
import Henon.Parts
import Henon.Checks
import Henon.Example

/-!
# The statements: from a tree certificate and the searches to C(N)

Each theorem below is a statement of the paper (`../paper/paper.pdf`), in the words of
`Henon/Defs.lean`. Each proof is one line: the same statement proved in one of the files imported
above (`orbit_bound'` for `orbit_bound`, and so on).

## What Lean proves here and what it does not

Lean proves the step from the finite conditions to `C(N)`, and nothing before that step. The endpoints
`main_of_inputs`, `main_of_parts`, `classical` and `classical_of_parts` are conditional: their
hypotheses, a `Certificate` and the result `Searched` of the searches, are not proved in Lean. They
are what the two programs establish (the paper, Propositions 9 and 10, Section 5 and the
appendices), outside Lean:

* `Certificate` is what the second program's check of the certificate file reports, leaf by leaf,
  the tiling of the root square by the leaves included (`../checks/`, `p2 check`);
* `Searched` at each period is what the two search programs report. Periods 59 to 70 were searched
  in parts, so they enter through `main_of_parts` (`classical_of_parts` at the constants of the
  certificate), and that the parts run at a period cover every leaf is checked by
  `../checks/cover-check.py`;
* that the sets `E`, `C`, `B ℓ` and `leaf i` of the hypotheses are those of the certificate file
  is the programs' matter as well.

`inputs_can_hold` and `inputs_can_hold_block` show only that the hypotheses are not contradictory;
they say nothing of the certificate file.

| Here | The paper |
| --- | --- |
| `orbit_bound` | Lemma 3 |
| `saddle_iff`, `sink_iff` | Lemma 4, and the same for sinks |
| `block_lemma` | Lemma 6 (block) |
| `chain_lemma` | Lemma 8 (chain), without the rate |
| `chain_rate` | Lemma 8 with the rate `g^(p/ℓ_max)`; with Proposition 9, Theorem 2 |
| `tree_theorem` | the proof of Theorem 1 at one period, for the delay form |
| `main_of_inputs` | the same for the map `H`: the endpoint |
| `classical` | the endpoint at a = 7/5, b = 3/10 with the constants of the certificate |
| `partIdx_union`, `partIdx_disjoint`, `partIdx_halve` | Section 4, the parts: the index sets `I(K, N)` |
| `searched_of_parts` | Section 4: the search on parts that cover every C leaf |
| `main_of_parts` | the endpoint with the search done in parts |
| `classical_of_parts` | Theorem 1 from Propositions 9 and 10 (Section 6) |
| `DHpow_hasFDerivAt` | `DHpow` is the derivative of `H^p` (a check of the definition) |
| `inputs_can_hold` | the hypotheses of `main_of_inputs` can hold together (N = 1, every point in C) |
| `inputs_can_hold_block` | the same with an E leaf, a B leaf and a C leaf in use (N = 1) |

The standing hypotheses are `0 < a`, `0 < b < 1`, `m ≥ 1`, `g > 1`, `0 < σ < 1`.
`partIdx_disjoint`, `partIdx_halve` and `searched_of_parts` are stated without `1 ≤ N` or `1 ≤ p`:
they hold without (a natural number divided by 0 is 0 in Lean, so with `N = 0` every `I(K, N)` is
empty). Three hypotheses are kept in the statements though the Lean proofs do not use them:
`hm : 1 ≤ m` in the chain lemma, the rate, the theorem with a tree and the endpoints, `hb1 : b < 1`
in `block_lemma`, and `hK : 1 ≤ K` in `partIdx_disjoint`.
-/

namespace Henon

open Matrix

/-! ## The bound and the saddle criterion (the paper, Lemmas 3 and 4) -/

/-- **Bound (Lemma 3).** Let `R` be the positive root of `a R² = 1 + (1 + b) R`. Every bounded orbit has
`|x_n| ≤ R` for all `n`. -/
theorem orbit_bound {a b R : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hR : 0 < R)
    (hroot : a * R ^ 2 = 1 + (1 + b) * R) {x : ℤ → ℝ} (hx : IsOrbit a b x) (hbd : IsBounded x) :
    ∀ n : ℤ, |x n| ≤ R := by
  exact orbit_bound' ha hb0 hR hroot hx hbd

/-- **Saddle criterion (Lemma 4).** A real 2 × 2 matrix `M` with `|det M| < 1` is a saddle exactly when
`|tr M| > 1 + det M`. -/
theorem saddle_iff (M : Matrix (Fin 2) (Fin 2) ℝ) (hdet : |M.det| < 1) :
    IsSaddle M ↔ 1 + M.det < |M.trace| := by
  exact saddle_iff' M hdet

/-- **The same for sinks.** A real 2 × 2 matrix `M` with `|det M| < 1` is a sink exactly when
`|tr M| < 1 + det M`. -/
theorem sink_iff (M : Matrix (Fin 2) (Fin 2) ℝ) (hdet : |M.det| < 1) :
    IsSink M ↔ |M.trace| < 1 + M.det := by
  exact sink_iff' M hdet

/-! ## The block lemma and the chain lemma (the paper, Lemmas 6 and 8) -/

/-- **Block lemma (Lemma 6).** If the block condition holds at `z_i` with length `ℓ`, then every vector `v`
of the cone `K_{i+m}` has `|P v| ≥ g |v|` and `P v ∈ K_{i+m+ℓ}`, where `P = Π(i+m, i+m+ℓ)`. -/
theorem block_lemma {a b : ℝ} {m : ℕ} {g σ : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hg : 1 < g)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) {ℓ : ℕ} {x : ℤ → ℝ} {i : ℤ} (hB : Block a b m g σ ℓ x i)
    {v : Fin 2 → ℝ} (hv : v ∈ Cone σ (uref a b m x (i + (m : ℤ)))) :
    g * nrm v ≤ nrm (Pi a b x (i + (m : ℤ)) ℓ *ᵥ v) ∧
      Pi a b x (i + (m : ℤ)) ℓ *ᵥ v ∈ Cone σ (uref a b m x (i + (m : ℤ) + (ℓ : ℤ))) := by
  exact block_lemma' hb0 hb1 hg hσ0 hσ1 hB hv

/-- **Chain lemma (Lemma 8, without the rate).** Given a tree certificate, a periodic orbit none of whose points `z_n` lies
in a C leaf is a saddle: `Π(0, p)`, which is `DH^p(z_0)` in the coordinates of the delay form, is a
saddle for every period `p ≥ 1` of the orbit. -/
theorem chain_lemma {a b : ℝ} {m : ℕ} {g σ ρ : ℝ} {E C : Set (ℝ × ℝ)} {B : ℕ → Set (ℝ × ℝ)}
    (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) (hm : 1 ≤ m) (hg : 1 < g) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (cert : Certificate a b m g σ ρ E C B) {x : ℤ → ℝ} (hx : IsOrbit a b x) {p : ℕ} (hp : 1 ≤ p)
    (hper : ∀ n : ℤ, x (n + (p : ℤ)) = x n) (hC : ∀ n : ℤ, pt x n ∉ C) :
    IsSaddle (Pi a b x 0 p) := by
  exact chain_lemma' ha hb0 hb1 hg hσ0 hσ1 cert hx hp hper hC

/-- **The rate of Lemma 8.** If moreover every B leaf has length at most `ℓmax`, the
expanding eigenvalue `l₁` of `Π(0, p)` has `|l₁| ≥ g^(p/ℓmax)`, written here without a real exponent
as `g^p ≤ |l₁|^ℓmax`. Here `p` is any period of the orbit, not only the least. -/
theorem chain_rate {a b : ℝ} {m : ℕ} {g σ ρ : ℝ} {E C : Set (ℝ × ℝ)} {B : ℕ → Set (ℝ × ℝ)}
    (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) (hm : 1 ≤ m) (hg : 1 < g) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (cert : Certificate a b m g σ ρ E C B) {ℓmax : ℕ} (hℓ : ∀ ℓ : ℕ, (B ℓ).Nonempty → ℓ ≤ ℓmax)
    {x : ℤ → ℝ} (hx : IsOrbit a b x) {p : ℕ} (hp : 1 ≤ p)
    (hper : ∀ n : ℤ, x (n + (p : ℤ)) = x n) (hC : ∀ n : ℤ, pt x n ∉ C) :
    ∃ l₁ l₂ : ℝ,
      (Pi a b x 0 p).charpoly =
          (Polynomial.X - Polynomial.C l₁) * (Polynomial.X - Polynomial.C l₂) ∧
        g ^ p ≤ |l₁| ^ ℓmax ∧ |l₂| < 1 := by
  exact chain_rate' ha hb0 hb1 hg hσ0 hσ1 cert hℓ hx hp hper hC

/-! ## The theorem with a tree, and the endpoint -/

/-- **Theorem (with a tree), delay form.** Given a tree certificate and the result of the search at
period `p`, every periodic orbit of period `p` is a saddle. -/
theorem tree_theorem {a b : ℝ} {m : ℕ} {g σ ρ : ℝ} {E C : Set (ℝ × ℝ)} {B : ℕ → Set (ℝ × ℝ)}
    (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) (hm : 1 ≤ m) (hg : 1 < g) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (cert : Certificate a b m g σ ρ E C B) {p : ℕ} (hp : 1 ≤ p) (hs : Searched a b C p)
    {x : ℤ → ℝ} (hx : IsOrbit a b x) (hper : ∀ n : ℤ, x (n + (p : ℤ)) = x n) :
    IsSaddle (Pi a b x 0 p) := by
  exact tree_theorem' ha hb0 hb1 hg hσ0 hσ1 cert hp hs hx hper

/-- **The endpoint.** The finite conditions that the programs check imply `C(N)` for the map `H`. -/
theorem main_of_inputs {a b : ℝ} {m : ℕ} {g σ ρ : ℝ} {N : ℕ} {E C : Set (ℝ × ℝ)}
    {B : ℕ → Set (ℝ × ℝ)} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) (hm : 1 ≤ m) (hg : 1 < g)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (h : Inputs a b m g σ ρ N E C B) : Claim a b N := by
  exact main_of_inputs' ha hb0 hb1 hg hσ0 hσ1 h

/-- **The endpoint at the classical parameters**, with the constants of the certificate:
`m = 8`, `g = 3/2`, `σ = 10⁻⁷`, root square `[-3/2, 3/2]²`, and `N = 70`. Conditional on `Inputs`,
which Lean does not prove (see the head of this file). -/
theorem classical {E C : Set (ℝ × ℝ)} {B : ℕ → Set (ℝ × ℝ)}
    (h : Inputs (7 / 5) (3 / 10) 8 (3 / 2) (1 / 10000000) (3 / 2) 70 E C B) :
    Claim (7 / 5) (3 / 10) 70 := by
  exact main_of_inputs' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h

/-! ## Parts -/

/-- For fixed `N ≥ 1` the union of `I(1, N), …, I(N, N)` is `{0, …, L − 1}`. -/
theorem partIdx_union (L N : ℕ) (hN : 1 ≤ N) :
    (Finset.Icc 1 N).biUnion (fun K => partIdx L K N) = Finset.range L := by
  exact partIdx_union' L N hN

/-- For fixed `N`, the sets `I(K, N)` and `I(K', N)` with `1 ≤ K < K'` are disjoint. -/
theorem partIdx_disjoint (L N : ℕ) {K K' : ℕ} (hK : 1 ≤ K) (hKK' : K < K') :
    Disjoint (partIdx L K N) (partIdx L K' N) := by
  exact partIdx_disjoint' L N hK hKK'

/-- `I(K, N)` is the disjoint union of `I(2K − 1, 2N)` and `I(2K, 2N)`. -/
theorem partIdx_halve (L N : ℕ) {K : ℕ} (hK : 1 ≤ K) :
    partIdx L K N = partIdx L (2 * K - 1) (2 * N) ∪ partIdx L (2 * K) (2 * N) ∧
      Disjoint (partIdx L (2 * K - 1) (2 * N)) (partIdx L (2 * K) (2 * N)) := by
  exact partIdx_halve' L N hK

/-- **The search on parts.** Let `I 0, …, I (r − 1)` be sets of leaf indices such that the index of
every C leaf lies in at least one of them. If the result of the search holds on every `𝒞(I j)` at
period `p`, it holds on `𝒞`, the union of all the C leaves. -/
theorem searched_of_parts {a b : ℝ} {p L : ℕ} {leaf : ℕ → Set (ℝ × ℝ)} {r : ℕ}
    (I : Fin r → Finset ℕ) (hcover : ∀ i : ℕ, i < L → (leaf i).Nonempty → ∃ j : Fin r, i ∈ I j)
    (hs : ∀ j : Fin r, Searched a b (CoreOn leaf (I j)) p) :
    Searched a b (CoreOn leaf (Finset.range L)) p := by
  exact searched_of_parts' I hcover hs

/-- **The endpoint with the search done in parts**: at each period the parts may differ. -/
theorem main_of_parts {a b : ℝ} {m : ℕ} {g σ ρ : ℝ} {N L : ℕ} {E : Set (ℝ × ℝ)}
    {leaf : ℕ → Set (ℝ × ℝ)} {B : ℕ → Set (ℝ × ℝ)} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1)
    (hm : 1 ≤ m) (hg : 1 < g) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (cert : Certificate a b m g σ ρ E (CoreOn leaf (Finset.range L)) B)
    (parts : ∀ p : ℕ, 1 ≤ p → p ≤ N → ∃ (r : ℕ) (I : Fin r → Finset ℕ),
      (∀ i : ℕ, i < L → (leaf i).Nonempty → ∃ j : Fin r, i ∈ I j) ∧
        ∀ j : Fin r, Searched a b (CoreOn leaf (I j)) p) :
    Claim a b N := by
  exact main_of_parts' ha hb0 hb1 hg hσ0 hσ1 cert parts

/-- **The endpoint at the classical parameters with the search done in parts**: the constants of the
certificate, its `L = 14,031,816` leaves, and `N = 70`. This is the form in which the result
of the programs enters, since the longer periods were searched in parts. Conditional on the
certificate's properties and on the result of the searches, which Lean does not prove. -/
theorem classical_of_parts {E : Set (ℝ × ℝ)} {leaf : ℕ → Set (ℝ × ℝ)} {B : ℕ → Set (ℝ × ℝ)}
    (cert : Certificate (7 / 5) (3 / 10) 8 (3 / 2) (1 / 10000000) (3 / 2) E
      (CoreOn leaf (Finset.range 14031816)) B)
    (parts : ∀ p : ℕ, 1 ≤ p → p ≤ 70 → ∃ (r : ℕ) (I : Fin r → Finset ℕ),
      (∀ i : ℕ, i < 14031816 → (leaf i).Nonempty → ∃ j : Fin r, i ∈ I j) ∧
        ∀ j : Fin r, Searched (7 / 5) (3 / 10) (CoreOn leaf (I j)) p) :
    Claim (7 / 5) (3 / 10) 70 := by
  exact main_of_parts' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) cert parts

/-! ## Checks of the definitions -/

/-- `DHpow a b p z` is the matrix of the derivative of `H^p` at `z`, in the standard basis of
`ℝ × ℝ`. -/
theorem DHpow_hasFDerivAt (a b : ℝ) (p : ℕ) (z : ℝ × ℝ) :
    HasFDerivAt ((H a b)^[p])
      (LinearMap.toContinuousLinearMap
        (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) (DHpow a b p z))) z := by
  exact DHpow_hasFDerivAt' a b p z

/-- The hypotheses of `main_of_inputs` can hold together: with every point of the plane in `C` they
hold at the classical parameters for `N = 1` (both fixed points are saddles). -/
theorem inputs_can_hold :
    Inputs (7 / 5) (3 / 10) 8 (3 / 2) (1 / 10000000) (3 / 2) 1 ∅ Set.univ (fun _ => ∅) := by
  exact inputs_can_hold'

/-- The hypotheses of `main_of_inputs` can hold together with the three kinds of leaf in use, at the
classical parameters with the constants of the certificate, for `N = 1`. `exE` is the part of the plane outside
the square of half-side `10/7`, `exB 1` is the negative fixed point `(x₋, x₋)` and there is no other
B leaf, `exC` is the rest (`Henon/Defs.lean`). Each kind is met: `exE` has a point of the root
square; `exB 1` has a point of a bounded orbit, so the block condition is asked there, and holds;
`exC` has a point of an orbit of period 1, so the result of the search is asked there, and holds. -/
theorem inputs_can_hold_block :
    Inputs (7 / 5) (3 / 10) 8 (3 / 2) (1 / 10000000) (3 / 2) 1 exE exC exB ∧
      ((3 / 2 : ℝ), (0 : ℝ)) ∈ exE ∧
      (∃ x : ℤ → ℝ, IsOrbit (7 / 5) (3 / 10) x ∧ IsBounded x ∧ pt x 0 ∈ exB 1) ∧
      (∃ x : ℤ → ℝ, IsOrbit (7 / 5) (3 / 10) x ∧ (∀ n : ℤ, x (n + ((1 : ℕ) : ℤ)) = x n) ∧
        pt x 0 ∈ exC) := by
  exact inputs_can_hold_block'

end Henon
