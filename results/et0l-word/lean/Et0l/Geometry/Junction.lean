import Et0l.Geometry.CaseB
import Et0l.Geometry.Edge.Statement
import Et0l.Geometry.Families

/-!
# Junctions at a vertex: the statements

Appendices I and J of the paper, in one form. The vertex has degree `d` and its origin is `1`.
`Arrive` is what the tracks of the edges satisfy near the vertex, `Connect` is what the
connections have to satisfy, and `Supplies` is everything that is chosen at the stage of the
vertex, in the order of the choices.
-/

namespace Et0l.Junction

open Et0l.Families Et0l.Edge

variable {G : Type} [Group G] {k : ℕ}

/-- The tracks at a vertex with origin `1`. Port `p` has the base point `y p` and the half `u p`.
The track `S p τ` leads from the terminal with the sign `xor (σ p) τ` to the point `b p τ`, which
lies outside the ball of radius `t`. -/
structure Arrive (φ : Fin k → G) (d n t T : ℕ) (R : Fin d → ℕ) (D : Fin d → Bool → Set G)
    (y : Fin d → G) (u : Fin d → ℕ → G) (σ : Fin d → Bool) (S : Fin d → Bool → Set G)
    (b : Fin d → Bool → G) : Prop where
  finite : ∀ p τ, (S p τ).Finite
  link : ∀ p τ, ∃ a ∈ D p (xor (σ p) τ), dst φ 1 a ≤ R p ∧ Link (cay φ) (S p τ) (y p * a) (b p τ)
  far : ∀ p τ, t < dst φ 1 (b p τ)
  tube : ∀ p τ, ∀ g ∈ S p τ, dst φ 1 g ≤ t → ∃ i ≤ n, dst φ (y p * u p i) g ≤ R p
  apart : ∀ p, ∀ g ∈ S p false, ∀ h ∈ S p true, dst φ 1 g ≤ t → 1000 * T < dst φ g h
  apart_term : ∀ p τ, ∀ g ∈ S p τ, dst φ 1 g ≤ t → ∀ a ∈ D p (xor (σ p) !τ),
    1000 * T < dst φ g (y p * a)

/-- The connection `Ψ q` together with the two tracks that end in it: the track `ε q` of the port
`q` and the track `!ε` of the next port in the cyclic order. -/
def piece {d : ℕ} (ε : Fin d → Bool) (S : Fin d → Bool → Set G) (Ψ : Fin d → Set G)
    (q : Fin d) : Set G :=
  Ψ q ∪ S q (ε q) ∪ S (finRotate d q) (!ε (finRotate d q))

/-- The connections `Ψ q` and the shortened tracks `S'`. -/
structure Connect (φ : Fin k → G) (d t T Q : ℕ) (S : Fin d → Bool → Set G)
    (b : Fin d → Bool → G) (ε : Fin d → Bool) (S' : Fin d → Bool → Set G) (Ψ : Fin d → Set G) :
    Prop where
  sub : ∀ p τ, S' p τ ⊆ S p τ
  ball : ∀ q, ∀ g ∈ Ψ q, dst φ 1 g ≤ Q
  conn : ∀ q, ∀ g ∈ Ψ q, ∀ h ∈ Ψ q, Link (cay φ) (Ψ q) g h
  fst : ∀ q, ∃ a ∈ Ψ q, Link (cay φ) (S' q (ε q)) a (b q (ε q))
  snd : ∀ q, ∃ a ∈ Ψ q, Link (cay φ) (S' (finRotate d q) (!ε (finRotate d q))) a
    (b (finRotate d q) (!ε (finRotate d q)))
  apart : ∀ q q', q ≠ q' → ∀ g ∈ piece ε S' Ψ q, ∀ h ∈ piece ε S' Ψ q', dst φ 1 g ≤ t →
    dst φ 1 h ≤ t → T < dst φ g h

/-- The choices at the stage of a vertex of degree `d` with the width `T`. The subgroup `H` and the
number `Δ₀` come from the earlier stages.

First a subgroup `H'` and the steps `st` are chosen. Then `K` families with these steps are added;
they are the members `b j` of the list `F` of all families, with the infinite words `ω j`. Then the
ends `E j` are chosen. The numbers `m`, `R` and the members `i₀` are those of `Edge.Statement`. Then
the ports get their families `c p`, base points `y p` and members `i p`, and the connections lie in
the ball of radius `Q`. -/
def Supplies (φ : Fin k → G) (𝓗 : Subgroup G → Prop) (H : Subgroup G) (Δ₀ T d : ℕ) : Prop :=
  ∃ H' ≤ H, 𝓗 H' ∧ ∃ (a K : ℕ) (st : Fin a → G), Allowed φ st ∧
  ∀ (P M : ℕ) (F : Fin M → Fam G P) (N : Set ℕ), N.Infinite → Good φ F N →
  ∀ (b : Fin K → Fin M), Function.Injective b →
  ∀ (w : Fin K → (n : ℕ) → Fin (n ^ P) → ℕ → Fin a) (ω : Fin K → ℕ → Fin a),
    (∀ j, F (b j) = ⟨a, st, w j⟩) →
    (∀ j r, ∃ n₀, ∀ n ∈ N, n₀ ≤ n → ∀ x, ∀ i < r, w j n x i = ω j i) →
  ∃ E : Fin K → EndFam φ,
    (∀ j, (E j).H = H' ∧ (E j).β.s = 1000 * T ∧ Δ₀ ≤ (E j).β.Δ) ∧
    (∀ j i, ∀ n ∈ N, ∀ x, IsHalf φ (E j).H (E j).β ((E j).L i) ((E j).D i) n ((F (b j)).U n x)) ∧
  ∀ (m R : Fin K → ℕ) (i₀ : ∀ j, (E j).ι),
  ∃ (c : Fin d → Fin K) (y : Fin d → G) (i : ∀ p, (E (c p)).ι) (Q : ℕ),
    Function.Injective c ∧ (∀ p, (E (c p)).Agree (i₀ (c p)) (m (c p)) (i p)) ∧
    (∀ p, dst φ 1 (y p) ≤ Q) ∧
  ∀ t, ∃ t' n₀, ∀ n ∈ N, n₀ ≤ n → ∀ (x : Fin d → Fin (n ^ P)) (σ : Fin d → Bool)
    (S : Fin d → Bool → Set G) (e : Fin d → Bool → G),
    Arrive φ d n t' T (fun p => R (c p)) (fun p => (E (c p)).D (i p)) y
      (fun p => (F (b (c p))).U n (x p)) σ S e →
    ∃ ε S' Ψ, Connect φ d t T Q S e ε S' Ψ

/-- Appendix I, with the ends of Case A (Appendix H.1 and H.2). -/
def StatementA : Prop :=
  ∀ (G : Type) [Group G] (k : ℕ) (φ : Fin k → G), IsSymmGen φ → OneEnded φ →
    ¬ Group.IsVirtuallyNilpotent G → ∀ Δ₀ T d : ℕ, 1 ≤ T → 1 ≤ d → d ≤ 3 →
      Supplies φ (fun H => H = ⊤) ⊤ Δ₀ T d

/-- Appendix J, with the ends of Case B (Appendix H.1 and H.2). -/
def StatementB : Prop :=
  ∀ (G : Type) [Group G] (k : ℕ) (φ : Fin k → G), IsSymmGen φ → NoOneEnded G →
    ∀ H : Subgroup G, Undist φ H → ¬ VirtuallyFree H → ∀ Δ₀ T d : ℕ, 1 ≤ T → 1 ≤ d → d ≤ 3 →
      Supplies φ (fun H => Undist φ H ∧ ¬ VirtuallyFree H) H Δ₀ T d

/-- What the piece for Case B has to prove. -/
def GoalB : Prop :=
  CaseB.ChainStatement → CaseB.ExitStatement → CaseB.LineStatement → StatementB

end Et0l.Junction
