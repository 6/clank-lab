import Std

namespace CoinMoving

universe u
variable {P : Type u}

abbrev Sites (P : Type u) := P → Prop

/-- A legal lift and landing. The two witnesses are both present after the lift. -/
structure Move (adj : P → P → Prop) (S T : Sites P) (src dst : P) : Prop where
  source : S src
  vacant : ¬ S dst
  image : ∀ x, T x ↔ x = dst ∨ (S x ∧ x ≠ src)
  supports : ∃ a b, a ≠ b ∧ adj dst a ∧ adj dst b ∧ S a ∧ S b ∧ a ≠ src ∧ b ≠ src

inductive Play (adj : P → P → Prop) (start : Sites P) : Nat → Sites P → Prop
  | nil : Play adj start 0 start
  | snoc {n S T src dst} : Play adj start n S → Move adj S T src dst → Play adj start (n+1) T

/-- Reverse chronological order. Each new vertex attaches to an earlier one. -/
inductive Rooted (adj : P → P → Prop) (seed : P) : List P → Prop
  | base : Rooted adj seed [seed]
  | attach {p ps} : Rooted adj seed ps → p ∉ ps →
      (∃ q ∈ ps, adj p q) → Rooted adj seed (p :: ps)

def Covers (zone S : Sites P) (xs : List P) : Prop :=
  ∀ x, S x → zone x → x ∈ xs

private theorem retain {adj : P → P → Prop} {S T Z : Sites P} {src dst : P} {xs : List P}
    (h : Move adj S T src dst) (old : Covers Z S xs) (land : Z dst → dst ∈ xs) :
    Covers Z T xs := by
  intro x hx hz
  rcases (h.image x).mp hx with e | prev
  · subst x
    exact land hz
  · exact old x prev.1 hz

private theorem extend {adj : P → P → Prop} {S T Z : Sites P} {src dst : P} {xs : List P}
    (h : Move adj S T src dst) (old : Covers Z S xs) : Covers Z T (dst :: xs) := by
  apply retain h
  · intro x hx hz
    exact List.mem_cons_of_mem _ (old x hx hz)
  · intro _
    exact List.mem_cons_self

/-- 'arena' is the union of the work box and the bank. 'work' means the sites off
the original scaffold in the work box. 'bank' means the initially empty bank targets.
The two geometric hypotheses concern individual grid neighbours, independently of play. -/
theorem firstArrival {adj : P → P → Prop} {arena work bank start finish : Sites P}
    {seed : P} {n : Nat}
    (closed : ∀ x a b, arena a → arena b → a ≠ b → adj x a → adj x b → arena x)
    (parent : ∀ x a b, work x → arena a → arena b → a ≠ b →
        adj x a → adj x b → work a ∨ work b)
    (disjoint : ∀ x, work x → ¬ bank x)
    (initial : ∀ x, start x → arena x)
    (seedOnly : ∀ x, start x → work x → x = seed)
    (noBank : ∀ x, start x → ¬ bank x)
    (play : Play adj start n finish) :
    (∀ x, finish x → arena x) ∧
    ∃ w b : List P, Rooted adj seed w ∧ b.Nodup ∧
      Covers work finish w ∧ Covers bank finish b ∧ w.length + b.length ≤ n + 1 := by
  classical
  induction play with
  | nil =>
    refine ⟨initial, [seed], [], .base, .nil, ?_, ?_, by simp⟩
    · intro x h hw
      simp [seedOnly x h hw]
    · intro x h hb
      exact (noBank x h hb).elim
  | @snoc k S T src dst _ step ih =>
    obtain ⟨inside, w, b, tree, distinct, wc, bc, budget⟩ := ih
    obtain ⟨a, c, ne, ha, hc, sa, sc, _, _⟩ := step.supports
    have dstIn := closed dst a c (inside a sa) (inside c sc) ne ha hc
    constructor
    · intro x hx
      rcases (step.image x).mp hx with e | prev
      · exact e ▸ dstIn
      · exact inside x prev.1
    · by_cases hw : work dst
      · have keepB := retain step bc (fun hb => (disjoint dst hw hb).elim)
        by_cases seen : dst ∈ w
        · exact ⟨w, b, tree, distinct, retain step wc (fun _ => seen), keepB, by omega⟩
        · have edge : ∃ q ∈ w, adj dst q := by
            rcases parent dst a c hw (inside a sa) (inside c sc) ne ha hc with aw | cw
            · exact ⟨a, wc a sa aw, ha⟩
            · exact ⟨c, wc c sc cw, hc⟩
          exact ⟨dst :: w, b, tree.attach seen edge, distinct, extend step wc, keepB,
                 by simp only [List.length_cons]; omega⟩
      · have keepW := retain step wc (fun positive => (hw positive).elim)
        by_cases newBank : bank dst ∧ dst ∉ b
        · exact ⟨w, dst :: b, tree, List.nodup_cons.mpr ⟨newBank.2, distinct⟩,
                 keepW, extend step bc, by simp only [List.length_cons]; omega⟩
        · have keepB := retain step bc (fun hb => Classical.byContradiction (fun missed => newBank ⟨hb, missed⟩))
          exact ⟨w, b, tree, distinct, keepW, keepB, by omega⟩

/-- An additive error strictly smaller than one scaled edge preserves the decision. -/
theorem separated {L C D R K optimum : Nat} (gap : C < L)
    (lo : D + L * R ≤ optimum) (hi : optimum ≤ D + L * R + C) :
    optimum ≤ D + L * K + C ↔ R ≤ K := by
  constructor
  · intro deadline
    apply Classical.byContradiction
    intro bad
    have tooLong := Nat.mul_le_mul_left L (show K+1 ≤ R from by omega)
    rw [Nat.mul_succ] at tooLong
    omega
  · intro fits
    have := Nat.mul_le_mul_left L fits
    omega

#print axioms firstArrival
#print axioms separated
end CoinMoving
