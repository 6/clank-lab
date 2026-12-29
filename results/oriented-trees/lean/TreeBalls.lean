import SplitTree

/-! The lead's rootExists and ball proofs, followed by their application
to bounded rootings. Extend two-sorted polymorphisms by first projection
on mixed inputs. On simultaneous steps, every side flips. -/
namespace Triad
variable {V : Type}

/-- A tree is used here via symmetry, the absence of squares, and
    the height of a rooting. A higher neighbor of a vertex has no
    other way down. -/
theorem rootExists (E : V → V → Prop) (h : V → V → V)
    (symm : ∀ {x y}, E x y → E y x)
    (noSquare : ∀ {a b c d}, E a b → E b c → E c d → E d a → a = c ∨ b = d)
    (level : V → Nat) (bound : Nat) (le : ∀ a, level a ≤ bound)
    (start : V) (rise : ∀ b, E start b → level start < level b)
    (down : ∀ {a b c}, E a b → E b c → level a < level b → a ≠ c → level b < level c)
    (idem : ∀ x, h x x = x)
    (parallel : ∀ {a b c d}, E a b → E c d → E (h a c) (h b d))
    (staggered : ∀ {a b c d}, E a b → E c b → E a d → E (h a c) (h b d)) :
    ∃ o, ∀ b d, E o b → E b d → h o d = o := by
  classical
  apply Classical.byContradiction
  intro hno
  have fail : ∀ a, ∃ b c, E a b ∧ E b c ∧ h a c ≠ a := by
    intro a
    apply Classical.byContradiction
    intro no
    apply hno
    refine ⟨a, ?_⟩
    intro b c ab bc
    exact Classical.byContradiction (fun bad => no ⟨b,c,ab,bc,bad⟩)
  -- A vertex without the root property points through its witness.
  have grow : ∀ n : Nat, ∃ a b c, E a b ∧ E b c ∧ h a c ≠ a ∧
      level a < level b ∧ n ≤ level b := by
    intro n
    induction n with
    | zero =>
        obtain ⟨b,c,ab,bc,bad⟩ := fail start
        exact ⟨start,b,c,ab,bc,bad,rise b ab,Nat.zero_le _⟩
    | succ n ih =>
        obtain ⟨a,b,c,ab,bc,err,up,k⟩ := ih
        obtain ⟨e,d,be,ed,bad⟩ := fail b
        have ne : a ≠ e := by
          intro ae
          subst e
          have fb : E (h a c) b := by simpa only [idem] using parallel ab (symm bc)
          have ag : E a (h b d) := by simpa only [idem] using parallel ab ed
          have fg := staggered ab (symm bc) ed
          exact (noSquare ab (symm fb) fg (symm ag)).elim
            (fun w => err w.symm) (fun w => bad w.symm)
        have up' := down ab be up ne
        exact ⟨b,e,d,be,ed,bad,up',by omega⟩
  obtain ⟨_,b,_,_,_,_,_,k⟩ := grow (bound+1)
  have := le b
  omega

inductive Steps (E : V → V → Prop) (x : V) : Nat → V → Prop
  | nil : Steps E x 0 x
  | next {k y z} : Steps E x k y → E y z → Steps E x (k+1) z

theorem ball (E : V → V → Prop) (h : V → V → V) (o : V)
    (parallel : ∀ {a b c d}, E a b → E c d → E (h a c) (h b d))
    (root : ∀ b d, E o b → E b d → h o d = o)
    {r x y} (first : Steps E o r x) (second : Steps E o (r+2) y) :
    Steps E o r (h x y) := by
  induction first generalizing y with
  | nil =>
    cases second with
    | next tail last =>
      cases tail with
      | next initial mid =>
        cases initial
        rw [root _ _ mid last]
        exact .nil
  | next prior e ih =>
    cases second with
    | next tail last => exact .next (ih tail) (parallel e last)

#print axioms rootExists
#print axioms ball
end Triad

namespace Triad.Tree
variable {H I : Type} {F : H → H → Prop} {o a b c d : H}

theorem noSquare (tree : Rooted F) (ab : F a b) (bc : F b c) (cd : F c d) (da : F d a) :
    a = c ∨ b = d := by
  obtain ⟨R⟩ := tree a
  by_cases h : a = c
  · exact .inl h
  have up := (R.direction bc).resolve_right (fun e => h ((R.fromRoot ab).parent e))
  have down := (R.direction cd).resolve_left (fun e => h ((R.fromRoot (R.symm da)).parent e))
  exact .inr (up.parent down)

structure TraceOp (F : H → H → Prop) (h : H → H → H) : Prop where
  idem : ∀ x, h x x = x
  parallel : ∀ {a b c d}, F a b → F c d → F (h a c) (h b d)
  staggered : ∀ {a b c d}, F a b → F c b → F a d → F (h a c) (h b d)

variable {h : H → H → H}

theorem TraceOp.center (W : TraceOp F h) (tree : Rooted F) (start : H) :
    ∃ o, ∀ b d, F o b → F b d → h o d = o := by
  obtain ⟨R⟩ := tree start
  refine rootExists F h R.symm (noSquare tree) R.depth R.bound R.le start
    (fun b e => by have := (R.fromRoot e).2; omega) ?_ W.idem W.parallel W.staggered
  intro a b c ab bc rise ne
  have up := (R.direction ab).resolve_right (fun f => by have := f.2; omega)
  have := ((R.direction bc).resolve_right (fun f => ne (up.parent f))).2
  omega

namespace Root
variable (T : Root F o)

theorem path (x) : Steps F o (T.depth x) x := by
  induction T.all x with
  | self => rw [T.zero]; exact .nil
  | step _ e ih => rw [e.2]; exact .next ih e.1

theorem least {n} (p : Steps F o n a) : T.depth a ≤ n := by
  induction p with
  | nil => rw [T.zero]; exact Nat.le_refl _
  | next _ e ih => rcases T.step e with h|h <;> omega

include T in
theorem pad {n} (p : Steps F o n a) (edge : F a b) : Steps F o (n+2) a :=
  .next (.next p edge) (T.symm edge)

theorem parity (color : H → Bool) (flip : ∀ {a b}, F a b → color a ≠ color b) (x) :
    T.depth x % 2 = if color x = color o then 0 else 1 := by
  induction T.all x with
  | self => simp [T.zero]
  | @step u v _ e ih =>
    have ne := flip e.1
    rw [e.2]
    cases hu : color u <;> cases hv : color v <;> cases ho : color o <;>
      simp [hu,hv,ho] at ne ih ⊢ <;> omega

theorem fill {n} (edge : F a b) (le : T.depth a ≤ n) (parity : T.depth a % 2 = n % 2) :
    Steps F o n a := by
  have aux (k) : Steps F o (T.depth a + 2*k) a := by
    induction k with
    | zero => exact T.path a
    | succ k ih =>
      rw [show T.depth a + 2*(k+1) = T.depth a + 2*k + 2 by omega]
      exact T.pad ih edge
  have eq : n = T.depth a + 2*((n - T.depth a)/2) := by omega
  exact eq.symm ▸ aux _
end Root

/- A family of solutions evaluated at a fixed extreme. The implication
below is the one-step absorption consequence of lift minimality.
The radius need not be a maximum. -/
def Shrink (F : H → H → Prop) (h : H → H → H) (x : I → H) :=
  ∀ o n, (∀ a b, Steps F o n a → Steps F o (n+2) b → Steps F o n (h a b)) →
    (∃ i, Steps F o n (x i)) → (∀ i, Steps F o (n+2) (x i)) → ∀ i, Steps F o n (x i)

theorem constant (W : TraceOp F h) (T : Root F o)
    (center : ∀ b d, F o b → F b d → h o d = o)
    (color : H → Bool) (flip : ∀ {a b}, F a b → color a ≠ color b)
    (x : I → H) (side : ∀ i j, color (x i) = color (x j))
    (adj : ∀ i, ∃ y, F (x i) y) (shrink : Shrink F h x) :
    ∀ i j, T.depth (x i) = T.depth (x j) := by
  have le (i j) : T.depth (x j) ≤ T.depth (x i) := by
    have descend (k n : Nat) (p : Steps F o n (x i))
        (bound : ∀ t, Steps F o (n+2*k) (x t)) : ∀ t, Steps F o n (x t) := by
      induction k generalizing n with
      | zero => exact bound
      | succ k ih =>
        apply shrink o n (fun _ _ => ball F h o W.parallel center) ⟨i,p⟩
        obtain ⟨_,edge⟩ := adj i
        apply ih _ (T.pad p edge)
        rw [show n+2+2*k = n+2*(k+1) by omega]
        exact bound
    apply T.least (descend T.bound _ (T.path _) ?_ j)
    intro t
    obtain ⟨y,e⟩ := adj t
    have eq : T.depth (x t) % 2 = T.depth (x i) % 2 := by
      rw [T.parity color flip,T.parity color flip,side t i]
    exact T.fill e (by have := T.le (x t); omega) (by omega)
  exact fun i j => Nat.le_antisymm (le j i) (le i j)

#print axioms TraceOp.center
#print axioms constant
end Triad.Tree
