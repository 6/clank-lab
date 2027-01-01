import Std

/-!
The group theory and the integer estimates used in the paper. The presentation of
the group of a torus knot with its longitude, van Kampen's theorem and all
geometry are outside these theorems.
-/
namespace ExoticK3

/-- A group: an associative product with a left identity and left inverses. -/
class Grp (G : Type u) extends Mul G, One G, Inv G where
  assoc : ∀ a b c : G, a*b*c = a*(b*c)
  one_mul : ∀ a : G, 1*a = a
  inv_mul : ∀ a : G, a⁻¹*a = 1

variable {G : Type u} [Grp G]

theorem mul_inv (a : G) : a*a⁻¹ = 1 := by
  have h : (a⁻¹)⁻¹*(a⁻¹*(a*a⁻¹)) = (a⁻¹)⁻¹*a⁻¹ := by
    rw [← Grp.assoc a⁻¹ a a⁻¹, Grp.inv_mul, Grp.one_mul]
  rw [← Grp.assoc, Grp.inv_mul, Grp.one_mul] at h
  exact h

theorem mul_one (a : G) : a*1 = a := by
  rw [← Grp.inv_mul a, ← Grp.assoc, mul_inv, Grp.one_mul]

theorem cancel {a b c : G} (h : a*b = a*c) : b = c := by
  have := congrArg (a⁻¹ * ·) h
  simpa only [← Grp.assoc, Grp.inv_mul, Grp.one_mul] using this

theorem eq_one_of_inv {a : G} (h : a⁻¹ = 1) : a = 1 := by
  have := mul_inv a
  rwa [h, mul_one] at this

theorem inv_one : (1 : G)⁻¹ = 1 := by
  have := mul_inv (1 : G)
  rwa [Grp.one_mul] at this

/-- `alt n u v` is the word `u v u ...` with `n` letters. -/
def alt : Nat → G → G → G
  | 0, _, _ => 1
  | n+1, u, v => u * alt n v u

/-- `pow c n` is the `n`-th power. -/
def pow (c : G) : Nat → G
  | 0 => 1
  | n+1 => c * pow c n

/-- An even alternating word ends in its second letter, an odd one in its first. -/
theorem alt_end (g : Nat) : ∀ u v : G,
    alt (2*g+1) u v = alt (2*g) u v * u ∧ alt (2*g+2) u v = alt (2*g+1) u v * v := by
  induction g with
  | zero => intro u v; simp [alt, Grp.one_mul, mul_one]
  | succ g ih =>
    intro u v
    have h1 : alt (2*(g+1)+1) u v = alt (2*(g+1)) u v * u := by
      show u * alt (2*g+2) v u = u * alt (2*g+1) v u * u
      rw [(ih v u).2, Grp.assoc]
    refine ⟨h1, ?_⟩
    show u * alt (2*(g+1)+1) v u = u * alt (2*g+2) v u * v
    have h2 : alt (2*(g+1)+1) v u = alt (2*g+2) v u * v := by
      show v * alt (2*g+2) u v = v * alt (2*g+1) u v * v
      rw [(ih u v).2, Grp.assoc]
    rw [h2, Grp.assoc]

theorem comm_mul {c a b : G} (ha : c*a = a*c) (hb : c*b = b*c) : c*(a*b) = a*b*c := by
  rw [← Grp.assoc, ha, Grp.assoc, hb, Grp.assoc]

theorem comm_alt {c : G} (n : Nat) : ∀ {u v : G}, c*u = u*c → c*v = v*c →
    c * alt n u v = alt n u v * c := by
  induction n with
  | zero => intro u v _ _; simp [alt, Grp.one_mul, mul_one]
  | succ n ih => intro u v hu hv; exact comm_mul hu (ih hv hu)

theorem comm_pow {c a : G} (h : c*a = a*c) (n : Nat) : pow c n * a = a * pow c n := by
  induction n with
  | zero => simp [pow, Grp.one_mul, mul_one]
  | succ n ih => show c * pow c n * a = a * (c * pow c n); rw [Grp.assoc, ih, ← Grp.assoc, h, Grp.assoc]

/-- The square of an odd alternating word, if both letters have the same square `c`. -/
theorem palindrome {c : G} (g : Nat) : ∀ {u v : G}, u*u = c → v*v = c →
    alt (2*g+1) u v * alt (2*g+1) u v = pow c (2*g+1) := by
  induction g with
  | zero => intro u v hu _; simp [alt, pow, mul_one, hu]
  | succ g ih =>
    intro u v hu hv
    have cu : c*u = u*c := by rw [← hu, Grp.assoc]
    have cv : c*v = v*c := by rw [← hv, Grp.assoc]
    have shape : alt (2*(g+1)+1) u v = u * (alt (2*g+1) v u * u) := by
      show u * alt (2*g+2) v u = _
      rw [(alt_end g v u).2]
    let m := alt (2*g+1) v u
    have hm : m*m = pow c (2*g+1) := ih hv hu
    have cm : c*m = m*c := comm_alt _ cv cu
    rw [shape]
    show u*(m*u)*(u*(m*u)) = c*(c*pow c (2*g+1))
    calc u*(m*u)*(u*(m*u)) = u*(m*((u*u)*(m*u))) := by simp only [Grp.assoc]
      _ = u*(m*((c*m)*u)) := by rw [hu, Grp.assoc]
      _ = u*((m*m)*(c*u)) := by rw [cm]; simp only [Grp.assoc]
      _ = u*(pow c (2*g+1)*(c*u)) := by rw [hm]
      _ = u*((c*u)*pow c (2*g+1)) := by
            rw [comm_pow (comm_mul rfl cu)]
      _ = (u*c*u)*pow c (2*g+1) := by simp only [Grp.assoc]
      _ = c*(c*pow c (2*g+1)) := by rw [← cu, Grp.assoc c u u, hu, Grp.assoc]

/-- The longitude dies when the square of the meridian is central in the group of `T(2,2g+1)`.
The hypothesis `lam` says that `lambda = W^2 u^(-2q)`. -/
theorem longitude (g : Nat) {u v l : G}
    (knot : alt (2*g+1) u v = alt (2*g+1) v u)
    (lam : l * pow (u*u) (2*g+1) = alt (2*g+1) u v * alt (2*g+1) u v)
    (central : u*u*v = v*(u*u)) : l = 1 := by
  have cu : u*u*u = u*(u*u) := Grp.assoc u u u
  let w := alt (2*g+1) u v
  have conj : u*w = w*v := by
    have h : w = alt (2*g) v u * v := knot.trans (alt_end g v u).1
    have h' : w = u * alt (2*g) v u := rfl
    calc u*w = u*(alt (2*g) v u * v) := by rw [← h]
      _ = w*v := by rw [← Grp.assoc, ← h']
  have cw : u*u*w = w*(u*u) := comm_alt _ cu central
  have sq : v*v = u*u := by
    apply cancel (a := w)
    calc w*(v*v) = u*w*v := by rw [← Grp.assoc, conj]
      _ = u*(u*w) := by rw [Grp.assoc, conj]
      _ = w*(u*u) := by rw [← Grp.assoc]; exact cw
  have hw : w*w = pow (u*u) (2*g+1) := palindrome g rfl sq
  have : l * pow (u*u) (2*g+1) = 1 * pow (u*u) (2*g+1) := by rw [lam, Grp.one_mul]; exact hw
  have e := congrArg (· * (pow (u*u) (2*g+1))⁻¹) this
  simpa only [Grp.assoc, mul_inv, mul_one] using e

/-- `x` is `y` or its inverse. -/
def Signed (x y : G) : Prop := x = y ∨ x = y⁻¹

theorem signed_one {x y : G} (h : Signed x y) (hx : x = 1) : y = 1 := by
  rcases h with h | h
  · exact h.symm.trans hx
  · exact eq_one_of_inv (h.symm.trans hx)

theorem inv_comm {a b : G} (h : a*b = b*a) : a⁻¹*b = b*a⁻¹ := by
  apply cancel (a := a)
  rw [← Grp.assoc, mul_inv, Grp.one_mul, ← Grp.assoc, h, Grp.assoc, mul_inv, mul_one]

theorem inv_sq (a : G) : a⁻¹*a⁻¹ = (a*a)⁻¹ := by
  apply cancel (a := a*a)
  rw [mul_inv, Grp.assoc, ← Grp.assoc a a⁻¹ a⁻¹, mul_inv, Grp.one_mul, mul_inv]

/-- The square of `x` or of its inverse commutes with what the square of `x` commutes with. -/
theorem signed_sq {a b t : G} (h : Signed a b) (c : b*b*t = t*(b*b)) : a*a*t = t*(a*a) := by
  rcases h with h | h
  · rw [h]; exact c
  · rw [h, inv_sq]; exact inv_comm c

/-- One piece, glued to a boundary torus with loops `p`, `A`, `L`. The circle of the piece is
`L A^2` or `L A^(-2)`. If `L = 1`, then `p = 1`. -/
theorem piece (g : Nat) {p A L B S u v l : G}
    (knot : alt (2*g+1) u v = alt (2*g+1) v u)
    (lam : l * pow (u*u) (2*g+1) = alt (2*g+1) u v * alt (2*g+1) u v)
    (glueL : Signed l p) (glueM : Signed u A)
    (mix : Signed B A) (circle : S = L*(B*B)) (commV : S*v = v*S)
    (dead : L = 1) : p = 1 := by
  have hS : S = B*B := by rw [circle, dead, Grp.one_mul]
  have hB : B*B*v = v*(B*B) := by rw [← hS]; exact commV
  have hA : A*A*v = v*(A*A) := by
    rcases mix with h | h
    · rw [← h]; exact hB
    · rw [h, inv_sq] at hB
      have := inv_comm hB
      have twice : ((A*A)⁻¹)⁻¹ = A*A := by
        apply cancel (a := (A*A)⁻¹)
        rw [mul_inv, Grp.inv_mul]
      rwa [twice] at this
  exact signed_one glueL (longitude g knot lam (signed_sq glueM hA))

/-- The group form of the local lemma, for every `q = 2g+1` and all signs. If `a'` and `L` die, then all
generators of the group of `R'` die: the loops of `N'` and both knot groups with their circles. -/
theorem localLemma (g : Nat) {p p' A L a z : G} {B S u v l B' S' u' v' l' : G}
    (fiber : ∃ e, Signed e z ∧ a = A*e) (disk : z = p*p')
    (knot : alt (2*g+1) u v = alt (2*g+1) v u)
    (lam : l * pow (u*u) (2*g+1) = alt (2*g+1) u v * alt (2*g+1) u v)
    (glueL : Signed l p) (glueM : Signed u A)
    (mix : Signed B A) (circle : S = L*(B*B)) (commV : S*v = v*S)
    (knot' : alt (2*g+1) u' v' = alt (2*g+1) v' u')
    (lam' : l' * pow (u'*u') (2*g+1) = alt (2*g+1) u' v' * alt (2*g+1) u' v')
    (glueL' : Signed l' p') (glueM' : Signed u' A)
    (mix' : Signed B' A) (circle' : S' = L*(B'*B')) (commV' : S'*v' = v'*S')
    (deadA : a = 1) (deadL : L = 1) :
    p = 1 ∧ p' = 1 ∧ A = 1 ∧ u = 1 ∧ v = 1 ∧ S = 1 ∧ u' = 1 ∧ v' = 1 ∧ S' = 1 := by
  have hp : p = 1 := piece g knot lam glueL glueM mix circle commV deadL
  have hp' : p' = 1 := piece g knot' lam' glueL' glueM' mix' circle' commV' deadL
  have hz : z = 1 := by rw [disk, hp, hp', Grp.one_mul]
  have one {x y : G} (h : Signed x y) (hy : y = 1) : x = 1 := by
    rcases h with h | h
    · exact h.trans hy
    · rw [h, hy, inv_one]
  have hA : A = 1 := by
    obtain ⟨e, he, h⟩ := fiber
    rw [one he hz, mul_one] at h
    exact h.symm.trans deadA
  have hS {B S : G} (m : Signed B A) (c : S = L*(B*B)) : S = 1 := by
    rw [c, deadL, one m hA, Grp.one_mul, Grp.one_mul]
  have hv {u v : G} (k : alt (2*g+1) u v = alt (2*g+1) v u) (hu : u = 1) : v = 1 := by
    have h1 : u * alt (2*g+1) u v = alt (2*g+1) u v * v := by
      calc u * alt (2*g+1) u v = u*(alt (2*g) v u * v) := by rw [k, (alt_end g v u).1]
        _ = u * alt (2*g) v u * v := (Grp.assoc _ _ _).symm
    rw [hu, Grp.one_mul] at h1
    apply cancel (a := alt (2*g+1) 1 v)
    rw [mul_one]
    exact h1.symm
  have hu := one glueM hA
  have hu' := one glueM' hA
  exact ⟨hp, hp', hA, hu, hv knot hu, hS mix circle, hu', hv knot' hu', hS mix' circle'⟩

/-!
Positions. Lengths are integers in a common unit, `H` is `pi` and `r` is the radius. On a straight segment
to a singular fiber a coordinate is `x` plus a multiple of `H`, with `|x| ≤ d`.
-/

theorem multiple {n H : Int} (h : 0 < H) (hn : n ≠ 0) : H ≤ n*H ∨ n*H ≤ -H := by
  rcases Int.lt_or_gt_of_ne hn with h1 | h1
  · right
    have := Int.mul_le_mul_of_nonneg_right (show n ≤ -1 by omega) (Int.le_of_lt h)
    omega
  · left
    have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ n by omega) (Int.le_of_lt h)
    omega

/-- The segment keeps more than `2r` away from another family with larger value `d'`. -/
theorem awayOther {H d d' r x e n : Int} (hx : -d ≤ x ∧ x ≤ d) (he : e = 1 ∨ e = -1)
    (gap : 4*r < d'-d) (half : 2*d' < H) (hd : 0 < d) (hr : 0 < r) :
    2*r < x-(e*d'+n*H) ∨ x-(e*d'+n*H) < -(2*r) := by
  by_cases hn : n = 0
  · subst hn; rcases he with h | h <;> subst h <;> omega
  · rcases multiple (show 0 < H by omega) hn with h | h <;>
      rcases he with h' | h' <;> subst h' <;> omega

/-- The segment keeps more than `2r` away from the other tori of its own family. The two coordinates of the
moving torus are `s e d` and `s e f`, here `x` and `y`, up to multiples of `H`. -/
theorem awayOwn {H d f r x y e n m : Int} (he : e = 1 ∨ e = -1)
    (hx : 0 ≤ e*x ∧ e*x ≤ d) (hy : 0 ≤ e*y ∧ e*y ≤ f)
    (hd : 4*r < d) (_hf : 4*r < f) (halfd : 8*r < H-2*d) (halff : 8*r < H-2*f) (hr : 0 < r)
    (e' : Int) (he' : e' = 1 ∨ e' = -1) (other : ¬(e' = e ∧ n = 0 ∧ m = 0)) :
    (2*r < x-(e'*d+n*H) ∨ x-(e'*d+n*H) < -(2*r)) ∨
    (2*r < y-(e'*f+m*H) ∨ y-(e'*f+m*H) < -(2*r)) := by
  have hH : 0 < H := by omega
  by_cases hn : n = 0
  · by_cases hm : m = 0
    · left; subst hn; rcases he with h | h <;> rcases he' with h' | h' <;> subst h <;> subst h' <;> omega
    · right
      rcases multiple hH hm with h | h <;> rcases he with h1 | h1 <;> rcases he' with h2 | h2 <;>
        subst h1 <;> subst h2 <;> omega
  · left
    rcases multiple hH hn with h | h <;> rcases he with h1 | h1 <;> rcases he' with h2 | h2 <;>
      subst h1 <;> subst h2 <;> omega

/-- A basic class `b` satisfies `|b1 c1 + b2 c2 + b3 c3| ≤ k(|c1|+|c2|+|c3|)` for all nonzero `c`. Then its first
coefficient is at most `k` in size. -/
theorem coefficient {b1 b2 b3 k : Int}
    (bound : ∀ c1 c2 c3 : Int, c1 ≠ 0 → c2 ≠ 0 → c3 ≠ 0 →
      b1*c1+b2*c2+b3*c3 ≤ k*(c1.natAbs+c2.natAbs+c3.natAbs)) : b1 ≤ k ∧ -k ≤ b1 := by
  -- Signs of c2, c3 can be chosen, so the two small terms are not negative.
  have key (s : Int) (hs : s = 1 ∨ s = -1) : s*b1 ≤ k := by
    apply Int.not_lt.mp
    intro h
    let N : Int := 2*k.natAbs+1
    have hN : 0 < N := by omega
    have test (t t' : Int) (ht : t = 1 ∨ t = -1) (ht' : t' = 1 ∨ t' = -1) (h2 : 0 ≤ t*b2) (h3 : 0 ≤ t'*b3) : False := by
      have b := bound (s*N) t t' (by rcases hs with h|h <;> subst h <;> omega) (by omega) (by omega)
      have a1 : ((s*N).natAbs : Int) = N := by rcases hs with h|h <;> subst h <;> omega
      have a2 : (t.natAbs : Int) = 1 := by omega
      have a3 : (t'.natAbs : Int) = 1 := by omega
      rw [a1, a2, a3] at b
      have e1 : b1*(s*N) = (s*b1)*N := by grind
      have e2 : b2*t = t*b2 := Int.mul_comm _ _
      have e3 : b3*t' = t'*b3 := Int.mul_comm _ _
      have e4 : k*(N+1+1) = k*N+2*k := by grind
      have e5 : (k+1)*N ≤ (s*b1)*N := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      have e6 : (k+1)*N = k*N+N := by grind
      omega
    rcases Int.le_total 0 b2 with h2 | h2 <;> rcases Int.le_total 0 b3 with h3 | h3
    · exact test 1 1 (.inl rfl) (.inl rfl) (by omega) (by omega)
    · exact test 1 (-1) (.inl rfl) (.inr rfl) (by omega) (by omega)
    · exact test (-1) 1 (.inr rfl) (.inl rfl) (by omega) (by omega)
    · exact test (-1) (-1) (.inr rfl) (.inr rfl) (by omega) (by omega)
  have h1 := key 1 (.inl rfl)
  have h2 := key (-1) (.inr rfl)
  omega

end ExoticK3
