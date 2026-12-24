import Tour.Words

/-! Permutations of a finite set of words along edges, and how to join their cycles. -/
namespace Rows
set_option autoImplicit false
open Classical

/-- `f` permutes `S` with inverse `g`, moving along pairs related by `E`. -/
structure MvE (E : W → W → Prop) (S : W → Prop) (f g : W → W) : Prop where
  fS : ∀ ⦃x⦄, S x → S (f x)
  gS : ∀ ⦃x⦄, S x → S (g x)
  gf : ∀ ⦃x⦄, S x → g (f x) = x
  fg : ∀ ⦃x⦄, S x → f (g x) = x
  nb : ∀ ⦃x⦄, S x → E x (f x)

/-- The usual case: the pairs are the edges. -/
abbrev Mv := MvE Nb

/-- `p` is constant along `f`. -/
def Pure (S : W → Prop) (f : W → W) (p : W → Prop) := ∀ ⦃x⦄, S x → p (f x) = p x
/-- `f` has a single cycle on `S`. -/
def Conn (S : W → Prop) (f : W → W) :=
  ∀ p, Pure S f p → ∀ ⦃x y⦄, S x → S y → p x = p y
/-- Every cycle of `f` on `S` meets `R`. -/
def Meets (S : W → Prop) (f : W → W) (R : W → Prop) :=
  ∀ p, Pure S f p → (∀ r, S r → R r → p r) → ∀ ⦃x⦄, S x → p x

variable {E : W → W → Prop} {S : W → Prop} {f g : W → W}

theorem Mv.symm (h : Mv S f g) : Mv S g f :=
  ⟨h.gS, h.fS, h.fg, h.gf, fun x s => by have := h.nb (h.gS s); rw [h.fg s] at this; exact this.symm⟩
theorem MvE.inj (h : MvE E S f g) {x y : W} (sx : S x) (sy : S y) (e : f x = f y) : x = y := by
  rw [← h.gf sx, e, h.gf sy]
theorem Pure.symm (h : MvE E S f g) {p : W → Prop} (k : Pure S f p) : Pure S g p := by
  intro x s
  have := k (h.gS s); rw [h.fg s] at this; exact this.symm
theorem Pure.not {p : W → Prop} (k : Pure S f p) : Pure S f (fun x => ¬ p x) := by
  intro x s; simp only [k s]

theorem MvE.iter (h : MvE E S f g) {x : W} (s : S x) : ∀ i, S (f^[i] x)
  | 0 => s
  | i+1 => by rw [Function.iterate_succ_apply']; exact h.fS (h.iter s i)
theorem Pure.iter (h : MvE E S f g) {p : W → Prop} (k : Pure S f p) {x : W} (s : S x) :
    ∀ i, p (f^[i] x) = p x
  | 0 => rfl
  | i+1 => by rw [Function.iterate_succ_apply', k (h.iter s i), Pure.iter h k s i]
theorem MvE.back (h : MvE E S f g) {x : W} (s : S x) : ∀ i, g^[i] (f^[i] x) = x
  | 0 => rfl
  | i+1 => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', h.gf (h.iter s i), h.back s i]

theorem MvE.period (h : MvE E S f g) (fin : {x | S x}.Finite) {x : W} (s : S x) :
    ∃ L, 1 ≤ L ∧ f^[L] x = x := by
  have := fin.to_subtype
  obtain ⟨i, j, ne, e⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i : ℕ => (⟨f^[i] x, h.iter s i⟩ : {x | S x}))
  simp only [Subtype.mk.injEq] at e
  wlog lt : i < j generalizing i j
  · exact this j i ne.symm e.symm (by omega)
  refine ⟨j - i, by omega, ?_⟩
  have e' : f^[j] x = f^[i] (f^[j-i] x) := by
    rw [← Function.iterate_add_apply]; congr 1; omega
  have a := h.back s i
  have b := h.back (h.iter s (j-i)) i
  rw [← b, ← e', ← e, a]

/-- Walking forward from any word one reaches `R`. -/
theorem Meets.hit {R : W → Prop} (m : Meets S f R) (h : MvE E S f g) (fin : {x | S x}.Finite)
    {x : W} (s : S x) : ∃ i, R (f^[i] x) := by
  refine m (fun x => ∃ i, R (f^[i] x)) ?_ (fun r _ hr => ⟨0, hr⟩) s
  intro x s
  apply propext
  constructor
  · rintro ⟨i, hi⟩; exact ⟨i+1, by rwa [Function.iterate_succ_apply]⟩
  · rintro ⟨i, hi⟩
    cases i with
    | succ i => exact ⟨i, by rwa [Function.iterate_succ_apply] at hi⟩
    | zero =>
      obtain ⟨L, hL, e⟩ := h.period fin s
      refine ⟨L-1, ?_⟩
      rw [← Function.iterate_succ_apply, show (L-1).succ = L by omega, e]; exact hi
theorem Meets.symm {R : W → Prop} (m : Meets S f R) (h : Mv S f g) : Meets S g R :=
  fun p k r => m p (k.symm h.symm) r
theorem Conn.meets {R : W → Prop} (c : Conn S f) {r : W} (s : S r) (hr : R r) : Meets S f R :=
  fun p k a x sx => by rw [c p k sx s]; exact a r s hr

/-- Exchange the images of `a` and `c`. -/
def swp (f : W → W) (a c : W) : W → W := fun x => if x = a then f c else if x = c then f a else f x
def swpi (f g : W → W) (a c : W) : W → W :=
  fun x => if x = f c then a else if x = f a then c else g x

theorem swp_left (f : W → W) (a c : W) : swp f a c a = f c := by simp [swp]
theorem swp_right (f : W → W) (a c : W) : swp f a c c = f a := by
  unfold swp; split <;> simp_all
theorem swp_off (f : W → W) {a c x : W} (h : x ≠ a) (k : x ≠ c) : swp f a c x = f x := by
  simp [swp, h, k]

theorem swp_mv (h : MvE E S f g) {a c : W} (sa : S a) (sc : S c) (na : E a (f c)) (nc : E c (f a)) :
    MvE E S (swp f a c) (swpi f g a c) := by
  have I := fun {x y} => h.inj (x := x) (y := y)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x s; unfold swp; split_ifs <;> [exact h.fS sc; exact h.fS sa; exact h.fS s]
  · intro x s; unfold swpi; split_ifs <;> [exact sa; exact sc; exact h.gS s]
  · intro x s
    by_cases xa : x = a
    · subst xa; rw [swp_left]; simp [swpi]
    by_cases xc : x = c
    · subst xc; rw [swp_right]; unfold swpi
      split_ifs with e
      · exact absurd (I sa s e).symm xa
      · rfl
      · exact absurd rfl ‹_›
    · rw [swp_off f xa xc]; unfold swpi
      rw [ite_eq_right (fun e => xc (I s sc e)), ite_eq_right (fun e => xa (I s sa e)), h.gf s]
  · intro x s
    unfold swpi
    split_ifs with e e'
    · rw [swp_left, e]
    · rw [swp_right, e']
    · rw [swp_off, h.fg s]
      · intro z; exact e' (by rw [← z, h.fg s])
      · intro z; exact e (by rw [← z, h.fg s])
  · intro x s; unfold swp
    split_ifs with e e'
    · rw [e]; exact na
    · rw [e']; exact nc
    · exact h.nb s

theorem swp_pure {a c : W} {p : W → Prop} (sa : S a) (sc : S c) (k : Pure S (swp f a c) p)
    (e : p a = p c) : Pure S f p := by
  intro x s
  by_cases xa : x = a
  · rw [xa]; have := k sc; rw [swp_right] at this; rw [this, e]
  by_cases xc : x = c
  · rw [xc]; have := k sa; rw [swp_left] at this; rw [this, e]
  · have := k s; rwa [swp_off f xa xc] at this

/-- Two different cycles become one. -/
theorem swp_joins (h : MvE E S f g) (fin : {x | S x}.Finite) {a c : W} (sa : S a) (sc : S c)
    {p0 : W → Prop} (k0 : Pure S f p0) (ne : p0 a ≠ p0 c)
    {p : W → Prop} (k : Pure S (swp f a c) p) : p a = p c := by
  have key : ∀ p : W → Prop, Pure S (swp f a c) p → p a → p c := by
    intro p k pa
    by_contra pc
    have never : ∀ i, f^[i] (f c) ≠ a := by
      intro i e
      apply ne
      have := Pure.iter h k0 (h.fS sc) i
      rw [e, k0 sc] at this; exact this
    have all : ∀ i, p (f^[i] (f c)) := by
      intro i
      induction i with
      | zero => have := k sa; rw [swp_left] at this; rw [Function.iterate_zero, id, this]; exact pa
      | succ i ih =>
        have s := h.iter (h.fS sc) i
        have := k s
        rw [swp_off f (never i) (fun e => pc (by rw [← e]; exact ih))] at this
        rw [Function.iterate_succ_apply', this]; exact ih
    obtain ⟨L, hL, e⟩ := h.period fin sc
    apply pc
    have := all (L-1)
    rwa [← Function.iterate_succ_apply, show (L-1).succ = L by omega, e] at this
  apply propext
  refine ⟨key p k, fun pc => ?_⟩
  by_contra pa
  exact key _ k.not pa pc

/-- Join along one square, or do nothing if `a` and `c` already share a cycle. -/
theorem join (h : MvE E S f g) (fin : {x | S x}.Finite) {a c : W} (sa : S a) (sc : S c)
    (na : E a (f c)) (nc : E c (f a)) :
    ∃ f' g', MvE E S f' g' ∧ (f' = f ∨ f' = swp f a c) ∧
      ∀ p, Pure S f' p → Pure S f p ∧ p a = p c := by
  by_cases q : ∀ p, Pure S f p → p a = p c
  · exact ⟨f, g, h, .inl rfl, fun p k => ⟨k, q p k⟩⟩
  · push Not at q
    obtain ⟨p0, k0, ne⟩ := q
    refine ⟨_, _, swp_mv h sa sc na nc, .inr rfl, fun p k => ?_⟩
    have e := swp_joins h fin sa sc k0 ne k
    exact ⟨swp_pure sa sc k e, e⟩

/-- Where a permutation flips the first letter. -/
def St (S : W → Prop) (f : W → W) (v : W) := S v ∧ f v = fl v

/-- Join along a list of squares with distinct corners, none of whose sides flips letter one. -/
theorem joins (fin : {x | S x}.Finite) : ∀ (L : List (W × W)) {f g : W → W}, Mv S f g →
    (L.flatMap (fun q => [q.1, q.2])).Nodup →
    (∀ q ∈ L, S q.1 ∧ S q.2 ∧ Nb q.1 (f q.2) ∧ Nb q.2 (f q.1) ∧
      f q.1 ≠ fl q.1 ∧ f q.2 ≠ fl q.2 ∧ f q.2 ≠ fl q.1 ∧ f q.1 ≠ fl q.2) →
    ∃ f' g', Mv S f' g' ∧ (∀ x, (∀ q ∈ L, x ≠ q.1 ∧ x ≠ q.2) → f' x = f x) ∧
      (∀ v, St S f' v ↔ St S f v) ∧
      ∀ p, Pure S f' p → Pure S f p ∧ ∀ q ∈ L, p q.1 = p q.2
  | [], f, g, h, _, _ => ⟨f, g, h, fun _ _ => rfl, fun _ => Iff.rfl, fun p k => ⟨k, by simp⟩⟩
  | (a, c) :: L, f, g, h, nd, hyp => by
    obtain ⟨sa, sc, na, nc, u1, u2, u3, u4⟩ := hyp (a, c) (by simp)
    obtain ⟨f1, g1, h1, alt, con⟩ := join h fin sa sc na nc
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons, not_or] at nd
    have far : ∀ q ∈ L, (q.1 ≠ a ∧ q.1 ≠ c) ∧ (q.2 ≠ a ∧ q.2 ≠ c) := by
      intro q hq
      have m1 : q.1 ∈ L.flatMap (fun q => [q.1, q.2]) := List.mem_flatMap.mpr ⟨q, hq, by simp⟩
      have m2 : q.2 ∈ L.flatMap (fun q => [q.1, q.2]) := List.mem_flatMap.mpr ⟨q, hq, by simp⟩
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> intro e
      · exact nd.1.2 (e ▸ m1)
      · exact nd.2.1 (e ▸ m1)
      · exact nd.1.2 (e ▸ m2)
      · exact nd.2.1 (e ▸ m2)
    have off : ∀ x, x ≠ a → x ≠ c → f1 x = f x := by
      intro x u1 u2; rcases alt with rfl | rfl
      · rfl
      · exact swp_off f u1 u2
    obtain ⟨f', g', h', off', st', con'⟩ := joins fin L h1 nd.2.2 (by
      intro q hq
      obtain ⟨⟨a1, a2⟩, b1, b2⟩ := far q hq
      rw [off _ a1 a2, off _ b1 b2]
      exact hyp q (by simp [hq]))
    refine ⟨f', g', h', ?_, ?_, ?_⟩
    · intro x hx
      have := hx (a, c) (by simp)
      rw [off' x (fun q hq => hx q (by simp [hq])), off x this.1 this.2]
    · intro v
      rw [st' v]
      rcases alt with rfl | rfl
      · rfl
      · by_cases va : v = a
        · subst va; simp [St, swp_left, u1, u3]
        by_cases vc : v = c
        · subst vc; simp [St, swp_right, u2, u4]
        · simp [St, swp_off f va vc]
    · intro p k
      obtain ⟨k1, e1⟩ := con' p k
      obtain ⟨k2, e2⟩ := con p k1
      refine ⟨k2, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact e2
      · exact e1 q hq
end Rows
