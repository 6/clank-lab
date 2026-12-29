import Augment

namespace TwoAnchors
open Letter

/-- The two edges are unordered, as are their endpoints. -/
def XPair {V : Type} (C : Set (Set V) → Prop) (a x b y : V) : Prop :=
  C {{a,x},{b,y}}

variable {V : Type} {C : Set (Set V) → Prop} {a b x y : V}

theorem XPair.fst (p : XPair C a x b y) : XPair C x a b y := by
  unfold XPair at *
  rwa [Set.pair_comm x a]

theorem XPair.snd (p : XPair C a x b y) : XPair C a x y b := by
  unfold XPair at *
  rwa [Set.pair_comm y b]

theorem XPair.swap (p : XPair C a x b y) : XPair C b y a x := by
  unfold XPair at *
  rwa [Set.pair_comm ({b,y} : Set V) {a,x}]

/-- A four-point sign table whose indicated crossings avoid one
    configuration. Two stars cannot cross in a directed triangle. -/
structure TriangleRule (R : Ranks V) (t : Table V) (C : Set (Set V) → Prop) : Prop where
  four : ∀ {o i j k}, Apart o i j k →
    left (t o i j k) = (R.cmp o i j k == R.cmp i o j k) ∧
    mid (t o i j k) = (R.cmp o i j k == R.cmp j o i k) ∧
    right (t o i j k) = (R.cmp o i j k == R.cmp k o i j)
  read : ∀ {o i j k}, Apart o i j k →
    (t o i j k = A → XPair C o i j k) ∧
    (t o i j k = M → XPair C o j i k) ∧
    (t o i j k = Z → XPair C o k i j)
  exclude : ∀ {a b x y z}, XPair C a x b y → XPair C a y b z → ¬ XPair C a z b x

variable {R : Ranks V} {t : Table V} {o i j k l : V}

theorem TriangleRule.chart (r : TriangleRule R t C) : Chart R t := by
  refine ⟨r.four,?_⟩
  intro o i j k l h
  have p := r.read h.1.apart
  have q := r.read h.2.1.apart
  have s := r.read h.2.2.1.apart
  have u := r.read h.2.2.2.apart
  simp only [Word, ne_eq, Prod.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro ⟨_,b,c,d⟩
    exact r.exclude (q.1 b).swap.fst (s.2.1 c).swap.fst (u.1 d).swap.fst
  · rintro ⟨_,b,c,d⟩
    exact r.exclude (q.2.1 b).snd (s.1 c).snd (u.2.1 d).snd
  · rintro ⟨a,b,c,_⟩
    exact r.exclude (p.2.2 a) (q.2.1 b) (s.2.2 c)
  · rintro ⟨a,b,c,_⟩
    exact r.exclude (p.2.1 a).swap (q.2.2 b).swap (s.2.1 c).swap
  · rintro ⟨a,b,c,d⟩
    have ijkl : Apart i j k l :=
      ⟨h.1.ij,h.1.ik,h.2.1.ik,h.1.jk,h.2.1.jk,h.2.2.1.jk⟩
    have signs {i j k} (z : Tri R o i j k) :
        left (t o i j k) = R.cmp i o j k ∧ mid (t o i j k) = R.cmp j o i k ∧
        right (t o i j k) = R.cmp k o i j := by
      simpa [z.dir] using r.four z.apart
    have ep : fans Z Z A A =
        ⟨fanAt R i o j k l, fanAt R j o i k l, fanAt R k o i j l, fanAt R l o i j k⟩ := by
      rw [← a,← c]
      obtain ⟨v1,v2,v3⟩ := signs h.1
      obtain ⟨w1,w2,w3⟩ := signs h.2.1
      obtain ⟨x1,x2,x3⟩ := signs h.2.2.1
      obtain ⟨y1,y2,y3⟩ := signs h.2.2.2
      simp only [fans,fanAt,← v1,← v2,← v3,← w1,← w2,← w3,← x1,← x2,← x3,
        ← y1,← y2,← y3,a,b,c,d]
    have kind : (fans Z Z A A).kind = t i j k l := by
      obtain ⟨e,f,_⟩ := r.four ijkl
      rw [ep]
      simp only [Fans.kind,fanSign R i o j k l h.1.jk h.2.1.jk,
        fanSign R j o i k l h.1.ik h.2.1.ik,fanSign R k o i j l h.1.ij h.2.1.ik, ← e, ← f]
      cases t i j k l <;> rfl
    have midpair : XPair C i k j l := (r.read ijkl).2.1 kind.symm
    exact r.exclude (s.1 c).fst.snd midpair.snd (q.2.2 b).swap.snd

#print axioms TriangleRule.chart

/-- Every path has at most as many vertices as the ambient set. -/
theorem Path.size {S : Finset V} {w : ℕ → V} {m : ℕ} (p : Path S t w m) :
    m+1 ≤ S.card := by
  have bound : (Finset.range (m+1)).card ≤ S.card := by
    apply Finset.card_le_card_of_injOn w
    · intro i hi
      exact p.mem i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    · intro i hi j hj eq
      have il := Finset.mem_range.mp hi
      have jl := Finset.mem_range.mp hj
      rcases lt_trichotomy i j with lt|same|lt
      · exact (p.distinct _ _ lt (by omega) eq).elim
      · exact same
      · exact (p.distinct _ _ lt (by omega) eq.symm).elim
  rwa [Finset.card_range] at bound

/-- Any three vertices give a plane cycle. -/
theorem triangle_loop (S : Finset V) (t : Table V) (hn : 3 ≤ S.card) :
    ∃ w, Loop S t w 2 := by
  obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk⟩ := Finset.two_lt_card_iff.mp hn
  let w (a : ℕ) := if a = 0 then i else if a = 1 then j else k
  refine ⟨w,⟨?_,?_,?_⟩,le_rfl,?_⟩
  · intro a ha
    unfold w
    split_ifs <;> assumption
  · intro a b ab hb
    unfold w
    split_ifs <;> first | assumption | omega
  · intro a b ab hb
    omega
  · intro a ha h
    rcases show a = 0 ∨ a = 1 by omega with rfl|rfl
    · exact h.1.2.2.2.1 rfl
    · exact h.1.2.2.1 rfl

/-- The maxima are attained, and opening a longest loop gives a path. -/
theorem maxima (S : Finset V) (t : Table V) (hn : 3 ≤ S.card) :
    ∃ p c, (∃ w, Path S t w p) ∧ (∃ w, Loop S t w c) ∧
      PathCap S t (p+1) ∧ CycleCap S t (c+1) ∧ 2 ≤ c ∧ c ≤ p := by
  classical
  let paths (p : ℕ) := ∃ w, Path S t w p
  let loops (c : ℕ) := ∃ w, Loop S t w c
  obtain ⟨u,tri⟩ := triangle_loop S t hn
  have small : 2 ≤ S.card := by omega
  have path : paths 2 := ⟨u,tri.toPath⟩
  have loop : loops 2 := ⟨u,tri⟩
  let p := Nat.findGreatest paths S.card
  let c := Nat.findGreatest loops S.card
  have top : PathCap S t (p+1) := fun w m h =>
    Nat.succ_le_succ (Nat.le_findGreatest (Nat.le_of_succ_le h.size) (show paths m from ⟨w,h⟩))
  have cap : CycleCap S t (c+1) := fun w m h =>
    Nat.succ_le_succ (Nat.le_findGreatest (Nat.le_of_succ_le h.toPath.size)
      (show loops m from ⟨w,h⟩))
  obtain ⟨v,best⟩ : loops c := Nat.findGreatest_spec small loop
  exact ⟨p,c,Nat.findGreatest_spec small path,⟨v,best⟩,top,cap,best.len,
    Nat.le_of_succ_le_succ (top v c best.toPath)⟩

/-- Edge-count form of the path guarantee, including a power with
    coefficient one for every drawing on at least three vertices. -/
theorem edge_bound {n p : ℕ} (hp : 2 ≤ p) (h : n ≤ 2^137 * (p+1)^4) :
    n ≤ 2^141 * p^4 ∧ n ≤ p^145 := by
  have b := h.trans (Nat.mul_le_mul_left (2^137)
    (Nat.pow_le_pow_left (show p+1 ≤ 2*p by omega) 4))
  rw [Nat.mul_pow, ← Nat.mul_assoc, ← Nat.pow_add] at b
  exact ⟨b,b.trans ((Nat.mul_le_mul_right (p^4) (Nat.pow_le_pow_left hp 141)).trans_eq
    (Nat.pow_add p 141 4).symm)⟩

/-- All three bounds with witnesses, from the local geometric rules.
    Only the last implication uses the theorem on maximal plane subgraphs. -/
theorem TriangleRule.guarantees (S : Finset V) (hn : 3 ≤ S.card)
    (num : Numbered R S.card) (r : TriangleRule R t C) :
    ∃ p c, (∃ w, Path S t w p) ∧ (∃ w, Loop S t w c) ∧
      S.card ≤ 2^137 * (p+1)^4 ∧ S.card ≤ 2^137 * (c+1)^3 * (p+1) ∧
      S.card ≤ 2^141 * p^4 ∧ S.card ≤ p^145 ∧
      (MaximalPlaneTheorem S t → S.card ≤ 2^137 * (c+1)^5) := by
  obtain ⟨p,c,u,v,top,cap,hc,cp⟩ := maxima S t hn
  have h := path_bound S num r.chart (by omega) top
  have e := edge_bound (hc.trans cp) h
  exact ⟨p,c,u,v,h,tradeoff S num r.chart (by omega) (by omega) cap top,e.1,e.2,
    fun ext => cycle_bound S num r.chart ext (by omega) cap⟩

#print axioms TriangleRule.guarantees
end TwoAnchors
