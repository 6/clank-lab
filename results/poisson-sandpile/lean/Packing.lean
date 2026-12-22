import Std

/-!
Finite packing and competing maximal candidates in one repair pass.
The input mark predicate can be infinite. The separation threshold is r
(10 D in the pass), the hull merging threshold is R, and the cap is N.
-/
namespace Sandpile.Packing

abbrev Point (d : Nat) := Fin d → Int
abbrev Region (d : Nat) := Point d → Prop

variable {d r R N : Nat} {M A B : Region d} {x y : Point d}

/-- Closed sup ball. -/
def Near (s : Nat) (x y : Point d) : Prop :=
  ∀ i, x i ≤ y i + s ∧ y i ≤ x i + s

theorem Near.symm {s : Nat} (h : Near s x y) : Near s y x :=
  fun i => (h i).symm

theorem Near.add {s t : Nat} {z : Point d} (h : Near s x y) (k : Near t y z) :
    Near (s + t) x z := by
  intro i
  have := h i
  have := k i
  omega

theorem Near.mono {s t : Nat} (h : Near s x y) (hst : s ≤ t) : Near t x y := by
  intro i
  have := h i
  omega

/-- The bounding box. Endpoints may be witnessed by different points on each axis. -/
def Hull (A : Region d) (z : Point d) : Prop :=
  ∀ i, ∃ a b, A a ∧ A b ∧ a i ≤ z i ∧ z i ≤ b i

theorem inHull (hx : A x) : Hull A x := fun _ => ⟨x, x, hx, hx, Int.le_refl _, Int.le_refl _⟩

def Touch (R : Nat) (A B : Region d) : Prop :=
  ∃ u v, Hull A u ∧ Hull B v ∧ Near R u v

def Separated (r : Nat) (l : List (Point d)) : Prop :=
  l.Pairwise (fun a b => ¬ Near r a b)

def Fits (r N : Nat) (A : Region d) : Prop :=
  ∀ l : List (Point d), (∀ p ∈ l, A p) → Separated r l → l.length ≤ N

def join (A B : Region d) : Region d := fun p => A p ∨ B p

/-- Finite construction trees. Their supports are sets, so merges may overlap. -/
inductive Candidate (M : Region d) (r R N : Nat) : Region d → Prop where
  | single (p : Point d) (mark : M p) (pos : 0 < N) :
      Candidate M r R N (fun q => q = p)
  | merge {U V : Region d} (left : Candidate M r R N U) (right : Candidate M r R N V)
      (close : Touch R U V) (cap : Fits r N (join U V)) :
      Candidate M r R N (join U V)

theorem Candidate.support (h : Candidate M r R N A) :
    ∃ l : List (Point d), l ≠ [] ∧ (∀ p, A p ↔ p ∈ l) ∧ (∀ p ∈ l, M p) := by
  induction h with
  | single p hp _ => exact ⟨[p], by simp, by simp, by simpa⟩
  | merge _ _ _ _ ih ik =>
    obtain ⟨l, hl, el, ml⟩ := ih
    obtain ⟨k, _, ek, mk⟩ := ik
    refine ⟨l ++ k, by simp [hl], ?_, ?_⟩
    · intro p
      simp [join, el p, ek p]
    · intro p hp
      exact (List.mem_append.mp hp).elim (ml p) (mk p)

theorem Candidate.marked (h : Candidate M r R N A) (hx : A x) : M x := by
  obtain ⟨_, _, e, m⟩ := h.support
  exact m _ ((e _).mp hx)

theorem Candidate.fits (h : Candidate M r R N A) : Fits r N A := by
  cases h with
  | merge _ _ _ cap => exact cap
  | single p _ pos =>
    intro l hl hs
    match l with
    | [] => simp
    | [a] => exact pos
    | a :: b :: t =>
      have ha : a = p := hl a (by simp)
      have hb : b = p := hl b (by simp)
      have hf := (List.pairwise_cons.mp hs).1 b (by simp)
      subst a
      subst b
      exact False.elim (hf (by intro i; omega))

/-- If no coordinate lies in (a,a+R], every point is on the same side. -/
def NoGap (R : Nat) (A : Region d) : Prop :=
  ∀ i a, (∀ p, A p → p i ≤ a ∨ a + (R : Int) < p i) →
    (∀ p, A p → p i ≤ a) ∨ (∀ p, A p → a + (R : Int) < p i)

theorem Candidate.noGap (h : Candidate M r R N A) : NoGap R A := by
  induction h with
  | single p _ _ =>
    intro i a hcut
    rcases hcut p rfl with lo | hi
    · exact .inl (fun _ he => he.symm ▸ lo)
    · exact .inr (fun _ he => he.symm ▸ hi)
  | @merge U V _ _ close _ ih ik =>
    intro i a hcut
    obtain ⟨u,v,hu,hv,hn⟩ := close
    obtain ⟨u₁,u₂,hu₁,hu₂,lu,ru⟩ := hu i
    obtain ⟨v₁,v₂,hv₁,hv₂,lv,rv⟩ := hv i
    have := hn i
    rcases ih i a (fun p hp => hcut p (.inl hp)) with l | l <;>
      rcases ik i a (fun p hp => hcut p (.inr hp)) with k | k
    · exact .inl (fun p hp => hp.elim (l p) (k p))
    · have := l u₂ hu₂
      have := k v₁ hv₁
      omega
    · have := l u₁ hu₁
      have := k v₂ hv₂
      omega
    · exact .inr (fun p hp => hp.elim (l p) (k p))

theorem NoGap.step (h : NoGap R A) (hx : A x) (hy : A y) (i : Fin d)
    (far : x i + (r : Int) < y i) :
    ∃ z, A z ∧ x i + (r : Int) < z i ∧ z i ≤ x i + r + R := by
  apply Classical.byContradiction
  intro bad
  have cut : ∀ p, A p → p i ≤ x i + r ∨ x i + r + R < p i := by
    intro p hp
    by_cases h₁ : p i ≤ x i + r
    · exact .inl h₁
    · exact .inr (by
        have h₂ : ¬ p i ≤ x i + r + R := fun he => bad ⟨p,hp,by omega,he⟩
        omega)
  rcases h i _ cut with lo | hi
  · have := lo y hy
    omega
  · have := hi x hx
    omega

/-- Greedily step just beyond r on a single axis. Each step costs at most r+R.
A span too large for k intervals already supplies k+1 separated points. -/
theorem NoGap.packing (h : NoGap R A) (i : Fin d) (k : Nat)
    (hx : A x) (hy : A y)
    (long : x i + ((k * (r + R) : Nat) : Int) < y i + R) :
    ∃ l : List (Point d), l.length = k + 1 ∧
      (∀ p ∈ l, A p ∧ x i ≤ p i) ∧ Separated r l := by
  induction k generalizing x with
  | zero => exact ⟨[x], rfl, by simp [hx], by simp [Separated]⟩
  | succ k ih =>
    rw [Nat.succ_mul] at long
    obtain ⟨z,hz,gt,le⟩ := h.step (r := r) hx hy i (by omega)
    obtain ⟨l,hl,mem,sep⟩ := ih hz (by omega)
    refine ⟨x :: l, by simp [hl], ?_, List.pairwise_cons.mpr ⟨?_,sep⟩⟩
    · intro p hp
      rcases List.mem_cons.mp hp with eq | hm
      · subst p
        exact ⟨hx,Int.le_refl _⟩
      · have := mem p hm
        exact ⟨this.1,by omega⟩
    · intro p hp hn
      have := (mem p hp).2
      have := hn i
      omega

/-- Sharper than the covering estimate: r N + (N-1) R. -/
def span (r R N : Nat) : Nat := N * r + (N - 1) * R

theorem Candidate.projection (h : Candidate M r R N A) (hx : A x) (hy : A y)
    (i : Fin d) : y i ≤ x i + span r R N := by
  have hn : 0 < N := h.fits [x] (by simpa) (by simp [Separated])
  apply Classical.byContradiction
  intro bad
  have eq : N * (r + R) = span r R N + R := by
    unfold span
    rw [Nat.mul_add, Nat.add_assoc, ← Nat.succ_mul, show (N - 1).succ = N by omega]
  obtain ⟨l,hl,mem,sep⟩ := h.noGap.packing (r := r) i N hx hy (by rw [eq]; omega)
  have := h.fits l (fun p hp => (mem p hp).1) sep
  omega

theorem Candidate.diameter (h : Candidate M r R N A) (hx : Hull A x) (hy : Hull A y) :
    Near (span r R N) x y := by
  intro i
  obtain ⟨a,b,ha,hb,la,ub⟩ := hx i
  obtain ⟨c,e,hc,he,lc,ue⟩ := hy i
  have := h.projection hc hb i
  have := h.projection ha he i
  omega


private theorem uniformLength {α β : Type} (l : List α) (f : α → List β) (n : Nat)
    (hf : ∀ a, (f a).length = n) : (l.flatMap f).length = l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, ih, hf,
      Nat.succ_mul, Nat.add_comm n]

/-- Explicit enumeration of the integer box of radius s about x. -/
def box (s : Nat) : {d : Nat} → Point d → List (Point d)
  | 0, x => [x]
  | d+1, x =>
    (List.range (2*s+1)).flatMap fun (k : Nat) =>
      (box (d := d) s (fun i => x i.succ)).map fun y =>
        Fin.cases (motive := fun _ => Int) (x 0 - s + k) y

theorem box_length (s : Nat) (x : Point d) : (box s x).length = (2*s+1)^d := by
  induction d with
  | zero => simp [box]
  | succ d ih =>
    rw [box, uniformLength _ _ ((2*s+1)^d), List.length_range,
      Nat.pow_succ, Nat.mul_comm]
    intro a
    rw [List.length_map, ih]

theorem mem_box {s : Nat} : y ∈ box s x ↔ Near s x y := by
  induction d with
  | zero =>
    have e : y = x := funext fun i => Fin.elim0 i
    exact ⟨fun _ i => Fin.elim0 i, fun _ => by simp [box, e]⟩
  | succ d ih =>
    rw [box, List.mem_flatMap]
    constructor
    · rintro ⟨k,hk,hm⟩
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
      have hk' := List.mem_range.mp hk
      have hn := ih.mp hz
      intro i
      cases i using Fin.cases with
      | zero => simp only [Fin.cases_zero]; omega
      | succ j => simpa only [Fin.cases_succ] using hn j
    · intro hn
      have := hn 0
      refine ⟨(y 0 - x 0 + s).toNat, List.mem_range.mpr (by omega), List.mem_map.mpr ?_⟩
      refine ⟨fun j => y j.succ, ih.mpr (fun j => hn j.succ), ?_⟩
      funext i
      cases i using Fin.cases with
      | zero => simp only [Fin.cases_zero]; omega
      | succ j => simp only [Fin.cases_succ]

def Sub (A B : Region d) : Prop := ∀ p, A p → B p

theorem Sub.refl (A : Region d) : Sub A A := fun _ h => h

theorem Sub.trans {C : Region d} (h : Sub A B) (k : Sub B C) : Sub A C :=
  fun p hp => k p (h p hp)

theorem Sub.antisymm (h : Sub A B) (k : Sub B A) : A = B :=
  funext fun p => propext ⟨h p,k p⟩

def Maximal (M : Region d) (r R N : Nat) (A : Region d) : Prop :=
  Candidate M r R N A ∧ ∀ B, Candidate M r R N B → Sub A B → Sub B A

/-- Process each possible extra point once. At that step, include it in an
extension if possible. No later extension can introduce a skipped point. -/
private theorem maximalOn (l : List (Point d)) (h : Candidate M r R N A) :
    ∃ B, Candidate M r R N B ∧ Sub A B ∧
      ∀ C, Candidate M r R N C → Sub B C → ∀ p ∈ l, C p → B p := by
  induction l generalizing A with
  | nil => exact ⟨A, h, Sub.refl _, by simp⟩
  | cons p l ih =>
    by_cases can : ∃ U, Candidate M r R N U ∧ Sub A U ∧ U p
    · obtain ⟨U,hu,au,hp⟩ := can
      obtain ⟨V,hv,uv,hmax⟩ := ih hu
      refine ⟨V,hv,au.trans uv,?_⟩
      intro C hc vc q hq cq
      rcases List.mem_cons.mp hq with rfl | mem
      · exact uv _ hp
      · exact hmax C hc vc q mem cq
    · obtain ⟨V,hv,av,hmax⟩ := ih h
      refine ⟨V,hv,av,?_⟩
      intro C hc vc q hq cq
      rcases List.mem_cons.mp hq with rfl | mem
      · exact False.elim (can ⟨C,hc,av.trans vc,cq⟩)
      · exact hmax C hc vc q mem cq

theorem Candidate.extension (h : Candidate M r R N A) :
    ∃ B, Maximal M r R N B ∧ Sub A B := by
  obtain ⟨l,ne,eq,_⟩ := h.support
  cases l with
  | nil => exact False.elim (ne rfl)
  | cons p l =>
    have hp := (eq p).mpr (by simp)
    obtain ⟨V,hv,av,hmax⟩ := maximalOn (box (span r R N) p) h
    refine ⟨V,⟨hv,?_⟩,av⟩
    intro C hc vc q hq
    have cp := vc p (av p hp)
    exact hmax C hc vc q (mem_box.mpr (hc.diameter (inHull cp) (inHull hq))) hq

theorem marked_maximal (hx : M x) (pos : 0 < N) :
    ∃ A, Maximal M r R N A ∧ A x := by
  obtain ⟨A,hA,sub⟩ := (Candidate.single (r := r) (R := R) x hx pos).extension
  exact ⟨A,hA,sub x rfl⟩


def Isolated (M : Region d) (r R N : Nat) (A : Region d) : Prop :=
  Maximal M r R N A ∧ ∀ B, Maximal M r R N B → Touch R A B → A = B

/-- Input marks outside all isolated maximal candidates. -/
def Carried (M : Region d) (r R N : Nat) (x : Point d) : Prop :=
  M x ∧ ¬ ∃ A, Isolated M r R N A ∧ A x

theorem Carried.competitors (h : Carried M r R N x) (pos : 0 < N) :
    ∃ A B, Maximal M r R N A ∧ Maximal M r R N B ∧
      A x ∧ Touch R A B ∧ A ≠ B := by
  obtain ⟨U,hu,hx⟩ := marked_maximal (r := r) (R := R) h.1 pos
  apply Classical.byContradiction
  intro bad
  refine h.2 ⟨U,⟨hu,?_⟩,hx⟩
  intro V hv close
  exact Classical.byContradiction fun ne => bad ⟨U,V,hu,hv,hx,close,ne⟩

/-- Two distinct maximal candidates with nearby hulls fail the packing cap.
Only inclusion maximality is used. Neither disjointness nor uniqueness is needed. -/
theorem Maximal.overflow (ha : Maximal M r R N A) (hb : Maximal M r R N B)
    (close : Touch R A B) (ne : A ≠ B) : ¬ Fits r N (join A B) := by
  intro cap
  have merged := Candidate.merge ha.1 hb.1 close cap
  have toA := ha.2 _ merged (fun _ hp => .inl hp)
  have toB := hb.2 _ merged (fun _ hp => .inr hp)
  exact ne (Sub.antisymm (fun p hp => toB p (.inl hp)) (fun p hp => toA p (.inr hp)))

theorem overflow_list (bad : ¬ Fits r N A) :
    ∃ l : List (Point d), l.length = N+1 ∧ Separated r l ∧ ∀ p ∈ l, A p := by
  apply Classical.byContradiction
  intro none
  apply bad
  intro l mem sep
  apply Classical.byContradiction
  intro tooLong
  exact none ⟨l.take (N+1), List.length_take_of_le (by omega),
    List.Pairwise.take sep, fun p hp => mem p (List.mem_of_mem_take hp)⟩

theorem near_union (ha : Candidate M r R N A) (hb : Candidate M r R N B)
    (close : Touch R A B) (hx : A x) (hy : join A B y) :
    Near (2 * span r R N + R) x y := by
  rcases hy with ay | by'
  · exact (ha.diameter (inHull hx) (inHull ay)).mono (by omega)
  · obtain ⟨u,v,hu,hv,uv⟩ := close
    have xu := ha.diameter (inHull hx) hu
    have vy := hb.diameter hv (inHull by')
    exact ((xu.add uv).add vy).mono (by omega)

/-- A deterministic witness, before substituting the pass parameters. -/
theorem Carried.witness (h : Carried M r R N x) (pos : 0 < N) :
    ∃ l : List (Point d), l.length = N+1 ∧ Separated r l ∧
      ∀ p ∈ l, M p ∧ Near (2 * span r R N + R) x p := by
  obtain ⟨U,V,hu,hv,hx,close,ne⟩ := h.competitors pos
  obtain ⟨l,hl,sep,mem⟩ := overflow_list (hu.overflow hv close ne)
  refine ⟨l,hl,sep,?_⟩
  intro p hp
  have m := mem p hp
  exact ⟨m.elim hu.1.marked hv.1.marked, near_union hu.1 hv.1 close hx m⟩

def T (N R : Nat) := 3 * N * R

theorem span_le_cover {D : Nat} :
    span (10*D) R N ≤ 20*D*N + (N-1)*R := by
  have := Nat.mul_le_mul_right N (show 10*D ≤ 20*D by omega)
  unfold span
  rw [Nat.mul_comm N (10*D)]
  omega

theorem cover_le_T {D : Nat} (scale : 10*D ≤ R) :
    20*D*N + (N-1)*R ≤ T N R := by
  have h₁ := Nat.mul_le_mul_right N (show 20*D ≤ 2*R by omega)
  rw [Nat.mul_assoc 2 R N, Nat.mul_comm R N] at h₁
  have h₂ := Nat.mul_le_mul_right R (show N-1 ≤ N by omega)
  unfold T
  rw [Nat.mul_assoc 3 N R]
  omega

theorem pass_diameter {D : Nat} (scale : 10*D ≤ R)
    (h : Candidate M (10*D) R N A) (hx : Hull A x) (hy : Hull A y) :
    Near (T N R) x y :=
  (h.diameter hx hy).mono (Nat.le_trans span_le_cover (cover_le_T scale))

theorem pass_witness {D : Nat} (scale : 10*D ≤ R) (pos : 0 < N)
    (h : Carried M (10*D) R N x) :
    ∃ l : List (Point d), l.length = N+1 ∧ Separated (10*D) l ∧
      ∀ p ∈ l, M p ∧ Near (3 * T N R) x p := by
  obtain ⟨l,hl,sep,mem⟩ := h.witness pos
  have hspan := Nat.le_trans span_le_cover (cover_le_T (N := N) scale)
  have hr : R ≤ T N R := by
    have := Nat.mul_le_mul_right R (show 1 ≤ 3*N by omega)
    simpa [T] using this
  exact ⟨l,hl,sep,fun p hp => ⟨(mem p hp).1, (mem p hp).2.mono (by omega)⟩⟩


/-- All ordered k-tuples over a finite list, before imposing separation.
This list is independent of the marks. -/
def tuples (l : List (Point d)) : Nat → List (List (Point d))
  | 0 => [[]]
  | n+1 => l.flatMap fun p => (tuples l n).map (List.cons p)

theorem tuples_length (l : List (Point d)) (k : Nat) :
    (tuples l k).length = l.length ^ k := by
  induction k with
  | zero => simp [tuples]
  | succ k ih =>
    rw [tuples, uniformLength _ _ (l.length ^ k), Nat.pow_succ, Nat.mul_comm]
    intro p
    rw [List.length_map, ih]

theorem mem_tuples {l w : List (Point d)} {k : Nat} :
    w ∈ tuples l k ↔ w.length = k ∧ ∀ p ∈ w, p ∈ l := by
  induction k generalizing w with
  | zero =>
    cases w <;> simp [tuples]
  | succ k ih =>
    rw [tuples, List.mem_flatMap]
    constructor
    · rintro ⟨p,hp,hmem⟩
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hmem
      obtain ⟨len,mem⟩ := ih.mp ht
      exact ⟨by simp [len],fun a ha => (List.mem_cons.mp ha).elim (fun e => e ▸ hp) (mem a)⟩
    · rintro ⟨len,mem⟩
      cases w with
      | nil => simp at len
      | cons p t =>
        refine ⟨p,mem p (by simp),List.mem_map.mpr ⟨t,ih.mpr ⟨?_,?_⟩,rfl⟩⟩
        · simpa using len
        · exact fun q hq => mem q (List.mem_cons_of_mem _ hq)

/-- A mark-independent family for the union bound. Tuples failing separation
give empty events, or can be discarded before taking the union. -/
def tests (N R : Nat) (x : Point d) : List (List (Point d)) :=
  tuples (box (3 * T N R) x) N

theorem test_count (x : Point d) (pos : 0 < N) (rpos : 0 < R) :
    (tests N R x).length ≤ ((7 * T N R)^d)^N := by
  have tpos : 0 < T N R := Nat.mul_pos (Nat.mul_pos (by omega) pos) rpos
  rw [tests, tuples_length, box_length]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (by omega) d) N

theorem test_geometry {w : List (Point d)} :
    w ∈ tests N R x ↔ w.length = N ∧ ∀ p ∈ w, Near (3 * T N R) x p := by
  simp only [tests, mem_tuples, mem_box]

/-- Deterministic event inclusion. Each term tests N mutually separated inputs
at prescribed sites. No probabilistic assumptions enter this theorem. -/
theorem carried_subset_union {D : Nat} (scale : 10*D ≤ R) (pos : 0 < N)
    (h : Carried M (10*D) R N x) :
    ∃ w ∈ tests N R x, Separated (10*D) w ∧ ∀ p ∈ w, M p := by
  obtain ⟨l,hl,sep,mem⟩ := pass_witness scale pos h
  refine ⟨l.take N,test_geometry.mpr ⟨List.length_take_of_le (by omega),?_⟩,
    List.Pairwise.take sep,?_⟩
  · exact fun p hp => (mem p (List.mem_of_mem_take hp)).2
  · exact fun p hp => (mem p (List.mem_of_mem_take hp)).1


/-- The pass formula implies the sole scale comparison used above. -/
def passRadius (d D N Q : Nat) := 10^6 * d * D * N * Q

theorem pass_scale {D Q : Nat} (hd : 0 < d) (hn : 0 < N) (hq : 0 < Q) :
    10*D ≤ passRadius d D N Q := by
  have small : 10 ≤ 10^6 * d := by
    have := Nat.mul_le_mul_left (10^6) (show 1 ≤ d from hd)
    omega
  have grow (a b : Nat) (hb : 0 < b) : a ≤ a*b := by
    simpa using Nat.mul_le_mul_left a (show 1 ≤ b from hb)
  exact Nat.le_trans (Nat.mul_le_mul_right D small)
    (Nat.le_trans (grow _ N hn) (grow _ Q hq))

/-- One fixed list of separated tests works simultaneously for every input.
Specialized to the pass radius, with the precise count needed before applying
independence and the union bound. -/
theorem pass_tests (x : Point d) {D Q : Nat}
    (hd : 0 < d) (hD : 0 < D) (hn : 0 < N) (hq : 0 < Q) :
    let R := passRadius d D N Q
    ∃ family : List (List (Point d)),
      family.length ≤ ((7 * T N R)^d)^N ∧
      (∀ w ∈ family, w.length = N ∧ Separated (10*D) w ∧
        ∀ p ∈ w, Near (3 * T N R) x p) ∧
      (∀ marks : Region d, Carried marks (10*D) R N x →
        ∃ w ∈ family, ∀ p ∈ w, marks p) := by
  classical
  intro R
  have scale : 10*D ≤ R := pass_scale hd hn hq
  let keep := fun w : List (Point d) => decide (Separated (10*D) w)
  refine ⟨(tests N R x).filter keep, ?_, ?_, ?_⟩
  · exact Nat.le_trans (List.length_filter_le _ _) (test_count x hn (by omega))
  · intro w hw
    obtain ⟨mem,sep⟩ := List.mem_filter.mp hw
    obtain ⟨len,near⟩ := test_geometry.mp mem
    exact ⟨len,of_decide_eq_true sep,near⟩
  · intro marks h
    obtain ⟨w,mem,sep,all⟩ := carried_subset_union scale hn h
    exact ⟨w,List.mem_filter.mpr ⟨mem,decide_eq_true sep⟩,all⟩

end Sandpile.Packing
