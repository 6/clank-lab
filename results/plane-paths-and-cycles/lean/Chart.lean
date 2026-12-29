import Turn

namespace TwoAnchors
open Letter
variable {V : Type} {R : Ranks V} {o i j k l : V}

def Apart (o i j k : V) := o ≠ i ∧ o ≠ j ∧ o ≠ k ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k

abbrev Table (V : Type) := V → V → V → V → Letter
variable {t : Table V}

def Word (t : Table V) (o i j k l : V) :=
  (t o i j k, t o i j l, t o i k l, t o j k l)

/-- Local rotation axioms. The first rule is invariant under reversal.
    The five forbidden words are images of the first obstruction and its
    reflection. The letters have the meaning of an ordered four-set
    even when the three neighbors are in negative cyclic order. -/
structure Chart (R : Ranks V) (t : Table V) : Prop where
  four : ∀ {o i j k}, Apart o i j k →
    left (t o i j k) = (R.cmp o i j k == R.cmp i o j k) ∧
    mid (t o i j k) = (R.cmp o i j k == R.cmp j o i k) ∧
    right (t o i j k) = (R.cmp o i j k == R.cmp k o i j)
  five : ∀ {o i j k l}, Quad R o i j k l →
    Word t o i j k l ≠ (A,A,M,A) ∧ Word t o i j k l ≠ (Z,M,A,M) ∧
    Word t o i j k l ≠ (Z,M,Z,Z) ∧ Word t o i j k l ≠ (M,Z,M,A) ∧
    Word t o i j k l ≠ (Z,Z,A,A)

theorem Tri.apart (h : Tri R o i j k) : Apart o i j k :=
  ⟨h.oi,h.oj,h.ok,h.ij,h.ik,h.jk⟩

theorem Chart.signs (g : Chart R t) (h : Tri R o i j k) :
    left (t o i j k) = R.cmp i o j k ∧ mid (t o i j k) = R.cmp j o i k ∧
    right (t o i j k) = R.cmp k o i j := by
  simpa [h.dir] using g.four h.apart

def swapLast : Letter → Letter
  | O => O
  | A => A
  | M => Z
  | Z => M

def cycle : Letter → Letter
  | O => O
  | A => Z
  | M => A
  | Z => M

theorem unique_letter {a b : Letter} (l : left a = left b) (m : mid a = mid b) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

theorem Chart.permute (g : Chart R t) (h : Apart o i j k) :
    t o i k j = swapLast (t o i j k) ∧ t i o j k = swapLast (t o i j k) ∧
    t o j k i = cycle (t o i j k) ∧ t j k o i = t o i j k := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  have src := g.four ⟨a,b,c,d,e,f⟩
  have p := g.four (o := o) (i := i) (j := k) (k := j) ⟨a,c,b,e,d,f.symm⟩
  have q := g.four (o := i) (i := o) (j := j) (k := k) ⟨a.symm,d,e,b,c,f⟩
  have r := g.four (o := o) (i := j) (j := k) (k := i) ⟨b,c,a,f,d.symm,e.symm⟩
  have s := g.four (o := j) (i := k) (j := o) (k := i) ⟨f,b.symm,d.symm,c.symm,e.symm,a⟩
  have mir : left (swapLast (t o i j k)) = left (t o i j k) ∧
      mid (swapLast (t o i j k)) = !(right (t o i j k)) := by
    cases t o i j k <;> exact ⟨rfl,rfl⟩
  have rot : left (cycle (t o i j k)) = !(mid (t o i j k)) ∧
      mid (cycle (t o i j k)) = !(right (t o i j k)) := by
    cases t o i j k <;> exact ⟨rfl,rfl⟩
  have fwd (v x y z : V) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
      R.cmp v y z x = R.cmp v x y z := by
    rw [R.reverse v y xz, R.turn v xy.symm yz xz, Bool.not_not]
  rw [R.reverse o i f, R.reverse i o f] at p
  rw [R.turn j a.symm e c, R.turn k a.symm d b] at q
  rw [fwd o i j k d e f,R.reverse j o e,R.reverse k o d] at r
  rw [← fwd j k o i c.symm e.symm a, ← fwd k j o i b.symm d.symm a, fwd o i j k d e f, fwd i o j k b c f] at s
  generalize R.cmp o i j k = x, R.cmp i o j k = y,
    R.cmp j o i k = z, R.cmp k o i j = w at src p q r s
  refine ⟨unique_letter ?_ ?_,unique_letter ?_ ?_,unique_letter ?_ ?_,unique_letter ?_ ?_⟩
  all_goals
    simp only [mir.1,mir.2,rot.1,rot.2,src.1,src.2.1,src.2.2,p.1,p.2.1,q.1,q.2.1,
      r.1,r.2.1,s.1,s.2.1]
    all_goals cases x <;> cases y <;> cases z <;> cases w <;> first | rfl | skip
  all_goals
    cases hL : t o i j k <;> simp [hL,left,mid,right] at src
def Hit (t : Table V) (o i j k : V) := Apart o i j k ∧ t o i j k = A

theorem Apart.adj (h : Apart o i j k) : Apart i o j k :=
  ⟨h.1.symm,h.2.2.2.1,h.2.2.2.2.1,h.2.1,h.2.2.1,h.2.2.2.2.2⟩

theorem Apart.alt (h : Apart o i j k) : Apart j k o i :=
  ⟨h.2.2.2.2.2,h.2.1.symm,h.2.2.2.1.symm,h.2.2.1.symm,h.2.2.2.2.1.symm,h.1⟩

theorem Apart.endSwap (h : Apart o i j k) : Apart o i k j :=
  ⟨h.1,h.2.2.1,h.2.1,h.2.2.2.2.1,h.2.2.2.1,h.2.2.2.2.2.symm⟩

theorem Apart.shift (h : Apart o i j k) : Apart o j k i :=
  ⟨h.2.1,h.2.2.1,h.1,h.2.2.2.2.2,h.2.2.2.1.symm,h.2.2.2.2.1.symm⟩

theorem Chart.flip (g : Chart R t) : Hit t o i j k ↔ Hit t i o j k := by
  constructor
  · rintro ⟨h,he⟩
    exact ⟨h.adj,by rw [(g.permute h).2.1,he]; rfl⟩
  · rintro ⟨h,he⟩
    exact ⟨h.adj,by rw [(g.permute h).2.1,he]; rfl⟩

theorem Chart.switch (g : Chart R t) : Hit t o i j k ↔ Hit t j k o i := by
  constructor
  · rintro ⟨h,he⟩
    exact ⟨h.alt, (g.permute h).2.2.2.trans he⟩
  · rintro ⟨h,he⟩
    exact ⟨h.alt, (g.permute h).2.2.2.trans he⟩

theorem Chart.flipLast (g : Chart R t) : Hit t o i j k ↔ Hit t o i k j :=
  g.switch.trans (g.flip.trans g.switch)

theorem Chart.mHit (g : Chart R t) (h : Apart o i j k) :
    Hit t o j i k ↔ t o i j k = M := by
  rw [g.flipLast]
  have eq := (g.permute h).2.2.1
  unfold Hit
  rw [eq, and_iff_right h.shift]
  cases t o i j k <;> decide

theorem Chart.zHit (g : Chart R t) (h : Apart o i j k) :
    Hit t o k i j ↔ t o i j k = Z := by
  unfold Hit
  rw [(g.permute h.shift).2.2.1, (g.permute h).2.2.1, and_iff_right h.shift.shift]
  cases t o i j k <;> decide

theorem Chart.back (g : Chart R t) (h : Apart o i j k) :
    t k j i o = t o i j k := by
  rw [(g.permute h.alt.adj).1,(g.permute h.alt).2.1,(g.permute h).2.2.2]
  cases t o i j k <;> rfl

#print axioms Chart.back
end TwoAnchors
