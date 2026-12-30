import Eleven.Checker

namespace Eleven
open Rectangle

def Interval.has (p : Interval) (x : ℝ) := (p.lo : ℝ) ≤ x ∧ x ≤ p.hi
def Cell.has (p : Cell) (x y : ℝ) := p.x.has x ∧ p.y.has y

theorem span_sq {p q : Interval} {x y : ℝ} (hp : p.has x) (hq : q.has y) :
    (x-y)^2 ≤ (span p q : ℝ)^2 := by
  have h : p.hi ≤ span p q + q.lo := Nat.sub_le_iff_le_add.mp (le_max_left _ _)
  have k : q.hi ≤ span p q + p.lo := Nat.sub_le_iff_le_add.mp (le_max_right _ _)
  have a : (p.hi : ℝ) ≤ span p q + (q.lo : ℝ) := by exact_mod_cast h
  have b : (q.hi : ℝ) ≤ span p q + (p.lo : ℝ) := by exact_mod_cast k
  apply small_sq
  rw [abs_le]
  constructor <;> linarith only [a,b,hp.1,hp.2,hq.1,hq.2]

theorem cut {p q : Cell} {d : ℕ} {x y u w : ℝ} (hp : p.has x y) (hq : q.has u w)
    (hs : 100000000 ≤ (x-u)^2 + (y-w)^2) (hl : legal p q d = true) :
    (left p q d).has x y ∧ (right p q d).has u w := by
  obtain ⟨a,b⟩ := of_decide_eq_true hl
  have ha : (p.x.hi : ℝ) < (q.x.lo : ℝ) + d := by exact_mod_cast a
  have hb : (span p.y q.y : ℝ)^2 + (d : ℝ)^2 ≤ 100000000 := by exact_mod_cast b
  have t : x-u < d := by linarith only [hp.1.2,hq.1.1,ha]
  have g : x+d ≤ u := by
    by_contra! v
    linarith only [hs,hb,span_sq hp.2 hq.2,
      mul_pos (sub_pos.mpr t) (sub_pos.mpr v)]
  refine ⟨⟨⟨hp.1.1,?_⟩,hp.2⟩,⟨⟨?_,hq.1.2⟩,hq.2⟩⟩
  · change x ≤ (↑(min p.x.hi (q.x.hi-d)) : ℝ)
    have ed : d ≤ q.x.hi := by
      have : (d : ℝ) ≤ q.x.hi := by linarith only [hp.1.1,g,hq.1.2,Nat.cast_nonneg (α:=ℝ) p.x.lo]
      exact_mod_cast this
    rw [Nat.cast_min, Nat.cast_sub ed]
    exact le_min hp.1.2 (by linarith only [g,hq.1.2])
  · change (↑(max q.x.lo (p.x.lo+d)) : ℝ) ≤ u
    rw [Nat.cast_max,Nat.cast_add]
    exact max_le hq.1.1 (by linarith only [hp.1.1,g])

variable {a b : ℝ} (p : Box 11 a b) (e : Labels)

def Fits (s : State) := ∀ i, (s i).has (10000*p.x (e i)) (10000*p.y (e i))

theorem apart {i j : I} (h : i ≠ j) :
    100000000 ≤ (10000*p.x i-10000*p.x j)^2 + (10000*p.y i-10000*p.y j)^2 := by
  linarith only [p.sep i j h]

theorem step {s : State} {i j : I} {v : Bool} {d : ℕ} (f : Fits p e s)
    (h : valid s i j v d = true) : Fits p e (update s i j v d) := by
  obtain ⟨hn,hl⟩ := Bool.and_eq_true_iff.mp h
  have ne := of_decide_eq_true hn
  have hs := apart p (e.injective.ne ne)
  intro k
  unfold update
  cases v with
  | false =>
    obtain ⟨l,r⟩ := cut (f i) (f j) hs hl
    split
    · subst k; exact l
    split
    · subst k; exact r
    exact f k
  | true =>
    rw [add_comm] at hs
    have swap (m) : (turn true (s m)).has (10000*p.y (e m)) (10000*p.x (e m)) :=
      ⟨(f m).2,(f m).1⟩
    obtain ⟨l,r⟩ := cut (swap i) (swap j) hs hl
    split
    · subst k; exact ⟨l.2,l.1⟩
    split
    · subst k; exact ⟨r.2,r.1⟩
    exact f k

theorem replay {s : State} {done : State → Bool} {ns : List ℕ} (f : Fits p e s)
    (h : run done ns s = true) : ∃ t, Fits p e t ∧ done t = true := by
  induction ns generalizing s with
  | nil => exact ⟨s,f,h⟩
  | cons n ns ih =>
    rw [run] at h
    obtain ⟨ok,rest⟩ := Bool.and_eq_true_iff.mp h
    exact ih (step p e f ok) rest

theorem Interval.consistent {t : Interval} {x : ℝ} (hx : t.has x) : ¬ t.hi < t.lo := by
  have : (t.lo : ℝ) ≤ t.hi := hx.1.trans hx.2
  exact not_lt.mpr (by exact_mod_cast this)

theorem survives {r : Row} {h : Fin 12} (sol : Solved r) (f : Fits p e (start r h))
    (low : (r.l : ℝ) ≤ 10000*a) (high : 10000*a ≤ r.a)
    (top : 10000*b ≤ (↑(r.k*r.v) : ℝ)) :
    (h = 5 ∨ h = 6) ∧ Near p e := by
  obtain ⟨ns,hns⟩ := sol h
  obtain ⟨t,fit,ht⟩ := replay p e f hns
  unfold finish at ht
  split at ht
  · rename_i hr
    obtain ⟨hl,ha,hv,hole⟩ := hr
    rw [hl] at low
    rw [ha] at high
    norm_num at low high
    have vt : (↑(r.k*r.v) : ℝ) ≤ 30032 := by exact_mod_cast hv
    obtain ⟨wall,inside,order⟩ := of_decide_eq_true ht
    refine ⟨hole,by linarith,by linarith,by linarith,?_,?_,?_⟩
    · intro s j
      cases s
      · have ht : ((t (outer false j)).x.hi : ℝ) ≤ 100 := by exact_mod_cast (wall j).1
        change p.x _ ≤ _
        linarith only [ht,(fit (outer false j)).1.2]
      · have ht : (17230 : ℝ) ≤ (t (outer true j)).x.lo := by exact_mod_cast (wall j).2
        change a - p.x _ ≤ _
        linarith only [ht,high,(fit (outer true j)).1.1]
    · intro s j
      have l : ((t (outer s j.castSucc)).y.hi : ℝ) < (t (mid j)).y.lo := by
        exact_mod_cast (order s j).1
      have u : ((t (mid j)).y.hi : ℝ) < (t (outer s j.succ)).y.lo := by
        exact_mod_cast (order s j).2
      constructor
      · linarith only [l,(fit (outer s j.castSucc)).2.2,(fit (mid j)).2.1]
      · linarith only [u,(fit (mid j)).2.2,(fit (outer s j.succ)).2.1]
    · intro s j
      cases s
      · have ht : (100 : ℝ) ≤ (t (mid j)).x.lo := by exact_mod_cast (inside j).1
        change _ ≤ p.x _
        linarith only [ht,(fit (mid j)).1.1]
      · have ht : ((t (mid j)).x.hi : ℝ) ≤ 17200 := by exact_mod_cast (inside j).2
        change _ ≤ a - p.x _
        linarith only [ht,low,(fit (mid j)).1.2]
  · obtain ⟨i,bad⟩ := of_decide_eq_true ht
    exact (bad.elim (Interval.consistent (fit i).1) (Interval.consistent (fit i).2)).elim

end Eleven
