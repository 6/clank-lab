import Flight.Separation
import NBody.NewtonOccupation

/-! # Finite termination of the restart procedure

The input concerns a single restart on a fixed regular path. The endpoint
alternative must have been ruled out on that path before applying this
argument. A restart exactly at an energy overshoot needs no extra ordinary
inequality at that point. -/

noncomputable section
namespace SixSeven.Flight
open NBody Set MeasureTheory
open scoped ENNReal

variable [Setting] {n r : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
  (v C L : ℝ) (q u : ℝ → Config (Fin n))

def energyStop (t : ℝ) : Prop :=
  ∃ i j, i ≠ j ∧ binding hm (q t) (u t) i j ≤ -(v^2)

def restart (t : ℝ) : Prop :=
  t = 0 ∨ ∃ d : Triple n, d.S hm (q t) = 2 * s n v ∧ d.Qge hm (q t) (qScale n v)

def regularPiece (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, Ordinary hm v (q t) (u t)

/-- Local alternatives. Only the incoming duration of one visit is needed.
No bound on the number of restarts or on the total variation is assumed. -/
def nextPiece : Prop :=
  ∀ a ∈ Ico 0 L, restart hm v q a →
    (∃ b ∈ Ico a L, energyStop hm v q u b ∧ (a < b → regularPiece hm v q u a b)) ∨
    (∃ b : Visit n, a ≤ b.entry ∧ b.exit < L ∧ regularPiece hm v q u a b.entry ∧
      VisitBounds hm v C q u b ∧ s n v ≤ C*v*(b.exit-b.entry))

variable {v C L q u}

private def startAt (a : ℝ) (V : Fin r → Visit n) : Fin (r+1) → ℝ :=
  Fin.cons a fun i => (V i).exit

omit [Setting] in
private lemma right_cons (V : Fin r → Visit n) (b : Visit n) (t : ℝ) :
    right (Fin.cons b V) t = Fin.cons b.entry (right V t) := by
  unfold right
  rw [Fin.cons_snoc_eq_snoc_cons]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

omit [Setting] in
private lemma start_cons (V : Fin r → Visit n) (b : Visit n) (a : ℝ) :
    startAt a (Fin.cons b V) = Fin.cons a (startAt b.exit V) := by
  unfold startAt
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

private structure Pieces (v C L : ℝ) (q u : ℝ → Config (Fin n))
    (a stop : ℝ) (V : Fin r → Visit n) : Prop where
  ends : stop ∈ Ico a L
  stopped : energyStop hm v q u stop
  order : ∀ i, startAt a V i ≤ right V stop i
  gaps : ∀ i, startAt a V i < stop → regularPiece hm v q u (startAt a V i) (right V stop i)
  bounds : ∀ i, VisitBounds hm v C q u (V i)
  times : ∀ i, s n v ≤ C*v*((V i).exit - (V i).entry)

private lemma entry_lt_exit {b : Visit n} (h : VisitBounds hm v C q u b) : b.entry < b.exit := by
  obtain ⟨t,ht,-⟩ := h.deep
  exact ht.1.trans ht.2

private theorem pieces_exist (step : nextPiece hm v C L q u) (hv : 0 < v) (hC : 0 < C)
    (k : ℕ) {a : ℝ} (ha : a ∈ Ico 0 L) (hs : restart hm v q a)
    (hk : C*v*(L-a) < k * s n v) :
    ∃ (r : ℕ) (V : Fin r → Visit n) (stop : ℝ), Pieces hm v C L q u a stop V := by
  induction k generalizing a with
  | zero =>
    simp only [Nat.cast_zero, zero_mul] at hk
    exact (hk.not_ge (mul_nonneg (by positivity) (sub_nonneg.mpr ha.2.le))).elim
  | succ k ih =>
    rcases step a ha hs with ⟨t,ht,he,hp⟩ | ⟨b,hb,hL,hp,hV,hd⟩
    · refine ⟨0,Fin.elim0,t,ht,he,?_,?_,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
      · intro i
        fin_cases i
        simpa [startAt,right,Fin.snoc_zero] using ht.1
      intro i
      fin_cases i
      simpa [startAt,right,Fin.snoc_zero] using hp
    have hlt := entry_lt_exit hm hV
    have hstart : restart hm v q b.exit :=
      Or.inr ⟨b.triple,hV.leaves,hV.separated _ ⟨hlt.le,le_rfl⟩⟩
    have hk' : C*v*(L-b.exit) < k * s n v := by
      rw [Nat.cast_succ] at hk
      linarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ C*v by positivity)]
    obtain ⟨r,V,t,ht⟩ := ih ⟨ha.1.trans (hb.trans hlt.le),hL⟩ hstart hk'
    refine ⟨r+1,Fin.cons b V,t,⟨(hb.trans hlt.le).trans ht.ends.1,ht.ends.2⟩,ht.stopped,
      ?_,?_,?_,?_⟩
    · rw [start_cons,right_cons]
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hb
      simpa using ht.order j
    · rw [start_cons,right_cons]
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero]
        exact fun _ => hp
      simpa using ht.gaps j
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hV
      simpa using ht.bounds j
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hd
    simpa using ht.times j

private theorem pieces_ranges {V : Fin r → Visit n} {t : ℝ}
    (p : Pieces hm v C L q u 0 t V) :
    (∀ i, 0 ≤ (V i).entry ∧ (V i).exit ≤ t) ∧
    (univ : Set (Fin r)).PairwiseDisjoint (fun i => Ioc (V i).entry (V i).exit) := by
  have h₁ (i : Fin r) : startAt 0 V i.castSucc ≤ (V i).entry := by
    simpa only [right,Fin.snoc_castSucc] using p.order i.castSucc
  have h₂ (i : Fin r) : startAt 0 V i.succ = (V i).exit := by simp [startAt]
  have hm' : Monotone (startAt 0 V) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    rw [h₂]
    exact (h₁ i).trans (entry_lt_exit hm (p.bounds i)).le
  have ht : startAt 0 V (Fin.last r) ≤ t := by
    simpa only [right,Fin.snoc_last] using p.order (Fin.last r)
  have dis {i j : Fin r} (hij : i < j) :
      Disjoint (Ioc (V i).entry (V i).exit) (Ioc (V j).entry (V j).exit) := by
    have h : (V i).exit ≤ (V j).entry := by
      rw [← h₂]
      exact (hm' (show i.succ ≤ j.castSucc from hij)).trans (h₁ j)
    exact disjoint_left.mpr fun x hxi hxj => (hxj.1.trans_le (hxi.2.trans h)).false
  constructor
  · intro i
    constructor
    · simpa [startAt] using (hm' (Fin.zero_le i.castSucc)).trans (h₁ i)
    rw [← h₂]
    exact (hm' (Fin.le_last _)).trans ht
  intro i _ j _ hij
  exact (lt_or_gt_of_ne hij).elim dis fun h => (dis h).symm

/-- Construct the exact schedule in Common.Visits. The rate bound is needed
only on regular compact prefixes. All restarts share this one bound. -/
theorem schedule_of_steps (hα : α = 1) (hv : 1 ≤ v) (hC : 0 < C) {T δ : ℝ}
    (he : ∀ i, 2 * s n v ≤ Real.sqrt (m i) * (qScale n v / 2))
    (hL : L ∈ Ioc 0 T) (hr : Regular m q u (Ico 0 L))
    (step : nextPiece hm v C L q u) {G : ℝ → ℝ≥0∞}
    (hg : ∀ b, 0 ≤ b.entry → b.exit < L → VisitBounds hm v C q u b → ∀ t ∈ Ioc b.entry b.exit,
      ENNReal.ofReal (variationCost m C v (separation b.triple hm (q t))) ≤ G t)
    (hδ : ∀ t ∈ Ico 0 L, (∫⁻ x in Icc 0 t, G x) ≤ ENNReal.ofReal δ) :
    ∃ (r : ℕ) (V : Fin r → Visit n) (stop : ℝ), Schedule hm v C δ T stop q u V := by
  have hv' := zero_lt_one.trans_le hv
  have hs : 0 < s n v := Real.rpow_pos_of_pos hv' _
  obtain ⟨k,hk⟩ := exists_nat_gt (C*v*(L-0)/s n v)
  obtain ⟨r,V,t,p⟩ := pieces_exist hm step hv' hC k ⟨le_rfl,hL.1⟩
    (Or.inl rfl) ((div_lt_iff₀ hs).mp hk)
  obtain ⟨hb,hd⟩ := pieces_ranges hm p
  have ht := p.ends.2.le.trans hL.2
  have hr' : Regular m q u (Icc 0 t) :=
    hr.mono fun _ hx => ⟨hx.1,hx.2.trans_lt p.ends.2⟩
  refine ⟨r,V,t,p.order,p.bounds,⟨p.ends.1,ht⟩,hr',p.gaps,p.stopped,?_,
    (variation_by_separation hm hα hv he hr' hd hb p.bounds (fun i => hg _ (hb i).1 ((hb i).2.trans_lt p.ends.2) (p.bounds i))).trans
      (hδ t p.ends)⟩
  have hcount := visit_count_le (J := Finset.univ) (a := fun i => (V i).entry)
    (b := fun i => (V i).exit) p.ends.1 hs (by simpa using hd) (fun i _ => hb i)
      (mul_pos hC hv').le (fun i _ => p.times i)
  simp only [Finset.card_univ,Fintype.card_fin] at hcount
  refine hcount.trans ?_
  calc
    _ ≤ C * T * v / s n v := by gcongr
    _ = C * (T*v/s n v) := by ring
    _ ≤ _ := by gcongr; linarith

end SixSeven.Flight
