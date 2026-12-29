import Tradeoff

namespace TwoAnchors
open Letter

variable {V : Type} {S X : Finset V} {R : Ranks V} {t : Table V} {o v : V}

/-- Moving v from last to first sends the letters A,M,Z to M,Z,A. -/
def rotateAnchor (first : Bool) (a : Letter) : Letter :=
  if first then cycle (cycle a) else a

def anchorLetter (t : Table V) (o v : V) (first : Bool) (i j : V) :=
  if first then t o v i j else t o i j v

/-- The two versions of the height lemma. Chain sizes may be replaced
by any upper bounds. The cut immediately after v orders X in both cases. -/
theorem height_bound (first : Bool) (sheet : Sheet R t S.card o v X)
    (ho : o ∈ S) (sub : X ⊆ S) {c a m : ℕ} (hc : 1 ≤ c) (cap : CycleCap S t c)
    (ha : @Bounded V (forward sheet.num o v) X
      (fun i j => anchorLetter t o v first i j = rotateAnchor first A) a)
    (hm : @Bounded V (forward sheet.num o v) X
      (fun i j => anchorLetter t o v first i j = rotateAnchor first M) m) :
    (∀ f : Letter, f ≠ O → @OrderedOn V (forward sheet.num o v) X
      (fun i j => anchorLetter t o v first i j = f)) ∧
    X.card ≤ c * (c+1) * a * m := by
  let _ := forward sheet.num o v
  have change (i) (hi : i ∈ X) (j) (hj : j ∈ X) (ij : i < j) :
      anchorLetter t o v first i j = rotateAnchor first (t o i j v) := by
    have h := (sheet.cut hi hj ij).apart
    cases first
    · rfl
    · exact (sheet.g.permute h.shift).2.2.1.trans
        (congrArg cycle (sheet.g.permute h).2.2.1)
  constructor
  · intro f hf i hi j hj k hk ij jk p q
    rw [change i hi j hj ij] at p
    rw [change j hj k hk jk] at q
    rw [change i hi k hk (lt_trans ij jk)]
    have inj : Function.Injective (rotateAnchor first) := by
      intro x y
      cases first <;> cases x <;> cases y <;> decide
    have ne : t o i j v ≠ O := by
      intro h
      rw [h] at p
      exact hf (p.symm.trans (by cases first <;> rfl))
    rw [sheet.trans hi hj hk ij jk ne rfl (inj (q.trans p.symm)), p]
  · have ss : X ⊆ others S o v :=
      fun i hi => others_mem.mpr ⟨sub hi, sheet.pts i hi⟩
    obtain ⟨tr,Z',tz,hz,h0⟩ :=
      (frontOrders sheet.num sheet.g ho sheet.ob hc cap).subset ss
    refine triple_partition (tr false) (tr true) tz (a := a) (m := m) ?_ ?_ hz h0
      |>.trans_eq ?_
    · intro Y hY chain
      apply ha Y hY
      intro i hi j hj ij
      exact (change i (hY hi) j (hY hj) ij).trans (congrArg _ (chain i hi j hj ij))
    · intro Y hY chain
      apply hm Y hY
      intro i hi j hj ij
      exact (change i (hY hi) j (hY hj) ij).trans (congrArg _ (chain i hi j hj ij))
    · exact Nat.mul_right_comm _ _ _

/-- The array lemma. Take T u as the columns (the other strip may
be empty). The column order is reversed, with A and Z interchanged.
Thus u ≠ z means (A,M) or (M,Z). For these types an even number of moves
gives two free spokes through o, exactly the clearance required by via. -/
theorem array_path {T : Bool → Finset V} {u z : Bool} {a : V}
    {F : Finset (V × Vᵒᵈ)} {k : ℕ}
    (s : Scene S R t o v X T)
    (rows : @Homogeneous V (forward s.num o v) X (Front t o v u))
    (cols : @Homogeneous Vᵒᵈ (backward s.num o v) (T u) (Rear t o a z))
    (anchor : a ∈ X)
    (kept : ∀ e ∈ F, paired X (T u) e ∧ (ribbon t o v u).eligible e.1 e.2 ∧
      (ribbon t o v u).eligible a e.2 ∧ @side V (forward s.num o v) z e.1 a)
    (many : k * (X.card + (T u).card) < F.card) :
    ∃ w, Path S t w (k+1) ∧ (∀ i ≤ k+1, o ≠ w i) ∧
      (u ≠ z → (∃ r, k = 2*r) → ∀ i ≤ k,
        ¬ Hit t o (w 0) (w i) (w (i+1)) ∧ ¬ Hit t o (w (k+1)) (w i) (w (i+1))) := by
  let _ := forward s.num o v
  let _ : LinearOrder Vᵒᵈ := backward s.num o v
  have h : Support (ribbon t o v u) X (T u) u z a F :=
    ⟨s.locality u, rows, cols, anchor,
      fun e he => ⟨(kept e he).1.1, (kept e he).1.2, (kept e he).2⟩⟩
  obtain ⟨walk⟩ := exists_walk (α := V) (β := Vᵒᵈ) X (T u) k u (fun e he => (kept e he).1) many
  have he (i) (hi : i ≤ k) := (kept _ (walk.mem i hi)).1
  obtain ⟨inc,dis,pl⟩ := walk.plane h.nested
  let e := walk.edges
  let w := fun i => forgetSide (walk.verts i)
  have mem (i) (hi : i ≤ k+1) : stays X (T u) (walk.verts i) := by
    by_cases h' : i ≤ k
    · obtain ⟨r,hr,_⟩ := inc i h'
      rw [hr]; exact staysTip (he _ h') r
    · obtain ⟨r,_,hr⟩ := inc k le_rfl
      rw [show i = k+1 by omega,hr]; exact staysTip (he _ le_rfl) (!r)
  have hit (i) (hi : i ≤ k) (x y : V) :
      Hit t (w i) (w (i+1)) x y ↔ Hit t (e i).1 (e i).2 x y := by
    obtain ⟨r,a,d⟩ := inc i hi
    unfold w
    rw [a,d]
    exact edgeTip s.g _ _ _ _
  have path : Path S t w (k+1) := by
    refine ⟨fun i hi => (s.info (mem i hi)).1,?_,?_⟩
    · intro i j ij hj eq
      exact dis i j ij hj (s.inject (mem i (by omega)) (mem j hj) eq)
    · intro i j ij hj h'
      have hi : i ≤ k := by omega
      have hk : j ≤ k := by omega
      have firstHit := (hit i hi _ _).mp h'
      have lastHit := s.g.switch.mp ((hit j hk _ _).mp (s.g.switch.mp firstHit))
      obtain ⟨a,d⟩ := walk.nested ij hk
      exact pl i j ij hk (s.cross (e := e i) (f := e j) (u := u) (he i hi) (he j hk) a d lastHit)
  refine ⟨w, path, fun i hi => (s.info (mem i hi)).2, ?_⟩
  intro ne even
  have hclose : Closed (ribbon t o v u).spoke k walk.verts e := by
    have hz : z = !u := by cases u <;> cases z <;> simp_all
    subst z
    obtain ⟨r,rfl⟩ := even
    exact walk.close h.exposed
  intro i li
  obtain ⟨l,r⟩ := hclose i li
  have back {a : V} (h : Hit t o a (w i) (w (i+1))) :=
    s.g.switch.mp ((hit i li _ _).mp (s.g.switch.mp h))
  exact ⟨fun cr => l (s.spoke (e := e i) (mem 0 (by omega)) (he i li) (back cr)),
    fun cr => r (s.spoke (e := e i) (mem _ le_rfl) (he i li) (back cr))⟩

#print axioms height_bound
#print axioms array_path
end TwoAnchors
