import Transport

namespace TwoAnchors
open Letter
variable {V : Type} {R : Ranks V} {o b : V}
  {S X : Finset V} {T : Bool → Finset V} {t : Table V} {u : Bool}
  {k c p : ℕ}

def forgetSide (x : V ⊕ Vᵒᵈ) : V := x.elim id (fun y => y)
def stays (X Y : Finset V) (x : V ⊕ Vᵒᵈ) :=
  x.elim (fun i => i ∈ X) (fun j => j ∈ Y)
def paired (X Y : Finset V) (e : V × Vᵒᵈ) := e.1 ∈ X ∧ e.2 ∈ Y

theorem staysTip {Y : Finset V} {e : V × Vᵒᵈ} (h : paired X Y e) (v : Bool) :
    stays X Y (tip v e) := by cases v; exact h.2; exact h.1

theorem edgeTip (g : Chart R t) (e : V × Vᵒᵈ) (v : Bool) (x y : V) :
    Hit t (forgetSide (tip v e)) (forgetSide (tip (!v) e)) x y ↔ Hit t e.1 e.2 x y := by
  cases v
  · exact g.flip
  · rfl

variable (s : Scene S R t o b X T)
include s

theorem Scene.inject {i j : V ⊕ Vᵒᵈ} (hi : stays X (T u) i) (hj : stays X (T u) j)
    (h : forgetSide i = forgetSide j) : i = j := by
  cases i <;> cases j
  · exact congrArg Sum.inl h
  · exact (s.disjoint (u := u) hi hj h).elim
  · exact (s.disjoint (u := u) hj hi h.symm).elim
  · exact congrArg Sum.inr h

theorem Scene.info {i : V ⊕ Vᵒᵈ} (hi : stays X (T u) i) :
    forgetSide i ∈ S ∧ o ≠ forgetSide i := by
  cases i with
  | inl j => exact ⟨(s.row j hi).1,(s.row j hi).2.1⟩
  | inr j => exact ⟨(s.col u j hi).1,(s.col u j hi).2.1⟩

theorem Scene.cross {e f : V × Vᵒᵈ} (he : paired X (T u) e) (hf : paired X (T u) f)
    (h₁ : up R S.card o b e.1 f.1) (h₂ : up R S.card o b f.2 e.2)
    (h : Hit t e.1 e.2 f.1 f.2) :
    (ribbon t o b u).cross e f := by
  have q := s.quad he.1 hf.1 he.2 hf.2 h₁ h₂
  have d : Apart e.1 f.1 f.2 e.2 := ⟨q.1.ij,q.1.ik,q.2.1.ik,q.1.jk,q.2.1.jk,q.2.2.1.jk⟩
  simp only [Sector.cross,Sector.box,ribbon,doubleMirror]
  exact (s.g.kind q).trans ((s.g.zHit d).mp h)

theorem Scene.spoke {i : V ⊕ Vᵒᵈ} {e : V × Vᵒᵈ} (hi : stays X (T u) i)
    (he : paired X (T u) e) (h : Hit t o (forgetSide i) e.1 e.2) :
    @Sector.spoke V Vᵒᵈ (forward s.num o b) (backward s.num o b) (ribbon t o b u) i e := by
  cases i with
  | inl j =>
    have ne := (Ranks.inj_pos s.num o b).ne (show j ≠ e.1 from h.1.2.2.2.1)
    rcases lt_or_gt_of_ne ne with l | l
    · exact Or.inl ⟨l,h.2⟩
    · exact Or.inr ⟨l,(s.g.mHit (s.pair he.1 hi he.2 l).apart).mp h⟩
  | inr j =>
    have ne := (Ranks.inj_pos s.num o b).ne (show j ≠ e.2 from h.1.2.2.2.2.1)
    rcases lt_or_gt_of_ne ne with l | l
    · have p := (s.g.mHit (s.triple he.1 he.2 hi l).apart).mp h
      exact Or.inr ⟨l,congrArg mirror p⟩
    · have p := (s.g.zHit (s.triple he.1 hi he.2 l).apart).mp h
      exact Or.inl ⟨l,congrArg mirror p⟩

theorem Scene.contradiction
    (cap : CycleCap S t c) (top : PathCap S t p)
    (h : @Witness V Vᵒᵈ (forward s.num o b) (backward s.num o b) (ribbon t o b) X T (2*p) c) :
    False := by
  obtain ⟨u,k,v,e,he,⟨inc,dis,pl⟩,nested,last⟩ := h
  let w := fun i => forgetSide (v i)
  have mem (i) (hi : i ≤ k+1) : stays X (T u) (v i) := by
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
      obtain ⟨a,d⟩ := nested i j ij hk
      exact pl i j ij hk (s.cross (e := e i) (f := e j) (u := u) (he i hi) (he j hk) a d lastHit)
  rcases last with hp | ⟨hk,hclose⟩
  · have := top w _ path
    omega
  have fresh (i) (hi : i ≤ k+1) := (s.info (mem i hi)).2
  have safe (i) (hi : i < k+1) :
      ¬ Hit t o (w 0) (w i) (w (i+1)) ∧ ¬ Hit t o (w (k+1)) (w i) (w (i+1)) := by
    have li : i ≤ k := by omega
    obtain ⟨l,r⟩ := hclose i li
    have back {a : V} (h : Hit t o a (w i) (w (i+1))) :=
      s.g.switch.mp ((hit i li _ _).mp (s.g.switch.mp h))
    exact ⟨fun cr => l (s.spoke (e := e i) (mem 0 (by omega)) (he i li) (back cr)),
      fun cr => r (s.spoke (e := e i) (mem _ le_rfl) (he i li) (back cr))⟩
  obtain ⟨a,ha⟩ := via s.g path (by omega) s.ho fresh safe
  have := cap a _ ha
  omega

#print axioms Scene.contradiction
end TwoAnchors
