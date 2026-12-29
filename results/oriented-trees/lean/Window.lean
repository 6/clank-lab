import Bridge

/-! A segment of the lift supplies two evaluation positions joined
by strict crossings in a single translated band. -/
namespace Triad
variable {V M : Type} {n : Nat} {G : Graph V} {h : Int}

def Graph.shift (G : Graph V) (a : Int) : Graph V where
  arc := G.arc
  z v := G.z v - a
  rise e := by have := G.rise e; omega

theorem extrema (z : Nat → Int) (m : Nat) :
    ∃ i j, i ≤ m ∧ j ≤ m ∧ ∀ k, k ≤ m → z i ≤ z k ∧ z k ≤ z j := by
  induction m with
  | zero => exact ⟨0,0,by simp⟩
  | succ m ih =>
    obtain ⟨i,j,hi,hj,b⟩ := ih
    refine ⟨if z i ≤ z (m+1) then i else m+1,if z j ≤ z (m+1) then m+1 else j,
      by split <;> omega,by split <;> omega,?_⟩
    intro k hk
    rcases Nat.eq_or_lt_of_le hk with rfl|lt
    · split <;> split <;> omega
    · have := b k (by omega)
      split <;> split <;> omega

def Strict (c : Trace h) (i j : Nat) := ∀ k, (i < k ∧ k < j) ∨ (j < k ∧ k < i) →
  0 < c.z k ∧ c.z k < h

theorem strictPair (c : Trace h) (i j : Nat) (hi : i ≤ c.n) (hj : j ≤ c.n)
    (a : c.z i = 0) (b : c.z j = h) :
    ∃ u v, u ≤ c.n ∧ v ≤ c.n ∧ c.z u = 0 ∧ c.z v = h ∧ Strict c u v := by
  by_cases ok : Strict c i j
  · exact ⟨i,j,hi,hj,a,b,ok⟩
  unfold Strict at ok
  obtain ⟨k,hk,bad⟩ := Classical.not_forall.mp ok |>.imp fun _ e => Classical.not_imp.mp e
  have bounds := c.bounds k (by omega)
  by_cases lo : c.z k = 0
  · exact strictPair c k j (by omega) hj lo b
  · exact strictPair c i k hi (by omega) a (by omega)
termination_by (i-j)+(j-i)
decreasing_by all_goals omega

theorem Track.cross {I : Type} {c : Trace h} (A : Track G c I) (s : I) (eq : A.offset s = 0)
    {i j : Nat} (hi : i ≤ c.n) (hj : j ≤ c.n)
    (a : c.z i = 0) (b : c.z j = h) (ok : Strict c i j) :
    G.Cross h (A.v s i) (A.v s j) := by
  let m := (i-j)+(j-i)
  let p := fun k => if i ≤ j then i+k else i-k
  have start : p 0 = i := by simp [p]
  have stop : p m = j := by unfold p m; split <;> omega
  have bound (k) (hk : k ≤ m) : p k ≤ c.n := by unfold m at hk; unfold p; split <;> omega
  have step (k) (hk : k < m) : G.Adj (A.v s (p k)) (A.v s (p (k+1))) := by
    unfold m at hk
    by_cases f : i ≤ j
    · simp only [p,ite_eq_left f,← Nat.add_assoc]
      exact A.adj s _ (by omega)
    · simp only [p,ite_eq_right f]
      have e := A.adj s (i-(k+1)) (by omega)
      rw [show i-(k+1)+1 = i-k by omega] at e
      exact Or.symm e
  have level (k) (hk : k ≤ m) : G.z (A.v s (p k)) = c.z (p k) := by
    rw [A.shifted s _ (bound k hk),eq,Int.add_zero]
  have jump (k) (hk : k < m) : UnitStep (c.z (p k)) (c.z (p (k+1))) := by
    rw [← level k (by omega),← level _ hk]
    exact (step k hk).imp (fun e => G.rise e) (fun e => G.rise e)
  refine ⟨⟨⟨m,fun k => c.z (p k),fun k e => c.bounds _ (bound k e),jump⟩,
    fun k => A.v s (p k),congrArg _ start,congrArg _ stop,level,step⟩,
    ⟨by change c.z (p 0) = 0; rw [start,a],by change c.z (p m) = h; rw [stop,b]⟩,?_⟩
  intro k l u
  change k < m at u
  apply ok (p k)
  unfold m at u
  unfold p
  split <;> omega

namespace Affine.Marks
variable {D : Domain V M} {W : Marks D n} {S : MapN V n → Prop} {x y : Fin n → V}

theorem Segment.number {E : V → V → Prop} (seg : W.Segment S E x y) :
    ∃ m : Nat, ∃ p : Nat → Fin n → V, 0 < m ∧ p 0 = x ∧ p m = y ∧
      (∀ i, 0 < i → i < m → W.Plane S (p i)) ∧
      ∀ i, i < m → Edge E (p i) (p (i+1)) ∨ Edge E (p (i+1)) (p i) := by
  induction seg with
  | @edge y e =>
    refine ⟨1,fun i => if i = 0 then x else y,by decide,rfl,rfl,by intros; omega,?_⟩
    intro i hi
    rw [show i = 0 by omega]
    exact e
  | @step v y seg hv e ih =>
    obtain ⟨m,p,pos,a,b,mid,step⟩ := ih
    refine ⟨m+1,fun i => if i = m+1 then y else p i,by omega,by simp [a],by simp,?_,?_⟩
    · intro i l u
      simp only [ite_eq_right (show i ≠ m+1 by omega)]
      by_cases g : i = m
      · rwa [g,b]
      exact mid _ l (by omega)
    · intro i u
      simp only [ite_eq_right (show i ≠ m+1 by omega)]
      by_cases g : i = m
      · simpa only [g,ite_true,b] using e
      simp only [ite_eq_right (show i+1 ≠ m+1 by omega)]
      exact step _ (by omega)

theorem Lifted.window (L : W.Lifted G.arc S) (ends : W.Ends S G.arc x y) :
    ∃ (a h : Int) (K : (G.shift a).Band h) (u v : Fin n → V),
      W.Pair S x y u v ∧ W.Pair S x y v u ∧
      ∀ s : Subtype S, K.Side (s.val u) ∧ K.flip.Side (s.val v) ∧
        (G.shift a).Cross h (s.val u) (s.val v) := by
  obtain ⟨m,p,pm,first,last,mid,step⟩ := ends.interior.number
  obtain ⟨r,hr,_⟩ := L.onto (D.g.zero,D.g.zero)
  let z := fun i => G.z (r (p i))
  obtain ⟨lo,hi,l,u,bounds⟩ := extrema z m
  let a := z lo
  let h := z hi - a
  have lift (s : Subtype S) (i) (b : i < m) :
      (G.arc (s.val (p i)) (s.val (p (i+1))) ∧ z (i+1) = z i + 1) ∨
      (G.arc (s.val (p (i+1))) (s.val (p i)) ∧ z i = z (i+1) + 1) := by
    have f := (L.solution _ s.property).2
    have g := (L.solution _ hr).2
    rcases step i b with e|e
    · exact .inl ⟨f _ _ e,G.rise (g _ _ e)⟩
    · exact .inr ⟨f _ _ e,G.rise (g _ _ e)⟩
  have jump (i) (b : i < m) : UnitStep (z i) (z (i+1)) :=
    (lift ⟨r,hr⟩ i b).imp And.right And.right
  have pos : 0 < h := by
    have e := jump 0 pm
    change UnitStep (z 0) (z 1) at e
    have f := bounds 0 (by omega)
    have g := bounds 1 pm
    unfold UnitStep at e
    unfold h a
    omega
  let c : Trace h := ⟨m,fun i => z i - a,fun i b => by
    have := bounds i b
    unfold h a
    omega,fun i b => by
      have e := jump i b
      unfold UnitStep at *
      omega⟩
  let A : Track (G.shift a) c (Subtype S) := {
    v s i := s.val (p i)
    offset s := G.z (s.val (p 0)) - z 0
    shifted s i b := by
      change i ≤ m at b
      change G.z (s.val (p i)) - a = z i - a + _
      induction i with
      | zero => omega
      | succ i ih =>
        have := ih (by omega)
        rcases lift s i b with ⟨e,g⟩|⟨e,g⟩ <;> have := G.rise e <;> omega
    adj s i b := (lift s i b).imp And.left And.left }
  have bottom : c.z lo = 0 := Int.sub_self _
  have top : c.z hi = h := rfl
  obtain ⟨K,all⟩ := L.sharedBand (G := G.shift a) ends A p first last
    (fun _ _ => rfl) pos lo hi l u bottom top ⟨⟨r,hr⟩,Int.sub_self _⟩
  obtain ⟨i,j,bi,bj,ei,ej,ok⟩ := strictPair c lo hi l u bottom top
  have ne : i ≠ j := by intro e; subst j; omega
  have pair (k t : Nat) (bk : k ≤ m) (bt : t ≤ m) (diff : k ≠ t) :
      W.Pair S x y (p k) (p t) := by
    by_cases e : 0 < k ∧ k < m
    · exact .inl (mid _ e.1 e.2)
    rcases (show k = 0 ∨ k = m by omega) with rfl|rfl
    · refine .inr ⟨.inl first,?_⟩
      by_cases g : t = m
      · exact .inr (.inl ⟨first,g.symm ▸ last⟩)
      exact .inl (mid _ (by omega) (by omega))
    · refine .inr ⟨.inr last,?_⟩
      by_cases g : t = 0
      · exact .inr (.inr ⟨last,g.symm ▸ first⟩)
      exact .inl (mid _ (by omega) (by omega))
  refine ⟨a,h,K,p i,p j,pair i j bi bj ne,pair j i bj bi (Ne.symm ne),fun s =>
    ⟨⟨(all s).2 _ bi,?_⟩,⟨(all s).2 _ bj,?_⟩,A.cross s (all s).1 bi bj ei ej ok⟩⟩
  · change (G.shift a).z (A.v s i) = 0
    rw [A.shifted s _ bi,ei,(all s).1,Int.add_zero]
  · change h - (G.shift a).z (A.v s j) = 0
    rw [A.shifted s _ bj,ej,(all s).1,Int.add_zero,Int.sub_self]

#print axioms Lifted.window
end Affine.Marks
end Triad
