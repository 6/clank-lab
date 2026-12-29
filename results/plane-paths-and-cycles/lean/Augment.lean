import Tradeoff
import Mathlib.Data.Nat.Find

namespace TwoAnchors
namespace Ladder

/-- A graph on path positions with the path edges and an edge
    straddling every internal position. Only indices through m count. -/
structure Frame (E : ℕ → ℕ → Prop) (m : ℕ) : Prop where
  sym : ∀ {a b}, E a b → E b a
  step : ∀ a < m, E a (a+1)
  bridge : ∀ a, 0 < a → a < m → ∃ b d, b < a ∧ a < d ∧ d ≤ m ∧ E b d

/-- A simple route from i through zero to j. Its last edge jumps
    over the unused interval (i,j). -/
structure Arch (E : ℕ → ℕ → Prop) (i j : ℕ) (v : ℕ → ℕ) (h : ℕ) : Prop where
  gap : i < j
  len : 2 ≤ h
  start : v 0 = i
  stop : v h = j
  zero : ∃ a ≤ h, v a = 0
  low : ∀ a < h, v a ≤ i
  inj : ∀ a b, a < b → b ≤ h → v a ≠ v b
  edge : ∀ a < h, E (v a) (v (a+1))

variable {E : ℕ → ℕ → Prop} {i j k l m h : ℕ} {v : ℕ → ℕ}

theorem Arch.bound (r : Arch E i j v h) (a : ℕ) (ha : a ≤ h) : v a ≤ j := by
  rcases ha.eq_or_lt with rfl|lt
  · exact r.stop.le
  · exact (r.low a lt).trans r.gap.le

theorem Arch.pad (r : Arch E i j v h) (f : Frame E m) (jm : j ≤ m)
    (il : i ≤ l) (lj : l < j) : ∃ u d, Arch E l j u d := by
  induction l, il using Nat.le_induction with
  | base => exact ⟨_,_,r⟩
  | succ a ia ih =>
    obtain ⟨w,d,p⟩ := ih (by omega)
    let u : ℕ → ℕ := fun b => if b = 0 then a+1 else w (b-1)
    have z : u 0 = a+1 := by simp [u]
    have s (b : ℕ) : u (b+1) = w b := by simp [u]
    have hd := p.len
    refine ⟨u,d+1,by omega,by omega,z,(s d).trans p.stop,?_,?_,?_,?_⟩
    · obtain ⟨b,hb,e⟩ := p.zero
      exact ⟨b+1,by omega,(s b).trans e⟩
    · rintro (_|b) hb
      · exact z.le
      · rw [s]
        exact (p.low b (by omega)).trans (by omega)
    · rintro (_|b) (_|c) bc hc <;> try omega
      · rw [z,s]
        by_cases ex : c = d
        · rw [ex,p.stop]
          omega
        · have := p.low c (by omega)
          omega
      · rw [s,s]
        exact p.inj _ _ (by omega) (by omega)
    · rintro (_|b) hb
      · rw [z,s,p.start]
        exact f.sym (f.step a (by omega))
      · rw [s,s]
        exact p.edge b (by omega)

theorem Arch.turn (r : Arch E l j v h) (f : Frame E m) (jk : j < k)
    (e : E l k) : ∃ u d, Arch E j k u d := by
  let u : ℕ → ℕ := fun a => if a ≤ h then v (h-a) else k
  have prev {a} (p : a ≤ h) : u a = v (h-a) := by simp [u,p]
  have last : u (h+1) = k := by simp [u]
  have hd := r.len
  refine ⟨u,h+1,jk,by omega,by simpa [u] using r.stop,last,?_,?_,?_,?_⟩
  · obtain ⟨b,hb,e⟩ := r.zero
    exact ⟨h-b,by omega,by rw [prev (by omega), show h-(h-b) = b by omega,e]⟩
  · intro a ha
    rw [prev (by omega)]
    exact r.bound _ (by omega)
  · intro a b ab hb
    rw [prev (by omega)]
    by_cases p : b ≤ h
    · rw [prev p]
      exact (r.inj _ _ (by omega) (by omega)).symm
    · rw [show b = h+1 by omega,last]
      exact ((r.bound _ (by omega)).trans_lt jk).ne
  · intro a ha
    rw [prev (by omega)]
    by_cases p : a = h
    · rw [p,last,Nat.sub_self,r.start]
      exact e
    · rw [prev (by omega)]
      have w := f.sym (r.edge (h-(a+1)) (by omega))
      rwa [show h-(a+1)+1 = h-a by omega] at w

theorem Frame.furthest (f : Frame E m) (hi : 0 < i) (im : i < m) :
    ∃ l j, l < i ∧ i < j ∧ j ≤ m ∧ E l j ∧ ∀ a b, a < i → b ≤ m → E a b → b ≤ j := by
  classical
  let p (d : ℕ) := ∃ b, b < i ∧ E b d
  obtain ⟨b,d,bi,id',dm,e⟩ := f.bridge i hi im
  have hit : p d := ⟨b,bi,e⟩
  obtain ⟨l,li,el⟩ := Nat.findGreatest_spec dm hit
  exact ⟨l,_,li,id'.trans_le (Nat.le_findGreatest dm hit),Nat.findGreatest_le m,
    el,fun a d ai dm ex => Nat.le_findGreatest dm (show p d from ⟨a,ai,ex⟩)⟩

theorem cycle (f : Frame E m) (hm : 2 ≤ m) :
    ∃ v h, Arch E (m-1) m v h := by
  classical
  let p (b : ℕ) := ∃ a w d, Arch E a b w d ∧
    ∀ x y, x < a → y ≤ m → E x y → y ≤ b
  obtain ⟨b,d,bl,ld,dm,e,top⟩ := f.furthest (i := 1) (by omega) (by omega)
  have bz : b = 0 := by omega
  subst b
  have seed : p d := by
    let w (a : ℕ) := if a = 0 then 1 else if a = 1 then 0 else d
    refine ⟨1,w,2,⟨ld,le_rfl,rfl,rfl,⟨1,by decide,rfl⟩,?_,?_,?_⟩,top⟩
    · intro a ha
      unfold w
      split_ifs <;> omega
    · intro a b ab hb
      unfold w
      split_ifs <;> omega
    · intro a ha
      rcases show a = 0 ∨ a = 1 by omega with rfl|rfl
      · exact f.sym (f.step 0 (by omega))
      · exact e
  let j := Nat.findGreatest p m
  have jm : j ≤ m := Nat.findGreatest_le _
  have dj : d ≤ j := Nat.le_findGreatest dm seed
  obtain ⟨i,v,h,r,peak⟩ : p j := Nat.findGreatest_spec dm seed
  have ij := r.gap
  by_cases jend : j = m
  · rw [jend] at r
    exact r.pad f le_rfl (by omega) (by omega)
  obtain ⟨l,k,lj,jk,km,elk,up⟩ := f.furthest (i := j) (by omega) (by omega)
  have il : i ≤ l := by
    by_contra! bad
    exact jk.not_ge (peak l k bad km elk)
  obtain ⟨w,a,z⟩ := r.pad f jm il lj
  obtain ⟨u,c,g⟩ := z.turn f jk elk
  exact False.elim (jk.not_ge (Nat.le_findGreatest km (show p k from ⟨j,u,c,g,up⟩)))

end Ladder

variable {V : Type} {S : Finset V} {t : Table V} {w : ℕ → V} {m c : ℕ}
  {E : ℕ → ℕ → Prop}

/-- Every plane path with at least three vertices admits extra edges
    straddling each internal position, all these edges and the original
    path being plane together. The vertices available are precisely
    those of the path. -/
def Augmentable (S : Finset V) (t : Table V) :=
  ∀ w m, Path S t w m → 2 ≤ m → ∃ E, Ladder.Frame E m ∧
    ∀ a b d e, a ≤ m → b ≤ m → d ≤ m → e ≤ m → E a b → E d e →
      ¬ Hit t (w a) (w b) (w d) (w e)

/-- An undirected simple plane subgraph of the complete drawing on
    vertices f 0, …, f (n-1). Store both orientations of each edge. -/
structure PlaneSubgraph {n : ℕ} (t : Table V) (f : Fin n → V)
    (G : Finset (Fin n × Fin n)) : Prop where
  distinct : ∀ i j, (i,j) ∈ G → i ≠ j
  sym : ∀ i j, (i,j) ∈ G → (j,i) ∈ G
  plane : ∀ i j k l, (i,j) ∈ G → (k,l) ∈ G → ¬ Hit t (f i) (f j) (f k) (f l)

/-- Connectivity on the indicated vertices, expressed by the cut criterion.
    Every partition into two nonempty parts has an edge across it. -/
def ConnectedOn {n : ℕ} (G : Finset (Fin n × Fin n)) (keep : Fin n → Prop) :=
  ∀ A : Fin n → Prop, (∃ i, keep i ∧ A i) → (∃ j, keep j ∧ ¬ A j) →
    ∃ i j, keep i ∧ keep j ∧ A i ∧ ¬ A j ∧ (i,j) ∈ G

/-- García, Pilz and Tejel, arXiv:2209.03072v1, p. 5, Theorem 3
    (journal Theorem 3.1). “A maximal plane subgraph of D_n is spanning
    and 2-connected.” Here f enumerates any complete subdrawing of
    order at least three. The vertices of an edge set are its endpoints. -/
def MaximalPlaneTheorem (S : Finset V) (t : Table V) :=
  ∀ (n : ℕ), 3 ≤ n → ∀ f : Fin n → V, Function.Injective f → (∀ i, f i ∈ S) →
    ∀ G, PlaneSubgraph t f G →
      (∀ H, PlaneSubgraph t f H → G ⊆ H → H ⊆ G) →
      (∀ i, ∃ j, (i,j) ∈ G) ∧ ConnectedOn G (fun _ => True) ∧
        ∀ v, ConnectedOn G (fun i => i ≠ v)

/-- Choose a plane supergraph with as many edges as possible. -/
theorem PlaneSubgraph.extend {n : ℕ} {f : Fin n → V} {G : Finset (Fin n × Fin n)}
    (p : PlaneSubgraph t f G) :
    ∃ H, G ⊆ H ∧ PlaneSubgraph t f H ∧
      ∀ K, PlaneSubgraph t f K → H ⊆ K → K ⊆ H := by
  classical
  let candidates := (Finset.univ : Finset (Fin n × Fin n)).powerset.filter
    (fun H => G ⊆ H ∧ PlaneSubgraph t f H)
  have mem (H) : H ∈ candidates ↔ G ⊆ H ∧ PlaneSubgraph t f H := by
    simp [candidates]
  obtain ⟨H,hH,top⟩ := candidates.exists_max_image Finset.card
    ⟨G,(mem G).mpr ⟨Finset.Subset.refl G,p⟩⟩
  obtain ⟨sub,h⟩ := (mem H).mp hH
  refine ⟨H,sub,h,fun K k hk => ?_⟩
  have bound := top K ((mem K).mpr ⟨Finset.Subset.trans sub hk,k⟩)
  exact (Finset.eq_of_subset_of_card_le hk bound).symm.subset

private theorem Path.steps_safe {R : Ranks V} (g : Chart R t) (p : Path S t w m)
    (i j : ℕ) (hi : i < m) (hj : j < m) :
    ¬ Hit t (w i) (w (i+1)) (w j) (w (j+1)) := by
  intro hit
  have ij : i ≠ j := fun e => hit.1.2.1 (congrArg w e)
  have left : i+1 ≠ j := fun e => hit.1.2.2.2.1 (congrArg w e)
  have right : i ≠ j+1 := fun e => hit.1.2.2.1 (congrArg w e)
  rcases ij.lt_or_gt with lt|lt
  · exact p.safe i j (by omega) hj hit
  · exact p.safe j i (by omega) hi (g.switch.mp hit)

/-- Apply the published theorem to the induced drawing on the path vertices.
    After deleting an internal vertex, cut between earlier and later indices. -/
theorem augmentable_of_maximal {R : Ranks V} (g : Chart R t)
    (ext : MaximalPlaneTheorem S t) : Augmentable S t := by
  intro w m p hm
  let f : Fin (m+1) → V := fun i => w i.val
  have inj : Function.Injective f := by
    intro i j eq
    apply Fin.ext
    change w i.val = w j.val at eq
    rcases lt_trichotomy i.val j.val with lt|same|lt
    · exact (p.distinct _ _ lt (by omega) eq).elim
    · exact same
    · exact (p.distinct _ _ lt (by omega) eq.symm).elim
  let G := (Finset.univ : Finset (Fin (m+1) × Fin (m+1))).filter
    (fun e => e.1.val + 1 = e.2.val ∨ e.2.val + 1 = e.1.val)
  have edge (i j : Fin (m+1)) :
      (i,j) ∈ G ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by simp [G]
  have plane : PlaneSubgraph t f G := by
    constructor
    · intro i j h
      have := (edge i j).mp h
      omega
    · intro i j h
      exact (edge j i).mpr ((edge i j).mp h).symm
    · intro i j k l h h' hit
      change Hit t (w i.val) (w j.val) (w k.val) (w l.val) at hit
      rcases (edge i j).mp h with a|a
      · rw [← a] at hit
        rcases (edge k l).mp h' with b|b
        · rw [← b] at hit
          exact p.steps_safe g i k (by omega) (by omega) hit
        · rw [← b] at hit
          exact p.steps_safe g i l (by omega) (by omega) (g.flipLast.mp hit)
      · rw [← a] at hit
        have flip := g.flip.mp hit
        rcases (edge k l).mp h' with b|b
        · rw [← b] at flip
          exact p.steps_safe g j k (by omega) (by omega) flip
        · rw [← b] at flip
          exact p.steps_safe g j l (by omega) (by omega) (g.flipLast.mp flip)
  obtain ⟨H,sub,h,maximal⟩ := plane.extend
  have connected := (ext (m+1) (by omega) f inj (fun i => p.mem i (by omega))
    H h maximal).2.2
  let F (a b : ℕ) := ∃ i j : Fin (m+1), i.val = a ∧ j.val = b ∧ (i,j) ∈ H
  refine ⟨F,⟨?_,?_,?_⟩,?_⟩
  · rintro a b ⟨i,j,rfl,rfl,e⟩
    exact ⟨j,i,rfl,rfl,h.sym i j e⟩
  · intro a ha
    exact ⟨⟨a,by omega⟩,⟨a+1,by omega⟩,rfl,rfl,sub ((edge _ _).mpr (Or.inl rfl))⟩
  · intro a ha am
    obtain ⟨i,j,_,ne,lt,ge,e⟩ := connected ⟨a,by omega⟩ (fun i => i.val < a)
      ⟨⟨0,by omega⟩,by simp; omega,ha⟩ ⟨⟨m,by omega⟩,by simp; omega,am.not_gt⟩
    have outside : j.val ≠ a := fun h => ne (Fin.ext h)
    exact ⟨i,j,lt,by omega,by omega,i,j,rfl,rfl,e⟩
  · rintro a b d e _ _ _ _ ⟨i,j,rfl,rfl,ij⟩ ⟨k,l,rfl,rfl,kl⟩
    exact h.plane i j k l ij kl

theorem Path.reindex (p : Path S t w m)
    (plane : ∀ a b d e, a ≤ m → b ≤ m → d ≤ m → e ≤ m → E a b → E d e →
      ¬ Hit t (w a) (w b) (w d) (w e))
    {v : ℕ → ℕ} {h : ℕ} (len : 2 ≤ h) (bounds : ∀ a ≤ h, v a ≤ m)
    (inj : ∀ a b, a < b → b ≤ h → v a ≠ v b)
    (step : ∀ a < h, E (v a) (v (a+1))) (close : E (v h) (v 0)) :
    Loop S t (w ∘ v) h := by
  refine ⟨⟨fun a ha => p.mem _ (bounds a ha),?_,?_⟩,len,?_⟩
  · intro a b ab bh
    rcases (inj a b ab bh).lt_or_gt with lt|lt
    · exact p.distinct _ _ lt (bounds b bh)
    · exact (p.distinct _ _ lt (bounds a (by omega))).symm
  · intro a b ab bh
    exact plane _ _ _ _ (bounds a (by omega)) (bounds (a+1) (by omega))
      (bounds b (by omega)) (bounds (b+1) bh) (step a (by omega)) (step b bh)
  · intro a ah
    exact plane _ _ _ _ (bounds h le_rfl) (bounds 0 (by omega))
      (bounds a (by omega)) (bounds (a+1) ah) close (step a ah)

theorem path_of_cycles (ext : Augmentable S t) (hc : 3 ≤ c) (cap : CycleCap S t c) :
    PathCap S t (c^2) := by
  intro w m p
  have cc : c ≤ c^2 := by
    rw [sq]
    simpa using Nat.mul_le_mul_left c (show 1 ≤ c by omega)
  by_cases hm : 2 ≤ m
  case neg => omega
  obtain ⟨E,f,plane⟩ := ext w m p hm
  have span (i j : ℕ) (jm : j ≤ m) (e : E i j) : j ≤ i+c := by
    by_cases far : 2 ≤ j-i
    case neg => omega
    have close : E (i+(j-i)) (i+0) := by
      rw [show i+(j-i) = j by omega, Nat.add_zero]
      exact f.sym e
    have loop := p.reindex plane (v := fun a => i+a) far
      (by intros; omega) (by intros; omega) (fun a ha => f.step (i+a) (by omega)) close
    have := cap _ _ loop
    omega
  obtain ⟨v,h,r⟩ := Ladder.cycle f hm
  have close : E (v h) (v 0) := by
    rw [r.stop,r.start]
    have e := f.sym (f.step (m-1) (by omega))
    rwa [show m-1+1=m by omega] at e
  have small := cap _ _ (p.reindex plane r.len r.bound r.inj r.edge close)
  obtain ⟨a,ah,z⟩ := r.zero
  have growth (b : ℕ) (ab : a ≤ b) (bh : b ≤ h) : v b ≤ b*c := by
    induction b, ab using Nat.le_induction with
    | base => rw [z]; omega
    | succ i _ ih =>
      rw [Nat.succ_mul]
      exact (span _ _ (r.bound (i+1) bh) (r.edge i bh)).trans
        (Nat.add_le_add_right (ih (by omega)) _)
  have last := growth h ah le_rfl
  rw [r.stop] at last
  have up := Nat.mul_le_mul_right c small
  rw [Nat.succ_mul] at up
  rw [sq]
  omega

theorem cycle_bound (S : Finset V) {R : Ranks V}
    (num : Numbered R S.card) (g : Chart R t) (ext : MaximalPlaneTheorem S t)
    (hc : 3 ≤ c) (cap : CycleCap S t c) : S.card ≤ 2^137 * c^5 := by
  have cc : c ≤ c^2 := by
    rw [sq]
    simpa using Nat.mul_le_mul_left c (show 1 ≤ c by omega)
  rw [show 5 = 3+2 by rfl, pow_add c 3 2,← mul_assoc]
  exact tradeoff S num g (by omega) cc cap (path_of_cycles (augmentable_of_maximal g ext) hc cap)

#print axioms cycle_bound
end TwoAnchors
