import Toronto.Sync
import Toronto.Sinks

/-! Moving a jump to the opposite extreme of its tag. First get a single
clock by merging through walks. Rechoose the family with strong columns. -/
namespace Toronto.Tree
open Timing

variable {V : Type} {T : Tree V} {l h : ℤ} {A : Set V}

private theorem common_clock (pos : l < h) (az : T.AtLevel A l)
    (reach : ∀ x ∈ A, ∃ y, T.Conn l h x y ∧ T.z y = h) (fin : A.Finite) (ne : A.Nonempty) :
    ∃ t : Trace (h-l), Through t ∧ ∀ x ∈ A, ∃ u, T.Follows l t u ∧ u 0 = x := by
  obtain ⟨x₀,h₀⟩ := ne
  have one (x) (hx : x ∈ A) :
      ∃ (t : Trace (h-l)) (u : ℕ → V), T.Follows l t u ∧ u 0 = x ∧ Through t := by
    obtain ⟨y,xy,hy⟩ := reach x hx
    obtain ⟨t,u,q,e,_,ht⟩ := conn_through xy (az hx) hy
    exact ⟨t,u,q,e,ht⟩
  suffices ∀ B ⊆ A, B.Finite →
      ∃ t : Trace (h-l), Through t ∧ ∀ x ∈ B, ∃ u, T.Follows l t u ∧ u 0 = x from
    this _ Set.Subset.rfl fin
  intro B sub hB
  induction B, hB using Set.Finite.induction_on with
  | empty =>
    obtain ⟨t,_,_,_,ht⟩ := one x₀ h₀
    exact ⟨t,ht,by simp⟩
  | @insert x B _ _ ih =>
    obtain ⟨t,ht,old⟩ := ih (Set.Subset.trans (Set.subset_insert _ _) sub)
    obtain ⟨s,v,q,e,hs⟩ := one x (sub (Set.mem_insert _ _))
    obtain ⟨w⟩ := (Sync.synchronize (by omega) t s hs).1 ht
    have start := (w.valid 0 (by omega)).2.2.1
    have finish := (w.valid _ le_rfl).2.2.1
    rw [w.start.1] at start
    rw [w.finish.1] at finish
    refine ⟨w.clock,⟨start.trans ht.1,finish.trans ht.2⟩,fun y hy => ?_⟩
    rcases Set.mem_insert_iff.mp hy with rfl|hy
    · exact ⟨_,q.retime w.right (fun i hi =>
        ⟨(w.valid i hi).2.1,(w.valid i hi).2.2.2⟩) (fun i hi => (w.step i hi).2),
        by simp [w.start.2,e]⟩
    · obtain ⟨u,p,u0⟩ := old y hy
      exact ⟨_,p.retime w.left (fun i hi =>
        ⟨(w.valid i hi).1,(w.valid i hi).2.2.1⟩) (fun i hi => (w.step i hi).1),
        by simp [w.start.1,u0]⟩

private def idx {r : ℤ} (t : Trace r) (i : ℕ) : Fin (t.n+1) := ⟨min i t.n,by omega⟩

private def paths (T : Tree V) {r : ℤ} (t : Trace r) (A : Set V) (l : ℤ) :
    Set (Fin (t.n+1) → V) := {p | p (idx t 0) ∈ A ∧ T.Follows l t (p ∘ idx t)}

private theorem paths_first {t : Trace (h-l)}
    (all : ∀ x ∈ A, ∃ u, T.Follows l t u ∧ u 0 = x) :
    (fun p => p (idx t 0)) '' T.paths t A l = A := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact hp.1
  · intro hx
    obtain ⟨u,hu,u0⟩ := all x hx
    refine ⟨fun i => u i.val, ⟨by simpa [idx,u0] using hx, ⟨?_,?_⟩⟩,by simp [idx,u0]⟩
    · intro i hi
      simpa [idx,min_eq_left hi] using hu.1 i hi
    · intro i hi
      simpa [idx,min_eq_left (show i+1 ≤ t.n from hi),min_eq_left (show i ≤ t.n by omega)]
        using hu.2 i hi

private theorem paths_closed {t : Trace (h-l)} (ht : Through t) (az : T.AtLevel A l)
    (cl : T.Closed A) ⦃p q⦄ (hp : p ∈ T.paths t A l) (hq : q ∈ T.paths t A l) :
    (fun j => T.f (p j) (q j)) ∈ T.paths t A l := by
  have mem := cl hp.1 hq.1
  exact ⟨mem,hp.2.mul hq.2 (.inl (by simpa [ht.1] using az mem))⟩

/-- The ordinary part of a moved jump. Distinct components of departure
remain distinct at every position, so every projected list has two values. -/
theorem jump_path (T : Tree V) [Finite V] {l h : ℤ} {A : Set V}
    (pos : l < h) (ga : T.Good A) (az : T.AtLevel A l)
    (reach : ∀ x ∈ A, ∃ y, T.Conn l h x y ∧ T.z y = h)
    (multi : ∃ x ∈ A, ∃ y ∈ A, ¬T.Conn l h x y) :
    ∃ B, T.AtLevel B h ∧ T.Chain l h A B := by
  obtain ⟨x,hx,y,hy,ne⟩ := multi
  obtain ⟨t,ht,all⟩ := common_clock pos az reach (Set.toFinite A) ⟨x,hx⟩
  have first := paths_first all
  have hn : (T.paths t A l).Nonempty := by
    obtain ⟨p,hp,_⟩ := (show x ∈ (fun p => p (idx t 0)) '' T.paths t A l by rw [first]; exact hx)
    exact ⟨p,hp⟩
  obtain ⟨B,sub,_,surj,strong⟩ := T.strong_subfamily hn (paths_closed ht az ga.1.1)
    (idx t 0) (by rw [first]; exact ga.1)
  let col (i : ℕ) := (fun p => p (idx t i)) '' B
  have zero : col 0 = A := surj.trans first
  have level (i) (hi : i ≤ t.n) : T.AtLevel (col i) (l + t.z i) := by
    rintro _ ⟨p,hp,rfl⟩
    exact (sub hp).2.1 i hi
  have incl (i) (hi : i ≤ t.n) : T.Inside l h (col i) := by
    intro z hz
    unfold InBand
    rw [level i hi hz]
    have := t.bounds i hi
    omega
  have conn (p) (hp : p ∈ B) (i) (hi : i ≤ t.n) :
      T.Conn l h (p (idx t 0)) (p (idx t i)) :=
    (sub hp).2.connect (fun j hj => incl j hj ⟨p,hp,rfl⟩) i hi
  have good (i) (hi : i ≤ t.n) : T.Good (col i) := by
    refine ⟨strong _,?_,_,level i hi⟩
    rw [← zero] at hx hy
    obtain ⟨p,hp,rfl⟩ := hx
    obtain ⟨q,hq,rfl⟩ := hy
    refine ⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩, fun e => ne ?_⟩
    have w := conn p hp i hi
    dsimp only at e
    rw [e] at w
    exact w.trans (conn q hq i hi).symm
  have chain (i) (hi : i ≤ t.n) : T.Chain l h A (col i) := by
    induction i with
    | zero =>
      rw [← zero]
      exact .refl (good _ hi) (incl _ hi)
    | succ i ih =>
      refine .step (ih (by omega)) (good _ hi) (incl _ hi) ⟨?_,?_⟩ <;>
        rintro _ ⟨p,hp,rfl⟩ <;> exact ⟨_,⟨p,hp,rfl⟩,(sub hp).2.2 i hi⟩
  exact ⟨_,by simpa [ht.2] using level t.n le_rfl,chain _ le_rfl⟩

end Toronto.Tree
