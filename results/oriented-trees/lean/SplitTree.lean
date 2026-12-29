import ContractTree

/-! Inverse operation used for the interior components. Split any
selection of nodes into pairs of adjacent halves. Old edges have one
lift apiece, and each new half must keep at least one old edge. -/
namespace Triad.Tree
variable {V H : Type} {E : V → V → Prop} {F : H → H → Prop} {q : V → H}
  {r x y a b : V} {u v : H}

namespace Root
variable {o : H} {T : Root F o} {cost : H → Nat}

inductive Weight (T : Root F o) (cost : H → Nat) : H → Nat → Prop
  | zero : Weight T cost o 0
  | add {u v : H} {n : Nat} : Weight T cost u n → T.Child u v → Weight T cost v (n + cost v)

theorem Weight.unique {i j} (s : T.Weight cost u i) (t : T.Weight cost u j) : i = j := by
  induction s generalizing j with
  | zero =>
    cases t with
    | zero => rfl
    | add _ e => have := T.zero; have := e.2; omega
  | add _ e ih =>
    cases t with
    | zero => have := T.zero; have := e.2; omega
    | add h g => exact congrArg (· + _) (ih ((g.parent e) ▸ h))

theorem weighted (T : Root F o) (cost : H → Nat) (bound : ∀ v, cost v ≤ 2) :
    ∃ w : H → Nat, w o = 0 ∧ (∀ v, w v ≤ 2*T.bound) ∧
      ∀ ⦃u v⦄, T.Child u v → w v = w u + cost v := by
  have ex (v) : ∃ n, T.Weight cost v n ∧ n ≤ 2*T.depth v := by
    induction T.all v with
    | self => exact ⟨_,.zero,Nat.zero_le _⟩
    | @step u v _ e ih =>
      obtain ⟨n,s,h⟩ := ih
      exact ⟨_,.add s e,by have := e.2; have := bound v; omega⟩
  let w := fun v => Classical.choose (ex v)
  have h := fun v => Classical.choose_spec (ex v)
  exact ⟨w,(h o).1.unique .zero,fun v =>
    Nat.le_trans (h v).2 (Nat.mul_le_mul_left _ (T.le v)),
    fun _ _ e => (h _).1.unique ((h _).1.add e)⟩
end Root

structure Expansion (E : V → V → Prop) (F : H → H → Prop) (q : V → H) : Prop where
  contract : Contract E F q
  fold : Fold E F q
  symm : ∀ {x y}, E x y → E y x
  irrefl : ∀ x, ¬ E x x
  pair : ∀ {x y}, q x = q y → x ≠ y → E x y
  atMost : ∀ {x y z}, q x = q y → q x = q z → x ≠ y → x ≠ z → y = z
  kept : ∀ x, ∃ y, E x y ∧ q x ≠ q y

namespace Expansion
variable (P : Expansion E F q) (T : Root F (q r))

/-- The two ends of the incoming edge, or the chosen root twice. -/
structure Ports (E : V → V → Prop) (q : V → H) (r : V) (T : Root F (q r)) where
  src : H → V
  dst : H → V
  proj : ∀ v, q (dst v) = v
  atRoot : dst (q r) = r
  edge : ∀ v, v ≠ q r → E (src v) (dst v) ∧ T.Child (q (src v)) v

include P in
theorem ports : Nonempty (Ports E q r T) := by
  have ex (v) : ∃ a b, q b = v ∧ (v = q r → b = r) ∧
      (v ≠ q r → E a b ∧ T.Child (q a) v) := by
    by_cases eq : v = q r
    · exact ⟨r,r,eq.symm,fun _ => rfl,fun h => (h eq).elim⟩
    obtain ⟨u,g,h⟩ := T.back v eq
    obtain ⟨_,a,b,e,ha,hb⟩ := P.contract.image.mp g
    exact ⟨a,b,hb,fun z => (eq z).elim,fun _ => ⟨e,by rw [ha]; exact ⟨g,h⟩⟩⟩
  let src := fun v => Classical.choose (ex v)
  let rest := fun v => Classical.choose_spec (ex v)
  let dst := fun v => Classical.choose (rest v)
  have h := fun v => Classical.choose_spec (rest v)
  exact ⟨⟨src,dst,fun v => (h v).1,(h _).2.1 rfl,fun v => (h v).2.2⟩⟩

variable {T} (p : Ports E q r T)

include P in
theorem incoming (e : E x y) (h : T.Child (q x) (q y)) :
    x = p.src (q y) ∧ y = p.dst (q y) := by
  have ne : q y ≠ q r := by
    intro eq
    have k := h.2
    rw [eq,T.zero] at k
    omega
  obtain ⟨g,j⟩ := p.edge _ ne
  exact P.fold.once e g (P.contract.image.mp h.1).1 (h.parent j) (p.proj _).symm

def Forward (p : Ports E q r T) (x y : V) :=
  (q x = q y ∧ x = p.dst (q y) ∧ x ≠ y) ∨ T.Child (q x) (q y)

include P in
theorem directs (e : E x y) : Forward p x y ∨ Forward p y x := by
  rcases P.fold.edge e with eq|adj
  · have ne : x ≠ y := fun h => P.irrefl _ (h ▸ e)
    by_cases h : x = p.dst (q y)
    · exact .inl (.inl ⟨eq,h,ne⟩)
    · have a := P.atMost eq (eq.trans (p.proj (q y)).symm) ne h
      exact .inr (.inl ⟨eq.symm,by rw [eq]; exact a,Ne.symm ne⟩)
  · exact (T.direction adj).imp Or.inr Or.inr

include P in
theorem parent (e : E x y) (up : Forward p x y) :
    (y = p.dst (q y) ∧ x = p.src (q y)) ∨ (y ≠ p.dst (q y) ∧ x = p.dst (q y)) := by
  rcases up with ⟨_,eq,ne⟩|h
  · exact .inr ⟨fun z => ne (eq.trans z.symm),eq⟩
  · exact .inl (P.incoming p e h).symm

include P in
theorem back (y) (ne : y ≠ r) : ∃ x, E x y ∧ Forward p x y := by
  by_cases h : y = p.dst (q y)
  · have k : q y ≠ q r := fun eq => ne (h.trans ((congrArg p.dst eq).trans p.atRoot))
    obtain ⟨e,g⟩ := p.edge _ k
    rw [← h] at e
    exact ⟨_,e,.inr g⟩
  · exact ⟨_,P.pair (p.proj (q y)) (Ne.symm h),.inl ⟨p.proj _,rfl,Ne.symm h⟩⟩

include P p in
theorem expandRoot : Nonempty (Root E r) := by
  classical
  let offset := fun x => if x = p.dst (q x) then 0 else 1
  have small (x) : offset x ≤ 1 := by unfold offset; split <;> decide
  obtain ⟨w,zero,bound,step⟩ := T.weighted (fun v => offset (p.src v) + 1)
    (fun v => Nat.succ_le_succ (small _))
  let d := fun x => w (q x) + offset x
  have up {x y} (e : E x y) (h : Forward p x y) : d y = d x + 1 := by
    rcases h with ⟨eq,h,ne⟩|f
    · have a : y ≠ p.dst (q y) := fun b => ne (h.trans b.symm)
      simp only [d,offset,eq,ite_eq_right a,ite_eq_left h,Nat.add_zero]
    · obtain ⟨i,j⟩ := P.incoming p e f
      have a : offset y = 0 := ite_eq_left j
      unfold d
      rw [step f,a,Nat.add_zero,← i,Nat.add_assoc]
  have forward {x y} (e : E x y) (h : d y = d x + 1) : Forward p x y :=
    (P.directs p e).resolve_right (fun bad => by have := up (P.symm e) bad; omega)
  refine ⟨⟨d,2*T.bound+1,fun x => Nat.add_le_add (bound _) (small _),
    by simp [d,zero,offset,p.atRoot],P.symm,fun e =>
      (P.directs p e).imp (up e) (up (P.symm e)),?_,?_⟩⟩
  · intro y ne
    obtain ⟨x,e,h⟩ := P.back p y ne
    exact ⟨x,e,up e h⟩
  · intro y x z e f a b
    rcases P.parent p e (forward e a) with ⟨u,g⟩|⟨u,g⟩ <;>
      rcases P.parent p f (forward f b) with ⟨v,h⟩|⟨v,h⟩ <;>
      first | exact g.trans h.symm | contradiction

include P in
theorem rooted (tree : Rooted F) : Rooted E := by
  intro r
  obtain ⟨T⟩ := tree (q r)
  obtain ⟨p⟩ := P.ports T
  exact P.expandRoot p

include P in
theorem leaf (h : Leaf E x) : Leaf F (q x) ∧ ∀ y, q y = q x → y = x := by
  obtain ⟨z,g,k⟩ := P.kept x
  have single (y) (e : q y = q x) : y = x := by
    apply Classical.byContradiction
    intro ne
    have eq := h.2 y z (P.pair e.symm (Ne.symm ne)) g
    exact k (e.symm.trans (congrArg q eq))
  have only (u) (e : F (q x) u) : u = q z := by
    obtain ⟨_,a,b,f,s,t⟩ := P.contract.image.mp e
    rw [single _ s] at f
    exact t.symm.trans (congrArg q (h.2 b z f g))
  exact ⟨⟨⟨q z,P.contract.image.mpr ⟨k,_,_,g,rfl,rfl⟩⟩,
    fun u v e f => (only _ e).trans (only _ f).symm⟩,single⟩

include P in
theorem three (bound : Three F) : Three E := by
  intro a b c d ha hb hc hd
  obtain ⟨i,s⟩ := P.leaf ha
  obtain ⟨j,t⟩ := P.leaf hb
  obtain ⟨k,u⟩ := P.leaf hc
  obtain ⟨l,v⟩ := P.leaf hd
  rcases bound _ _ _ _ i j k l with h|h|h|h|h|h
  · exact .inl (t _ h)
  · exact .inr (.inl (u _ h))
  · exact .inr (.inr (.inl (v _ h)))
  · exact .inr (.inr (.inr (.inl (u _ h))))
  · exact .inr (.inr (.inr (.inr (.inl (v _ h)))))
  · exact .inr (.inr (.inr (.inr (.inr (v _ h)))))

#print axioms rooted
#print axioms three
end Expansion
end Triad.Tree
