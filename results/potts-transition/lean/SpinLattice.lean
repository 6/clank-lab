import Route

namespace Potts.FK

def Compatible {X : Type} {q : Nat} (z : Fin q)
    (P : X → Prop) (A : X → X → Prop) (f : X → Fin q) : Prop :=
  (∀ x, P x → f x = z) ∧ (∀ x y, A x y → f x = f y)

noncomputable def compatibleSpins {X : Type} {q : Nat} (z : Fin q)
    (spins : List (X → Fin q)) (P : X → Prop) (A : X → X → Prop) :
    List (X → Fin q) :=
  open Classical in
  spins.filter (fun f => decide (Compatible z P A f))

/-- Number of listed spins satisfying the pins and the equality constraints. -/
noncomputable def count {X : Type} {q : Nat} (z : Fin q)
    (spins : List (X → Fin q)) (P : X → Prop) (A : X → X → Prop) : Nat :=
  (compatibleSpins z spins P A).length

private theorem mem_compatibleSpins {X : Type} {q : Nat} {z : Fin q}
    {spins : List (X → Fin q)} {P : X → Prop} {A : X → X → Prop}
    {f : X → Fin q} :
    f ∈ compatibleSpins z spins P A ↔ f ∈ spins ∧ Compatible z P A f := by
  classical
  simp [compatibleSpins]

private theorem nodup_compatibleSpins {X : Type} {q : Nat} {z : Fin q}
    {spins : List (X → Fin q)} {P : X → Prop} {A : X → X → Prop}
    (hn : spins.Nodup) : (compatibleSpins z spins P A).Nodup :=
  hn.filter _

private def listPairs {α β : Type} (as : List α) (bs : List β) : List (α × β) :=
  as.flatMap fun a => bs.map (fun b => (a, b))

private theorem mem_listPairs {α β : Type} {as : List α} {bs : List β} {p : α × β} :
    p ∈ listPairs as bs ↔ p.1 ∈ as ∧ p.2 ∈ bs := by
  rcases p with ⟨a, b⟩
  simp [listPairs, List.mem_flatMap, List.mem_map, Prod.mk.injEq]

@[simp] private theorem length_listPairs {α β : Type} (as : List α) (bs : List β) :
    (listPairs as bs).length = as.length * bs.length := by
  induction as with
  | nil => simp [listPairs]
  | cons a as ih =>
    change ((bs.map (fun b => (a, b))) ++ listPairs as bs).length = (a :: as).length * bs.length
    simp only [List.length_append, List.length_map, List.length_cons, ih, Nat.succ_mul,
      Nat.add_comm]

private theorem nodup_listPairs {α β : Type} {as : List α} {bs : List β}
    (ha : as.Nodup) (hb : bs.Nodup) : (listPairs as bs).Nodup := by
  change (listPairs as bs).Pairwise (· ≠ ·)
  rw [listPairs, List.pairwise_flatMap]
  constructor
  · intro a _
    rw [List.pairwise_map]
    exact hb.imp (fun h e => h (congrArg Prod.snd e))
  · apply ha.imp
    intro a a' haa p hp p' hp' e
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨b', _, rfl⟩ := List.mem_map.mp hp'
    exact haa (congrArg Prod.fst e)

private theorem length_le_of_injection {α β : Type} {as : List α} {bs : List β}
    (ha : as.Nodup) (F : α → β)
    (hm : ∀ a ∈ as, F a ∈ bs)
    (hi : ∀ a ∈ as, ∀ b ∈ as, F a = F b → a = b) : as.length ≤ bs.length := by
  have hmap : (as.map F).Nodup := by
    change (as.map F).Pairwise (· ≠ ·)
    rw [List.pairwise_map]
    exact ha.imp_of_mem (fun {a b} ha hb hab he => hab (hi a ha b hb he))
  have hsub : as.map F ⊆ bs := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact hm a ha
  simpa using hmap.length_le_of_subset hsub

private theorem exists_representative {X : Type} (R : X → X → Prop)
    (T : X → Prop) (c : Quot R) :
    ∃ x, Quot.mk R x = c ∧ ((∃ y, Quot.mk R y = c ∧ T y) → T x) := by
  by_cases h : ∃ y, Quot.mk R y = c ∧ T y
  · obtain ⟨x, hx, ht⟩ := h
    exact ⟨x, hx, fun _ => ht⟩
  · revert h
    refine Quot.inductionOn c ?_
    intro x h
    exact ⟨x, rfl, fun ht => False.elim (h ht)⟩

private noncomputable def representative {X : Type} (R : X → X → Prop)
    (T : X → Prop) (c : Quot R) : X :=
  Classical.choose (exists_representative R T c)

private theorem representative_spec {X : Type} (R : X → X → Prop)
    (T : X → Prop) (c : Quot R) :
    Quot.mk R (representative R T c) = c ∧
      ((∃ y, Quot.mk R y = c ∧ T y) → T (representative R T c)) :=
  Classical.choose_spec (exists_representative R T c)

-- Use z as the origin for addition modulo q.
private def mix {q : Nat} (z a b : Fin q) : Fin q :=
  ⟨(a.val + b.val + (q - z.val)) % q, Nat.mod_lt _ (Nat.zero_lt_of_lt z.isLt)⟩

private theorem mix_self {q : Nat} (z : Fin q) : mix z z z = z := by
  apply Fin.ext
  change (z.val + z.val + (q - z.val)) % q = z.val
  rw [Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_lt z.isLt), Nat.add_mod_right,
    Nat.mod_eq_of_lt z.isLt]

private theorem mix_comm {q : Nat} (z a b : Fin q) : mix z a b = mix z b a := by
  apply Fin.ext
  change (a.val + b.val + (q - z.val)) % q = (b.val + a.val + (q - z.val)) % q
  rw [Nat.add_comm a.val b.val]

private theorem mix_cancel {q : Nat} {z a b c : Fin q}
    (he : mix z a b = mix z a c) : b = c := by
  let k := a.val + (q - z.val)
  have h (v : Fin q) : (mix z a v).val = (v.val + k) % q := by
    change (a.val + v.val + (q - z.val)) % q = (v.val + k) % q
    rw [Nat.add_comm a.val v.val, Nat.add_assoc]
  have recover (v : Fin q) : ((v.val + k) % q + (q - k % q)) % q = v.val := by
    have hlt : k % q < q := Nat.mod_lt _ (Nat.zero_lt_of_lt z.isLt)
    rw [Nat.mod_add_mod]
    calc
      (v.val + k + (q - k % q)) % q =
          (v.val + k % q + (q - k % q)) % q := by
        rw [Nat.add_right_comm v.val k (q - k % q),
          Nat.add_right_comm v.val (k % q) (q - k % q), Nat.add_mod_mod]
      _ = v.val := by
        rw [Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_lt hlt), Nat.add_mod_right,
          Nat.mod_eq_of_lt v.isLt]
  have hv := congrArg Fin.val he
  rw [h, h] at hv
  exact Fin.ext ((recover b).symm.trans
    ((congrArg (fun n => (n + (q - k % q)) % q) hv).trans (recover c)))

/-- A compatible pair for the two input constraints determines a pair for
their intersection and union. The second output records one colour per
union component. A pinned vertex supplies the representative when available. -/
theorem spinLattice {X : Type} {q : Nat} (z : Fin q) (spins : List (X → Fin q))
    (hn : spins.Nodup) (xs : List X)
    (hall : ∀ f, f ∈ spins ↔ ∀ x, x ∉ xs → f x = z)
    (P Q : X → Prop) (hp : ∀ x, Q x → P x) (A B : X → X → Prop) :
    count z spins P A * count z spins Q B ≤
      count z spins Q (fun x y => A x y ∧ B x y) *
        count z spins P (fun x y => A x y ∨ B x y) := by
  let R := fun x y => A x y ∨ B x y
  let repr := representative R (fun x => P x ∨ x ∉ xs)
  let F (p : (X → Fin q) × (X → Fin q)) :=
    (fun x => mix z (p.1 x) (p.2 x), fun x => p.1 (repr (Quot.mk R x)))
  have rep_mem (x : X) : Quot.mk R (repr (Quot.mk R x)) = Quot.mk R x :=
    (representative_spec R _ _).1
  have rep_pin (x : X) (hx : P x ∨ x ∉ xs) : P (repr (Quot.mk R x)) ∨ repr (Quot.mk R x) ∉ xs :=
    (representative_spec R (fun y => P y ∨ y ∉ xs) _).2 ⟨x, rfl, hx⟩
  have admissible (p : (X → Fin q) × (X → Fin q))
      (hf : p.1 ∈ spins ∧ Compatible z P A p.1) (hg : p.2 ∈ spins ∧ Compatible z Q B p.2) :
      (F p).1 ∈ compatibleSpins z spins Q (fun x y => A x y ∧ B x y) ∧
        (F p).2 ∈ compatibleSpins z spins P R := by
    have pinned (x : X) (hx : P x ∨ x ∉ xs) : (F p).2 x = z := by
      change p.1 (repr (Quot.mk R x)) = z
      rcases rep_pin x hx with h | h
      · exact hf.2.1 _ h
      · exact (hall _).mp hf.1 _ h
    constructor
    · apply mem_compatibleSpins.mpr
      refine ⟨(hall _).mpr ?_, ?_, ?_⟩
      · intro x hx
        change mix z (p.1 x) (p.2 x) = z
        rw [(hall _).mp hf.1 x hx, (hall _).mp hg.1 x hx, mix_self]
      · intro x hx
        change mix z (p.1 x) (p.2 x) = z
        rw [hf.2.1 x (hp x hx), hg.2.1 x hx, mix_self]
      · intro x y hxy
        change mix z (p.1 x) (p.2 x) = mix z (p.1 y) (p.2 y)
        rw [hf.2.2 x y hxy.1, hg.2.2 x y hxy.2]
    · exact mem_compatibleSpins.mpr ⟨(hall _).mpr (fun x hx => pinned x (Or.inr hx)),
        fun x hx => pinned x (Or.inl hx),
        fun _ _ hxy => congrArg (fun c => p.1 (repr c)) (Quot.sound hxy)⟩
  have recover (p p' : (X → Fin q) × (X → Fin q))
      (hf : Compatible z P A p.1) (hg : Compatible z Q B p.2)
      (hf' : Compatible z P A p'.1) (hg' : Compatible z Q B p'.2)
      (he : F p = F p') : p = p' := by
    have sum_eq (x : X) : mix z (p.1 x) (p.2 x) = mix z (p'.1 x) (p'.2 x) :=
      congrFun (congrArg Prod.fst he) x
    have second_eq (x : X) (h : p.1 x = p'.1 x) : p.2 x = p'.2 x := by
      apply mix_cancel (z := z) (a := p'.1 x)
      simpa only [h] using sum_eq x
    have first_eq (x : X) (h : p.2 x = p'.2 x) : p.1 x = p'.1 x := by
      apply mix_cancel (z := z) (a := p'.2 x)
      rw [mix_comm z (p'.2 x) (p.1 x), mix_comm z (p'.2 x) (p'.1 x)]
      simpa only [h] using sum_eq x
    -- Agreement is constant on each quotient class because it propagates over each edge.
    let agrees (x : X) := p.1 x = p'.1 x ∧ p.2 x = p'.2 x
    have edge (x y : X) (hxy : R x y) : agrees x = agrees y := by
      apply propext
      rcases hxy with ha | hb
      · have eq_iff : p.1 x = p'.1 x ↔ p.1 y = p'.1 y := by
          rw [hf.2 x y ha, hf'.2 x y ha]
        exact ⟨fun hx => ⟨eq_iff.mp hx.1, second_eq y (eq_iff.mp hx.1)⟩,
          fun hy => ⟨eq_iff.mpr hy.1, second_eq x (eq_iff.mpr hy.1)⟩⟩
      · have eq_iff : p.2 x = p'.2 x ↔ p.2 y = p'.2 y := by
          rw [hg.2 x y hb, hg'.2 x y hb]
        exact ⟨fun hx => ⟨first_eq y (eq_iff.mp hx.2), eq_iff.mp hx.2⟩,
          fun hy => ⟨first_eq x (eq_iff.mpr hy.2), eq_iff.mpr hy.2⟩⟩
    have all_agree (x : X) : agrees x := by
      let y := repr (Quot.mk R x)
      have hfy : p.1 y = p'.1 y := congrFun (congrArg Prod.snd he) x
      have hy : agrees y := ⟨hfy, second_eq y hfy⟩
      have hyx : agrees y = agrees x :=
        congrArg (Quot.lift agrees edge) (rep_mem x)
      exact hyx ▸ hy
    exact Prod.ext (funext fun x => (all_agree x).1) (funext fun x => (all_agree x).2)
  unfold count
  simpa only [length_listPairs] using
    (length_le_of_injection
      (nodup_listPairs (nodup_compatibleSpins (P := P) (A := A) (z := z) hn)
        (nodup_compatibleSpins (P := Q) (A := B) (z := z) hn))
      (bs := listPairs (compatibleSpins z spins Q (fun x y => A x y ∧ B x y))
        (compatibleSpins z spins P R)) F
      (fun p h => mem_listPairs.mpr
        (admissible p (mem_compatibleSpins.mp (mem_listPairs.mp h).1)
          (mem_compatibleSpins.mp (mem_listPairs.mp h).2)))
      (fun p h p' h' he => recover p p'
        (mem_compatibleSpins.mp (mem_listPairs.mp h).1).2
        (mem_compatibleSpins.mp (mem_listPairs.mp h).2).2
        (mem_compatibleSpins.mp (mem_listPairs.mp h').1).2
        (mem_compatibleSpins.mp (mem_listPairs.mp h').2).2 he))

private theorem count_le_pin (z : Fin q) (spins : List (X → Fin q))
    (hn : spins.Nodup) (xs : List X)
    (hall : ∀ f, f ∈ spins ↔ ∀ x, x ∉ xs → f x = z)
    (P : X → Prop) (A : X → X → Prop) (x : X) :
    count z spins P A ≤ q * count z spins (fun y => P y ∨ y = x) A := by
  classical
  let recolour (f : X → Fin q) (y : X) :=
    if Quot.mk A y = Quot.mk A x then z else f y
  let F (f : X → Fin q) := (f x, recolour f)
  have admissible (f : X → Fin q) (hf : f ∈ spins) (h : Compatible z P A f) :
      recolour f ∈ compatibleSpins z spins (fun y => P y ∨ y = x) A := by
    apply mem_compatibleSpins.mpr
    refine ⟨(hall _).mpr ?_, ?_, ?_⟩
    · intro y hy
      simp [recolour, (hall _).mp hf y hy]
    · intro y hy
      rcases hy with hy | rfl
      · simp [recolour, h.1 y hy]
      · simp [recolour]
    · intro u v huv
      have e : Quot.mk A u = Quot.mk A v := Quot.sound huv
      simp only [recolour, e, h.2 u v huv]
  have recover (f g : X → Fin q)
      (hf : Compatible z P A f) (hg : Compatible z P A g) (h : F f = F g) : f = g := by
    funext y
    by_cases e : Quot.mk A y = Quot.mk A x
    · have hfx : f y = f x := congrArg (Quot.lift f hf.2) e
      have hgx : g y = g x := congrArg (Quot.lift g hg.2) e
      exact hfx.trans ((congrArg Prod.fst h).trans hgx.symm)
    · have he : recolour f y = recolour g y := congrFun (congrArg Prod.snd h) y
      simpa only [recolour, ite_eq_right e] using he
  unfold count
  simpa only [length_listPairs, List.length_finRange] using
    (length_le_of_injection (nodup_compatibleSpins (z := z) (P := P) (A := A) hn)
      (bs := listPairs (List.finRange q) (compatibleSpins z spins (fun y => P y ∨ y = x) A))
      F (fun f hf => mem_listPairs.mpr ⟨List.mem_finRange (f x),
        admissible f (mem_compatibleSpins.mp hf).1 (mem_compatibleSpins.mp hf).2⟩)
      (fun f hf g hg h => recover f g (mem_compatibleSpins.mp hf).2
        (mem_compatibleSpins.mp hg).2 h))

/-- Adding a list of pins costs at most one factor of `q` per list entry. -/
theorem count_le_pinList {X : Type} {q : Nat} (z : Fin q) (spins : List (X → Fin q))
    (hn : spins.Nodup) (xs : List X)
    (hall : ∀ f, f ∈ spins ↔ ∀ x, x ∉ xs → f x = z)
    (P : X → Prop) (A : X → X → Prop) (pins : List X) :
    count z spins P A ≤ q ^ pins.length * count z spins (fun y => P y ∨ y ∈ pins) A := by
  induction pins generalizing P with
  | nil => simp
  | cons x pins ih =>
    let P' (y : X) := P y ∨ y = x
    have he : (fun y => P' y ∨ y ∈ pins) = (fun y => P y ∨ y ∈ x :: pins) := by
      funext y
      simp [P', List.mem_cons, or_assoc]
    calc
      count z spins P A ≤ q * count z spins P' A :=
        count_le_pin z spins hn xs hall P A x
      _ ≤ q * (q ^ pins.length * count z spins (fun y => P' y ∨ y ∈ pins) A) :=
        Nat.mul_le_mul_left q (ih P')
      _ = _ := by rw [he, List.length_cons, Nat.pow_succ', Nat.mul_assoc]

#print axioms spinLattice
#print axioms count_le_pinList

end Potts.FK
