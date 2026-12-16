import Cover

/- Recover the reflection action without any
   compatibility assumption on the other three presented generators. -/
namespace Marin.Paths
open Rigidity
noncomputable section
set_option maxHeartbeats 1400000
variable (r : Root)

def lab : DeckWord → Mirror → Mirror
  | [] => id
  | i :: w => fun a => lab w (conj (gen i) a)

lemma lab_mirror (w) (a) : lab w (mirror a) = mirror (relabel w a) := by
  induction w generalizing a with
  | nil => rfl
  | cons i w ih => simp only [lab,relabel,← ih,Labels.action]

lemma lab_conj (w a b) : lab w (conj a b) = conj (lab w a) (lab w b) := by
  have d : ∀ p x y, conj p (conj x y) = conj (conj p x) (conj p y) := by decide +kernel
  induction w generalizing a b with
  | nil => rfl
  | cons i w ih => simp only [lab]; rw [d,ih]

def β (b : B r) := lab (Classical.choose (represented r (covering r) b))

lemma beta_close (w p) : β r (close r w p) = lab w := by
  unfold β
  generalize he : close r w p = b
  obtain ⟨q,hq⟩ := Classical.choose_spec (represented r (covering r) b)
  let u := Classical.choose (represented r (covering r) b)
  obtain ⟨e,_⟩ := Paths.compare r (covering r) q p (invariant r u base)
    (invariant r w base) (hq.trans he.symm)
  have eq := axes_eq r e
  funext x
  obtain ⟨a,rfl⟩ := Labels.labels.surjective x
  change lab u (mirror a) = lab w (mirror a)
  rw [lab_mirror,lab_mirror]
  apply (show ∀ b c, (∀ p, swap b p = swap c p) → b = c by decide)
  intro t
  apply (Function.LeftInverse.injective (show Function.LeftInverse (axes w.reverse)
    (axes w) from undo w))
  have g := intertwine u t a
  rw [eq] at g
  exact g.symm.trans (intertwine w t a)

lemma beta_mul (x y : B r) (p) : β r (x*y) p = β r x (β r y p) := by
  obtain ⟨u,q,rfl⟩ := represented r (covering r) x
  obtain ⟨v,s,rfl⟩ := represented r (covering r) y
  rw [← close_join,beta_close,beta_close,beta_close]
  suffices ∀ w : DeckWord, ∀ a, lab (w ++ u) a = lab u (lab w a) from this v p
  intro w
  induction w <;> simp [lab, *]

lemma beta_one (a) : β r 1 a = a := by
  have h : close r [] (Path.refl base) = 1 := by apply CategoryTheory.Aut.ext; rfl
  rw [← h,beta_close]; rfl

lemma beta_gen (i a) : β r (generator r i) a = conj (gen i) a := by
  rw [generator,beta_close]; rfl

lemma beta_conj (x a b) : β r x (conj a b) = conj (β r x a) (β r x b) := lab_conj _ _ _

lemma transitive (a) : ∃ x, β r x (gen 0) = a := by
  obtain ⟨j,rfl⟩ := Labels.labels.surjective a
  change ∃ x, β r x (gen 0) = mirror j
  rw [← show orbitMirror j = mirror j from by
    simpa only [show slot (idx j) = j from numbering.right_inv j] using
      mirrors.2.2.2.2.1 (idx j)]
  cases j with
  | v => exact ⟨1,beta_one _ _⟩
  | X i => exact ⟨generator r i.succ,beta_gen _ _ _⟩
  | A i => exact ⟨generator r 0 * generator r i.succ,by rw [beta_mul,beta_gen,beta_gen]; rfl⟩
  | P => exact ⟨generator r 2 * generator r 1,by rw [beta_mul,beta_gen,beta_gen]; rfl⟩
  | Q => exact ⟨generator r 1 * generator r 2,by rw [beta_mul,beta_gen,beta_gen]; rfl⟩

def lin (b c a : Mirror) : Mirror :=
  (b.1*a.1 + (c.1-b.1)*a.2, b.2*a.1 + (c.2-b.2)*a.2)

lemma linear (b c x y) : lin b c (conj x y) = conj (lin b c x) (lin b c y) := by
  apply Prod.ext <;> simp [lin,conj] <;> ring

variable {r}
lemma labels_of_laws {g : Fin 4 → B r} (laws : Laws g) (s : g 0 = generator r 0) :
    ∃ b c, ∀ i a, β r (g i) (lin b c a) = lin b c (conj (gen i) a) := by
  let z := gen 0
  let t := fun i : Fin 3 => β r (g 0 * g i.succ) z
  have act (i : Fin 3) (a) : β r (g i.succ) a = conj (t i) a := by
    let h := g 0 * g i.succ
    have e : h * g 0 = g i.succ * h := (laws.braid i).trans (mul_assoc _ _ _)
    have v := congrArg (fun x => β r x (β r h⁻¹ a)) e
    dsimp only at v
    rw [beta_mul,beta_mul (x := g i.succ), ← beta_mul r h h⁻¹,
      mul_inv_cancel,beta_one,s,beta_gen,beta_conj,← beta_mul r, mul_inv_cancel,beta_one] at v
    exact v.symm
  have pair : g (2 : Fin 3).succ * g (1 : Fin 3).succ = g (1 : Fin 3).succ * g (0 : Fin 3).succ :=
    laws.pair 2
  have d := congrArg (fun x => β r x z) pair
  dsimp only at d
  rw [beta_mul,beta_mul,act,act,act,act] at d
  refine ⟨t 0,t 1,fun i a => ?_⟩
  rw [linear]
  induction i using Fin.cases with
  | zero =>
    rw [s,beta_gen,show lin (t 0) (t 1) (gen 0) = gen 0 by simp [lin,gen]]
  | succ i =>
    rw [act]
    congr 1
    have step : ∀ b c u, conj u (conj c (gen 0)) = conj c (conj b (gen 0)) →
        b = lin b c (gen 1) ∧ c = lin b c (gen 2) ∧ u = lin b c (gen 3) := by decide +kernel
    obtain ⟨a₀,a₁,a₂⟩ := step _ _ _ d
    fin_cases i
    · exact a₀
    · exact a₁
    · exact a₂

/-- The fourth letter is forced. Surjectivity forces independence of
    the first two T labels. No prescribed primitive root orientation. -/
theorem align (p : Braid →* B r) (onto : Function.Surjective p)
    (s : p (generators 0) = generator r 0) :
    ∃ E : Rigidity.Slot ≃ Rigidity.Slot, E Slot.v = Slot.v ∧
      ∀ i a, β r (p (generators i)) (mirror (E a)) = mirror (E (Labels.permute i a)) := by
  have law : Laws (p ∘ generators) := by
    have h := laws presented
    constructor
    · intro i; simp only [Function.comp_apply,← map_mul,h.braid]
    · intro i; simp only [Function.comp_apply,D,← map_mul]; exact congrArg p (h.pair i)
  obtain ⟨b,c,act⟩ := labels_of_laws law s
  have reach (x : Braid) (t : Mirror) : ∃ a, β r (p x) (lin b c t) = lin b c a := by
    obtain ⟨w,rfl⟩ : ∃ w, Braid.ofWord w = x := Quotient.exists_rep x
    induction w with
    | nil =>
      change ∃ a, β r (p 1) _ = _
      rw [map_one,beta_one]
      exact ⟨_,rfl⟩
    | cons l w ih =>
      obtain ⟨a,ha⟩ := ih
      change ∃ a, β r (p (Braid.ofWord [l] * Braid.ofWord w)) _ = _
      rw [map_mul,beta_mul,ha]
      obtain ⟨i,_|_⟩ := l
      · refine ⟨conj (gen i) a,?_⟩
        have h := act i (conj (gen i) a)
        rw [show ∀ x y, conj x (conj x y) = y by decide] at h
        have e : Braid.ofWord [(i,false)] * generators i = 1 := Braid.ofWord_rel (.cancel i false)
        rw [← h,Function.comp_apply,← beta_mul,← map_mul,e,map_one,beta_one]
      · exact ⟨_,act i a⟩
  have sur : Function.Surjective (lin b c) := by
    intro a
    obtain ⟨x,hx⟩ := transitive r a
    obtain ⟨y,rfl⟩ := onto x
    obtain ⟨t,ht⟩ := reach y (gen 0)
    rw [show lin b c (gen 0) = gen 0 by simp [lin,gen],hx] at ht
    exact ⟨t,ht.symm⟩
  let L := Equiv.ofBijective (lin b c) (Finite.surjective_iff_bijective.mp sur)
  let E := (Labels.labels.trans L).trans Labels.labels.symm
  have key (a) : mirror (E a) = lin b c (mirror a) := Labels.labels.right_inv _
  refine ⟨E,Labels.labels.injective ?_,fun i a => ?_⟩
  · change mirror (E Slot.v) = mirror Slot.v
    rw [key]; simp [lin,mirror]
  · rw [key,key,Labels.action]; exact act i _

#print axioms align
end
end Marin.Paths
