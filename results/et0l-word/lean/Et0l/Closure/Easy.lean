import Et0l.Closure.Transduce
import Et0l.Plane.Main

/-!
# Virtually free groups have ET0L word problems, and the choice of generators

`VirtuallyFree.isET0L` is one direction of Theorem 1.1. `IsET0L.subgroup` says that an ET0L word
problem gives ET0L word problems for all finitely generated subgroups and all finite generating
sets. `not_isET0L_of_plane` applies this to the plane. None of them uses a cited theorem.
-/

namespace Et0l

section Machine
variable {A B Q F G : Type*} [Group F] [Group G]

/-- The output of a machine that satisfies `f (out q b) = (c q)⁻¹ * ψ b * c (δ q b)`. -/
theorem eval_outW (φ : A → F) (f : F →* G) (ψ : B → G) (c : Q → G) (δ : Q → B → Q)
    (out : Q → B → List A) (h : ∀ q b, f (eval φ (out q b)) = (c q)⁻¹ * ψ b * c (δ q b)) :
    ∀ (w : List B) (q : Q), f (eval φ (outW δ out q w)) = (c q)⁻¹ * eval ψ w * c (endS δ q w)
  | [], q => by simp [outW, endS, eval]
  | b :: w, q => by
      rw [outW, eval_append, map_mul, h, eval_outW φ f ψ c δ out h w]
      simp [endS, eval, mul_assoc]

/-- The main tool: `ψ` is translated into `φ` by a machine whose state returns to `q₀` on all
words of value one. -/
theorem IsET0L.translate [Finite A] [Finite B] [Finite Q] {φ : A → F}
    (hφ : IsET0L (wordProblem φ)) (f : F →* G) (hf : Function.Injective f) (ψ : B → G) (c : Q → G)
    (δ : Q → B → Q) (out : Q → B → List A) (hout : ∀ q b, out q b ≠ [])
    (h : ∀ q b, f (eval φ (out q b)) = (c q)⁻¹ * ψ b * c (δ q b)) (q₀ : Q)
    (hq : ∀ w, eval ψ w = 1 → endS δ q₀ w = q₀) : IsET0L (wordProblem ψ) := by
  convert hφ.machine δ out hout q₀ using 1
  ext w
  have h1 := eval_outW φ f ψ c δ out h w q₀
  constructor
  · intro hw
    have h2 := hq w hw
    refine ⟨h2, hf ?_⟩
    rw [h1, h2, show eval ψ w = 1 from hw]; simp
  · rintro ⟨h2, h3⟩
    rw [h2, show eval φ _ = 1 from h3, map_one] at h1
    have h4 : c q₀ * 1 * (c q₀)⁻¹ = eval ψ w := by rw [h1]; group
    change eval ψ w = 1
    simpa using h4.symm

end Machine

/-- Every element of the group is the value of a nonempty word. -/
theorem IsSymmGen.exists_word {A G : Type*} [Group G] [Nonempty A] {φ : A → G}
    (hφ : IsSymmGen φ) (g : G) : ∃ w : List A, w ≠ [] ∧ eval φ w = g := by
  have h1 : ∃ w : List A, eval φ w = g := by
    have hg : g ∈ Subgroup.closure (Set.range φ) := by rw [hφ.gen]; trivial
    induction hg using Subgroup.closure_induction with
    | mem x hx => obtain ⟨a, rfl⟩ := hx; exact ⟨[a], by simp [eval]⟩
    | one => exact ⟨[], by simp [eval]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨u, rfl⟩ := hx
      obtain ⟨v, rfl⟩ := hy
      exact ⟨u ++ v, eval_append u v⟩
    | inv x _ hx =>
      obtain ⟨u, rfl⟩ := hx
      clear * - hφ
      induction u with
      | nil => exact ⟨[], by simp [eval]⟩
      | cons a u ih =>
        obtain ⟨v, hv⟩ := ih
        obtain ⟨b, hb⟩ := hφ.symm a
        exact ⟨v ++ [b], by rw [eval_append, hv]; simp [eval, hb]⟩
  obtain ⟨w, hw⟩ := h1
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨b, hb⟩ := hφ.symm a
  exact ⟨a :: b :: w, by simp, by simpa [eval, hb] using hw⟩

section Free
variable {X : Type*}

/-- Letters for a free group: finitely many generators, their inverses and a letter of value one. -/
abbrev Let (T : Finset X) := Option (T × Bool)

/-- The value of a letter. -/
def lval {T : Finset X} : Let T → FreeGroup X
  | none => 1
  | some (x, b) => FreeGroup.mk [((x : X), b)]

/-- Balanced words. -/
inductive Bal {T : Finset X} : List (Let T) → Prop
  | nil : Bal []
  | one {w} : Bal w → Bal (none :: w)
  | pair {x b u v} : Bal u → Bal v → Bal (some (x, b) :: (u ++ some (x, !b) :: v))

theorem Bal.append {T : Finset X} {u v : List (Let T)} (hu : Bal u) (hv : Bal v) :
    Bal (u ++ v) := by
  induction hu with
  | nil => exact hv
  | one _ ih => exact ih.one
  | pair h1 _ _ ih2 => simpa using Bal.pair h1 ih2

theorem Bal.insert {T : Finset X} {m : List (Let T)} (hm : Bal m) {w : List (Let T)} (h : Bal w) :
    ∀ u v, w = u ++ v → Bal (u ++ m ++ v) := by
  induction h with
  | nil => intro u v h; obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h.symm; simpa using hm
  | @one w h ih =>
    intro u v huv
    cases u with
    | nil => simp only [List.nil_append] at huv ⊢; rw [← huv]; exact hm.append h.one
    | cons a u =>
      simp only [List.cons_append, List.cons.injEq] at huv ⊢
      obtain ⟨rfl, rfl⟩ := huv
      exact (ih u v rfl).one
  | @pair x b p q hp hq ih1 ih2 =>
    intro u v huv
    cases u with
    | nil => simp only [List.nil_append] at huv ⊢; rw [← huv]; exact hm.append (hp.pair hq)
    | cons a u =>
      simp only [List.cons_append, List.cons.injEq] at huv ⊢
      obtain ⟨rfl, huv⟩ := huv
      rcases List.append_eq_append_iff.1 huv with ⟨s, rfl, h2⟩ | ⟨s, rfl, rfl⟩
      · cases s with
        | nil =>
          simp only [List.nil_append] at h2
          subst h2
          have := (hp.append hm).pair (x := x) (b := b) hq
          simpa using this
        | cons d s =>
          simp only [List.cons_append, List.cons.injEq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          have := hp.pair (x := x) (b := b) (ih2 s v rfl)
          simpa using this
      · have := (ih1 u s rfl).pair (x := x) (b := b) hq
        simpa using this

theorem eval_lval {T : Finset X} (w : List (Let T)) :
    eval lval w = FreeGroup.mk (w.filterMap fun a => a.map fun x => ((x.1 : X), x.2)) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have h : eval lval (a :: w) = lval a * eval lval w := by simp [eval]
    rw [h, ih]
    cases a with
    | none => simp [lval]
    | some x => simp [lval, FreeGroup.mul_mk]

/-- The words of value one in a free group are the balanced words. -/
theorem bal_iff {T : Finset X} (w : List (Let T)) : Bal w ↔ eval lval w = 1 := by
  constructor
  · intro h
    induction h with
    | nil => simp [eval]
    | one _ ih => simpa [eval, lval] using ih
    | @pair x b u v _ _ ih1 ih2 =>
      have h1 : lval (some (x, b)) * lval (some (x, !b)) = (1 : FreeGroup X) := by
        simp only [lval, FreeGroup.mul_mk, FreeGroup.one_eq_mk]
        exact FreeGroup.Red.exact.2 ⟨[], (FreeGroup.Red.Step.not (L₁ := []) (L₂ := [])).to_red, .refl⟩
      have h2 : eval lval (some (x, b) :: (u ++ some (x, !b) :: v)) =
          lval (some (x, b)) * eval lval u * lval (some (x, !b)) * eval lval v := by
        simp [eval, mul_assoc]
      rw [h2, ih1, ih2, mul_one, mul_one, h1]
  · rw [eval_lval, FreeGroup.one_eq_mk, FreeGroup.Red.exact]
    rintro ⟨z, h1, h2⟩
    rw [FreeGroup.Red.nil_iff] at h2
    subst h2
    generalize hm : (w.filterMap fun a => a.map fun x => ((x.1 : X), x.2)) = m at h1
    -- words without letters of value one, up to inserting such letters
    have key : ∀ (m : List (X × Bool)), FreeGroup.Red m [] → ∀ w : List (Let T),
        (w.filterMap fun a => a.map fun x => ((x.1 : X), x.2)) = m → Bal w := by
      intro m hm
      induction hm using Relation.ReflTransGen.head_induction_on with
      | refl =>
        intro w
        induction w with
        | nil => intro _; exact .nil
        | cons a w ih =>
          cases a with
          | none => intro h; exact (ih (by simpa using h)).one
          | some x => intro h; simp at h
      | @head m m' hs _ ih =>
        cases hs with
        | @not L₁ L₂ x b =>
          intro w hw
          obtain ⟨w₁, w₂, rfl, h1, h2⟩ := List.filterMap_eq_append_iff.1 hw
          obtain ⟨p, a, w₃, rfl, hp, ha, h3⟩ := List.filterMap_eq_cons_iff.1 h2
          obtain ⟨p', a', w₄, rfl, hp', ha', h4⟩ := List.filterMap_eq_cons_iff.1 h3
          have hn : ∀ p : List (Let T), (∀ y ∈ p, y.map (fun x => ((x.1 : X), x.2)) = none) →
              Bal p := by
            intro p
            induction p with
            | nil => intro _; exact .nil
            | cons a p ih =>
              intro h
              have := h a (by simp)
              cases a with
              | none => exact (ih fun y hy => h y (by simp [hy])).one
              | some x => simp at this
          obtain ⟨y, rfl, hy⟩ := Option.map_eq_some_iff.1 ha
          obtain ⟨y', rfl, hy'⟩ := Option.map_eq_some_iff.1 ha'
          have h5 : y' = (y.1, !y.2) := by
            obtain ⟨h6, h7⟩ := Prod.mk.inj hy
            obtain ⟨h8, h9⟩ := Prod.mk.inj hy'
            exact Prod.ext (Subtype.ext (h8.trans h6.symm)) (by rw [h9, h7])
          subst h5
          have h6 : Bal (p ++ some y :: (p' ++ some (y.1, !y.2) :: [])) :=
            (hn p hp).append ((hn p' hp').pair .nil)
          have h7 := ih (w₁ ++ w₄) (by rw [List.filterMap_append, h1, h4])
          simpa using h6.insert h7 w₁ w₄ rfl
    exact key m h1 w hm

/-- The word problem of a free group for the letters `Let T` is ET0L. -/
theorem free_isET0L (T : Finset X) : IsET0L (wordProblem (lval : Let T → FreeGroup X)) := by
  let σ : Let T ⊕ Unit := .inr ()
  let S : Set ((Let T ⊕ Unit) × List (Let T ⊕ Unit)) := {x | (∃ a, x = (.inl a, [.inl a])) ∨
    x = (σ, []) ∨ x = (σ, [.inl none, σ]) ∨
    ∃ y : T × Bool, x = (σ, [.inl (some y), σ, .inl (some (y.1, !y.2)), σ])}
  have hS : S.Finite := by
    refine ((Set.finite_range fun a : Let T => ((.inl a, [.inl a]) :
      (Let T ⊕ Unit) × List (Let T ⊕ Unit))).union ((Set.finite_singleton (σ, [])).union
      ((Set.finite_singleton (σ, [.inl none, σ])).union (Set.finite_range fun y : T × Bool =>
        (σ, [.inl (some y), σ, .inl (some (y.1, !y.2)), σ]))))).subset ?_
    rintro x (⟨a, rfl⟩ | rfl | rfl | ⟨y, rfl⟩)
    · exact .inl ⟨a, rfl⟩
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr ⟨y, rfl⟩))
  let t := hS.toFinset
  have ht : ∀ x, x ∈ t ↔ x ∈ S := fun x => hS.mem_toFinset
  let H : System (Let T) Unit := ⟨[t], by
    intro t' h c
    obtain rfl := List.mem_singleton.1 h
    cases c with
    | inl a => exact ⟨_, (ht _).2 (.inl ⟨a, rfl⟩)⟩
    | inr u => exact ⟨[], (ht _).2 (.inr (.inl rfl))⟩, {[σ]}⟩
  convert isET0L_of H using 1
  ext w
  let val : Let T ⊕ Unit → FreeGroup X := Sum.elim lval fun _ => 1
  constructor
  · intro hw
    have key : ∀ w : List (Let T), Bal w → ∃ N, ∀ n, N ≤ n →
        Steps (List.replicate n t) [σ] (w.map .inl) := by
      have idle : ∀ (n : ℕ) (a : Let T), Steps (List.replicate n t) [.inl a] [.inl a] := by
        intro n a
        induction n with
        | zero => rfl
        | succ n ih =>
          exact ⟨[.inl a], ⟨[[.inl a]], .cons ((ht _).2 (.inl ⟨a, rfl⟩)) .nil, rfl⟩, ih⟩
      intro w hw
      induction hw with
      | nil =>
        refine ⟨1, fun n hn => ?_⟩
        obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
        exact ⟨[], ⟨[[]], .cons ((ht _).2 (.inr (.inl rfl))) .nil, rfl⟩, steps_nil' _⟩
      | one _ ih =>
        obtain ⟨N, ih⟩ := ih
        refine ⟨N + 1, fun n hn => ?_⟩
        obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
        refine ⟨[.inl none, σ], ⟨[_], .cons ((ht _).2 (.inr (.inr (.inl rfl)))) .nil, rfl⟩, ?_⟩
        exact steps_append (idle n none) (ih n (by omega))
      | @pair x b u v _ _ ih1 ih2 =>
        obtain ⟨N, ih1⟩ := ih1
        obtain ⟨M, ih2⟩ := ih2
        refine ⟨N + M + 1, fun n hn => ?_⟩
        obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
        refine ⟨[.inl (some (x, b)), σ, .inl (some (x, !b)), σ],
          ⟨[_], .cons ((ht _).2 (.inr (.inr (.inr ⟨(x, b), rfl⟩)))) .nil, rfl⟩, ?_⟩
        have := steps_append (idle n (some (x, b))) (steps_append (ih1 n (by omega))
          (steps_append (idle n (some (x, !b))) (ih2 n (by omega))))
        simpa using this
    obtain ⟨N, h⟩ := key w ((bal_iff w).2 hw)
    exact ⟨[σ], by simp [H], List.replicate N t, fun s hs => by
      rw [List.eq_of_mem_replicate hs]; simp [H], h N le_rfl⟩
  · rintro ⟨u, hu, ts, hts, h⟩
    have h1 : ∀ u v, Step t u v → eval val u = eval val v := by
      intro u
      induction u with
      | nil => intro v h; rw [step_nil h]
      | cons c u ih =>
        intro v h
        obtain ⟨y, v', h1, h2, rfl⟩ := step_cons h
        have h3 : val c = eval val y := by
          rcases (ht _).1 h1 with ⟨a, h⟩ | h | h | ⟨y, h⟩ <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          · simp [eval]
          · simp [eval, val, σ]
          · simp [eval, val, σ, lval]
          · have := (bal_iff [some y, some (y.1, !y.2)]).1 (Bal.pair (u := []) .nil .nil)
            simpa [eval, val, σ] using this.symm
        rw [eval_append, ← ih v' h2, ← h3]; simp [eval]
    have h2 : ∀ ts : List _, (∀ s ∈ ts, s ∈ H.tables) → ∀ u v, Steps ts u v →
        eval val u = eval val v := by
      intro ts
      induction ts with
      | nil => rintro _ u v rfl; rfl
      | cons s ts ih =>
        rintro hts u v ⟨z, h3, h4⟩
        have : s = t := by simpa [H] using hts s (by simp)
        subst this
        exact (h1 u z h3).trans (ih (fun s hs => hts s (by simp [hs])) z v h4)
    have h3 := h2 ts hts _ _ h
    have h4 : u = [σ] := by simpa [H] using hu
    subst h4
    have h5 : eval val (w.map .inl) = eval lval w := by simp [eval, val, Function.comp_def]
    rw [h5] at h3
    exact h3.symm.trans (by simp [eval, val, σ])

end Free

/-- Virtually free groups have ET0L word problems, for all finite lists of letters. -/
theorem VirtuallyFree.isET0L {G B : Type*} [Group G] [Finite B] (h : VirtuallyFree G) (ψ : B → G) :
    IsET0L (wordProblem ψ) := by
  classical
  obtain ⟨H, hH, hfree⟩ := h
  let e : H ≃* FreeGroup (IsFreeGroup.Generators H) := IsFreeGroup.toFreeGroup H
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let c : G ⧸ H → G := fun q => q.out
  let δ : G ⧸ H → B → G ⧸ H := fun q b => (ψ b)⁻¹ • q
  have hmem : ∀ q b, (c q)⁻¹ * ψ b * c (δ q b) ∈ H := by
    intro q b
    have h1 : ((ψ b * c (δ q b) : G) : G ⧸ H) = (c q : G) := by
      have h2 : ((c (δ q b) : G) : G ⧸ H) = (ψ b)⁻¹ • q := QuotientGroup.out_eq' _
      have h3 : ((c q : G) : G ⧸ H) = q := QuotientGroup.out_eq' _
      rw [← smul_eq_mul, ← MulAction.Quotient.smul_coe, h2, h3, smul_inv_smul]
    have := QuotientGroup.eq.1 h1.symm
    rwa [← mul_assoc] at this
  let u : G ⧸ H → B → List (IsFreeGroup.Generators H × Bool) := fun q b =>
    (e ⟨_, hmem q b⟩).toWord
  obtain ⟨T, hT⟩ : ∃ T : Finset (IsFreeGroup.Generators H), ∀ q b, ∀ x ∈ u q b, x.1 ∈ T := by
    have hfin : (⋃ y : (G ⧸ H) × B, {x | x ∈ (u y.1 y.2).map Prod.fst}).Finite :=
      Set.finite_iUnion fun y => List.finite_toSet _
    refine ⟨hfin.toFinset, fun q b x hx => hfin.mem_toFinset.2 ?_⟩
    exact Set.mem_iUnion.2 ⟨(q, b), List.mem_map.2 ⟨x, hx, rfl⟩⟩
  let out : G ⧸ H → B → List (Let T) := fun q b =>
    none :: (u q b).attach.map fun x => some (⟨x.1.1, hT q b x.1 x.2⟩, x.1.2)
  have hval : ∀ q b, eval lval (out q b) = e ⟨_, hmem q b⟩ := by
    intro q b
    have h1 : (out q b).filterMap (fun a => a.map fun x => ((x.1 : IsFreeGroup.Generators H), x.2))
        = u q b := by
      simp only [out, List.filterMap_cons, Option.map_none, List.filterMap_map]
      conv_rhs => rw [← List.attach_map_subtype_val (u q b)]
      rw [← List.filterMap_eq_map]
      rfl
    rw [eval_lval, h1, FreeGroup.mk_toWord]
  refine (free_isET0L T).translate (H.subtype.comp e.symm.toMonoidHom)
    (H.subtype_injective.comp e.symm.injective) ψ c δ out (by simp [out]) ?_ (1 : G) ?_
  · intro q b
    rw [hval]; simp
  · intro w hw
    have h1 : ∀ (w : List B) (q : G ⧸ H), endS δ q w = (eval ψ w)⁻¹ • q := by
      intro w
      induction w with
      | nil => intro q; simp [endS, eval]
      | cons b w ih =>
        intro q
        rw [endS, ih]
        simp [δ, eval, smul_smul]
    rw [h1, show eval ψ w = 1 from hw]; simp

/-- An ET0L word problem passes to all finitely generated subgroups and all finite lists of
letters. -/
theorem IsET0L.subgroup {A B K G : Type*} [Group K] [Group G] [Finite A] [Finite B]
    {φ : A → G} (hφ : IsSymmGen φ) (h : IsET0L (wordProblem φ)) (f : K →* G)
    (hf : Function.Injective f) (ψ : B → K) : IsET0L (wordProblem ψ) := by
  rcases isEmpty_or_nonempty A with hA | hA
  · -- the group is trivial
    have hG : ∀ g : G, g = 1 := by
      intro g
      have : g ∈ Subgroup.closure (Set.range φ) := by rw [hφ.gen]; trivial
      rwa [Set.range_eq_empty, Subgroup.closure_empty, Subgroup.mem_bot] at this
    have hK : Subsingleton K := ⟨fun a b => hf ((hG _).trans (hG _).symm)⟩
    refine VirtuallyFree.isET0L ⟨⊤, inferInstance, ?_⟩ ψ
    have : Subsingleton (⊤ : Subgroup K) := inferInstance
    exact IsFreeGroup.ofMulEquiv (G := FreeGroup Empty)
      { toFun := fun _ => 1, invFun := fun _ => 1, left_inv := fun _ => Subsingleton.elim _ _,
        right_inv := fun _ => Subsingleton.elim _ _, map_mul' := fun _ _ => Subsingleton.elim _ _ }
  · choose out hout using fun b => hφ.exists_word (f (ψ b))
    have h1 : IsET0L (wordProblem fun b => f (ψ b)) :=
      h.translate (MonoidHom.id G) Function.injective_id _ (fun _ : Unit => 1) (fun _ _ => ())
        (fun _ b => out b) (fun _ b => (hout b).1) (fun _ b => by simp [(hout b).2]) () fun _ _ => rfl
    convert h1 using 1
    ext w
    have h2 : eval (fun b => f (ψ b)) w = f (eval ψ w) := by
      simp [eval, map_list_prod, Function.comp_def]
    change eval ψ w = 1 ↔ eval (fun b => f (ψ b)) w = 1
    rw [h2, ← map_one f, hf.eq_iff]

/-- A group that contains a copy of `ℤ²` has no ET0L word problem. -/
theorem not_isET0L_of_plane {A G : Type*} [Group G] [Finite A] {φ : A → G} (hφ : IsSymmGen φ)
    (f : Multiplicative (ℤ × ℤ) →* G) (hf : Function.Injective f) : ¬ IsET0L (wordProblem φ) :=
  fun h => Plane.plane (h.subgroup hφ f hf Plane.gen)

end Et0l
