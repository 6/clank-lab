import FoxLi.Main
import Mathlib.Combinatorics.SimpleGraph.Copy

/-! Fox and Li's Conjecture 8.2 in Mathlib's terms. Everything needed to read the statement is
defined in this file or in Mathlib. -/

namespace EdgeRamsey
open Finset

/-- A graph is `d`-degenerate if every nonempty induced subgraph has a vertex of degree at
most `d`. -/
def Degenerate {n : ℕ} (H : SimpleGraph (Fin n)) (d : ℕ) : Prop :=
  ∀ S : Set (Fin n), S.Nonempty → ∃ v : S, ((H.induce S).neighborSet v).ncard ≤ d

/-- The edge-ordered graph `(G, oG)` contains, for every colouring of its edges with two colours, a
copy of `H` in one colour on which `oG` induces the order `oH`. -/
def Arrows {N n : ℕ} (G : SimpleGraph (Fin N)) (oG : LinearOrder G.edgeSet)
    (H : SimpleGraph (Fin n)) (oH : LinearOrder H.edgeSet) : Prop :=
  ∀ col : G.edgeSet → Bool, ∃ (c : Bool) (f : H.Copy G),
    (∀ e, col (f.toHom.mapEdgeSet e) = c) ∧
    ∀ e e', oH.lt e e' → oG.lt (f.toHom.mapEdgeSet e) (f.toHom.mapEdgeSet e')

/-- The numbers of vertices of the edge-ordered graphs with this property. -/
def hosts {n : ℕ} (H : SimpleGraph (Fin n)) (oH : LinearOrder H.edgeSet) : Set ℕ :=
  {N | ∃ (G : SimpleGraph (Fin N)) (oG : LinearOrder G.edgeSet), Arrows G oG H oH}

/-- The edge-ordered Ramsey number for two colours. -/
noncomputable def edgeRamsey {n : ℕ} (H : SimpleGraph (Fin n)) (oH : LinearOrder H.edgeSet) : ℕ :=
  sInf (hosts H oH)

lemma Degenerate.count {n d : ℕ} {H : SimpleGraph (Fin n)} (h : Degenerate H d) :
    FoxLi.Degenerate H d := by
  classical
  intro S hS
  obtain ⟨v, hv⟩ := h (S : Set (Fin n)) hS
  refine ⟨v.1, v.2, le_trans (le_of_eq ?_) hv⟩
  have : (S.filter fun w => H.Adj v.1 w : Finset (Fin n)) =
      Subtype.val '' ((H.induce (S : Set (Fin n))).neighborSet v) := by
    ext w
    simp only [coe_filter, Set.mem_ofPred_eq, Set.mem_image, SimpleGraph.mem_neighborSet,
      SimpleGraph.comap_adj, Function.Embedding.subtype_apply, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩
  rw [← Set.ncard_coe_finset, this, Set.ncard_image_of_injective _ Subtype.val_injective]

/-- A linear order of the edges as a function with natural values. -/
lemma exists_rho {n : ℕ} (H : SimpleGraph (Fin n)) (oH : LinearOrder H.edgeSet) :
    ∃ ρ : Sym2 (Fin n) → ℕ, ∀ e e' : H.edgeSet, oH.lt e e' → ρ e < ρ e' := by
  classical
  refine ⟨fun x => if h : x ∈ H.edgeSet then #{e : H.edgeSet | oH.lt e ⟨x, h⟩} else 0, fun e e' h => ?_⟩
  simp only [e.2, e'.2, dite_eq_left]
  refine card_lt_card ⟨fun x hx => ?_, fun hs => ?_⟩
  · exact mem_filter.mpr ⟨mem_univ _, @lt_trans _ oH.toPreorder _ _ _ (mem_filter.mp hx).2 h⟩
  · exact @lt_irrefl _ oH.toPreorder _ (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ e, h⟩))).2

/-- From orders given by numbers to linear orders of the edge sets. -/
lemma transfer {d n M : ℕ} (h : ∃ N ≤ M, ∃ rk : Sym2 (Fin N) → ℕ, Function.Injective rk ∧
      ∀ col : Sym2 (Fin N) → Bool, ∃ c : Bool, ∀ H : SimpleGraph (Fin n), FoxLi.Degenerate H d →
        ∀ ρ : Sym2 (Fin n) → ℕ, ∃ f : Fin n → Fin N, Function.Injective f ∧
          (∀ v w, H.Adj v w → col s(f v, f w) = c) ∧
          ∀ v w v' w', H.Adj v w → H.Adj v' w' → ρ s(v, w) < ρ s(v', w') →
            rk s(f v, f w) < rk s(f v', f w')) :
    ∃ N ≤ M, ∃ oG : LinearOrder (⊤ : SimpleGraph (Fin N)).edgeSet,
      ∀ col : (⊤ : SimpleGraph (Fin N)).edgeSet → Bool, ∃ c : Bool,
        ∀ H : SimpleGraph (Fin n), Degenerate H d → ∀ oH : LinearOrder H.edgeSet,
          ∃ f : H.Copy (⊤ : SimpleGraph (Fin N)), (∀ e, col (f.toHom.mapEdgeSet e) = c) ∧
            ∀ e e', oH.lt e e' → oG.lt (f.toHom.mapEdgeSet e) (f.toHom.mapEdgeSet e') := by
  classical
  obtain ⟨N, hN, rk, r1, r2⟩ := h
  refine ⟨N, hN, LinearOrder.lift' (fun e => rk e.1) fun a b h => Subtype.ext (r1 h), fun col => ?_⟩
  obtain ⟨c, hc⟩ := r2 fun x => if h : x ∈ (⊤ : SimpleGraph (Fin N)).edgeSet then col ⟨x, h⟩ else true
  refine ⟨c, fun H hH oH => ?_⟩
  obtain ⟨ρ, hρ⟩ := exists_rho H oH
  obtain ⟨f, f1, f2, f3⟩ := hc H hH.count ρ
  let g : H →g (⊤ : SimpleGraph (Fin N)) := ⟨f, fun h => f1.ne h.ne⟩
  refine ⟨⟨g, f1⟩, ?_, ?_⟩
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ v w =>
      have h := f2 v w he
      have hm : s(f v, f w) ∈ (⊤ : SimpleGraph (Fin N)).edgeSet := f1.ne (H.ne_of_adj he)
      rw [dite_eq_left hm] at h
      exact h
  · rintro ⟨e, he⟩ ⟨e', he'⟩ h
    have q := hρ _ _ h
    induction e using Sym2.ind with
    | _ v w =>
      induction e' using Sym2.ind with
      | _ v' w' => exact f3 v w v' w' he he' q

/-- **One host for all graphs.** For some constant `C` and all `d, n ≥ 1` there is an edge-ordered
complete graph on at most `n ^ (C d)` vertices such that, for every colouring of its edges with two
colours, there is one colour in which it contains every `d`-degenerate graph on `n` vertices with
every order of the edges. -/
theorem one_host : ∃ C : ℕ, ∀ d n : ℕ, 1 ≤ d → 1 ≤ n → ∃ N ≤ n ^ (C * d),
    ∃ oG : LinearOrder (⊤ : SimpleGraph (Fin N)).edgeSet,
      ∀ col : (⊤ : SimpleGraph (Fin N)).edgeSet → Bool, ∃ c : Bool,
        ∀ H : SimpleGraph (Fin n), Degenerate H d → ∀ oH : LinearOrder H.edgeSet,
          ∃ f : H.Copy (⊤ : SimpleGraph (Fin N)), (∀ e, col (f.toHom.mapEdgeSet e) = c) ∧
            ∀ e e', oH.lt e e' → oG.lt (f.toHom.mapEdgeSet e) (f.toHom.mapEdgeSet e') := by
  obtain ⟨C, hC⟩ := FoxLi.universal_host
  exact ⟨C, fun d n hd hn => transfer (hC d n hd hn)⟩

/-- **Fox and Li, Conjecture 8.2.** For some constant `C`, every edge-ordered `d`-degenerate graph on
`n` vertices has edge-ordered Ramsey number at most `n ^ (C d)`. The set in the definition of the
number is not empty. -/
theorem conjecture82 : ∃ C : ℕ, ∀ d n : ℕ, 1 ≤ d → 1 ≤ n → ∀ H : SimpleGraph (Fin n),
    Degenerate H d → ∀ oH : LinearOrder H.edgeSet,
      (hosts H oH).Nonempty ∧ edgeRamsey H oH ≤ n ^ (C * d) := by
  obtain ⟨C, hC⟩ := one_host
  refine ⟨C, fun d n hd hn H hH oH => ?_⟩
  obtain ⟨N, hN, oG, h⟩ := hC d n hd hn
  have hm : N ∈ hosts H oH := ⟨⊤, oG, fun col => by
    obtain ⟨c, hc⟩ := h col
    exact ⟨c, hc H hH oH⟩⟩
  exact ⟨⟨N, hm⟩, (Nat.sInf_le hm).trans hN⟩

/-- Every graph on `n` vertices is `(n-1)`-degenerate. -/
theorem degenerate_of_le {n d : ℕ} (H : SimpleGraph (Fin n)) (h : n ≤ d + 1) : Degenerate H d := by
  classical
  rintro S ⟨v, hv⟩
  refine ⟨⟨v, hv⟩, ?_⟩
  have h1 : Subtype.val '' ((H.induce S).neighborSet ⟨v, hv⟩) ⊆ ((univ.erase v : Finset (Fin n)) : Set _) := by
    rintro _ ⟨w, hw, rfl⟩
    simp only [coe_erase, coe_univ, Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_singleton_iff]
    exact fun e => (H.induce S).ne_of_adj hw (Subtype.ext e.symm)
  have h2 := Set.ncard_le_ncard h1 (Finset.finite_toSet _)
  rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset,
    card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at h2
  omega

/-- The edge-ordered graph `(G, oG)` is Ramsey universal for all edge-ordered graphs on `n` vertices
(Fox and Li, Definition 8.1): for every colouring of its edges with two colours there is one colour in
which it contains a copy of every graph on `n` vertices with every order of the edges. -/
def Universal {N : ℕ} (G : SimpleGraph (Fin N)) (oG : LinearOrder G.edgeSet) (n : ℕ) : Prop :=
  ∀ col : G.edgeSet → Bool, ∃ c : Bool, ∀ (H : SimpleGraph (Fin n)) (oH : LinearOrder H.edgeSet),
    ∃ f : H.Copy G, (∀ e, col (f.toHom.mapEdgeSet e) = c) ∧
      ∀ e e', oH.lt e e' → oG.lt (f.toHom.mapEdgeSet e) (f.toHom.mapEdgeSet e')

/-- The numbers of vertices of the edge-ordered graphs with this property. -/
def universalHosts (n : ℕ) : Set ℕ :=
  {N | ∃ (G : SimpleGraph (Fin N)) (oG : LinearOrder G.edgeSet), Universal G oG n}

/-- The least number of vertices of an edge-ordered graph that is Ramsey universal for all edge-ordered
graphs on `n` vertices. -/
noncomputable def universalNumber (n : ℕ) : ℕ := sInf (universalHosts n)

/-- **Upper bound for one host.** The set in the definition of the number is not empty. -/
theorem universalNumber_le : ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
    (universalHosts n).Nonempty ∧ universalNumber n ≤ n ^ (C * n) := by
  obtain ⟨C, hC⟩ := one_host
  refine ⟨C, fun n hn => ?_⟩
  obtain ⟨N, hN, oG, h⟩ := hC n n hn hn
  have hm : N ∈ universalHosts n := ⟨⊤, oG, fun col => by
    obtain ⟨c, hc⟩ := h col
    exact ⟨c, fun H oH => hc H (degenerate_of_le H n.le_succ) oH⟩⟩
  exact ⟨⟨N, hm⟩, (Nat.sInf_le hm).trans hN⟩

/-- The upper bound with an explicit constant for large `n`. -/
theorem universalNumber_le_large (n : ℕ) (hn : 12500000 ≤ n) :
    universalNumber n ≤ n ^ (85800000000 * n) := by
  obtain ⟨N, hN, h⟩ := transfer (FoxLi.universal_host_large (d := n - 1) (n := n) (by omega) (by omega))
  rw [show n - 1 + 1 = n by omega] at hN
  obtain ⟨oG, h⟩ := h
  have hm : N ∈ universalHosts n := ⟨⊤, oG, fun col => by
    obtain ⟨c, hc⟩ := h col
    exact ⟨c, fun H oH => hc H (degenerate_of_le H (by omega)) oH⟩⟩
  exact (Nat.sInf_le hm).trans hN

/-- Fox and Li's count (Section 8.1): the copies of the complete graph on `n` vertices must show all
orders of its edges. -/
theorem factorial_le {n N : ℕ} (h : N ∈ universalHosts n) : (n.choose 2).factorial ≤ N ^ n := by
  classical
  obtain ⟨G, oG, h⟩ := h
  obtain ⟨c, h⟩ := h fun _ => true
  let E := (⊤ : SimpleGraph (Fin n)).edgeSet
  have cE : Fintype.card E = n.choose 2 := by
    rw [← SimpleGraph.edgeFinset_card, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin]
  let k : E ≃ Fin (Fintype.card E) := Fintype.equivFin E
  let o : Equiv.Perm E → LinearOrder E := fun σ =>
    LinearOrder.lift' (fun e => k (σ e)) fun a b h => σ.injective (k.injective h)
  choose f f1 hf using fun σ => h ⊤ (o σ)
  have inj : Function.Injective fun σ => (⇑(f σ).toHom : Fin n → Fin N) := by
    intro σ τ hst
    have e0 : (f σ).toHom = (f τ).toHom := DFunLike.coe_injective hst
    have mono : StrictMono fun i => k (τ (σ.symm (k.symm i))) := by
      intro i j hij
      by_contra hcon
      have ne : k (τ (σ.symm (k.symm i))) ≠ k (τ (σ.symm (k.symm j))) := fun q =>
        hij.ne (k.symm.injective (σ.symm.injective (τ.injective (k.injective q))))
      have h1 := hf σ (σ.symm (k.symm i)) (σ.symm (k.symm j))
        (show k (σ (σ.symm (k.symm i))) < k (σ (σ.symm (k.symm j))) by simpa using hij)
      have h2 := hf τ (σ.symm (k.symm j)) (σ.symm (k.symm i))
        (show k (τ _) < k (τ _) from lt_of_le_of_ne (not_lt.mp hcon) ne.symm)
      rw [e0] at h1
      exact @lt_irrefl _ oG.toPreorder _ (@lt_trans _ oG.toPreorder _ _ _ h1 h2)
    have hid := (StrictMono.range_inj mono strictMono_id).mp (by
      rw [Set.range_id]
      exact Set.range_eq_univ.mpr (((k.symm.trans σ.symm).trans τ).trans k).surjective)
    ext1 e
    have := congrFun hid (k (σ e))
    simp only [Equiv.symm_apply_apply, id_eq] at this
    exact (k.injective this).symm
  have := Fintype.card_le_of_injective _ inj
  rwa [Fintype.card_perm, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, cE] at this

/-- **Lower bound for one host**, from Fox and Li's count: the number is at least `n ^ (n / 5)`. -/
theorem le_universalNumber (n : ℕ) (hn : 1 ≤ n) : n ^ n ≤ universalNumber n ^ 5 := by
  obtain ⟨C, hC⟩ := universalNumber_le
  have hm : universalNumber n ∈ universalHosts n := Nat.sInf_mem (hC n hn).1
  set N := universalNumber n
  have hnN : n ≤ N := by
    obtain ⟨G, oG, h⟩ := hm
    obtain ⟨c, hc⟩ := h fun _ => true
    have em : IsEmpty (⊥ : SimpleGraph (Fin n)).edgeSet := ⟨fun a => by simpa using a.2⟩
    obtain ⟨f, -⟩ := hc ⊥ (LinearOrder.lift' (fun _ => (0:ℕ)) fun a => em.elim a)
    simpa using Fintype.card_le_of_injective f f.injective
  rcases Nat.lt_or_ge n 5 with h5 | h5
  · exact (Nat.pow_le_pow_left hnN n).trans (Nat.pow_le_pow_right (by omega) h5.le)
  · have h1 := factorial_le hm
    obtain ⟨a, rfl⟩ : ∃ a, n = a + 5 := ⟨n - 5, by omega⟩
    -- the factorial has more than `b` factors that are at least `n`
    obtain ⟨b, hb⟩ : ∃ b, 2 * b = (a + 4) * (a + 3) := by
      obtain ⟨b, hb⟩ := (Nat.even_mul_succ_self (a + 3)).two_dvd
      exact ⟨b, by rw [← hb]; ring⟩
    have hc : (a + 5).choose 2 = a + 4 + b := by
      rw [Nat.choose_two_right, show a + 5 - 1 = a + 4 by omega]
      have : (a + 5) * (a + 4) = 2 * (a + 4 + b) := by linarith [hb]
      rw [this]; simp
    have h2 : (a + 5) ^ b ≤ (a + 4 + b).factorial :=
      (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans (Nat.factorial_mul_pow_le_factorial (m := a + 4) (n := b))
    rw [← hc] at h2
    have h3 : (a + 5) * (a + 5) ≤ b * 5 := by nlinarith [hb]
    have h4 : ((a + 5) ^ (a + 5)) ^ (a + 5) ≤ (N ^ 5) ^ (a + 5) := by
      calc ((a + 5) ^ (a + 5)) ^ (a + 5) = (a + 5) ^ ((a + 5) * (a + 5)) := (pow_mul _ _ _).symm
        _ ≤ (a + 5) ^ (b * 5) := Nat.pow_le_pow_right (by omega) h3
        _ = ((a + 5) ^ b) ^ 5 := pow_mul _ _ _
        _ ≤ (N ^ (a + 5)) ^ 5 := Nat.pow_le_pow_left (h2.trans h1) 5
        _ = (N ^ 5) ^ (a + 5) := by rw [← pow_mul, ← pow_mul, mul_comm]
    exact (Nat.pow_le_pow_iff_left (by omega)).mp h4

/-- For some constant `C`, every edge-ordered graph on `n` vertices has edge-ordered Ramsey number at
most `n ^ (C n)`. -/
theorem edgeRamsey_le : ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ (H : SimpleGraph (Fin n))
    (oH : LinearOrder H.edgeSet), (hosts H oH).Nonempty ∧ edgeRamsey H oH ≤ n ^ (C * n) := by
  obtain ⟨C, hC⟩ := conjecture82
  exact ⟨C, fun n hn H oH => hC n n hn hn H (degenerate_of_le H n.le_succ) oH⟩

/-! Checks of the definitions. -/

/-- The number is never smaller than the number of vertices of the graph. -/
theorem le_of_mem_hosts {n N : ℕ} {H : SimpleGraph (Fin n)} {oH : LinearOrder H.edgeSet}
    (h : N ∈ hosts H oH) : n ≤ N := by
  obtain ⟨G, oG, h⟩ := h
  obtain ⟨-, f, -⟩ := h fun _ => true
  simpa using Fintype.card_le_of_injective f f.injective

/-- The complete graph on `d+2` vertices is not `d`-degenerate. -/
theorem not_degenerate_top (d : ℕ) : ¬ Degenerate (⊤ : SimpleGraph (Fin (d + 2))) d := by
  classical
  intro h
  obtain ⟨v, -, hv⟩ := h.count univ univ_nonempty
  have h2 : (univ.erase v).card ≤ d := by
    refine le_trans (card_le_card fun w hw => ?_) hv
    exact (@mem_filter _ _ (_) _ _).mpr ⟨mem_univ _, (ne_of_mem_erase hw).symm⟩
  rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at h2
  omega

end EdgeRamsey

/-- info: 'EdgeRamsey.one_host' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeRamsey.one_host

/-- info: 'EdgeRamsey.conjecture82' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeRamsey.conjecture82

/-- info: 'EdgeRamsey.universalNumber_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeRamsey.universalNumber_le

/-- info: 'EdgeRamsey.universalNumber_le_large' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeRamsey.universalNumber_le_large

/-- info: 'EdgeRamsey.le_universalNumber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeRamsey.le_universalNumber

/-- info: 'EdgeRamsey.edgeRamsey_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeRamsey.edgeRamsey_le
