import Separation

namespace Separation
open Finset
noncomputable section
open scoped Classical

variable {W : Type}

/-- Ignore double failures except the distinguished start. -/
def chosen (s : W) (z : Table W) (w : W) :=
  (z (z w).2).1 ≠ w ∧ ((z (z w).1).2 = w ∨ w = s)

def other (s : W) (z : Table W) (w : W) :=
  (z (z w).2).1 = w ∧ (z (z w).1).2 ≠ w ∧ w ≠ s

theorem balance [Fintype W] (s : W) (z : Table W)
    (hp : (z s).1 = s) (hs : (z s).2 ≠ s) :
    (univ.filter (chosen s z)).card = (univ.filter (other s z)).card + 1 ∧
    2 * (univ.filter (chosen s z)).card ≤ (univ.filter (Sol s z)).card + 1 := by
  let f := fun w => (z (z w).2).1 = w
  let g := fun w => (z (z w).1).2 = w
  have bij : (univ.filter f).card = (univ.filter g).card := by
    refine card_bij' (fun w _ => (z w).2) (fun w _ => (z w).1) ?_ ?_ ?_ ?_
    · intro w hw
      have h : (z (z w).2).1 = w := (mem_filter.mp hw).2
      exact mem_filter.mpr ⟨mem_univ _, by unfold g; rw [h]⟩
    · intro w hw
      have h : (z (z w).1).2 = w := (mem_filter.mp hw).2
      exact mem_filter.mpr ⟨mem_univ _, by unfold f; rw [h]⟩
    · exact fun w hw => (mem_filter.mp hw).2
    · exact fun w hw => (mem_filter.mp hw).2
  have count (p : W → Prop) : mass p = ↑(univ.filter p).card := by
    simp [mass, ind]
  have h : mass (chosen s z) + mass f = mass (other s z) + mass g + 1 := by
    have one : mass (fun w => w = s) = 1 := by simp [mass,ind]
    rw [← one]
    unfold mass
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    by_cases he : w = s
    · subst w
      simp [ind,chosen,other,f,g,hp,hs]
      split <;> simp_all
    · by_cases a : (z (z w).2).1 = w <;> by_cases b : (z (z w).1).2 = w <;>
        simp [ind,chosen,other,f,g,a,b,he]
  simp only [count, bij] at h
  have e : (univ.filter (chosen s z)).card = (univ.filter (other s z)).card + 1 := by
    have h' : ((univ.filter (chosen s z)).card : ℚ) =
        ((univ.filter (other s z)).card : ℚ) + 1 := by linarith
    exact_mod_cast h'
  have u : univ.filter (chosen s z) ∪ univ.filter (other s z) ⊆ univ.filter (Sol s z) := by
    simp only [subset_iff,mem_union,mem_filter,mem_univ,true_and,chosen,other,Sol]
    tauto
  have d : Disjoint (univ.filter (chosen s z)) (univ.filter (other s z)) := by
    exact disjoint_left.mpr fun w a b => (mem_filter.mp a).2.1 (mem_filter.mp b).2.1
  have hu := card_le_card u
  rw [card_union_of_disjoint d] at hu
  exact ⟨e,by omega⟩

variable {n r k Q : ℕ}

structure Lists (n r Q : ℕ) where
  good : Table (V n) → Prop
  names : Table (V n) → Finset (V n)
  few : ∀ z, good z → (names z).card ≤ r
  cover : ∀ z, ∃ T : Finset (V n), T.card ≤ Q ∧ ∀ y, good y →
    (∀ v ∈ T, z v = y v) → ∃ v ∈ names y, Sol none z v

namespace Lists
variable (R : Lists n r Q)

def win (k : ℕ) (x : Ω n) := R.good (graph x k)
def hit (k : ℕ) (x : Ω n) (i : Fin (n+1)) :=
  R.win k x ∧ A (x.1 i) ∈ R.names (graph x k)

lemma quota (hk : k ≤ n) :
    (k+1 : ℚ) * mass (fun x => R.hit k x 0) ≤ (r : ℚ) * mass (R.win k) := by
  let I := early (n+1) (k+1)
  have sub : ({0} : Finset (Fin (n+1))) ⊆ I :=
    singleton_subset_iff.mpr (mem_early.mpr (Nat.succ_pos k))
  have hc : I.card = k+1 := sizeEarly (Nat.succ_le_succ hk)
  have h := exchange I {0} sub (R.hit k) (by
    intro a ha b hb
    let e : Ω n ≃ Ω n := (Equiv.mulRight (Equiv.swap a b)).prodCongr (Equiv.refl _)
    refine ⟨e, fun x => ?_⟩
    have H : graph (e x) k = graph x k := by
      refine graph_eq (fun i hi => ?_) (by intros; rfl)
      change x.1 (Equiv.swap a b i.succ) = x.1 _
      rw [Equiv.swap_apply_of_ne_of_ne]
      · exact fun h => by have := mem_early.mp ha; subst a; simp at this; omega
      · exact fun h => by have := mem_early.mp hb; subst b; simp at this; omega
    have E : (e x).1 b = x.1 a := by
      change x.1 (Equiv.swap a b b) = _
      simp
    unfold hit win
    rw [H, E])
  simp only [hc, sum_singleton, card_singleton, Nat.cast_add, Nat.cast_one,one_mul] at h
  rw [h]
  unfold mass
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  by_cases w : R.win k x
  · rw [ind_true w,mul_one]
    have le : (I.filter (R.hit k x)).card ≤ r := by
      refine le_trans ?_ (R.few _ w)
      exact card_le_card_of_injOn (fun i => A (x.1 i))
        (fun i hi => (mem_filter.mp hi).2.2)
        (fun i _ j _ h' => x.1.injective (Sum.inl.inj (Option.some.inj h')))
    unfold ind
    rw [sum_boole]
    exact_mod_cast le
  · simp [ind,hit,w]

lemma base_name {x : Ω n} {v : V n} (h : Sol none (graph x 0) v) :
    v = A (x.1 0) := by
  rcases v with _ | (i|i)
  · exact (notStart x 0 h).elim
  · obtain ⟨j,rfl⟩ := x.1.surjective i
    have hj := (solA x 0 j).mp h
    rw [show j = 0 from Fin.ext (Nat.eq_zero_of_le_zero hj)]
    rfl
  · obtain ⟨j,rfl⟩ := x.2.surjective i
    have hj := (solB x 0 j).mp h
    omega

theorem bound (hn : 0 < n) (hk : k ≤ n) :
    mass (R.win k) * ((k+1 : ℚ) - r) * n ≤
      (Fintype.card (Ω n) : ℚ) * (k+1) * k * Q := by
  let m : Marks (V n) Q :=
    ⟨fun _ => True, fun x => (R.cover x).choose, fun x => (R.cover x).choose_spec.1⟩
  let K := keep m 0 k
  have hr : (Fintype.card (Ω n) : ℚ) * (1 - (Q:ℚ)*k/n) ≤ mass K := by
    have hh : mass (fun x : Ω n => m.good (graph x 0)) = Fintype.card (Ω n) := by
      simp [mass,m]
    have H := retention m (Nat.zero_le k) hk
    rw [hh] at H
    simpa only [Nat.sub_zero] using H
  have htot : mass (R.win k) + mass K ≤
      mass (fun x => R.hit k x 0) + Fintype.card (Ω n) := by
    have h : (Fintype.card (Ω n) : ℚ) = ∑ _x : Ω n, (1:ℚ) := by simp
    rw [h]
    unfold mass
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have hboth (g : R.win k x) (e : K x) : R.hit k x 0 := by
      obtain ⟨v,hv,hs⟩ := (R.cover _).choose_spec.2 _ g (untouched m (Nat.zero_le k) le_rfl e)
      exact ⟨g, base_name hs ▸ hv⟩
    unfold ind
    split_ifs <;> first | norm_num; done | tauto
  have hpos : 0 < (n : ℚ) := by exact_mod_cast hn
  have H : mass (R.win k) - mass (fun x => R.hit k x 0) ≤
      (Fintype.card (Ω n) : ℚ) * (Q*k/n) := by linarith
  field_simp at H
  have hp : (0 : ℚ) < k+1 := by positivity
  linarith only [mul_le_mul_of_nonneg_right H hp.le,
    mul_le_mul_of_nonneg_right (R.quota hk) hpos.le]
end Lists


namespace Attempt
variable {b l p t d : ℕ} (a : Attempt b l p t d)

def pick (w : a.W) (o : Oracle) :=
  let g := a.build o
  chosen (a.zero g) (a.ptr g o) w

def chosenSet (o : Oracle) : Finset a.W :=
  let _ := a.finiteW
  let _ := Fintype.ofFinite a.W
  univ.filter fun w => a.pick w o

def answers (o : Oracle) : Finset a.W :=
  let _ := a.finiteW
  let _ := Fintype.ofFinite a.W
  univ.filter fun w => a.answer w o

def compress (r : ℕ) (o : Oracle) : Prop :=
  a.admissible o ∧ (a.answers o).card ≤ 2*r ∧
    ∀ w, a.answer w o → ∃ v, a.output w o = some v ∧ Sol none (o b) v

lemma pick_balance (o : Oracle) (h : a.admissible o) : 0 < (a.chosenSet o).card ∧
    2 * (a.chosenSet o).card ≤ (a.answers o).card + 1 := by
  let _ := a.finiteW
  let _ := Fintype.ofFinite a.W
  have he := balance (a.zero (a.build o)) (a.ptr (a.build o) o) h.2.1 h.2.2
  refine ⟨?_,he.2⟩
  exact (Nat.succ_pos _).trans_le he.1.ge

@[simp] lemma pick_mem (o : Oracle) (w : a.W) :
    w ∈ a.chosenSet o ↔ a.pick w o := by simp [chosenSet]

lemma pickCost (w : a.W) :
    Probes b l (p + (t+t + (t+t) + d)) (fun o => (a.pick w o, a.output w o)) := by
  let left := fun g o => a.P g (a.S g w o) o
  let right := fun g o => a.S g (a.P g w o) o
  let test := fun g x y => (x ≠ w ∧ (y = w ∨ w = a.zero g))
  have hleft g : Probes b l (t+t) (left g) :=
    Probes.bind (a.P g) (a.succCost g w) (a.predCost g)
  have hright g : Probes b l (t+t) (right g) :=
    Probes.bind (a.S g) (a.predCost g w) (a.succCost g)
  have htest g : Probes b l (t+t + (t+t)) (fun o => test g (left g o) (right g o)) :=
    Probes.bind (fun x o => test g x (right g o)) (hleft g)
      (fun x => (hright g).map (test g x))
  exact Probes.bind (fun g o => (test g (left g o) (right g o), a.dec g w o)) a.buildCost
    (fun g => Probes.bind (fun v o => (v, a.dec g w o)) (htest g)
      (fun v => (a.decCost g w).map (Prod.mk v)))

def labels (o : Oracle) :=
  (a.chosenSet o).image fun w => (a.output w o).getD none

theorem protectList (o : Oracle) (r : ℕ) :
    ∃ Q : Finset (V (size b)), Q.card ≤ p + 4*t + d + 1 ∧
    ∀ u, a.compress r u → (∃ x k, u b = graph x k) → (∀ i, i ≠ b → o i = u i) →
      (∀ v ∈ Q, o b v = u b v) → ∃ v ∈ a.labels u, Sol none (o b) v := by
  by_cases h : a.admissible o
  · obtain ⟨w,hw⟩ := card_pos.mp (a.pick_balance o h).1
    obtain ⟨Q,hQ,e⟩ := (a.pickCost w).trace o
    let v := (a.output w o).getD none
    let R : Finset (V (size b)) := {v}
    have hR : R.card = 1 := card_singleton _
    refine ⟨Q ∪ R, (card_union_le Q R).trans (by omega), fun u hu hg same marks => ?_⟩
    obtain ⟨he,hd⟩ := Prod.mk.inj (e u same (fun z hz => marks z (mem_union_left _ hz)))
    have hw' : a.pick w u := he.mp ((a.pick_mem o w).mp hw)
    obtain ⟨y,hy,hs⟩ := hu.2.2 w (Or.inl hw'.1)
    have hv : v = y := by simp [v,hd,hy]
    have hrow := marks y (mem_union_right _ (by simp [R,hv]))
    refine ⟨y, mem_image.mpr ⟨w,(a.pick_mem u w).mpr hw',by simp [hy]⟩,?_⟩
    obtain ⟨x,k,hx⟩ := hg
    rw [hx] at hs hrow
    exact transfers hs hrow
  · obtain ⟨Q,hQ,e⟩ := a.startCost.trace o
    exact ⟨Q, by omega, fun u hu _ same marks => (h ((e u same marks).mpr hu.1)).elim⟩

def listScheme (r : ℕ) (o : Oracle) : Lists (size b) r (p+4*t+d+1) where
  good z := a.compress r (Function.update o b z) ∧ ∃ x k, z = graph x k
  names z := a.labels (Function.update o b z)
  few z h := by
    refine card_image_le.trans ?_
    have u := (a.pick_balance _ h.1.1).2
    have v := h.1.2.1
    omega
  cover z := by
    obtain ⟨Q,hQ,h⟩ := a.protectList (Function.update o b z) r
    refine ⟨Q,hQ,fun y hy same => ?_⟩
    have hh := h (Function.update o b y) hy.1 (by simpa using hy.2)
      (fun i hi => by rw [Function.update_of_ne hi,Function.update_of_ne hi]) (by simpa using same)
    rw [Function.update_self] at hh
    exact hh

theorem compression (o : Oracle) (hb : 0 < b) (hk : k ≤ size b) (r : ℕ) :
    mass (fun x : Ω (size b) => a.compress r (Function.update o b (graph x k))) *
      ((k+1 : ℚ) - r) * size b ≤
      (Fintype.card (Ω (size b)) : ℚ) * (k+1) * k * ↑(p + 4*t + d + 1) := by
  have he : (a.listScheme r o).win k =
      (fun x => a.compress r (Function.update o b (graph x k))) := by
    funext x
    exact propext ⟨And.left,fun h => ⟨h,x,k,rfl⟩⟩
  have hh := (a.listScheme r o).bound (hb.trans_le (size_large b)) hk
  rwa [he] at hh
end Attempt


/-- Count distinct solutions, including every backward failure away from the start. -/
theorem level (x : Ω n) (hk : k ≤ n) :
    (univ.filter (Sol none (graph x k))).card = 2*k+1 := by
  let S := (early (n+1) (k+1)).image (fun i => A (x.1 i))
  let T := (early n k).image (fun i => B (x.2 i))
  have e : univ.filter (Sol none (graph x k)) = S ∪ T := by
    ext v
    rcases v with _ | (i|i)
    · simp [S,T,A,B]
    · obtain ⟨j,rfl⟩ := x.1.surjective i
      change A (x.1 j) ∈ _ ↔ _
      simp only [mem_filter, mem_univ, true_and, solA]
      simp [S,T,A,B, Nat.lt_succ_iff]
    · obtain ⟨j,rfl⟩ := x.2.surjective i
      change B (x.2 j) ∈ _ ↔ _
      simp only [mem_filter, mem_univ, true_and, solB]
      simp [S,T,A,B]
  have d : Disjoint S T := by
    refine disjoint_left.mpr ?_
    intro v hv hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    simp [T,A,B] at hw
  have s : S.card = k+1 := by
    unfold S
    rw [card_image_of_injective _ (by
      intro i j h
      exact x.1.injective (Sum.inl.inj (Option.some.inj h)))]
    exact sizeEarly (Nat.succ_le_succ hk)
  have t : T.card = k := by
    unfold T
    rw [card_image_of_injective _ (by
      intro i j h
      exact x.2.injective (Sum.inr.inj (Option.some.inj h)))]
    exact sizeEarly hk
  rw [e,card_union_of_disjoint d,s,t]
  omega

lemma Attempt.compact {b l p t d : ℕ} (a : Attempt b l p t d) {o u}
    (hu : agrees (max (b+1) l) o u) :
    a.compress r o ↔ a.compress r u := by
  have h : agrees l o u := fun i hi => hu i (by omega)
  have hp : ∀ g w, a.P g w o = a.P g w u := fun g w => (a.predCost g w).use h
  have hs : ∀ g w, a.S g w o = a.S g w u := fun g w => (a.succCost g w).use h
  have hd : ∀ g w, a.dec g w o = a.dec g w u := fun g w => (a.decCost g w).use h
  have ha (w : a.W) : a.answer w o = a.answer w u := by
    simp only [answer,Sol,ptr,a.buildCost.use h,hp,hs]
  have he : a.answers o = a.answers u := by
    ext w
    simp [answers,ha]
  simp only [compress,he,ha,admissible,output,a.buildCost.use h,hp,hs,hd,hu b (by omega)]

def Machine.frequency (m : Machine) (b r : ℕ) (o : Oracle) :=
  mass (fun c => (m.run b c).compress r o) / Fintype.card (Fin (m.coins b+1))

theorem Machine.lose (m : Machine) (o : Oracle) {b : ℕ} (hb : 0 < b) (hk : k ≤ size b) :
    ∃ x : Ω (size b), m.frequency b k (Function.update o b (graph x k)) * size b ≤
      ((k:ℚ)+1) * k * ↑(m.p b + 4*m.t b + m.d b + 1) := by
  let C := Fin (m.coins b+1)
  have h := sum_le_sum (s := (univ : Finset C))
    (fun c _ => (m.run b c).compression o hb hk k)
  have h' : (∑ x : Ω (size b), m.frequency b k (Function.update o b (graph x k)) * size b) ≤
      ∑ _x : Ω (size b), ((k:ℚ)+1) * k * ↑(m.p b + 4*m.t b + m.d b + 1) := by
    unfold frequency mass
    simp only [sum_const, card_univ, nsmul_eq_mul,add_sub_cancel_left,mul_one] at h ⊢
    rw [← sum_mul, ← sum_div, sum_comm, div_mul_eq_mul_div]
    apply (div_le_iff₀ (show (0:ℚ) < Fintype.card C by exact_mod_cast Fintype.card_pos)).mpr
    unfold mass at h
    rw [← sum_mul] at h
    simpa only [mul_comm (Fintype.card C : ℚ),mul_assoc] using h
  obtain ⟨x, _, hx⟩ := exists_le_of_sum_le univ_nonempty h'
  exact ⟨x, hx⟩

/- Arbitrary prefix extensions suffice. No assumption of unique decoding. -/
namespace Prefix
variable (goal : ℕ → Oracle → Prop)
    (step : ∀ i (s : Stage), ∃ t : Stage, s.1 < t.1 ∧ agrees s.1 s.2 t.2 ∧
      ∀ o, agrees t.1 t.2 o → goal i o)

def seq : ℕ → Stage
  | 0 => (0,fun _ _ => (none,none))
  | i+1 => (step i (seq i)).choose

lemma succ (i : ℕ) :
    (seq goal step i).1 < (seq goal step (i+1)).1 ∧
    agrees (seq goal step i).1 (seq goal step i).2 (seq goal step (i+1)).2 ∧
    ∀ o, agrees (seq goal step (i+1)).1 (seq goal step (i+1)).2 o → goal i o := by
  simp only [seq]
  exact (step i _).choose_spec

lemma reaches (i : ℕ) : i ≤ (seq goal step i).1 := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => exact Nat.lt_of_le_of_lt ih (succ goal step i).1

lemma stable {i j : ℕ} (h : i ≤ j) :
    (seq goal step i).1 ≤ (seq goal step j).1 ∧
      agrees (seq goal step i).1 (seq goal step i).2 (seq goal step j).2 := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨le_rfl,fun _ _ => rfl⟩
  | succ j _ ih =>
    obtain ⟨hlt, ha, _⟩ := succ goal step j
    exact ⟨ih.1.trans hlt.le,fun k hk => (ih.2 k hk).trans (ha k (hk.trans_le ih.1))⟩

include step in
theorem diagonal : ∃ o, ∀ i, goal i o := by
  refine ⟨fun b => (seq goal step (b+1)).2 b, fun i => ?_⟩
  apply (succ goal step i).2.2
  intro b hb
  rcases le_total (i+1) (b+1) with h|h
  · exact (stable goal step h).2 b hb
  · exact ((stable goal step h).2 b (reaches goal step (b+1))).symm
end Prefix

theorem hierarchy (M : ℕ → Machine) (K : ℕ → ℕ) :
    ∃ o : Oracle, ∀ i, ∃ b ≥ i, 0 < b ∧ K i ≤ size b ∧
      (∃ x, o b = graph x (K i)) ∧
      (univ.filter (Sol none (o b))).card = 2*K i+1 ∧
      (M i).frequency b (K i) o * size b ≤
        ((K i:ℚ)+1) * K i * ↑((M i).p b + 4*(M i).t b + (M i).d b + 1) := by
  apply Prefix.diagonal
  intro i s
  let b := s.1+i+K i+1
  let l := max (b+1) ((M i).l b)
  have hk : K i ≤ size b := le_trans (by omega : K i ≤ b) (size_large b)
  obtain ⟨x,hx⟩ := (M i).lose s.2 (by omega : 0 < b) hk
  let u := Function.update s.2 b (graph x (K i))
  refine ⟨(l,u), by dsimp [l]; omega, fun j hj => ?_,fun o ho => ?_⟩
  · exact (Function.update_of_ne (show j ≠ b by omega) _ s.2).symm
  · have he : o b = graph x (K i) :=
      (ho b (by dsimp [l]; omega)).symm.trans (Function.update_self ..)
    have hf : (M i).frequency b (K i) u = (M i).frequency b (K i) o := by
      have hh : (fun c => ((M i).run b c).compress (K i) u) =
          (fun c => ((M i).run b c).compress (K i) o) :=
        funext fun c => propext (((M i).run b c).compact ho)
      unfold Machine.frequency
      rw [hh]
    exact ⟨b,by omega,by omega,hk,⟨x,he⟩,by rw [he]; exact level x hk,by rw [← hf]; exact hx⟩

/- Drop nonreciprocal pointers. On a failed start use one isolated edge. -/
def normal (z : Table W) : Table W := fun w =>
  (if (z (z w).1).2 = w then (z w).1 else w,
   if (z (z w).2).1 = w then (z w).2 else w)

def fixTable (s : W) (z : Table W) : Table W :=
  if (z (z s).2).1 = s then normal z else fun w =>
    (if w = (z s).2 then s else w, if w = s then (z s).2 else w)

def fixOutput (s : W) (z : Table W) (w : W) : W :=
  if (z (z s).2).1 = s then w else s

lemma normal_answers (s : W) (z : Table W) (w : W) (h : (z (z s).2).1 = s) :
    Sol s (normal z) w ↔ chosen s z w ∨ other s z w := by
  have f : (normal z (normal z w).2).1 ≠ w ↔
      (z (z w).2).1 ≠ w ∧ (z (z w).1).2 = w := by
    by_cases a : (z (z w).2).1 = w
    · simp [normal,a]
    · have nn : (z (z w).1).2 = w → (z w).1 ≠ w := by
        intro b e
        rw [e] at b
        exact a (by rw [b,e])
      by_cases b : (z (z w).1).2 = w
      · simp [normal,a,b,nn b]
      · simp [normal,a,b]
  have g : (normal z (normal z w).1).2 ≠ w ↔
      (z (z w).2).1 = w ∧ (z (z w).1).2 ≠ w := by
    by_cases b : (z (z w).1).2 = w
    · simp [normal,b]
    · have nn : (z (z w).2).1 = w → (z w).2 ≠ w := by
        intro a e
        rw [e] at a
        exact b (by rw [a,e])
      by_cases a : (z (z w).2).1 = w
      · simp [normal,a,b,nn a]
      · simp [normal,a,b]
  unfold Sol chosen other
  rw [f,g]
  by_cases e : w = s
  · subst w
    simp [h]
  · tauto

theorem even_step [Fintype W] (s : W) (z : Table W)
    (hp : (z s).1 = s) (hs : (z s).2 ≠ s) (hr : 0 < r)
    (cap : (univ.filter (Sol s z)).card ≤ 2*r) :
    (fixTable s z s).1 = s ∧ (fixTable s z s).2 ≠ s ∧
    (univ.filter (Sol s (fixTable s z))).card ≤ 2*r-1 ∧
    ∀ w, Sol s (fixTable s z) w → Sol s z (fixOutput s z w) := by
  by_cases h : (z (z s).2).1 = s
  · have he : univ.filter (Sol s (fixTable s z)) =
        univ.filter (chosen s z) ∪ univ.filter (other s z) := by
      ext w
      simp [fixTable,h,normal_answers s z w h]
    have d : Disjoint (univ.filter (chosen s z)) (univ.filter (other s z)) :=
      disjoint_left.mpr fun _ a b => (mem_filter.mp a).2.1 (mem_filter.mp b).2.1
    refine ⟨by simp [fixTable,h,normal,hp,hs],by simp [fixTable,h,normal,hs],?_,?_⟩
    · rw [he,card_union_of_disjoint d]
      obtain ⟨eq,le⟩ := balance s z hp hs
      omega
    · intro w hw
      simp only [fixOutput,fixTable, h,↓reduceIte,normal_answers s z w h] at *
      exact hw.elim (fun a => Or.inl a.1) (fun a => Or.inr a.2)
  · have he : univ.filter (Sol s (fixTable s z)) = {(z s).2} := by
      ext w
      by_cases e : w = s
      · subst w
        simp [Sol,fixTable,h,hs,Ne.symm hs]
      · by_cases a : w = (z s).2
        · subst w
          simp [Sol,fixTable,h,hs,Ne.symm hs]
        · simp [Sol,fixTable,h,e,a]
    refine ⟨by simp [fixTable,h],by simp [fixTable,h,hs],?_,?_⟩
    · rw [he,card_singleton]
      omega
    · intro w _
      simp [fixOutput,h,Sol]

end
end Separation

#print axioms Separation.balance
#print axioms Separation.Lists.bound
#print axioms Separation.Attempt.protectList
#print axioms Separation.Attempt.compression
#print axioms Separation.level
#print axioms Separation.Machine.lose
#print axioms Separation.hierarchy

#print axioms Separation.even_step
