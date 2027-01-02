import Separation
import Mathlib.Data.Fintype.Pi

namespace Separation.Batch
open Finset
noncomputable section
open scoped Classical

abbrev Family (m n : ℕ) := Fin m → Table (V n)
abbrev Space (m n : ℕ) := Fin m → Ω n
variable {m n q : ℕ}

structure Test (m n q : ℕ) where
  good : Fin m → Family m n → Prop
  label : Fin m → Family m n → V n
  mark : Family m n → Fin m → Finset (V n)
  cost : ∀ z, ∑ j, (mark z j).card ≤ q
  force : ∀ z y, (∀ j, ∀ v ∈ mark z j, z j v = y j v) →
    ∀ i, good i y → Sol none (z i) (label i y)

def full (x : Space m n) : Family m n := fun i => graph (x i) 1
def mix (S : Finset (Fin m)) (x : Space m n) : Family m n :=
  fun i => graph (x i) (if i ∈ S then 1 else 0)

def act (i : Fin m) (e : Ω n ≃ Ω n) : Space m n ≃ Space m n :=
  Equiv.piCongrRight fun j => if j = i then e else Equiv.refl _

@[simp] lemma act_here (i : Fin m) (e : Ω n ≃ Ω n) (x : Space m n) :
    act i e x i = e (x i) := by simp [act]

lemma act_away {i j : Fin m} (h : j ≠ i) (e : Ω n ≃ Ω n) (x : Space m n) :
    act i e x j = x j := by simp [act,h]

variable (R : Test m n q)

def failed (i : Fin m) (x : Space m n) :=
  R.good i (full x) ∧ ¬Sol none (graph (x i) 0) (R.label i (full x))

lemma unique_base {x : Ω n} {v : V n} (h : Sol none (graph x 0) v) :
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

lemma half (hn : 0 < n) (i : Fin m) :
    mass (fun x => R.good i (full x)) ≤ 2 * mass (failed R i) := by
  let a : Fin (n+1) := ⟨1,by omega⟩
  let f : Ω n ≃ Ω n := (Equiv.mulRight (Equiv.swap 0 a)).prodCongr (Equiv.refl _)
  let e := act (m:=m) i f
  have hmass : mass (failed R i) = mass (fun x => failed R i (e x)) :=
    (Fintype.sum_equiv e (fun x => ind (failed R i (e x))) (fun x => ind (failed R i x)) (fun _ => rfl)).symm
  rw [two_mul]
  conv => rhs; rhs; rw [hmass]
  have he : ∀ x, full (e x) = full x := by
    intro x
    funext j
    by_cases h : j = i
    · subst j
      unfold full e
      rw [act_here]
      refine graph_eq (fun t ht => ?_) (by intros; rfl)
      change (x i).1 (Equiv.swap 0 a t.succ) = _
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by
        intro he
        have := congrArg Fin.val he
        simp [a] at this
        omega)]
    · exact congrArg (fun z => graph z 1) (act_away h f x)
  unfold mass
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have hh : R.good i (full x) → failed R i x ∨ failed R i (e x) := by
    intro hg
    by_cases h : Sol none (graph (x i) 0) (R.label i (full x))
    · right
      unfold failed
      rw [he]
      refine ⟨hg,fun h' => ?_⟩
      have eq := (unique_base h).symm.trans (unique_base h')
      rw [show e x i = f (x i) from act_here ..] at eq
      have hh := (x i).1.injective (Sum.inl.inj (Option.some.inj eq))
      change (0:Fin (n+1)) = Equiv.swap 0 a 0 at hh
      rw [Equiv.swap_apply_left] at hh
      exact absurd (congrArg Fin.val hh) (by simp [a])
    · exact Or.inl ⟨hg,h⟩
  exact (ind_mono hh).trans (ind_or _ _)

def changeAt (j : Fin m) (i t : Fin n) := act j (both i t)

lemma mix_const {S : Finset (Fin m)} {j : Fin m} (hj : j ∉ S) (i t : Fin n)
    (x : Space m n) : mix S (changeAt j i t x) = mix S x := by
  funext b
  by_cases h : b = j
  · subst b
    simp only [mix,changeAt,act_here,hj,↓reduceIte]
    exact graph_both i t (Nat.zero_le _) (Nat.zero_le _) _
  · simp only [mix,changeAt,act_away h]

def Past (S : Finset (Fin m)) (P : Space m n → Prop) :=
  ∀ j ∉ S, ∀ (i t : Fin n) x, P x ↔ P (changeAt j i t x)

def strike (S : Finset (Fin m)) (j : Fin m) (x : Space m n) (i : Fin n) :=
  A ((x j).1 i.succ) ∈ R.mark (mix S x) j ∨ B ((x j).2 i) ∈ R.mark (mix S x) j

lemma past_insert {S : Finset (Fin m)} {P : Space m n → Prop} (hp : Past S P)
    (j : Fin m) (i : Fin n) :
    Past (insert j S) (fun x => P x ∧ strike R S j x i) := by
  intro b hb u v x
  obtain ⟨ne,h⟩ := not_or.mp (mt mem_insert.mpr hb)
  simp only [strike]
  rw [← hp b h u v x,mix_const h]
  unfold changeAt
  rw [act_away (Ne.symm ne)]

lemma strike_bound {S : Finset (Fin m)} {P : Space m n → Prop} (hp : Past S P)
    {j : Fin m} (hj : j ∉ S) (a : Fin n) :
    mass (fun x => P x ∧ strike R S j x a) * n ≤
      ∑ x, ind (P x) * ((R.mark (mix S x) j).card:ℚ) := by
  have e := exchange univ {a} (subset_univ _)
    (fun x i => P x ∧ strike R S j x i) (by
      intro i _ t _
      refine ⟨changeAt j i t,fun x => ?_⟩
      unfold strike
      rw [← hp j hj i t x,mix_const hj]
      have fa : (both i t (x j)).1 t.succ = (x j).1 i.succ := by
        change (x j).1 (Equiv.swap i.succ t.succ t.succ) = _
        simp
      have fb : (both i t (x j)).2 t = (x j).2 i := by
        change (x j).2 (Equiv.swap i t t) = _
        simp
      simp only [changeAt,act_here,fa,fb])
  simp only [card_univ,Fintype.card_fin,sum_singleton,card_singleton,Nat.cast_one,one_mul] at e
  rw [mul_comm, e]
  refine sum_le_sum fun x _ => ?_
  by_cases h : P x
  · simp only [h,true_and,ind_true,one_mul]
    let M : Marks (V n) (R.mark (mix S x) j).card :=
      ⟨fun _ => True,fun _ => R.mark (mix S x) j,fun _ => le_rfl⟩
    have hc := touch_count M 0 (x j)
    rw [show late n 0 = univ by ext; simp [late]] at hc
    exact hc
  · simp [h,ind]

def misses (x : Space m n) := univ.filter fun i => failed R i x

lemma must_hit {S : Finset (Fin m)} {x : Space m n} (h : S.card < (misses R x).card)
    (a : Fin n) (ha : a.val = 0) : ∃ j ∈ univ \ S, strike R S j x a := by
  obtain ⟨i,hi,ni⟩ := exists_mem_notMem_of_card_lt_card h
  obtain ⟨good,bad⟩ := (mem_filter.mp hi).2
  by_contra! no
  apply bad
  have same : ∀ j, ∀ v ∈ R.mark (mix S x) j, mix S x j v = full x j v := by
    intro j v hv
    by_cases hj : j ∈ S
    · simp [mix,hj,full]
    let M : Marks (V n) (R.mark (mix S x) j).card :=
      ⟨fun _ => True,fun _ => R.mark (mix S x) j,fun _ => le_rfl⟩
    have hk : keep M 0 1 (x j) := by
      refine ⟨trivial,?_⟩
      rintro ⟨t,ht,he⟩
      have et : t = a := Fin.ext (by have := (mem_changed.mp ht).1; omega)
      subst t
      exact no j (mem_sdiff.mpr ⟨mem_univ _,hj⟩) he
    simp only [mix,hj,↓reduceIte,full]
    exact untouched M (by decide : 0 ≤ 1) le_rfl hk v hv
  have hs := R.force _ _ same _ good
  simpa only [mix,ni,↓reduceIte] using hs

theorem tail (hn : 0 < n) (L : ℕ) (S : Finset (Fin m)) (P : Space m n → Prop)
    (hp : Past S P) :
    mass (fun x => P x ∧ S.card + L ≤ (misses R x).card) ≤
      mass P * ((q:ℚ)/n)^L := by
  induction L generalizing S P with
  | zero =>
    rw [pow_zero,mul_one]
    exact mass_mono (fun _ h => h.1)
  | succ L ih =>
    let a : Fin n := ⟨0,hn⟩
    let T := (univ : Finset (Fin m)) \ S
    let Q := fun j x => P x ∧ strike R S j x a
    let E := fun x j => Q j x ∧ (insert j S).card + L ≤ (misses R x).card
    have hsub : ∀ x, (P x ∧ S.card + (L+1) ≤ (misses R x).card) → ∃ j ∈ T, E x j := by
      rintro x ⟨px,h⟩
      obtain ⟨j,hj,hh⟩ := must_hit R (S:=S) (x:=x) (by omega) a rfl
      refine ⟨j,hj,⟨px,hh⟩,?_⟩
      rw [card_insert_of_notMem (mem_sdiff.mp hj).2]
      omega
    let f := (q:ℚ)/n
    have hn' : (0:ℚ) < n := by exact_mod_cast hn
    have hf : 0 ≤ f := by unfold f; positivity
    have ht : (∑ j ∈ T, mass (Q j)) * n ≤ mass P * q := by
      rw [sum_mul]
      refine (sum_le_sum (fun j hj => strike_bound R hp (mem_sdiff.mp hj).2 a)).trans ?_
      unfold mass
      rw [sum_comm, sum_mul]
      refine sum_le_sum fun x _ => ?_
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (ind_nn _)
      have hh := (sum_le_sum_of_subset (f:=fun j => (R.mark (mix S x) j).card)
        (subset_univ T)).trans (R.cost (mix S x))
      exact_mod_cast hh
    calc
      _ ≤ ∑ j ∈ T, mass (fun x => E x j) := (mass_mono hsub).trans (mass_ex_le T E)
      _ ≤ ∑ j ∈ T, mass (Q j) * f^L :=
        sum_le_sum fun j _ => ih (insert j S) (Q j) (past_insert R hp j a)
      _ ≤ (mass P * q / n) * f^L := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hn').mpr ht) (pow_nonneg hf L)
      _ = _ := by unfold f; rw [pow_succ]; ring


lemma total_misses (hn : 0 < n) :
    (∑ x : Space m n, ∑ i, ind (R.good i (full x))) ≤
      2 * ∑ x : Space m n, ((misses R x).card:ℚ) := by
  have h := sum_le_sum (s:=univ) fun i _ => half R hn i
  unfold mass at h
  rw [← mul_sum, sum_comm, sum_comm (f:=fun i x => ind (failed R i x))] at h
  simpa [misses,ind] using h

variable {D C : Type} [Fintype D] [Fintype C] [Nonempty C]

lemma union_le {A : Type} [Fintype A] (f : A → Fin m → Finset (V n))
    (h : ∀ i, ∑ j, (f i j).card ≤ q) :
    ∑ j, (univ.biUnion fun i => f i j).card ≤ Fintype.card A * q := by
  refine (sum_le_sum fun _ _ => card_biUnion_le).trans ?_
  rw [sum_comm]
  simpa using sum_le_sum (s:=univ) (fun i _ => h i)

/-- The advice may be chosen after seeing all the deleted tables. -/
def adapt (T : D → Test m n q) (adv : Family m n → D) :
    Test m n (Fintype.card D * q) where
  good i y := (T (adv y)).good i y
  label i y := (T (adv y)).label i y
  mark z j := univ.biUnion fun a => (T a).mark z j
  cost z := union_le (fun a => (T a).mark z) (fun a => (T a).cost z)
  force z y h := (T (adv y)).force z y (fun j v hv =>
    h j v (mem_biUnion.mpr ⟨_,mem_univ (adv y),hv⟩))

lemma geometric (k : ℕ) :
    (∑ j ∈ range k, (1/2:ℚ)^(j+1)) = 1 - (1/2:ℚ)^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ,ih,pow_succ]; ring

lemma layers (c h N : ℕ) (hc : c ≤ N) :
    (c : ℚ) ≤ h + ∑ j ∈ range N, ind (h + (j+1) ≤ c) := by
  have he : ∑ j ∈ range (c-h), ind (h + (j+1) ≤ c) = ((c-h : ℕ) : ℚ) := by
    have e (j) (hj : j ∈ range (c-h)) : ind (h+(j+1) ≤ c) = 1 :=
      ind_true (by have := mem_range.mp hj; omega)
    simp [sum_congr rfl e]
  have hh : ∑ j ∈ range (c-h), ind (h+(j+1) ≤ c) ≤ ∑ j ∈ range N, ind (h+(j+1) ≤ c) :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => ind_nn _)
  rw [he] at hh
  apply le_trans _ (add_le_add_right hh _)
  exact_mod_cast (show c ≤ h + (c-h) by omega)

lemma single (hn : 0 < n) (T : D → Test m n q) (adv : Family m n → D) {h : ℕ}
    (hc : Fintype.card D ≤ 2^h) (hq : 2*q ≤ n) :
    (∑ x : Space m n, ∑ i, ind ((T (adv (full x))).good i (full x))) ≤
      (Fintype.card (Space m n):ℚ) * (2 * ((h:ℚ)+1)) := by
  let N := (Fintype.card (Space m n):ℚ)
  let F := fun x => (misses (adapt T adv) x).card
  have hh (j : ℕ) : mass (fun x => h+(j+1) ≤ F x) ≤ N * (1/2:ℚ)^(j+1) := by
    let L := h+(j+1)
    let E := fun x a => L ≤ (misses (T a) x).card
    have hsub : ∀ x, L ≤ F x → ∃ a ∈ univ, E x a :=
      fun x h => ⟨adv (full x),mem_univ _,h⟩
    have hn' : (0 : ℚ) < n := by exact_mod_cast hn
    have hf : (q:ℚ)/n ≤ 1/2 := by
      apply (div_le_iff₀ hn').mpr
      have : 2*(q:ℚ) ≤ n := by exact_mod_cast hq
      linarith
    have hc' : (Fintype.card D:ℚ) ≤ 2^h := by exact_mod_cast hc
    calc
      _ ≤ ∑ a, mass (fun x => E x a) := (mass_mono hsub).trans (mass_ex_le univ E)
      _ ≤ ∑ _a : D, N * ((q:ℚ)/n)^L := by
        refine sum_le_sum fun a _ => ?_
        have hh := tail (T a) hn L ∅ (fun _ => True) (by intro; intros; rfl)
        have one : mass (fun _ : Space m n => True) = N := by simp [mass,N]
        rw [one] at hh
        simpa only [card_empty,zero_add,true_and] using hh
      _ ≤ 2^h * (N * (1/2:ℚ)^L) := by
        rw [sum_const,card_univ,nsmul_eq_mul]
        unfold N
        gcongr
      _ = _ := by
        unfold L
        rw [pow_add,← mul_assoc, mul_comm ((2:ℚ)^h) N, mul_assoc,← mul_assoc ((2:ℚ)^h),
          ← mul_pow]
        norm_num
  have upper : (∑ x : Space m n, (F x:ℚ)) ≤ N * ((h:ℚ)+1) := by
    refine (sum_le_sum (s:=univ) fun x _ => layers (F x) h m
      (by simpa using card_le_univ (misses (adapt T adv) x))).trans ?_
    rw [sum_add_distrib, sum_const,card_univ,nsmul_eq_mul,sum_comm]
    have ht := sum_le_sum (s:=range m) fun j _ => hh j
    rw [← mul_sum,geometric] at ht
    unfold mass at ht
    have pos : 0 ≤ N * (1/2:ℚ)^m := by unfold N; positivity
    unfold N at *
    linarith
  refine (total_misses (adapt T adv) hn).trans ?_
  unfold N F at upper
  linarith

def score (U : C → Test m n q) (y : Family m n) : ℚ :=
  (∑ c, ∑ i, ind ((U c).good i y)) / Fintype.card C

theorem advice [Nonempty D] (hn : 0 < n) (T : D → C → Test m n q) {h : ℕ}
    (hc : Fintype.card D ≤ 2^h) (hq : 2*q ≤ n) :
    ∃ x : Space m n, ∀ a, score (T a) (full x) ≤
      2 * ((h:ℚ)+1) := by
  let B := 2 * ((h:ℚ)+1)
  by_contra! bad
  let adv : Family m n → D := fun y =>
    if h : ∃ a, B < score (T a) y then h.choose else Classical.arbitrary D
  have hi (x : Space m n) : B < score (T (adv (full x))) (full x) := by
    have h : ∃ a, B < score (T a) (full x) := bad x
    unfold adv
    simpa only [h,↓reduceDIte] using h.choose_spec
  have hh := sum_lt_sum_of_nonempty (univ_nonempty) (fun x _ => hi x)
  have hb := sum_le_sum (s:=univ) fun c _ => single hn (fun a => T a c) adv hc hq
  change (∑ c, ∑ x, ∑ i, ind ((T (adv (full x)) c).good i (full x))) ≤
    ∑ _c : C, (Fintype.card (Space m n):ℚ) * B at hb
  unfold score at hh
  rw [sum_const,card_univ,nsmul_eq_mul,← sum_div,sum_comm] at hh
  have pos : (0:ℚ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  rw [lt_div_iff₀ pos] at hh
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm (Fintype.card C : ℚ)] at hb
  exact hh.not_ge hb

variable {b p t d l : ℕ}

structure View (m b : ℕ) (i : Fin m) where
  see : Family m (size b) → Oracle
  source : ∀ z, see z b = z i
  row : ∀ z j v, ∃ U : Fin m → Finset (V (size b)), (∑ a, (U a).card ≤ 1) ∧
    ∀ y, (∀ a, ∀ w ∈ U a, z a w = y a w) → see z j v = see y j v

variable {i : Fin m} (e : View m b i)

lemma trace {α : Type} {f : Oracle → α} (h : Probes b l p f) (z : Family m (size b)) :
    ∃ U : Fin m → Finset (V (size b)), (∑ a, (U a).card ≤ p) ∧
    ∀ y, (∀ a, ∀ w ∈ U a, z a w = y a w) → f (e.see z) = f (e.see y) := by
  induction h with
  | pure => exact ⟨fun _ => ∅, by simp, fun _ _ => rfl⟩
  | read j _ v => exact e.row z j v
  | @bind α β p q f g _ _ ih jh =>
    obtain ⟨Q,hQ,a⟩ := ih
    obtain ⟨T,hT,c⟩ := jh (f (e.see z))
    refine ⟨fun j => Q j ∪ T j,
      (sum_le_sum fun _ _ => card_union_le _ _).trans (by rw [sum_add_distrib]; exact Nat.add_le_add hQ hT),fun y h => ?_⟩
    have h₁ := a y (fun j v hv => h j v (mem_union_left _ hv))
    have h₂ := c y (fun j v hv => h j v (mem_union_right _ hv))
    exact h₂.trans (congrArg (fun x => g x (e.see y)) h₁)
  | weaken _ le ih =>
    obtain ⟨Q,h,a⟩ := ih
    exact ⟨Q,h.trans le,a⟩

theorem protect (a : Attempt b l p t d) (z : Family m (size b)) :
    ∃ U : Fin m → Finset (V (size b)), (∑ j, (U j).card ≤ p+2*t+d+1) ∧
    ∀ y, (∀ j, ∀ v ∈ U j, z j v = y j v) → a.success (e.see y) →
    (∃ x, y i = graph x 1) → Sol none (z i) (a.label (e.see y)) := by
  let o := e.see z
  by_cases h : a.admissible o
  · let _ := a.finiteW
    obtain ⟨w,hw⟩ := solution_exists (a.zero (a.build o)) (a.ptr (a.build o) o) h.2.1 h.2.2
    obtain ⟨Q,hQ,eq⟩ := trace e (a.forwardCost w) z
    let v := (a.output w o).getD none
    let U := fun j => if j = i then ({v} : Finset (V (size b))) else ∅
    refine ⟨fun j => Q j ∪ U j,?_,fun y marks hu hg => ?_⟩
    · refine (sum_le_sum fun _ _ => card_union_le _ _).trans ?_
      rw [sum_add_distrib]
      have hU : ∑ j, (U j).card = 1 := by simp [U,apply_ite Finset.card]
      omega
    obtain ⟨he,hd⟩ := Prod.mk.inj (eq y (fun j a ha => marks j a (mem_union_left _ ha)))
    have ha : a.answer w (e.see y) := Or.inl (fun h' => hw (he.trans h'))
    have hw' := (hu.2.choose_spec.1 w).mp ha
    have hv : v = a.label (e.see y) := by
      unfold v o
      rw [hd,hw',hu.2.choose_spec.2.choose_spec.1]
      simp only [Attempt.label,hu,↓reduceDIte,Option.getD_some]
    have hsol := a.sound hu
    have hrow := marks i (a.label (e.see y)) (by simp [U,hv])
    obtain ⟨x,hx⟩ := hg
    rw [e.source] at hsol
    rw [hx] at hsol hrow
    exact transfers hsol hrow
  · obtain ⟨Q,hQ,eq⟩ := trace e a.startCost z
    exact ⟨Q,by omega,
      fun y marks hu _ => (h ((eq y marks).mpr hu.1)).elim⟩

def many (E : ∀ j : Fin m, View m b j) (a : Fin m → Attempt b l p t d) :
    Test m (size b) (m*(p+2*t+d+1)) where
  good i y := (a i).success ((E i).see y) ∧ ∃ x, y i = graph x 1
  label i y := (a i).label ((E i).see y)
  mark z j := univ.biUnion fun i => (protect (E i) (a i) z).choose j
  cost z := by
    simpa using union_le (fun i => (protect (E i) (a i) z).choose)
      (fun i => (protect (E i) (a i) z).choose_spec.1)
  force z y h i hy :=
    (protect (E i) (a i) z).choose_spec.2 y
      (fun j v hv => h j v (mem_biUnion.mpr ⟨_,mem_univ i,hv⟩)) hy.1 hy.2

theorem simultaneous [Nonempty D] (hb : 0 < b) (E : ∀ j : Fin m, View m b j)
    (T : D → C → Fin m → Attempt b l p t d) {h : ℕ}
    (hc : Fintype.card D ≤ 2^h) (hq : 2*(m*(p+2*t+d+1)) ≤ size b) :
    ∃ x : Space m (size b), ∀ a,
      (∑ c, ∑ i, ind ((T a c i).success ((E i).see (full x)))) / Fintype.card C ≤
        2 * ((h:ℚ)+1) := by
  obtain ⟨x,h⟩ := advice (hb.trans_le (size_large b)) (fun a c => many E (T a c)) hc hq
  refine ⟨x,fun a => ?_⟩
  have he (i : Fin m) : ∃ u, full x i = graph u 1 := ⟨x i,rfl⟩
  simpa only [score,many,he,and_true] using h a

end
end Separation.Batch

#print axioms Separation.Batch.half
#print axioms Separation.Batch.must_hit
#print axioms Separation.Batch.tail
#print axioms Separation.Batch.advice
#print axioms Separation.Batch.protect
#print axioms Separation.Batch.simultaneous
