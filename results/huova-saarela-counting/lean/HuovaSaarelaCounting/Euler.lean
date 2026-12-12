import HuovaSaarelaCounting.Flow
import Mathlib.Data.Nat.Find

namespace HuovaSaarela.Directed

open scoped BigOperators

variable {V E : Type}
variable (source target : E → V)

inductive IsWalk : V → V → List E → Prop
  | nil (v : V) : IsWalk v v []
  | cons (e : E) {v : V} {l : List E} :
      IsWalk (target e) v l → IsWalk (source e) v (e :: l)

theorem IsWalk.append {s u t : V} {l r : List E}
    (hl : IsWalk source target s u l) (hr : IsWalk source target u t r) :
    IsWalk source target s t (l ++ r) := by
  induction hl with
  | nil => exact hr
  | cons e _ ih => exact .cons e (ih hr)

def Visits {s t : V} (l : List E) (u : V) : Prop :=
  ∃ l₁ l₂, l = l₁ ++ l₂ ∧ IsWalk source target s u l₁ ∧ IsWalk source target u t l₂

theorem visited_start {s t : V} {l : List E} (hl : IsWalk source target s t l) :
    Visits source target (s := s) (t := t) l s :=
  ⟨[], l, rfl, .nil s, hl⟩

theorem visited_of_mem {s t : V} {l : List E} {e : E}
    (hl : IsWalk source target s t l) (he : e ∈ l) :
    Visits source target (s := s) (t := t) l (source e) ∧
      Visits source target (s := s) (t := t) l (target e) := by
  induction hl with
  | nil => simp at he
  | cons a hl ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨visited_start _ _ (.cons e hl), ⟨[e], _, rfl, .cons e (.nil _), hl⟩⟩
    · obtain ⟨⟨l₁, l₂, h, hp, hq⟩, ⟨r₁, r₂, h', hp', hq'⟩⟩ := ih he
      exact ⟨⟨a :: l₁, l₂, congrArg (a :: ·) h, .cons a hp, hq⟩,
        ⟨a :: r₁, r₂, congrArg (a :: ·) h', .cons a hp', hq'⟩⟩

open Classical in
noncomputable def mult (l : List E) (e : E) : ℕ := l.count e

open Classical in
theorem mult_cons (l : List E) (e f : E) :
    mult (e :: l) f = mult l f + (if f = e then 1 else 0) := by
  simp only [mult, List.count_cons, beq_iff_eq, eq_comm (a := e) (b := f)]

theorem mult_append (l r : List E) (e : E) : mult (l ++ r) e = mult l e + mult r e := by
  simp [mult, List.count_append]

theorem mem_of_mult_pos {l : List E} {e : E} (h : 0 < mult l e) : e ∈ l := by
  classical
  exact List.count_pos_iff.mp h

variable [Fintype E]

theorem sum_mult (l : List E) : ∑ e, mult l e = l.length := by
  classical
  induction l with
  | nil => simp [mult]
  | cons e l ih =>
    simp only [mult_cons, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, ih, List.length_cons]

open Classical in
noncomputable def indicator (u v : V) : ℤ := if u = v then 1 else 0

noncomputable def divAt (f : E → ℤ) (v : V) : ℤ :=
  ∑ e, f e * (indicator (source e) v - indicator (target e) v)

theorem divAt_sub (f g : E → ℤ) (v : V) :
    divAt source target (fun e => f e - g e) v =
      divAt source target f v - divAt source target g v := by
  simp only [divAt, sub_mul, Finset.sum_sub_distrib]

theorem walk_divAt {s t : V} {l : List E} (hl : IsWalk source target s t l) (v : V) :
    divAt source target (fun e => (mult l e : ℤ)) v = indicator s v - indicator t v := by
  classical
  induction hl with
  | nil => simp [divAt, mult]
  | @cons e _ r hl ih =>
    have hm (f : E) :
        (mult (e :: r) f : ℤ) = (mult r f : ℤ) + (if f = e then 1 else 0) := by
      rw [mult_cons, Nat.cast_add]
      congr 1
      split <;> simp
    simp only [hm, divAt, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← divAt, ih]
    abel

theorem outgoing_of_div_pos {f : E → ℕ} {u : V}
    (hf : 0 < divAt source target (fun e => (f e : ℤ)) u) :
    ∃ e, source e = u ∧ 0 < f e := by
  classical
  by_contra! h
  have hz : divAt source target (fun e => (f e : ℤ)) u ≤ 0 := by
    apply Finset.sum_nonpos
    intro e _
    by_cases hs : source e = u
    · have : f e = 0 := Nat.eq_zero_of_le_zero (h e hs)
      simp [this]
    · by_cases ht : target e = u <;> simp [indicator, hs, ht]
  exact (not_lt_of_ge hz) hf

abbrev Fits (f : E → ℕ) (l : List E) := ∀ e, mult l e ≤ f e

theorem length_le_of_fits {f : E → ℕ} {l : List E} (hl : Fits f l) :
    l.length ≤ ∑ e, f e := by
  rw [← sum_mult l]
  exact Finset.sum_le_sum (fun e _ => hl e)

theorem exists_longest (f : E → ℕ) (s : V) :
    ∃ t l, IsWalk source target s t l ∧ Fits f l ∧
      ∀ u r, IsWalk source target s u r → Fits f r → r.length ≤ l.length := by
  classical
  let P (n : ℕ) := ∃ t l, IsWalk source target s t l ∧ Fits f l ∧ l.length = n
  have hz : P 0 := ⟨s, [], .nil s, by simp [Fits, mult], rfl⟩
  obtain ⟨t, l, hw, hfit, hn⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le (∑ e, f e)) hz
  refine ⟨t, l, hw, hfit, ?_⟩
  intro u r hwalk hr
  by_contra! h
  exact Nat.findGreatest_is_greatest (hn ▸ h) (length_le_of_fits hr) ⟨u, r, hwalk, hr, rfl⟩

omit [Fintype E] in
theorem fits_append_edge {f : E → ℕ} {l : List E} {e : E}
    (hl : Fits f l) (he : mult l e < f e) : Fits f (l ++ [e]) := by
  classical
  intro a
  rw [mult_append, mult_cons]
  by_cases ha : a = e
  · subst a
    simpa [mult] using he
  · simpa [ha, mult] using hl a

theorem terminal_of_longest {s t u : V} {l : List E} {f : E → ℕ}
    (hdiv : ∀ v, divAt source target (fun e => (f e : ℤ)) v = indicator s v - indicator t v)
    (hw : IsWalk source target s u l) (hf : Fits f l)
    (hm : ∀ v r, IsWalk source target s v r → Fits f r → r.length ≤ l.length) :
    u = t := by
  classical
  by_contra hne
  let g (e : E) := f e - mult l e
  have hcast (e : E) : (g e : ℤ) = (f e : ℤ) - (mult l e : ℤ) := Nat.cast_sub (hf e)
  have hpos : 0 < divAt source target (fun e => (g e : ℤ)) u := by
    simp only [hcast, divAt_sub, hdiv, walk_divAt _ _ hw, indicator, (Ne.symm hne), ite_false,
      ite_true]
    simp
  obtain ⟨e, he, hge⟩ := outgoing_of_div_pos source target hpos
  have hout : IsWalk source target u (target e) [e] := he ▸ .cons e (.nil _)
  have hbig := hm _ _ (IsWalk.append _ _ hw hout) (fits_append_edge hf (Nat.sub_pos_iff_lt.mp hge))
  simp at hbig

/-- A longest walk uses all available edges. A leftover edge would yield a
closed walk that can be inserted at one of the visited vertices. -/
theorem euler {s t : V} {f : E → ℕ}
    (hdiv : ∀ v, divAt source target (fun e => (f e : ℤ)) v = indicator s v - indicator t v)
    (hconn : ∀ v, (v = t ∨ ∃ e, 0 < f e ∧ (source e = v ∨ target e = v)) →
      Relation.ReflTransGen (fun u v => ∃ e, 0 < f e ∧
        ((source e = u ∧ target e = v) ∨ (source e = v ∧ target e = u))) s v) :
    ∃ l, IsWalk source target s t l ∧ ∀ e, mult l e = f e := by
  classical
  obtain ⟨u, l, hw, hf, hm⟩ := exists_longest source target f s
  have heq := terminal_of_longest source target hdiv hw hf hm
  subst u
  refine ⟨l, hw, ?_⟩
  let g (e : E) := f e - mult l e
  have hgdiv (v : V) : divAt source target (fun e => (g e : ℤ)) v = 0 := by
    have hcast (e : E) : (g e : ℤ) = (f e : ℤ) - (mult l e : ℤ) := Nat.cast_sub (hf e)
    simp only [hcast, divAt_sub, hdiv, walk_divAt _ _ hw, sub_self]
  let visited := Visits source target (s := s) (t := t) l
  have noOut (e : E) (hv : visited (source e)) : g e = 0 := by
    by_contra hne
    let u := source e
    obtain ⟨v, c, hc, hfit, hmax⟩ := exists_longest source target g u
    have hbal (w : V) : divAt source target (fun e => (g e : ℤ)) w =
        indicator u w - indicator u w := by rw [hgdiv, sub_self]
    have heq := terminal_of_longest source target hbal hc hfit hmax
    subst v
    have hsingle : Fits g [e] := fits_append_edge (l := []) (by simp [Fits, mult])
      (by simpa [mult] using Nat.pos_of_ne_zero hne)
    have hpos := hmax _ _ (.cons e (.nil _)) hsingle
    obtain ⟨l₁, l₂, hl, h₁, h₂⟩ := hv
    have hnew : IsWalk source target s t (l₁ ++ c ++ l₂) :=
      IsWalk.append _ _ (IsWalk.append _ _ h₁ hc) h₂
    have hfits : Fits f (l₁ ++ c ++ l₂) := by
      intro j
      have hh := hf j
      have hc' := hfit j
      rw [hl, mult_append] at hh
      change mult c j ≤ f j - mult l j at hc'
      rw [hl, mult_append] at hc'
      rw [mult_append, mult_append]
      omega
    have hbad := hm _ _ hnew hfits
    simp only [List.length_append] at hbad
    rw [hl, List.length_append] at hbad
    simp only [List.length_singleton] at hpos
    omega
  have noIn (e : E) (hv : visited (target e)) : g e = 0 := by
    let u := target e
    have hh : divAt source target (fun e => (g e : ℤ)) u = 0 := hgdiv u
    unfold divAt at hh
    have hnonpos (a : E) (_ : a ∈ (Finset.univ : Finset E)) :
        (g a : ℤ) * (indicator (source a) u - indicator (target a) u) ≤ 0 := by
      by_cases hsa : source a = u
      · rw [noOut a (hsa ▸ hv)]
        simp
      · by_cases hta : target a = u <;> simp [indicator, hsa, hta]
    have he := Finset.sum_le_sum_of_subset_of_nonpos (s := {e}) (t := Finset.univ)
      (Finset.subset_univ _) (fun a ha _ => hnonpos a ha)
    simp only [Finset.sum_singleton, hh] at he
    by_cases hse : source e = u
    · exact noOut e (hse ▸ hv)
    · have hte : target e = u := rfl
      simp only [indicator, hse, hte, ite_false, ite_true, zero_sub, mul_neg, mul_one] at he
      omega
  have hvisit (v : V) (hp : Relation.ReflTransGen
      (fun a b => ∃ j, 0 < f j ∧ ((source j = a ∧ target j = b) ∨
        (source j = b ∧ target j = a))) s v) : visited v := by
    induction hp with
    | refl => exact visited_start _ _ hw
    | @tail x y _ hxy ih =>
      obtain ⟨e, hep, hst | hts⟩ := hxy
      · have hz := noOut e (hst.1 ▸ ih)
        have hmem : e ∈ l := mem_of_mult_pos (by change f e - mult l e = 0 at hz; omega)
        exact hst.2 ▸ (visited_of_mem _ _ hw hmem).2
      · have hz := noIn e (hts.2 ▸ ih)
        have hmem : e ∈ l := mem_of_mult_pos (by change f e - mult l e = 0 at hz; omega)
        exact hts.1 ▸ (visited_of_mem _ _ hw hmem).1
  intro e
  by_cases he : 0 < f e
  · have hv := hvisit (source e) (hconn _ (Or.inr ⟨e, he, Or.inl rfl⟩))
    have hz := noOut e hv
    change f e - mult l e = 0 at hz
    have hle := hf e
    omega
  · have hle := hf e
    omega

end HuovaSaarela.Directed

namespace HuovaSaarela

variable {α : Type}

theorem spell_walk {h : ℕ} {s t : List α} {l : List (Edge α h)} (hs : s.length = h)
    (W : Directed.IsWalk edgeStart edgeEnd s t l) :
    ∃ r : List α, h ≤ r.length ∧ r.take h = s ∧ suffix h r = t ∧
      ∀ e, edgeCount r e = Directed.mult l e := by
  classical
  induction W with
  | nil v =>
    refine ⟨v, hs.ge, List.take_of_length_le hs.le, suffix_eq_self hs.le, fun e => ?_⟩
    exact factorCount_eq_zero_of_lt (by simp [hs])
  | cons e W ih =>
    have hlen : (edgeEnd e).length = h := by simp [edgeEnd]
    obtain ⟨r, hr, hrS, hrT, hrC⟩ := ih hlen
    let w := e 0 :: r
    have hw : w.take (h + 1) = List.ofFn e := by
      rw [show w.take (h + 1) = e 0 :: r.take h from rfl, hrS]
      rw [edgeEnd, List.ofFn_succ]
      rfl
    refine ⟨w, by simp [w]; omega, ?_, suffix_cons_of_le _ _ hr ▸ hrT, fun f => ?_⟩
    · rw [edgeStart, ← hw, List.take_take, min_eq_left (Nat.le_succ h)]
    · unfold w
      rw [edgeCount, factorCount, List.length_ofFn, show _ = List.ofFn e from hw,
        show factorCount (List.ofFn f) r = Directed.mult _ f from hrC f,
        Directed.mult_cons]
      simp only [List.ofFn_inj, Nat.add_comm, eq_comm (a := e) (b := f)]
      by_cases h : f = e <;> simp [h]

theorem directedEulerRealization [Fintype α] (h : ℕ) : DirectedEulerRealization α h := by
  intro s t hs _ f hf hc
  have hI (u v : List α) : Directed.indicator u v = delta u v := by
    by_cases h : u = v <;> simp [Directed.indicator, delta, h]
  have hdiv (v : List α) : Directed.divAt edgeStart edgeEnd (fun e => (f e : ℤ)) v =
      Directed.indicator s v - Directed.indicator t v := by
    simpa only [Directed.divAt, edgeDivergence, hI] using hf v
  obtain ⟨l, hl, hcount⟩ := Directed.euler (edgeStart (h := h)) edgeEnd hdiv hc
  obtain ⟨r, hr, hrS, hrT, hrC⟩ := spell_walk hs hl
  exact ⟨r, hr, hrS, hrT, fun e => (hrC e).trans (hcount e)⟩

/-- The full exact local test beyond the cutoff. -/
theorem strongPower_iff_longTest [Fintype α] {h p : ℕ} (hp : 0 < p) {w : List α}
    (hlong : p * h < w.length) : StrongPower (h + 1) p w ↔ LongTest h p w :=
  ⟨longTest_of_strongPower hp hlong, strongPower_of_longTest (directedEulerRealization h) hp hlong⟩

end HuovaSaarela
