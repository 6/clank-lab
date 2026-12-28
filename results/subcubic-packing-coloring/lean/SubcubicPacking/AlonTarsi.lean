-- Soundness of the polynomial test.
import Mathlib
import PackingSearch

namespace SubcubicPacking.Search
set_option autoImplicit false
set_option linter.all false
open MvPolynomial

theorem tot_shift_aux (v c : ℕ) (s : ℤ) (p : Pol) (k : ℕ) (hk : 1 <<< (3*v) ≤ k) (g : dig (k - 1 <<< (3*v)) v + 1 < c) :
    tot (shift p v c s) k = s * tot p (k - 1 <<< (3*v)) := by
  induction p with
  | nil => simp [shift,tot]
  | cons x p ih =>
    obtain ⟨l,a⟩ := x
    simp only [shift,List.filterMap_cons] at ih ⊢
    by_cases e : l = k - 1 <<< (3*v)
    · subst e
      have r : k - 1 <<< (3*v) + 1 <<< (3*v) = k := by omega
      simp only [g,if_true,tot,ih,r]
      ring
    · by_cases q : dig l v + 1 < c
      · have r : ¬ (l + 1 <<< (3*v) = k) := by omega
        simp only [q,if_true,tot,ih,if_neg r,if_neg e]
        ring
      · simp only [q,if_false,tot,ih,if_neg e]
        ring

theorem tot_shift_none (v c : ℕ) (s : ℤ) (p : Pol) (k : ℕ)
    (g : ∀ l, l + 1 <<< (3*v) = k → ¬ (dig l v + 1 < c)) : tot (shift p v c s) k = 0 := by
  induction p with
  | nil => simp [shift,tot]
  | cons x p ih =>
    obtain ⟨l,a⟩ := x
    simp only [shift,List.filterMap_cons] at ih ⊢
    by_cases q : dig l v + 1 < c
    · have r : ¬ (l + 1 <<< (3*v) = k) := fun e => g l e q
      simp only [q,if_true,tot,ih,if_neg r]
      rfl
    · simp only [q,if_false,ih]

theorem tot_append (p q : Pol) (k : ℕ) : tot (p ++ q) k = tot p k + tot q k := by
  induction p with
  | nil => simp [tot]
  | cons x p ih => obtain ⟨l,a⟩ := x; simp only [List.cons_append,tot,ih]; ring

theorem tot_mergeIn (n : ℕ) (p q : Pol) (k : ℕ) : tot (mergeIn n p q) k = tot p k + tot q k := by
  induction n generalizing p q with
  | zero => rw [mergeIn]; exact tot_append p q k
  | succ n ih =>
    match p,q with
    | [],q => simp [mergeIn,tot]
    | (l,a)::p,[] => simp [mergeIn,tot]
    | (l,a)::p,(m,b)::q =>
      rw [mergeIn]
      split
      · simp only [tot,ih]; ring
      · split
        · simp only [tot,ih]; ring
        · rename_i h h'
          rw [Nat.blt_eq] at h h'
          have : l = m := by omega
          subst this
          split
          · rename_i e
            rw [ih]; simp only [tot]
            split
            · linear_combination -e
            · ring
          · simp only [tot,ih]
            split <;> ring

theorem tot_merge (p q : Pol) (k : ℕ) : tot (merge p q) k = tot p k + tot q k := tot_mergeIn _ p q k

theorem mem_mergeIn (n : ℕ) (p q : Pol) (x : ℕ × ℤ) (h : x ∈ mergeIn n p q) :
    (∃ y ∈ p, y.1 = x.1) ∨ ∃ y ∈ q, y.1 = x.1 := by
  induction n generalizing p q with
  | zero =>
    rw [mergeIn,List.mem_append] at h
    exact h.imp (fun m => ⟨x,m,rfl⟩) fun m => ⟨x,m,rfl⟩
  | succ n ih =>
    match p,q with
    | [],q => exact .inr ⟨x,by simpa [mergeIn] using h,rfl⟩
    | (l,a)::p,[] => exact .inl ⟨x,by simpa [mergeIn] using h,rfl⟩
    | (l,a)::p,(m,b)::q =>
      rw [mergeIn] at h
      split at h
      · rcases List.mem_cons.mp h with rfl|h
        · exact .inl ⟨_,List.mem_cons_self,rfl⟩
        · rcases ih _ _ h with ⟨y,m,e⟩|r
          · exact .inl ⟨y,List.mem_cons_of_mem _ m,e⟩
          · exact .inr r
      split at h
      · rcases List.mem_cons.mp h with rfl|h
        · exact .inr ⟨_,List.mem_cons_self,rfl⟩
        · rcases ih _ _ h with r|⟨y,m,e⟩
          · exact .inl r
          · exact .inr ⟨y,List.mem_cons_of_mem _ m,e⟩
      have key : x ∈ mergeIn n p q → (∃ y ∈ (l,a)::p, y.1 = x.1) ∨ ∃ y ∈ (m,b)::q, y.1 = x.1 := fun h =>
        (ih _ _ h).imp (fun ⟨y,m,e⟩ => ⟨y,List.mem_cons_of_mem _ m,e⟩) fun ⟨y,m,e⟩ => ⟨y,List.mem_cons_of_mem _ m,e⟩
      split at h
      · exact key h
      · rcases List.mem_cons.mp h with rfl|h
        · exact .inl ⟨_,List.mem_cons_self,rfl⟩
        · exact key h

theorem mem_merge (p q : Pol) (x : ℕ × ℤ) (h : x ∈ merge p q) : (∃ y ∈ p, y.1 = x.1) ∨ ∃ y ∈ q, y.1 = x.1 :=
  mem_mergeIn _ p q x h

/-- The packed form of an exponent vector. -/
noncomputable def key (c : ℕ →₀ ℕ) : ℕ := c.sum fun v n => n * 8^v

theorem key_add (c d : ℕ →₀ ℕ) : key (c+d) = key c + key d :=
  Finsupp.sum_add_index' (by simp) (by intros; ring)
theorem key_single (v n : ℕ) : key (Finsupp.single v n) = n * 8^v := by simp [key]

theorem shift_one (v : ℕ) : 1 <<< (3*v) = 8^v := by
  rw [Nat.shiftLeft_eq,one_mul,pow_mul]; norm_num
theorem dig_eq (k v : ℕ) : dig k v = k / 8^v % 8 := by
  unfold dig; rw [Nat.shiftRight_eq_div_pow,pow_mul]; norm_num

/-- Unpacking inverts packing when every exponent is below eight. -/
theorem dig_key (c : ℕ →₀ ℕ) (h : ∀ v, c v < 8) (v : ℕ) : dig (key c) v = c v := by
  rw [dig_eq]
  have ex : ∀ n, (∀ w, n ≤ w → c w = 0) → key c = ∑ w ∈ Finset.range n, c w * 8^w := by
    intro n hn
    unfold key
    refine Finsupp.sum_of_support_subset _ ?_ _ (by simp)
    intro w hw
    rw [Finset.mem_range]
    by_contra q
    exact (Finsupp.mem_support_iff.mp hw) (hn w (by omega))
  have low : ∀ n, ∑ w ∈ Finset.range n, c w * 8^w < 8^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,pow_succ]
      have : c n * 8^n ≤ 7 * 8^n := Nat.mul_le_mul_right _ (by have := h n; omega)
      omega
  have cut : ∀ m, ∃ r, ∑ w ∈ Finset.range (v+1+m), c w * 8^w = ∑ w ∈ Finset.range v, c w * 8^w + 8^v * (c v + 8 * r) := by
    intro m
    induction m with
    | zero => exact ⟨0,by rw [add_zero,Finset.sum_range_succ]; ring⟩
    | succ m ih =>
      obtain ⟨r,e⟩ := ih
      refine ⟨r + c (v+1+m) * 8^m,?_⟩
      rw [← add_assoc,Finset.sum_range_succ,e]
      ring
  obtain ⟨n,hn⟩ : ∃ n, ∀ w, n ≤ w → c w = 0 := by
    refine ⟨c.support.sup id + 1,fun w hw => ?_⟩
    by_contra q
    have : w ≤ c.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr q)
    omega
  obtain ⟨r,e⟩ := cut n
  rw [ex (v+1+n) (fun w hw => hn w (by omega)),e,Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt (low v)]
  have := h v
  omega

variable (V : List ℕ) (cap : ℕ → ℕ)

/-- Exponent vectors within the bounds, with prescribed values at finished vertices. -/
def Live (D : List (ℕ × ℕ)) (c : ℕ →₀ ℕ) : Prop :=
  (∀ v, c v < 8) ∧ (∀ v ∈ V, c v < cap v) ∧ ∀ x ∈ D, c x.1 = x.2

structure Rep (D : List (ℕ × ℕ)) (p : Pol) (P : MvPolynomial ℕ ℤ) : Prop where
  coeff : ∀ c, Live V cap D c → P.coeff c = tot p (key c)
  keys : ∀ x ∈ p, ∃ c, Live V cap D c ∧ key c = x.1

variable {V cap}

theorem live_sub {D : List (ℕ × ℕ)} {c : ℕ →₀ ℕ} (l : Live V cap D c) {u : ℕ} (hu : ∀ x ∈ D, x.1 ≠ u) :
    Live V cap D (c - Finsupp.single u 1) := by
  refine ⟨fun v => ?_,fun v m => ?_,fun x m => ?_⟩
  · rw [Finsupp.tsub_apply]; have := l.1 v; omega
  · rw [Finsupp.tsub_apply]; have := l.2.1 v m; omega
  · rw [Finsupp.tsub_apply,Finsupp.single_apply,if_neg (hu x m).symm]; exact l.2.2 x m

theorem live_add {D : List (ℕ × ℕ)} {c : ℕ →₀ ℕ} (l : Live V cap D c) {u : ℕ} (hu : ∀ x ∈ D, x.1 ≠ u)
    (hc : cap u ≤ 8) (g : c u + 1 < cap u) : Live V cap D (c + Finsupp.single u 1) := by
  refine ⟨fun v => ?_,fun v m => ?_,fun x m => ?_⟩
  · rw [Finsupp.add_apply,Finsupp.single_apply]; have := l.1 v; split
    · subst_vars; omega
    · omega
  · rw [Finsupp.add_apply,Finsupp.single_apply]; have := l.2.1 v m; split
    · subst_vars; omega
    · omega
  · rw [Finsupp.add_apply,Finsupp.single_apply,if_neg (hu x m).symm]; exact l.2.2 x m

theorem Rep.shift {D : List (ℕ × ℕ)} {p : Pol} {P : MvPolynomial ℕ ℤ} (r : Rep V cap D p P) {u : ℕ} (s : ℤ)
    (uV : u ∈ V) (hu : ∀ x ∈ D, x.1 ≠ u) (hc : cap u ≤ 8) : Rep V cap D (shift p u (cap u) s) (C s * (X u * P)) := by
  refine ⟨fun c l => ?_,fun x m => ?_⟩
  · rw [coeff_C_mul,coeff_X_mul']
    by_cases z : c u = 0
    · rw [if_neg (by simpa using z),mul_zero,tot_shift_none]
      intro k e g
      have a := dig_key c l.1 u
      rw [← e,z,dig_eq,shift_one,Nat.add_div_right _ (by positivity)] at a
      rw [dig_eq] at g
      omega
    · have e : c - Finsupp.single u 1 + Finsupp.single u 1 = c :=
        tsub_add_cancel_of_le (by rw [Finsupp.single_le_iff]; omega)
      have ek : key c = key (c - Finsupp.single u 1) + 8^u := by
        conv_lhs => rw [← e]
        rw [key_add,key_single,one_mul]
      have l' := live_sub l hu
      rw [if_pos (by simpa using z),r.coeff _ l',tot_shift_aux]
      · rw [shift_one,ek,Nat.add_sub_cancel]
      · rw [shift_one,ek]; omega
      · rw [shift_one,ek,Nat.add_sub_cancel,dig_key _ l'.1,Finsupp.tsub_apply,Finsupp.single_eq_same]
        have := l.2.1 u uV; omega
  · obtain ⟨⟨y,b⟩,my,e⟩ := List.mem_filterMap.mp m
    obtain ⟨c,l,k⟩ := r.keys (y,b) my
    dsimp only at e k
    split at e
    · rename_i g
      rw [← k,dig_key c l.1] at g
      refine ⟨_,live_add l hu hc g,?_⟩
      rw [key_add,key_single,one_mul,k,← Option.some.inj e,shift_one]
    · exact absurd e (by simp)

theorem Rep.merge {D : List (ℕ × ℕ)} {p q : Pol} {P Q : MvPolynomial ℕ ℤ} (r : Rep V cap D p P) (s : Rep V cap D q Q) :
    Rep V cap D (merge p q) (P+Q) := by
  refine ⟨fun c l => by rw [MvPolynomial.coeff_add,r.coeff c l,s.coeff c l,tot_merge],fun x m => ?_⟩
  rcases mem_merge p q x m with ⟨y,my,e⟩|⟨y,my,e⟩
  · obtain ⟨c,l,k⟩ := r.keys y my; exact ⟨c,l,k.trans e⟩
  · obtain ⟨c,l,k⟩ := s.keys y my; exact ⟨c,l,k.trans e⟩

noncomputable def star (u : ℕ) (l : List ℕ) : MvPolynomial ℕ ℤ := (l.map fun v => X u - X v).prod

theorem Rep.edges {D : List (ℕ × ℕ)} {u : ℕ} (uV : u ∈ V) (hu : ∀ x ∈ D, x.1 ≠ u) (l : List ℕ)
    (hc : ∀ v ∈ V, cap v ≤ 8) (hl : ∀ v ∈ l, v ∈ V ∧ ∀ x ∈ D, x.1 ≠ v) {p : Pol} {P : MvPolynomial ℕ ℤ}
    (r : Rep V cap D p P) (ne : edges cap u l p ≠ []) : Rep V cap D (edges cap u l p) (star u l * P) := by
  induction l generalizing p P with
  | nil => simpa only [star,Search.edges,List.map_nil,List.prod_nil,one_mul] using r
  | cons v l ih =>
    cases p with
    | nil => simp [Search.edges] at ne
    | cons a p =>
      have h := hl v List.mem_cons_self
      have r' := (r.shift 1 uV hu (hc u uV)).merge (r.shift (-1) h.1 h.2 (hc v h.1))
      have := ih (fun w m => hl w (List.mem_cons_of_mem _ m)) r' ne
      have e : star u (v::l) * P = star u l * (C 1 * (X u * P) + C (-1) * (X v * P)) := by
        simp only [star,List.map_cons,List.prod_cons,C_neg,C_1]
        ring
      rw [e]
      exact this

noncomputable def poly (adj : ℕ → ℕ → Bool) : List ℕ → MvPolynomial ℕ ℤ
  | [] => 1
  | u::l => star u (l.filter (adj u)) * poly adj l

theorem Rep.filter {D : List (ℕ × ℕ)} {p : Pol} {P : MvPolynomial ℕ ℤ} (r : Rep V cap D p P) (u m : ℕ) :
    Rep V cap ((u,m)::D) (p.filter fun x => dig x.1 u == m) P := by
  have down : ∀ {c}, Live V cap ((u,m)::D) c → Live V cap D c := fun l =>
    ⟨l.1,l.2.1,fun x h => l.2.2 x (List.mem_cons_of_mem _ h)⟩
  refine ⟨fun c l => ?_,fun x h => ?_⟩
  · rw [r.coeff c (down l)]
    have e : dig (key c) u = m := (dig_key c l.1 u).trans (l.2.2 (u,m) List.mem_cons_self)
    clear r
    induction p with
    | nil => rfl
    | cons x p ih =>
      obtain ⟨k,a⟩ := x
      by_cases q : dig k u = m
      · rw [List.filter_cons_of_pos (by simpa using q)]; simp only [tot,ih]
      · rw [List.filter_cons_of_neg (by simpa using q)]
        have : k ≠ key c := fun f => q (f ▸ e)
        simp only [tot,ih,if_neg this,zero_add]
  · rw [List.mem_filter] at h
    obtain ⟨c,l,k⟩ := r.keys x h.1
    refine ⟨c,⟨l.1,l.2.1,?_⟩,k⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · have := h.2
      rw [beq_iff_eq,← k,dig_key c l.1] at this
      exact this
    · exact l.2.2 y hy

theorem Rep.run (adj : ℕ → ℕ → Bool) (hc : ∀ v ∈ V, cap v ≤ 8) (l : List ℕ) (nd : l.Nodup) (hl : ∀ v ∈ l, v ∈ V)
    {D : List (ℕ × ℕ)} (hD : ∀ x ∈ D, x.1 ∉ l) {p : Pol} {P : MvPolynomial ℕ ℤ}
    (r : Rep V cap D p P) (ne : run adj cap l p ≠ []) : ∃ D', Rep V cap D' (run adj cap l p) (poly adj l * P) := by
  induction l generalizing p P D with
  | nil => exact ⟨D,by simpa [poly,Search.run] using r⟩
  | cons u l ih =>
    rw [List.nodup_cons] at nd
    unfold Search.run at ne ⊢
    have ne' : Search.edges cap u (l.filter (adj u)) p ≠ [] := by
      intro e; rw [e] at ne; exact ne rfl
    have q := r.edges (hl u List.mem_cons_self) (fun x m e => hD x m (e ▸ List.mem_cons_self)) (l.filter (adj u)) hc
      (fun v m => ⟨hl v (List.mem_cons_of_mem _ (List.mem_of_mem_filter m)),
        fun x h e => hD x h (e ▸ List.mem_cons_of_mem _ (List.mem_of_mem_filter m))⟩) ne'
    revert ne q
    generalize Search.edges cap u (l.filter (adj u)) p = w at ne'
    cases w with
    | nil => exact absurd rfl ne'
    | cons a w =>
      intro ne q
      have := ih nd.2 (fun v m => hl v (List.mem_cons_of_mem _ m)) (D := (u,top (a::w) u)::D)
        (fun x h => by
          rcases List.mem_cons.mp h with rfl|h
          · exact nd.1
          · exact fun m => hD x h (List.mem_cons_of_mem _ m)) (q.filter u (top (a::w) u)) ne
      simpa only [poly,mul_assoc,mul_comm,mul_left_comm] using this

theorem poly_hom (adj : ℕ → ℕ → Bool) (l : List ℕ) : ∃ d, (poly adj l).IsHomogeneous d := by
  have st : ∀ u l, ∃ d, (star u l).IsHomogeneous d := by
    intro u l
    induction l with
    | nil => exact ⟨0,isHomogeneous_one _ _⟩
    | cons v l ih =>
      obtain ⟨d,h⟩ := ih
      exact ⟨1+d,((isHomogeneous_X _ _).sub (isHomogeneous_X _ _)).mul h⟩
  induction l with
  | nil => exact ⟨0,isHomogeneous_one _ _⟩
  | cons u l ih =>
    obtain ⟨d,h⟩ := ih
    obtain ⟨e,h'⟩ := st u (l.filter (adj u))
    exact ⟨e+d,h'.mul h⟩

theorem poly_ne (adj : ℕ → ℕ → Bool) (s : ℕ → ℤ) (l : List ℕ) (h : eval s (poly adj l) ≠ 0) :
    l.Pairwise fun u v => adj u v = true → s u ≠ s v := by
  induction l with
  | nil => exact .nil
  | cons u l ih =>
    simp only [poly,map_mul] at h
    refine List.pairwise_cons.mpr ⟨fun v m a e => ?_,ih (right_ne_zero_of_mul h)⟩
    apply left_ne_zero_of_mul h
    unfold star
    rw [map_list_prod]
    apply List.prod_eq_zero
    rw [List.mem_map]
    exact ⟨X u - X v,List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨m,a⟩,rfl⟩,by simp [e]⟩

theorem nodupB_iff (l : List ℕ) (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    simp only [nodupB,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem] at h
    exact List.nodup_cons.mpr ⟨h.1,ih h.2⟩

theorem nonvanishing (f : MvPolynomial ℕ ℤ) {d : ℕ} (hd : f.IsHomogeneous d) (t : ℕ →₀ ℕ) (ht : f.coeff t ≠ 0)
    (S : ℕ → Finset ℤ) (htS : ∀ i, t i < (S i).card) : ∃ s : ℕ → ℤ, (∀ i, s i ∈ S i) ∧ eval s f ≠ 0 := by
  obtain ⟨n,g,hg,q,rfl⟩ := exists_fin_rename f
  obtain ⟨u,rfl,hu⟩ := coeff_rename_ne_zero g q t ht
  have hq := (IsHomogeneous.rename_isHomogeneous_iff hg).mp hd
  have deg : q.totalDegree = u.degree := by
    rw [hq.totalDegree (fun e => hu (by rw [e]; rfl))]
    by_contra w
    exact hu (hq.coeff_eq_zero (fun e => w e.symm))
  obtain ⟨s,hs,ev⟩ := combinatorial_nullstellensatz_exists_eval_nonzero q u hu deg (fun i => S (g i)) (fun i => by
    have := htS (g i)
    rwa [Finsupp.mapDomain_apply_of_injective hg] at this)
  have ne : ∀ i, ∃ x, x ∈ S i := fun i => Finset.card_pos.mp ((Nat.zero_le _).trans_lt (htS i))
  choose o ho using ne
  refine ⟨Function.extend g s o,fun i => ?_,?_⟩
  · by_cases h : ∃ a, g a = i
    · obtain ⟨a,rfl⟩ := h; rw [hg.extend_apply]; exact hs a
    · rw [Function.extend_apply' _ _ _ h]; exact ho i
  · rw [eval_rename]
    have : Function.extend g s o ∘ g = s := funext fun a => hg.extend_apply _ _ a
    rwa [this]

/-- When the test succeeds, any lists of the stated sizes have a proper choice. -/
theorem alonTarsi_sound {adj : ℕ → ℕ → Bool} {l : List ℕ} (h : alonTarsi adj cap l = true)
    (L : ℕ → Finset (Fin 5)) (hL : ∀ v ∈ l, cap v ≤ (L v).card) :
    ∃ f : ℕ → Fin 5, (∀ v ∈ l, f v ∈ L v) ∧ l.Pairwise fun u v => adj u v = true → f u ≠ f v := by
  unfold alonTarsi at h
  rw [Bool.and_eq_true,Bool.and_eq_true] at h
  obtain ⟨⟨nd,caps⟩,h⟩ := h
  have nd := nodupB_iff l nd
  have caps' : ∀ v ∈ l, 0 < cap v ∧ cap v < 8 := by
    intro v m
    have := List.all_eq_true.mp caps v m
    simpa [Nat.blt_eq] using this
  have start : Rep l cap [] [(0,1)] (1 : MvPolynomial ℕ ℤ) := by
    refine ⟨fun c lv => ?_,fun x m => ⟨0,⟨by simp,fun v m => by simpa using (caps' v m).1,by simp⟩,?_⟩⟩
    · rw [coeff_one]
      by_cases z : (0 : ℕ →₀ ℕ) = c
      · subst z; simp [tot,key]
      · have : ¬ (0 = key c) := by
          intro e
          apply z
          ext v
          have := dig_key c lv.1 v
          rw [← e] at this
          simpa [dig] using this
        simp [tot,z,this]
    · rw [List.mem_singleton] at m; subst m; simp [key]
  revert h
  have run' := start.run adj (fun v m => (caps' v m).2.le) l nd (fun _ m => m) (by simp)
  revert run'
  generalize run adj cap l [(0,1)] = r
  intro run' h
  cases r with
  | nil => exact absurd h (by simp)
  | cons x r =>
    obtain ⟨k,a⟩ := x
    obtain ⟨D,R⟩ := run' (by simp)
    rw [mul_one] at R
    obtain ⟨c,lv,ek⟩ := R.keys (k,a) List.mem_cons_self
    have nz : (poly adj l).coeff c ≠ 0 := by
      rw [R.coeff c lv,ek]
      simpa using h
    obtain ⟨d,hd⟩ := poly_hom adj l
    let S : ℕ → Finset ℤ := fun v => if v ∈ l then (L v).image (fun x : Fin 5 => (x.val : ℤ)) else (Finset.range 8).image (fun x : ℕ => (x : ℤ))
    have inj : Function.Injective fun x : Fin 5 => (x.val : ℤ) := fun x y e => Fin.ext (Int.ofNat.inj e)
    obtain ⟨s,hs,ev⟩ := nonvanishing (poly adj l) hd c nz S (by
      intro v
      by_cases m : v ∈ l
      · simp only [S,if_pos m,Finset.card_image_of_injective _ inj]
        exact (lv.2.1 v m).trans_le (hL v m)
      · simp only [S,if_neg m,Finset.card_image_of_injective _ Nat.cast_injective,Finset.card_range]
        exact lv.1 v)
    have pick : ∀ v, ∃ x : Fin 5, v ∈ l → x ∈ L v ∧ (x.val : ℤ) = s v := by
      intro v
      by_cases m : v ∈ l
      · have := hs v
        simp only [S,if_pos m,Finset.mem_image] at this
        obtain ⟨x,hx,e⟩ := this
        exact ⟨x,fun _ => ⟨hx,e⟩⟩
      · exact ⟨0,fun q => absurd q m⟩
    choose f hf using pick
    refine ⟨f,fun v m => (hf v m).1,?_⟩
    refine (poly_ne adj s l ev).imp_of_mem fun {u v} mu mv g a e => g a ?_
    rw [← (hf u mu).2,← (hf v mv).2,e]

end SubcubicPacking.Search
