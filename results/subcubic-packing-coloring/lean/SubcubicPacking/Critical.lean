-- Critical graphs as lists of vertices: size, deficit and Ore graphs.
import Std

/- Finite simple graphs are specified by a duplicate-free vertex list and a
   total adjacency test. Only the restriction to the list is relevant.
   All graphs in a composition may reuse the ambient labels. -/
namespace Critical
variable {α : Type}

structure Graph (α : Type) where
  adj : α → α → Bool
  sym : ∀ x y, adj x y = adj y x
  irr : ∀ x, adj x x = false

variable {G H : Graph α} {V W : List α} {x y : α}

def Sub (V : List α) (G H : Graph α) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, G.adj x y → H.adj x y

def Color (G : Graph α) (V : List α) (k : Nat) : Prop :=
  ∃ f : α → Nat, (∀ x ∈ V, f x < k) ∧
    ∀ x ∈ V, ∀ y ∈ V, G.adj x y → f x ≠ f y

def Clique (G : Graph α) (V : List α) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, x ≠ y → G.adj x y

def NoK6 (G : Graph α) (V : List α) : Prop :=
  ∀ W ⊆ V, W.Nodup → 6 ≤ W.length → ¬ Clique G W

def deg (G : Graph α) (V : List α) (x : α) :=
  (V.filter (G.adj x)).length

def vol (G : Graph α) (V : List α) := (V.map (deg G V)).sum
def edges (G : Graph α) (V : List α) := vol G V / 2
def deficit (G : Graph α) (V : List α) := (V.map fun x => 6 - deg G V x).sum

def SixCritical (G : Graph α) (V : List α) : Prop :=
  ¬ Color G V 5 ∧ Color G V 6 ∧
  ∀ W ⊆ V, ∀ F, Sub W F G →
    ((∃ x ∈ V, x ∉ W) ∨ ¬Sub W G F) → Color F W 5

/-- The right graph's split vertex is labelled x before the split.
    The left edge xy is deleted. There are no A-to-B edges. -/
structure Join (L R G : Graph α) (x y : α) (A B : List α) : Prop where
  oldEdge : L.adj x y
  deleted : G.adj x y = false
  left : ∀ v ∈ A, ∀ w ∈ x :: y :: A, G.adj v w = L.adj v w
  right : ∀ v ∈ B, ∀ w ∈ B, G.adj v w = R.adj v w
  cross : ∀ v ∈ A, ∀ w ∈ B, G.adj v w = false
  split : ∀ w ∈ B, (G.adj x w || G.adj y w) = R.adj x w
  disj : ∀ w ∈ B, ¬ (G.adj x w ∧ G.adj y w)
  posX : ∃ w ∈ B, G.adj x w
  posY : ∃ w ∈ B, G.adj y w

/-- DHGO-composition, with arbitrary order of the output vertex list. -/
inductive Ore : Graph α → List α → Prop
  | base {V : List α} {G : Graph α} : V.length = 6 → Clique G V → Ore G V
  | join {V A B : List α} {G L R : Graph α} {x y : α} :
      V.Perm (x :: y :: (A ++ B)) →
      Ore L (x :: y :: A) → Ore R (x :: B) → Join L R G x y A B → Ore G V

/-- Kostochka & Yancey, A Brooks-type result for sparse critical graphs,
    Theorem 6, second assertion at k=6 (pp. 2–4).
    https://kostochk.web.illinois.edu/docs/submit/cca18y.pdf
    y₆ = max(2·6−6, 6²−5·6+2) = 8. The only external theorem input. -/
def KostochkaYanceyThm6 (α : Type) : Prop :=
  ∀ (G : Graph α) (V : List α), V.Nodup → SixCritical G V → ¬ Ore G V →
    28 * V.length ≤ 10 * edges G V + 8

def Claim (G : Graph α) (V : List α) : Prop :=
  ∃ K ⊆ V, K.Nodup ∧ ¬ Color G K 5 ∧
    (∀ W ⊆ K, (∃ x ∈ K, x ∉ W) → Color G W 5) ∧
    (∀ x ∈ K, 5 ≤ deg G K x ∧ deg G K x ≤ 6) ∧
    9 ≤ K.length ∧ 5 * deficit G K ≤ 2 * K.length + 8 ∧ deficit G K % 2 = 0

structure Inputs (H : Graph α) (V : List α) : Prop where
  ky : KostochkaYanceyThm6 α
  simple : V.Nodup
  noClique : NoK6 H V
  maxDeg : ∀ x ∈ V, deg H V x ≤ 6
  bad : ¬ Color H V 5

def Minimal (H : Graph α) (K : List α) : Prop :=
  ¬ Color H K 5 ∧ ∀ W ⊆ K, (∃ x ∈ K, x ∉ W) → Color H W 5

theorem reduce
    (pick : ∀ (H : Graph α) V, V.Nodup → ¬ Color H V 5 →
      ∃ K ⊆ V, K.Nodup ∧ Minimal H K ∧ ∃ G, Sub K G H ∧ SixCritical G K)
    (bounds : ∀ (H G : Graph α) K, K.Nodup → Sub K G H → SixCritical G K →
      NoK6 H K → (∀ x ∈ K, deg H K x ≤ 6) →
      (∀ x ∈ K, 5 ≤ deg H K x ∧ deg H K x ≤ 6) ∧ 9 ≤ K.length ∧ ¬Ore G K)
    (transfer : ∀ (H G : Graph α) K, Sub K G H → (∀ x ∈ K, deg H K x ≤ 6) →
      28 * K.length ≤ 10 * edges G K + 8 →
      5 * deficit H K ≤ 2 * K.length + 8 ∧ deficit H K % 2 = 0) :
    Inputs H V → Claim H V := by
  intro i
  obtain ⟨K,s,d,m,G,g,c⟩ := pick H V i.simple i.bad
  have upper : ∀ x ∈ K, deg H K x ≤ 6 := fun x h =>
    Nat.le_trans ((d.sublist List.filter_sublist).length_le_of_subset
      (List.filter_subset (H.adj x) s)) (i.maxDeg x (s h))
  obtain ⟨b,n,o⟩ := bounds H G K d g c
    (fun W u => i.noClique W (u.trans s)) upper
  exact ⟨K,s,d,m.1,m.2,b,n,transfer H G K g upper (i.ky G K d c o)⟩

theorem nbr_sub (s : Sub V G H) (hx : x ∈ V) : (V.filter (G.adj x)).Sublist (V.filter (H.adj x)) := by
    rw [← show (V.filter (G.adj x)).filter (H.adj x) = V.filter (G.adj x) from
      List.filter_eq_self.mpr fun y hy => by
        obtain ⟨m,a⟩ := List.mem_filter.mp hy
        exact s x hx y m a]
    exact List.filter_sublist.filter _

theorem deg_le (s : Sub V G H) (hx : x ∈ V) : deg G V x ≤ deg H V x :=
  (nbr_sub s hx).length_le

theorem deg_eq_of_le (s : Sub V G H) (hx : x ∈ V) (e : deg H V x ≤ deg G V x)
    (hy : y ∈ V) (a : H.adj x y) : G.adj x y := by
  have t := nbr_sub s hx
  have m : y ∈ V.filter (H.adj x) := List.mem_filter.mpr ⟨hy,a⟩
  rw [← t.eq_of_length_le e] at m
  exact (List.mem_filter.mp m).2

theorem sum_mono {f g : α → Nat} (h : ∀ x ∈ V, f x ≤ g x) :
    (V.map f).sum ≤ (V.map g).sum ∧
    ((V.map g).sum ≤ (V.map f).sum → ∀ x ∈ V, g x ≤ f x) := by
  induction V with
  | nil => simp
  | cons a l ih =>
    obtain ⟨le,eq⟩ := ih fun x m => h x (by simp [m])
    have al := h a (by simp)
    simp only [List.map_cons, List.sum_cons, List.mem_cons]
    refine ⟨by omega, fun e x m => ?_⟩
    rcases m with rfl | m
    · omega
    · exact eq (by omega) x m

theorem vol_mono (s : Sub V G H) :
    vol G V ≤ vol H V ∧ (vol H V ≤ vol G V → Sub V H G) := by
  obtain ⟨le,eq⟩ := sum_mono (f := deg G V) (g := deg H V) (V := V)
    (fun _ hx => deg_le s hx)
  exact ⟨le, fun e x hx _ hy a => deg_eq_of_le s hx (eq e x hx) hy a⟩

theorem deg_cons (G : Graph α) (V : List α) (x y : α) :
    deg G (y :: V) x = (if G.adj x y then 1 else 0) + deg G V x := by
  simp only [deg, List.filter_cons]
  split <;> simp [Nat.add_comm]

theorem insert_vol (G : Graph α) (V : List α) (x : α) :
    vol G (x :: V) = 2 * deg G V x + vol G V := by
  have h (W : List α) : (W.map (deg G (x :: V))).sum =
      deg G W x + (W.map (deg G V)).sum := by
    induction W with
    | nil => simp [deg]
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, ih, deg_cons, G.sym a x]
      omega
  simp only [vol, List.map_cons, List.sum_cons, h, deg_cons, G.irr, Bool.false_eq_true,
    ↓reduceIte]
  omega

theorem handshake (G : Graph α) (V : List α) : vol G V = 2 * edges G V := by
  unfold edges
  induction V with
  | nil => simp [vol]
  | cons x l ih => rw [insert_vol]; omega

theorem transfer (H G : Graph α) (K : List α) (s : Sub K G H)
    (u : ∀ x ∈ K, deg H K x ≤ 6) (ky : 28 * K.length ≤ 10 * edges G K + 8) :
    5 * deficit H K ≤ 2 * K.length + 8 ∧ deficit H K % 2 = 0 := by
  have h (W : List α) (t : W ⊆ K) :
      (W.map fun x => 6 - deg H K x).sum + (W.map (deg H K)).sum = 6 * W.length := by
    induction W with
    | nil => simp
    | cons x W ih =>
      obtain ⟨m,r⟩ := List.cons_subset.mp t
      specialize ih r
      have := u x m
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have e : deficit H K + vol H K = 6 * K.length := h K (List.Subset.refl _)
  have a := (vol_mono s).1
  have b := handshake H K
  have c := handshake G K
  omega

theorem minimize {β : Type} (P : β → Prop) (cost : β → Nat) (b : β) (hb : P b) :
    ∃ a, P a ∧ ∀ c, P c → cost a ≤ cost c := by
  suffices h : ∀ n : Nat, ∀ x, P x → cost x = n → ∃ a, P a ∧ ∀ c, P c → cost a ≤ cost c from
    h (cost b) b hb rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x hx e
    by_cases h : ∃ c, P c ∧ cost c < n
    · obtain ⟨c,hc,l⟩ := h
      exact ih _ l c hc rfl
    · exact ⟨x,hx, fun c hc => Nat.le_of_not_gt fun l => h ⟨c,hc,e ▸ l⟩⟩

theorem Color.sub {k : Nat} (c : Color H V k) (t : W ⊆ V) (s : Sub W G H) :
    Color G W k := by
  obtain ⟨f,h,a⟩ := c
  exact ⟨f,fun x m => h x (t m),fun x m y n e => a x (t m) y (t n) (s x m y n e)⟩

theorem Sub.refl (G : Graph α) (V : List α) : Sub V G G := fun _ _ _ _ e => e

theorem Graph.flip (e : G.adj x y) : G.adj y x := (G.sym y x).trans e

theorem Graph.ne (e : G.adj x y) : x ≠ y := by
  rintro rfl
  simp [G.irr] at e

theorem small {k : Nat} (G : Graph α) (V : List α) [DecidableEq α] (h : V.length ≤ k) :
    Color G V k := by
  refine ⟨fun x => V.idxOf x, fun _ m => Nat.lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr m) h,
    fun x hx y hy e eq => Graph.ne e ?_⟩
  change V.idxOf x = V.idxOf y at eq
  have ix := List.idxOf_lt_length_iff.mpr hx
  have iy := List.idxOf_lt_length_iff.mpr hy
  calc
    x = V[V.idxOf x] := (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hx)).symm
    _ = V[V.idxOf y] := by simp only [eq]
    _ = y := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hy)

variable [DecidableEq α]

theorem extend {k : Nat} {f : α → Nat} {i : Nat} (hi : i < k)
    (h : ∀ y ∈ V.erase x, f y < k)
    (p : ∀ a ∈ V.erase x, ∀ b ∈ V.erase x, G.adj a b → f a ≠ f b)
    (fresh : ∀ y ∈ V, G.adj x y → i ≠ f y) : Color G V k := by
  have mem : ∀ y ∈ V, y ≠ x → y ∈ V.erase x :=
    fun _ m e => (List.mem_erase_of_ne e).mpr m
  refine ⟨fun y => if y = x then i else f y, ?_, ?_⟩
  · intro y m
    change (if y = x then i else f y) < k
    split
    · exact hi
    · exact h y (mem y m ‹_›)
  · intro a ha b hb ab
    by_cases ea : a = x
    · subst a
      simpa [(Graph.ne ab).symm] using fresh b hb ab
    by_cases eb : b = x
    · subst b
      simpa [ea] using (fresh a ha (Graph.flip ab)).symm
    simpa [ea,eb] using p a (mem a ha ea) b (mem b hb eb) ab

theorem mindeg (d : V.Nodup) (m : Minimal H V) (hx : x ∈ V) : 5 ≤ deg H V x := by
  obtain ⟨f,h,p⟩ := m.2 _ List.erase_subset ⟨x,hx,d.not_mem_erase⟩
  have cover : List.range 5 ⊆ (V.filter (H.adj x)).map f := by
    intro i hi
    apply Classical.byContradiction
    intro no
    apply m.1
    apply extend (List.mem_range.mp hi) h p
    exact fun y hy a e => no (List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨hy,a⟩,e.symm⟩)
  simpa [deg] using List.nodup_range.length_le_of_subset cover

theorem pick (H : Graph α) (V : List α) (d : V.Nodup) (bad : ¬ Color H V 5) :
    ∃ K ⊆ V, K.Nodup ∧ Minimal H K ∧ ∃ G, Sub K G H ∧ SixCritical G K := by
  obtain ⟨K,⟨s,u,b⟩,minK⟩ := minimize
    (fun W => W ⊆ V ∧ W.Nodup ∧ ¬ Color H W 5) List.length V ⟨List.Subset.refl _,d,bad⟩
  have prop : ∀ W ⊆ K, (∃ x ∈ K, x ∉ W) → Color H W 5 := by
    rintro W t ⟨x,hx,n⟩
    have c : Color H (K.erase x) 5 := by
      apply Classical.byContradiction
      intro f
      have l := minK _ ⟨List.erase_subset.trans s, u.erase x,f⟩
      have pos := List.length_pos_of_mem hx
      rw [List.length_erase_of_mem hx] at l
      omega
    exact c.sub (fun {y} hy => (List.mem_erase_of_ne
      (show y ≠ x from fun e => n (e ▸ hy))).mpr (t hy)) (Sub.refl _ _)
  obtain ⟨G,⟨g,q⟩,minG⟩ := minimize (fun F => Sub K F H ∧ ¬ Color F K 5)
    (fun F => vol F K) H ⟨Sub.refl _ _,b⟩
  refine ⟨K,s,u,⟨b,prop⟩,G,g,q,?_,?_⟩
  · have pos : 5 < K.length := Nat.lt_of_not_ge fun l => b (small H K l)
    obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (by omega : 0 < K.length)
    obtain ⟨f,h,p⟩ := (prop _ List.erase_subset ⟨x,hx,u.not_mem_erase⟩).sub
      (List.Subset.refl _) (G := G) (fun a ha z hz =>
        g a (List.mem_of_mem_erase ha) z (List.mem_of_mem_erase hz))
    apply extend (i := 5) (f := f) (x := x) (by decide)
      (fun a ha => Nat.lt_succ_of_lt (h a ha)) p
    intro y hy e
    have := h y ((List.mem_erase_of_ne (Graph.ne e).symm).mpr hy)
    omega
  · intro W t F r strict
    by_cases missing : ∃ x ∈ K, x ∉ W
    · exact (prop W t missing).sub (List.Subset.refl _)
        (fun a ha z hz e => g a (t ha) z (t hz) (r a ha z hz e))
    have back : K ⊆ W := fun {x} hx => Classical.byContradiction fun n => missing ⟨x,hx,n⟩
    have fg : Sub K F G := fun a ha z hz => r a (back ha) z (back hz)
    apply Classical.byContradiction
    intro no
    have l := minG F ⟨fun a ha z hz e => g a ha z hz (fg a ha z hz e),
      fun c => no (c.sub t (Sub.refl _ _))⟩
    have gf := (vol_mono fg).2 l
    exact (strict.resolve_left missing) fun a ha z hz => gf a (t ha) z (t hz)

section OreProof
omit [DecidableEq α]

theorem perm_deg (p : V.Perm W) : deg G V x = deg G W x :=
  (p.filter _).length_eq

theorem deg_append (G : Graph α) (V W : List α) (x : α) :
    deg G (V ++ W) x = deg G V x + deg G W x := by simp [deg]

theorem deg_pos (e : ∃ w ∈ V, G.adj x w) : 0 < deg G V x := by
  obtain ⟨w,m,a⟩ := e
  exact List.length_pos_of_mem (List.mem_filter.mpr ⟨m,a⟩ : w ∈ V.filter (G.adj x))

variable {A B : List α} {L R : Graph α}

theorem Join.parts (j : Join L R G x y A B) :
    deg G B x + deg G B y = deg R B x := by
  suffices h : ∀ W ⊆ B, deg G W x + deg G W y = deg R W x from h B (List.Subset.refl _)
  intro W
  induction W with
  | nil => simp [deg]
  | cons w T ih =>
    intro t
    obtain ⟨m,s⟩ := List.cons_subset.mp t
    have z := j.disj w m
    specialize ih s
    simp only [deg_cons, ← j.split w m]
    cases ha : G.adj x w <;> cases hb : G.adj y w <;> simp [ha,hb] at z ⊢ <;> omega

theorem Join.ends (j : Join L R G x y A B) (p : V.Perm (x :: y :: (A ++ B)))
    (l : ∀ v ∈ x :: y :: A, 5 ≤ deg L (x :: y :: A) v)
    (r : ∀ v ∈ x :: B, 5 ≤ deg R (x :: B) v) :
    5 ≤ deg G V x ∧ 5 ≤ deg G V y ∧ 13 ≤ deg G V x + deg G V y := by
  have lx := l x (by simp)
  have ly := l y (by simp)
  have rx := r x (by simp)
  have dx : deg G A x = deg L A x := congrArg List.length (List.filter_congr
    fun w m => by rw [G.sym, j.left w m x (by simp), L.sym w x])
  have dy : deg G A y = deg L A y := congrArg List.length (List.filter_congr
    fun w m => by rw [G.sym, j.left w m y (by simp), L.sym w y])
  rw [perm_deg (G := G) (x := x) p, perm_deg (G := G) (x := y) p]
  simp only [deg_cons, deg_append, L.irr, G.irr, R.irr, L.sym y x, G.sym y x,
    j.oldEdge, j.deleted, Bool.false_eq_true, ↓reduceIte] at lx ly rx ⊢
  have a := deg_pos j.posX
  have b := deg_pos j.posY
  have c := j.parts
  omega

theorem Join.lower (j : Join L R G x y A B) (p : V.Perm (x :: y :: (A ++ B)))
    (l : ∀ v ∈ x :: y :: A, 5 ≤ deg L (x :: y :: A) v)
    (r : ∀ v ∈ x :: B, 5 ≤ deg R (x :: B) v) :
    ∀ v ∈ V, 5 ≤ deg G V v := by
  intro v m
  have h := p.mem_iff.mp m
  simp only [List.mem_cons,List.mem_append] at h
  rcases h with rfl | rfl | ha | hb
  · exact (j.ends p l r).1
  · exact (j.ends p l r).2.1
  · have t : deg G (x :: y :: A) v = deg L (x :: y :: A) v :=
      congrArg List.length (List.filter_congr (j.left v ha))
    have a := l v (by simp [ha])
    rw [perm_deg p]
    change 5 ≤ deg G ((x :: y :: A) ++ B) v
    rw [deg_append,t]
    omega
  · have t : deg G B v = deg R B v :=
      congrArg List.length (List.filter_congr (j.right v hb))
    have b := r v (by simp [hb])
    rw [perm_deg p]
    simp only [deg_cons, deg_append, t, R.sym v x, ← j.split v hb,
      G.sym v x, G.sym v y] at b ⊢
    cases ha : G.adj x v <;> cases hc : G.adj y v <;> simp [ha,hc] at b ⊢ <;> omega

end OreProof

theorem Ore.lower (o : Ore G V) (d : V.Nodup) :
    ∀ v ∈ V, 5 ≤ deg G V v := by
  induction o with
  | @base V G n c =>
    intro v m
    have s : V.erase v ⊆ V.filter (G.adj v) := by
      intro w h
      have hw := List.mem_of_mem_erase h
      exact List.mem_filter.mpr ⟨hw,c v m w hw (by
        rintro rfl
        exact d.not_mem_erase h)⟩
    have l := (d.erase v).length_le_of_subset s
    rw [List.length_erase_of_mem m,n] at l
    exact l
  | @join V A B G L R x y p _ _ j ihl ihr =>
    have dn := p.nodup_iff.mp d
    apply j.lower p
    · apply ihl
      change ((x :: y :: A) ++ B).Nodup at dn
      exact (List.nodup_append.mp dn).1
    · apply ihr
      simp only [List.nodup_cons, List.mem_cons,List.mem_append,List.nodup_append] at dn ⊢
      grind

theorem notOre (d : V.Nodup) (u : ∀ v ∈ V, deg G V v ≤ 6)
    (nc : NoK6 G V) : ¬Ore G V := by
  intro o
  cases o with
  | base n c => exact nc V (List.Subset.refl _) d (by omega) c
  | @join _ A B _ L R x y p ol orr j =>
    have dn := p.nodup_iff.mp d
    have dl : (x :: y :: A).Nodup := (List.nodup_append.mp
      (show ((x :: y :: A) ++ B).Nodup from dn)).1
    have dr : (x :: B).Nodup := by
      simp only [List.nodup_cons, List.mem_cons,List.mem_append,List.nodup_append] at dn ⊢
      grind
    have h := (j.ends p (ol.lower dl) (orr.lower dr)).2.2
    have a := u x (p.mem_iff.mpr (by simp))
    have b := u y (p.mem_iff.mpr (by simp))
    omega

/- The matching argument for small orders. A missing pair uses one
   extra color. All degrees and all colorings refer to the same graph. -/

theorem usePair {k : Nat} (a : ¬G.adj x y) (c : Color G W k)
    (s : V ⊆ x :: y :: W) : Color G V (k+1) := by
  obtain ⟨f,h,p⟩ := c
  let M := fun z => z = x ∨ z = y
  have mem (z) (hz : z ∈ V) (n : ¬ M z) : z ∈ W := by
    have := s hz
    simp only [List.mem_cons] at this
    unfold M at n
    exact this.elim (fun e => False.elim (n (.inl e)))
      (fun t => t.resolve_left fun e => n (.inr e))
  have ind (u v) (e : G.adj u v) (mu : M u) (mv : M v) : False := by
    rcases mu with rfl | rfl <;> rcases mv with rfl | rfl
    · exact Graph.ne e rfl
    · exact a e
    · exact a (Graph.flip e)
    · exact Graph.ne e rfl
  classical
  refine ⟨fun z => if M z then k else f z, ?_, ?_⟩
  · intro z hz
    change (if M z then k else f z) < k+1
    split
    · omega
    · exact Nat.lt_succ_of_lt (h z (mem z hz ‹_›))
  · intro u hu v hv e
    change (if M u then k else f u) ≠ (if M v then k else f v)
    split <;> split
    · exact False.elim (ind u v e ‹_› ‹_›)
    · exact (Nat.ne_of_lt (h v (mem v hv ‹_›))).symm
    · exact Nat.ne_of_lt (h u (mem u hu ‹_›))
    · exact p u (mem u hu ‹_›) v (mem v hv ‹_›) e

theorem extractPair (hx : x ∈ V) (hy : y ∈ V) (ne : x ≠ y) :
    ∃ S, V.Perm (x :: y :: S) := by
  have m := (List.mem_erase_of_ne ne.symm).mpr hy
  exact ⟨_,(List.perm_cons_erase hx).trans ((List.perm_cons_erase m).cons x)⟩

theorem split_bad {k : Nat} (b : ¬ Color G V (k+1)) (n : ¬Clique G V) :
    ∃ x y S, V.Perm (x :: y :: S) ∧ ¬G.adj x y ∧ ¬ Color G S k := by
  have h : ∃ x ∈ V, ∃ y ∈ V, x ≠ y ∧ ¬G.adj x y := by
    apply Classical.byContradiction
    intro t
    exact n fun x hx y hy ne => Classical.byContradiction
      fun e => t ⟨x,hx,y,hy,ne,e⟩
  obtain ⟨x,hx,y,hy,ne,a⟩ := h
  obtain ⟨S,p⟩ := extractPair hx hy ne
  exact ⟨x,y,S,p,a,fun c => b (usePair a c p.subset)⟩

theorem forced_clique {k : Nat} (b : ¬ Color G V (k+1)) (l : V.length ≤ k+2) :
    Clique G V := by
  apply Classical.byContradiction
  intro n
  obtain ⟨x,y,S,p,_,e⟩ := split_bad b n
  have := p.length_eq
  simp only [List.length_cons] at this
  exact e (small _ _ (by omega))

variable {a b c d s t : α} {S : List α}

omit [DecidableEq α] in
theorem excluded (u : V.Nodup) (w : W.Nodup) (sub : W ⊆ V)
    (m : ∀ y ∈ W, ¬G.adj x y) : W.length + deg G V x ≤ V.length := by
  have q : (W ++ V.filter (G.adj x)).Nodup := by
    refine List.nodup_append.mpr ⟨w,u.sublist List.filter_sublist,?_⟩
    rintro a ha b hb rfl
    exact m a ha (List.mem_filter.mp hb).2
  have r : W ++ V.filter (G.adj x) ⊆ V := by
    intro a ha
    exact (List.mem_append.mp ha).elim (fun h => sub h)
      (fun h => (List.mem_filter.mp h).1)
  simpa only [List.length_append,deg] using q.length_le_of_subset r

omit [DecidableEq α] in
theorem missLimit (u : V.Nodup) (l : V.length ≤ 8) (minD : ∀ x ∈ V, 5 ≤ deg G V x)
    (ha : a ∈ V) (hb : b ∈ V) (hs : s ∈ V) (ht : t ∈ V)
    (n : [a,b,s,t].Nodup) (ab : ¬G.adj a b) (as' : ¬G.adj a s) (at' : ¬G.adj a t) :
    False := by
  have e := excluded (G := G) (x := a) u n (by simp [List.cons_subset,ha,hb,hs,ht])
    (by simp [G.irr,ab,as',at'])
  simp only [List.length_cons, List.length_nil] at e
  have := minD a ha
  omega

omit [DecidableEq α] in
theorem seven (u : V.Nodup) (l : V.length = 7) (minD : ∀ x ∈ V, 5 ≤ deg G V x)
    (nc : NoK6 G V) (p : V.Perm (a :: b :: S)) (ab : ¬ G.adj a b)
    (cl : Clique G S) : False := by
  have dn := p.nodup_iff.mp u
  simp only [List.nodup_cons,List.mem_cons,not_or] at dn
  have ha : a ∈ V := p.mem_iff.mpr (by simp)
  have hb : b ∈ V := p.mem_iff.mpr (by simp)
  have sub : a :: S ⊆ V := List.cons_subset.mpr
    ⟨ha, fun {_} m => p.mem_iff.mpr (by simp [m])⟩
  have all (s : α) (hs : s ∈ S) : G.adj a s := by
    apply Classical.byContradiction
    intro miss
    have nv : [a,b,s].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, List.nodup_nil]
      grind
    have ms := sub (List.mem_cons_of_mem a hs)
    have e := excluded (G := G) (x := a) u nv (by simp [List.cons_subset,ha,hb,ms])
      (by simp [G.irr,ab,miss])
    simp only [List.length_cons,List.length_nil] at e
    have := minD a ha
    omega
  have n := p.length_eq
  simp only [List.length_cons] at n
  apply nc _ sub (List.nodup_cons.mpr ⟨dn.1.2,dn.2.2⟩) (by simp; omega)
  intro x hx y hy ne
  rcases List.mem_cons.mp hx with rfl | m <;> rcases List.mem_cons.mp hy with rfl | k
  · exact False.elim (ne rfl)
  · exact all y k
  · exact Graph.flip (all x m)
  · exact cl x m y k ne

/-- If the two missing edges to unmatched vertices use different
    endpoints, replace one matched pair by two. -/
theorem augment (l : S.length = 4) (bad : ¬Color G (a :: b :: S) 4)
    (hs : s ∈ S) (ht : t ∈ S) (ne : s ≠ t) (as' : ¬G.adj a s) (bt : ¬G.adj b t) :
    False := by
  obtain ⟨T,p⟩ := extractPair hs ht ne
  have n := p.length_eq
  simp only [List.length_cons] at n
  have ct := small (k := 2) G T (by omega)
  have bcol : Color G (b :: t :: T) 3 := usePair bt ct (List.Subset.refl _)
  apply bad
  apply usePair as' bcol
  intro x hx
  simp only [List.mem_cons,p.mem_iff] at hx ⊢
  grind

def Miss (G : Graph α) (a b s : α) : Prop := ¬G.adj a s ∨ ¬G.adj b s

theorem pair_unique (u : V.Nodup) (l : V.length = 8) (minD : ∀ x ∈ V, 5 ≤ deg G V x)
    (ha : a ∈ V) (hb : b ∈ V) (sub : S ⊆ V) (dn : (a :: b :: S).Nodup)
    (sl : S.length = 4) (ab : ¬G.adj a b) (bad : ¬Color G (a :: b :: S) 4)
    (hs : s ∈ S) (ht : t ∈ S) (ne : s ≠ t) (ms : Miss G a b s) (mt : Miss G a b t) :
    False := by
  have one := missLimit u (Nat.le_of_eq l) minD ha hb (sub hs) (sub ht)
  have two := missLimit u (Nat.le_of_eq l) minD hb ha (sub hs) (sub ht)
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,List.nodup_nil] at dn one two
  rcases ms with a₁ | b₁ <;> rcases mt with a₂ | b₂
  · exact one (by grind) ab a₁ a₂
  · exact augment sl bad hs ht ne a₁ b₂
  · exact augment sl bad ht hs ne.symm a₂ b₁
  · exact two (by grind) (fun e => ab (Graph.flip e)) b₁ b₂

theorem eight (u : V.Nodup) (l : V.length = 8) (minD : ∀ x ∈ V, 5 ≤ deg G V x)
    (maxD : ∀ x ∈ V, deg G V x ≤ 6)
    (p : V.Perm (a :: b :: c :: d :: S)) (ab : ¬G.adj a b) (cd : ¬G.adj c d)
    (bad : ¬Color G V 5) (bs : ¬Color G S 3) : False := by
  have dn := p.nodup_iff.mp u
  have len := p.length_eq
  simp only [List.length_cons] at len
  have sl : S.length = 4 := by omega
  have cl := forced_clique (k := 2) bs (by omega)
  have sub : S ⊆ V := fun {_} m => p.mem_iff.mpr (by simp [m])
  have cover (w) (m : w ∈ S) : Miss G a b w ∨ Miss G c d w := by
    apply Classical.byContradiction
    intro z
    simp only [Miss,not_or,Classical.not_not] at z
    have all : V.erase w ⊆ V.filter (G.adj w) := by
      intro x hx
      have mx := List.mem_of_mem_erase hx
      refine List.mem_filter.mpr ⟨mx,Graph.flip ?_⟩
      have cases' := p.mem_iff.mp mx
      simp only [List.mem_cons] at cases'
      rcases cases' with rfl | rfl | rfl | rfl | k
      · exact z.1.1
      · exact z.1.2
      · exact z.2.1
      · exact z.2.2
      · exact cl x k w m (by rintro rfl; exact u.not_mem_erase hx)
    have limit : (V.erase w).length ≤ deg G V w :=
      (u.erase w).length_le_of_subset all
    rw [List.length_erase_of_mem (sub m)] at limit
    have := maxD w (sub m)
    omega
  have ba : ¬ Color G (a :: b :: S) 4 := by
    intro h
    apply bad
    apply usePair cd h
    intro x hx
    rw [p.mem_iff] at hx
    simp only [List.mem_cons] at hx ⊢
    grind
  have bc : ¬ Color G (c :: d :: S) 4 := fun h => bad (usePair ab h p.subset)
  have na : (a :: b :: S).Nodup := by
    simp only [List.nodup_cons,List.mem_cons,not_or] at dn ⊢
    grind
  have nc : (c :: d :: S).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp dn).2).2
  have ua := fun {s t} => pair_unique u l minD (a := a) (b := b)
    (p.mem_iff.mpr (by simp)) (p.mem_iff.mpr (by simp)) sub na sl ab ba (s := s) (t := t)
  have uc := fun {s t} => pair_unique u l minD (a := c) (b := d)
    (p.mem_iff.mpr (by simp)) (p.mem_iff.mpr (by simp)) sub nc sl cd bc (s := s) (t := t)
  obtain ⟨s,t,w,ms,mt,mw,st,sw,tw⟩ :
      ∃ s t w, s ∈ S ∧ t ∈ S ∧ w ∈ S ∧ s ≠ t ∧ s ≠ w ∧ t ≠ w := by
    have ns := (List.nodup_cons.mp (List.nodup_cons.mp nc).2).2
    match S with
    | s :: t :: w :: _ =>
      refine ⟨s,t,w,by simp,by simp,by simp,?_⟩
      simp only [List.nodup_cons,List.mem_cons,not_or] at ns
      grind
    | [] | [_] | [_,_] => simp at sl
  rcases cover s ms with h | h
  · exact uc mt mw tw ((cover t mt).resolve_left (ua ms mt st h))
      ((cover w mw).resolve_left (ua ms mw sw h))
  · exact ua mt mw tw ((cover t mt).resolve_right (uc ms mt st h))
      ((cover w mw).resolve_right (uc ms mw sw h))

theorem order_ge_nine (u : V.Nodup) (nc : NoK6 G V)
    (minD : ∀ x ∈ V, 5 ≤ deg G V x) (maxD : ∀ x ∈ V, deg G V x ≤ 6)
    (bad : ¬Color G V 5) : 9 ≤ V.length := by
  apply Nat.le_of_not_gt
  intro lt
  have low : 6 ≤ V.length := Nat.lt_of_not_ge fun n => bad (small _ _ n)
  obtain ⟨a,b,T,p,ab,bt⟩ := split_bad (k := 4) bad (nc V (List.Subset.refl _) u low)
  have n := p.length_eq
  simp only [List.length_cons] at n
  have more : 4 < T.length := Nat.lt_of_not_ge fun h => bt (small _ _ h)
  by_cases sev : V.length = 7
  · exact seven u sev minD nc p ab (forced_clique (k := 3) bt (by omega))
  have dn := (List.nodup_cons.mp (List.nodup_cons.mp (p.nodup_iff.mp u)).2).2
  have sub : T ⊆ V := fun {_} m => p.mem_iff.mpr (by simp [m])
  obtain ⟨c,d,S,q,cd,bs⟩ := split_bad (k := 3) bt (nc T sub dn (by omega))
  exact eight u (by omega) minD maxD (p.trans ((q.cons b).cons a)) ab cd bad bs

theorem bounds (H G : Graph α) (K : List α) (d : K.Nodup) (g : Sub K G H)
    (c : SixCritical G K) (nc : NoK6 H K) (maxD : ∀ x ∈ K, deg H K x ≤ 6) :
    (∀ x ∈ K, 5 ≤ deg H K x ∧ deg H K x ≤ 6) ∧ 9 ≤ K.length ∧ ¬Ore G K := by
  have minimal : Minimal G K :=
    ⟨c.1,fun W s m => c.2.2 W s G (Sub.refl _ _) (.inl m)⟩
  have upper : ∀ x ∈ K, deg G K x ≤ 6 :=
    fun x h => Nat.le_trans (deg_le g h) (maxD x h)
  have free : NoK6 G K := fun W s u n cl => nc W s u n
    (fun x hx y hy ne => g x (s hx) y (s hy) (cl x hx y hy ne))
  exact ⟨fun x h => ⟨Nat.le_trans (mindeg d minimal h) (deg_le g h),maxD x h⟩,
    order_ge_nine d free (fun _ h => mindeg d minimal h) upper c.1,notOre d upper free⟩

/-- Given the published density theorem, choose K in the uncolorable
    remainder H[V]. All conclusions use induced adjacency in H. -/
theorem main_of_inputs : Inputs H V → Claim H V :=
  reduce pick bounds transfer

end Critical
