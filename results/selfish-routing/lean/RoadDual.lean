import Reduction

/-! A finite theorem of alternatives and its application to the road system. -/
namespace Traffic.RoadDual
noncomputable section
open Finset

section Elimination

/-- Choose a point in a finite family of closed half-lines using pairwise bounds. -/
private theorem line {W : Type} (S : Finset W) (b a : W → ℝ)
    (hz : ∀ i ∈ S, a i = 0 → 0 ≤ b i)
    (hp : ∀ i ∈ S, ∀ j ∈ S, 0 < a i → a j < 0 → 0 ≤ -a j * b i + a i * b j) :
    ∃ t : ℝ, ∀ i ∈ S, 0 ≤ b i + t * a i := by
  classical
  let P := S.filter fun i => 0 < a i
  let N := S.filter fun i => a i < 0
  let r (i : W) := -b i / a i
  have choose : ∃ t, (∀ i ∈ P, r i ≤ t) ∧ (∀ j ∈ N, t ≤ r j) := by
    by_cases hP : P.Nonempty
    · obtain ⟨i,hi,hm⟩ := P.exists_max_image r hP
      refine ⟨r i,hm,?_⟩
      intro j hj
      obtain ⟨his,hai⟩ := mem_filter.mp hi
      obtain ⟨hjs,haj⟩ := mem_filter.mp hj
      unfold r
      rw [div_le_iff₀ hai, div_mul_eq_mul_div, le_div_iff_of_neg haj]
      linarith [hp i his j hjs hai haj]
    · by_cases hN : N.Nonempty
      · obtain ⟨j,_,hm⟩ := N.exists_min_image r hN
        exact ⟨r j, fun i hi => (hP ⟨i,hi⟩).elim, hm⟩
      · exact ⟨0, fun i hi => (hP ⟨i,hi⟩).elim, fun i hi => (hN ⟨i,hi⟩).elim⟩
  obtain ⟨t,hl,hu⟩ := choose
  refine ⟨t,?_⟩
  intro i hi
  rcases lt_trichotomy (a i) 0 with hn|he|hpos
  · linarith [(le_div_iff_of_neg hn).mp (hu i (mem_filter.mpr ⟨hi,hn⟩))]
  · simpa [he] using hz i hi he
  · linarith [(div_le_iff₀ hpos).mp (hl i (mem_filter.mpr ⟨hi,hpos⟩))]

variable {I D : Type} [Fintype I]
private def dot (w v : I → ℝ) : ℝ := ∑ i, w i * v i

private def mix (a : (I → ℝ) → ℝ) (p n : I → ℝ) : I → ℝ :=
  fun i => -a n * p i + a p * n i

private theorem mix_dot (a : (I → ℝ) → ℝ) (p n v : I → ℝ) :
    dot (mix a p n) v = -a n * dot p v + a p * dot n v := by
  unfold dot mix
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- Finite Farkas alternative by eliminating one price direction at a time.
The zero rows and every positive-negative pair form the projected system. -/
theorem alternative [Fintype D] {X : Type} (b : X → I → ℝ) (z : X)
    (c : D → I → ℝ) (move : X → D → ℝ → X)
    (aff : ∀ x d t i, b (move x d t) i = b x i + t * c d i) :
    (∃ x, ∀ i, 0 ≤ b x i) ∨
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ d, ∑ i, w i * c d i = 0) ∧
      ∑ i, w i * b z i < 0 := by
  classical
  by_cases bad : ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ d, dot w (c d) = 0) ∧ dot w (b z) < 0
  · exact Or.inr bad
  left
  have recov (U : Finset D) (S : Finset (I → ℝ))
      (hs : ∀ w ∈ S, ∀ i, 0 ≤ w i)
      (zero : ∀ w ∈ S, ∀ d ∉ U, dot w (c d) = 0) :
      ∃ x, ∀ w ∈ S, 0 ≤ dot w (b x) := by
    induction U using Finset.induction_on generalizing S with
    | empty =>
      exact ⟨z, fun w hw => le_of_not_gt fun h =>
        bad ⟨w, hs w hw, fun d => zero w hw d (notMem_empty _), h⟩⟩
    | @insert d U _ ih =>
      let a (w : I → ℝ) := dot w (c d)
      let P := S.filter fun w => 0 < a w
      let N := S.filter fun w => a w < 0
      let T := (S.filter fun w => a w = 0) ∪ (P ×ˢ N).image (fun v => mix a v.1 v.2)
      have hT : ∀ w ∈ T, ∀ i, 0 ≤ w i := by
        intro w hw i
        rcases mem_union.mp hw with hw|hw
        · exact hs w (mem_filter.mp hw).1 i
        obtain ⟨⟨p,n⟩,hpn,rfl⟩ := mem_image.mp hw
        obtain ⟨hp,hn⟩ := mem_product.mp hpn
        exact add_nonneg (mul_nonneg (neg_nonneg.mpr (mem_filter.mp hn).2.le)
          (hs p (mem_filter.mp hp).1 i))
          (mul_nonneg (mem_filter.mp hp).2.le (hs n (mem_filter.mp hn).1 i))
      have zT : ∀ w ∈ T, ∀ e ∉ U, dot w (c e) = 0 := by
        intro w hw e he
        rcases mem_union.mp hw with hw|hw
        · obtain ⟨hw,h⟩ := mem_filter.mp hw
          by_cases hed : e = d
          · subst e
            exact h
          exact zero w hw e (by simp [hed,he])
        obtain ⟨⟨p,n⟩,hpn,rfl⟩ := mem_image.mp hw
        obtain ⟨hp,hn⟩ := mem_product.mp hpn
        change dot (mix a p n) (c e) = 0
        rw [mix_dot]
        by_cases hed : e = d
        · subst e
          change -a n * a p + a p * a n = 0
          ring
        have h : e ∉ insert d U := by simp [hed,he]
        rw [zero p (mem_filter.mp hp).1 e h, zero n (mem_filter.mp hn).1 e h]
        ring
      obtain ⟨x,hx⟩ := ih T hT zT
      have hl := line S (fun w => dot w (b x)) a
        (fun w hw h => hx w (mem_union_left _ (mem_filter.mpr ⟨hw,h⟩)))
      obtain ⟨t,ht⟩ := hl (by
        intro p hp n hn ap an
        rw [← mix_dot]
        exact hx _ (mem_union_right _ (mem_image.mpr ⟨(p,n),mem_product.mpr
          ⟨mem_filter.mpr ⟨hp,ap⟩,mem_filter.mpr ⟨hn,an⟩⟩,rfl⟩)))
      refine ⟨move x d t,?_⟩
      intro w hw
      refine (ht w hw).trans_eq ?_
      unfold a dot
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by rw [aff]; ring
  let u (i j : I) : ℝ := if i = j then 1 else 0
  obtain ⟨x,hx⟩ := recov univ (univ.image u) (by
    intro w hw i
    obtain ⟨j,_,rfl⟩ := mem_image.mp hw
    simp [u, apply_ite]) (by simp)
  exact ⟨x,fun i => by simpa [dot,u] using hx (u i) (mem_image_of_mem _ (mem_univ i))⟩
end Elimination

open scoped Classical

/-- The two outside vertices are distinct even for a singleton grid. -/
abbrev V (g : Grid) := Option (Option (Fin g.m → g.S))
variable {g : Grid}
def src (g : Grid) : V g := none
def dst (g : Grid) : V g := some none
def inside (g : Grid) (p : Profile g.m) (hp : g.has p) : V g :=
  some (some (fun a => ⟨p a, hp a⟩))
def label (g : Grid) : V g → Profile g.m
  | none => flat g.m g.s
  | some none => flat g.m 1
  | some (some p) => fun a => p a

theorem label_pos (g : Grid) (v : V g) (a : Fin g.m) : 0 < label g v a := by
  rcases v with _|(_|p)
  · exact g.pos
  · exact one_pos
  · exact g.pos.trans_le (g.least _ (p a).property)

abbrev Tag (g : Grid) := V g × V g × Fin (g.m+1) × (Fin g.m → Bool) × Bool
def lag (g : Grid) (r : Tag g) : ℝ :=
  stamp (label g r.2.1) r.2.2.1.val - stamp (label g r.1) r.2.2.1.val
def pattern (g : Grid) (r : Tag g) : Profile g.m :=
  fun a => if r.2.2.2.1 a then label g r.2.1 a else 0
def Legal (g : Grid) (r : Tag g) : Prop :=
  r.1 ≠ r.2.1 ∧ r.2.1 ≠ src g ∧ r.1 ≠ dst g ∧ 0 ≤ lag g r ∧
    compatible (label g r.1) (label g r.2.1) (lag g r) (pattern g r)

abbrev R (g : Grid) := {r : Tag g // Legal g r}
def bit (b : Bool) : ℝ := if b then 1 else 0
def use (g : Grid) (r : R g) : ℝ := bit r.val.2.2.2.2

/-- The last two inequalities control the static difference and the dynamic budget. -/
abbrev I (g : Grid) := Option (Option (R g))
abbrev K (g : Grid) := Option (Fin g.m)
abbrev D (g : Grid) := K g × V g

def tail (g : Grid) : I g → V g
  | some (some r) => r.val.1
  | _ => src g

def head (g : Grid) : I g → V g
  | some (some r) => r.val.2.1
  | _ => dst g

def base (g : Grid) (H : ℝ) : I g → ℝ
  | none => g.s - H
  | some none => 1
  | some (some r) => lag g r * use g r

def amount (g : Grid) : I g → K g → ℝ
  | none, none => -1
  | none, some _ => 0
  | some none, none => 0
  | some none, some _ => 1
  | some (some r), none => use g r
  | some (some r), some a => -pattern g r a

def inc {A : Type} [DecidableEq A] (u v w : A) (b : ℝ) : ℝ :=
  (if u = w then b else 0) - (if v = w then b else 0)

def column (g : Grid) (d : D g) (i : I g) : ℝ :=
  inc (tail g i) (head g i) d.2 (amount g i d.1)

def row (g : Grid) (H : ℝ) (y : D g → ℝ) (i : I g) : ℝ :=
  base g H i + ∑ d, y d * column g d i

theorem eval_row (g : Grid) (H : ℝ) (y : D g → ℝ) (i : I g) :
    row g H y i = base g H i +
      ∑ k : K g, amount g i k * (y (k,tail g i) - y (k,head g i)) := by
  unfold row
  rw [Fintype.sum_prod_type]
  congr 1
  apply sum_congr rfl
  intro k _
  simp only [column, inc, mul_sub, sum_sub_distrib, mul_ite, mul_zero,
    Fintype.sum_ite_eq]
  ring

theorem system (g : Grid) (H : ℝ) :
    (∃ y, ∀ i, 0 ≤ row g H y i) ∨
    ∃ w : I g → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ d, ∑ i, w i * column g d i = 0) ∧
      ∑ i, w i * base g H i < 0 := by
  let mv (y : D g → ℝ) (d : D g) (t : ℝ) (j : D g) := y j + if d = j then t else 0
  have aff : ∀ y d t i, row g H (mv y d t) i = row g H y i + t * column g d i := by
    intro y d t i
    simp [row,mv,add_mul,sum_add_distrib,ite_mul,add_assoc]
  simpa [row] using alternative (row g H) 0 (column g) mv aff

def h (g : Grid) (y : D g → ℝ) (v : V g) := y (none,v)
def phi (g : Grid) (y : D g → ℝ) (v : V g) : Profile g.m := fun a => y (some a,v)

theorem road_test {H : ℝ} {y : D g → ℝ} (hy : ∀ i, 0 ≤ row g H y i)
    (u v : V g) (huv : u ≠ v) (hv : v ≠ src g) (hu : u ≠ dst g)
    (d : ℝ) (hd : 0 ≤ d)
    (hb : ∃ k ≤ g.m, d = stamp (label g v) k - stamp (label g u) k)
    (x : Profile g.m) (hx : compatible (label g u) (label g v) d x) :
    max 0 (h g y v - h g y u - d) ≤
      ∑ a, x a * (phi g y v a - phi g y u a) := by
  obtain ⟨k,hk,hkd⟩ := hb
  let tag (b : Bool) : Tag g := (u,v,⟨k,Nat.lt_succ_of_le hk⟩,
    (fun a => decide (x a ≠ 0)),b)
  have hl (b) : lag g (tag b) = d := hkd.symm
  have hp (b) : pattern g (tag b) = x := by
    funext a
    by_cases e : x a = 0
    · simp [tag,pattern,e]
    have eq : x a = label g v a := ((hx a).resolve_left (fun h0 => e h0.2.2)).2.2
    simp [tag,pattern,eq,(label_pos g v a).ne']
  let r (b) : R g := ⟨tag b,huv,hv,hu,by rw [hl]; exact hd,by rw [hl,hp]; exact hx⟩
  have test (b : Bool) : 0 ≤ d * bit b + (bit b * (h g y u - h g y v) +
      ∑ a, x a * (phi g y v a - phi g y u a)) := by
    have t := hy (some (some (r b)))
    rw [eval_row,Fintype.sum_option] at t
    change 0 ≤ lag g (tag b) * bit b + (bit b * (h g y u - h g y v) +
      ∑ a, -pattern g (tag b) a * (phi g y u a - phi g y v a)) at t
    rw [hl,hp] at t
    simpa only [neg_mul, ← mul_neg, neg_sub] using t
  have t0 := test false
  have t1 := test true
  simp only [bit, Bool.false_eq_true, ite_false, ite_true] at t0 t1
  exact max_le (by linarith) (by linarith)

/-- Empty ties constrain static time. Single-phase ties constrain each price. -/
theorem tie {H : ℝ} {y : D g → ℝ} (hy : ∀ i, 0 ≤ row g H y i)
    (u v : V g) (huv : u ≠ v) (hv : v ≠ src g) (hu : u ≠ dst g)
    (he : label g u = label g v) :
    h g y v ≤ h g y u ∧ ∀ a, phi g y u a ≤ phi g y v a := by
  have test := road_test hy u v huv hv hu 0 le_rfl ⟨0,Nat.zero_le _,by rw [he,sub_self]⟩
  constructor
  · have z : compatible (label g u) (label g v) 0 0 := by
      intro i
      left
      simp [he]
    have ht := (le_max_right _ _).trans (test 0 z)
    simpa using ht
  intro a
  let x : Profile g.m := fun i => if a = i then label g v i else 0
  have hx : compatible (label g u) (label g v) 0 x := by
    intro i
    by_cases e : a = i
    · right
      simp [x,e,he]
    · left
      simp [x,e,he]
  have ht := (le_max_left _ _).trans (test x hx)
  simp only [x,ite_mul,zero_mul,Fintype.sum_ite_eq] at ht
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ht (label_pos g v a))

def copy (g : Grid) (p : Profile g.m) : V g := if hp : g.has p then inside g p hp else src g

theorem dual {H : ℝ} {y : D g → ℝ} (hy : ∀ i, 0 ≤ row g H y i) :
    ∃ Y, Tests g Y ∧ H ≤ Y.h (flat g.m 1) := by
  let s := flat g.m g.s
  let t := flat g.m 1
  have hs : g.has s := fun _ => g.botMem
  have ht : g.has t := fun _ => g.topMem
  have cp (p) (hp : g.has p) : copy g p = inside g p hp := by simp [copy,hp]
  have a := tie hy (src g) (copy g s) (by rw [cp s hs]; exact nofun)
    (by rw [cp s hs]; exact nofun) (by exact nofun) (by rw [cp s hs]; rfl)
  have b := tie hy (copy g t) (dst g) (by rw [cp t ht]; exact nofun)
    (by exact nofun) (by rw [cp t ht]; exact nofun) (by rw [cp t ht]; rfl)
  have stat := hy none
  have dyn := hy (some none)
  rw [eval_row,Fintype.sum_option] at stat dyn
  simp only [base,amount,tail,head,zero_mul,one_mul,sum_const_zero,zero_add,add_zero,
    neg_one_mul] at stat dyn
  change 0 ≤ g.s - H + -(h g y (src g) - h g y (dst g)) at stat
  change 0 ≤ 1 + ∑ j, (phi g y (src g) j - phi g y (dst g) j) at dyn
  let Y : Prices g.m :=
    ⟨fun p => h g y (copy g p) - h g y (src g) + g.s,
     fun p j => phi g y (copy g p) j - phi g y (copy g s) j⟩
  refine ⟨Y,⟨?_,?_,?_,?_⟩,?_⟩
  · exact add_le_of_nonpos_left (sub_nonpos.mpr a.1)
  · funext j
    exact sub_self _
  · have hle : (∑ j, Y.price t j) ≤
        ∑ j, -(phi g y (src g) j - phi g y (dst g) j) := by
      apply sum_le_sum
      intro j _
      rw [neg_sub]
      exact sub_le_sub (b.2 j) (a.2 j)
    rw [sum_neg_distrib] at hle
    change (∑ j, Y.price t j) ≤ 1
    linarith
  · intro p q hp hq d hd hb x hx
    by_cases e : p = q
    · subst q
      simp [pay,hd]
    have hn : inside g p hp ≠ inside g q hq := by
      intro eq
      apply e
      exact congrArg (label g) eq
    have hr := road_test hy _ _ hn (by exact nofun) (by exact nofun) d hd hb x hx
    simp only [Y, pay, cp p hp, cp q hq, add_sub_add_right_eq_sub, sub_sub_sub_cancel_right]
    exact hr
  · change H ≤ h g y (copy g t) - h g y (src g) + g.s
    linarith [b.1]

#print axioms Traffic.RoadDual.alternative
#print axioms Traffic.RoadDual.system
#print axioms Traffic.RoadDual.dual

/-- A physical road before normalization of the common phase flux. -/
structure Arc (g : Grid) where
  u : V g
  v : V g
  d : ℝ
  x : Profile g.m
  c : ℝ
  f : ℝ
  uv : u ≠ v
  vs : v ≠ src g
  ut : u ≠ dst g
  hd : 0 ≤ d
  hx : compatible (label g u) (label g v) d x
  hc : 0 < c
  hf : 0 ≤ f
  hf' : f ≤ c

def idle (g : Grid) (v : {v : V g // v ≠ src g}) : Arc g := by
  let diff (i : Fin (g.m + 1)) := stamp (label g v.val) i.val - stamp (label g (src g)) i.val
  let d := max 0 (univ.sup' univ_nonempty diff)
  have bound (k : ℕ) (hk : k ≤ g.m) :
      stamp (label g v.val) k - stamp (label g (src g)) k ≤ d :=
    (le_sup' diff (mem_univ (⟨k,Nat.lt_succ_of_le hk⟩ : Fin (g.m+1)))).trans
      (le_max_right _ _)
  refine ⟨src g,v.val,d,0,1,0,v.property.symm,v.property,by exact nofun,
    le_max_left _ _,?_,one_pos,le_rfl,zero_le_one⟩
  intro i
  exact Or.inl ⟨sub_nonpos.mpr (bound _ i.isLt.le), sub_nonpos.mpr (bound _ i.isLt),rfl⟩

theorem flat_le (m k : ℕ) {s : ℝ} (hs : s ≤ 1) :
    stamp (flat m s) k ≤ stamp (flat m 1) k := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact sum_le_sum fun i _ => by by_cases h : i.val < k <;> simp [h,flat,hs]

def direct (g : Grid) (c : ℝ) (hc : 0 < c) : Arc g := by
  refine ⟨src g,dst g,0,flat g.m 1,c,0,by exact nofun,by exact nofun,by exact nofun,
    le_rfl,?_,hc,le_rfl,hc.le⟩
  intro a
  have ht (k) := sub_nonneg.mpr (flat_le g.m k (g.least 1 g.topMem))
  exact Or.inr ⟨by rw [sub_zero]; exact ht _, by rw [sub_zero]; exact ht _, rfl⟩

def weighted (g : Grid) (r : R g) (c : ℝ) (hc : 0 < c) : Arc g :=
  ⟨r.val.1, r.val.2.1, lag g r, pattern g r, c, c * use g r,
   r.property.1,r.property.2.1,r.property.2.2.1,r.property.2.2.2.1,r.property.2.2.2.2,hc,
   by unfold use bit; split <;> simp [hc.le],
   by unfold use bit; split <;> simp [hc.le]⟩

theorem inc_div {A : Type} [DecidableEq A] (u v w : A) (b c : ℝ) :
    inc u v w (b / c) = inc u v w b / c := by
  simp [inc,sub_div,ite_div]

theorem inc_mul {A : Type} [DecidableEq A] (u v w : A) (b c : ℝ) :
    inc u v w (c * b) = c * inc u v w b := by
  simp [inc,mul_sub,mul_ite]

theorem inc_add {A : Type} [DecidableEq A] (u v w : A) (b c : ℝ) :
    inc u v w (b + c) = inc u v w b + inc u v w c := by
  unfold inc
  split_ifs <;> ring

private theorem sum_quot {E : Type} [Fintype E] (f : E → ℝ) (c : ℝ) :
    (∑ e, f e) / c = ∑ e, f e / c := by simp only [div_eq_mul_inv,sum_mul]

/-- Reindex the graph and normalize the dynamic flux to one. -/
theorem realize {E : Type} [Fintype E] (A : E → Arc g) (F C H : ℝ)
    (hF : 0 ≤ F) (hC : 0 < C) (rate : g.s * F ≤ C)
    (ha : ∀ v, v ≠ src g → ∃ e, (A e).u = src g ∧ (A e).v = v)
    (hs : ∀ v, ∑ e, inc (A e).u (A e).v v (A e).f = inc (src g) (dst g) v F)
    (hd : ∀ a v, ∑ e, inc (A e).u (A e).v v ((A e).c * (A e).x a) =
      inc (src g) (dst g) v C)
    (win : C < H * F - ∑ e, (A e).d * (A e).f) :
    ∃ G : Network, G.rate = 1/g.s ∧ Phases G g.m ∧ G.Beats H := by
  let j := Fintype.equivFin (V g)
  let k := (Fintype.equivFin E).symm
  let G : Network :=
    { n := Fintype.card (V g)
      m := Fintype.card E
      src := j (src g)
      dst := j (dst g)
      distinct := j.injective.ne (by exact nofun)
      tail := fun e => j (A (k e)).u
      head := fun e => j (A (k e)).v
      noLoop := fun e => j.injective.ne (A (k e)).uv
      noEnter := fun e => j.injective.ne (A (k e)).vs
      noLeave := fun e => j.injective.ne (A (k e)).ut
      cap := fun e => (A (k e)).c / C
      delay := fun e => (A (k e)).d
      rate := 1/g.s
      capPos := fun e => div_pos (A (k e)).hc hC
      delayNN := fun e => (A (k e)).hd
      ratePos := one_div_pos.mpr g.pos }
  have div (f : E → ℝ) (z : ℝ)
      (bal : ∀ v, ∑ e, inc (A e).u (A e).v v (f e) = inc (src g) (dst g) v z)
      (w : G.V) :
      G.div (fun e => f (k e) / C) w = G.flux (z / C) w := by
    obtain ⟨v,rfl⟩ := j.surjective w
    change (∑ e, inc (j (A (k e)).u) (j (A (k e)).v) (j v) (f (k e) / C)) =
      (if j v = j (src g) then z / C else 0) - (if j v = j (dst g) then z / C else 0)
    simp only [inc,j.injective.eq_iff]
    simp only [eq_comm (a := v) (b := src g), eq_comm (a := v) (b := dst g)]
    change (∑ e, inc (A (k e)).u (A (k e)).v v (f (k e) / C)) =
      inc (src g) (dst g) v (z / C)
    simp only [inc_div,← sum_quot]
    rw [k.sum_comp (fun e => inc (A e).u (A e).v v (f e)),bal]
  refine ⟨G,rfl,⟨g.phases,?_,fun v => label g (j.symm v),fun e => (A (k e)).x,
    fun _ _ => label_pos _ _ _,?_,?_,?_⟩, F/C,fun e => (A (k e)).f / C,
    div_nonneg hF hC.le,?_,?_,div _ _ hs,?_⟩
  · intro w
    obtain ⟨v,rfl⟩ := j.surjective w
    by_cases h : v = src g
    · subst v
      exact Access.start
    obtain ⟨e,hu,hv⟩ := ha v h
    obtain ⟨e,rfl⟩ := k.surjective e
    rw [← hv]
    apply Access.step (G := G) (e := e)
    change Access G (j (A (k e)).u)
    rw [hu]
    exact Access.start
  · intro a
    change label g (j.symm (j (src g))) a = 1 / (1 / g.s) ∧ label g (j.symm (j (dst g))) a = 1
    simp [label,src,dst,flat]
  · intro e
    change compatible (label g (j.symm (j _))) (label g (j.symm (j _))) _ _
    rw [j.symm_apply_apply,j.symm_apply_apply]
    exact (A (k e)).hx
  · intro a v
    have hh := div _ C (hd a) v
    rw [div_self hC.ne'] at hh
    change G.div (fun e => (A (k e)).c / C * (A (k e)).x a) v = _
    simpa only [div_mul_eq_mul_div] using hh
  · change F / C ≤ 1 / g.s
    rw [div_le_div_iff₀ hC g.pos,one_mul,mul_comm]
    exact rate
  · intro e
    exact ⟨div_nonneg (A (k e)).hf hC.le,div_le_div_of_nonneg_right (A (k e)).hf' hC.le⟩
  · change 1 < H * (F / C) - ∑ e, (A (k e)).d * ((A (k e)).f / C)
    simp only [← mul_div_assoc,← sum_quot,← sub_div]
    rw [k.sum_comp (fun e => (A e).d * (A e).f),lt_div_iff₀ hC,one_mul]
    exact win

theorem inc_zero {A : Type} [DecidableEq A] (u v w : A) : inc u v w 0 = 0 := by
  simp [inc]

theorem inc_neg {A : Type} [DecidableEq A] (u v w : A) (b : ℝ) :
    inc u v w (-b) = -inc u v w b := by
  unfold inc
  split_ifs <;> ring

/-- Discard zero weights without changing any linear statistic. -/
private theorem support_sum {B : Type} [Fintype B] (w : B → ℝ) (hw : ∀ i, 0 ≤ w i)
    (f : B → ℝ) (hz : ∀ i, w i = 0 → f i = 0) :
    ∑ i : {i // 0 < w i}, f i.val = ∑ i, f i := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => 0 < w i) f]
  have he : ∑ i : {i // ¬ 0 < w i}, f i.val = 0 :=
    sum_eq_zero fun i _ => hz i (le_antisymm (le_of_not_gt i.property) (hw i))
  rw [he,add_zero]

/-- A direct dynamic road of capacity sF pays for the source rate constraint.
It carries no static flow. Long empty roads make all vertices accessible. -/
theorem assemble (w : R g → ℝ) (hw : ∀ r, 0 ≤ w r)
    (F B H : ℝ) (hf : 0 ≤ F) (hb : 0 ≤ B)
    (hs : ∀ v, ∑ r : R g, inc r.val.1 r.val.2.1 v (w r * use g r) =
      inc (src g) (dst g) v F)
    (hd : ∀ a v, ∑ r : R g, inc r.val.1 r.val.2.1 v (w r * pattern g r a) =
      inc (src g) (dst g) v B)
    (win : B + g.s * F < H * F - ∑ r : R g, lag g r * (w r * use g r)) :
    ∃ G : Network, G.rate = 1/g.s ∧ Phases G g.m ∧ G.Beats H := by
  have pos : 0 < F := by
    refine hf.lt_of_ne ?_
    intro he
    have cost : 0 ≤ ∑ r : R g, lag g r * (w r * use g r) := by
      apply sum_nonneg
      intro r _
      apply mul_nonneg r.property.2.2.2.1
      exact mul_nonneg (hw r) (by unfold use bit; split <;> simp)
    rw [← he,mul_zero,mul_zero] at win
    linarith
  have hp := mul_pos g.pos pos
  let E := {v : V g // v ≠ src g} ⊕ Option {r : R g // 0 < w r}
  let A : E → Arc g := Sum.elim (idle g) (Option.elim · (direct g (g.s * F) hp)
    (fun r => weighted g r.val (w r.val) r.property))
  apply realize A F (B + g.s * F) H hf (add_pos_of_nonneg_of_pos hb hp)
    (le_add_of_nonneg_left hb)
  · exact fun v h => ⟨Sum.inl ⟨v,h⟩,rfl,rfl⟩
  · intro v
    rw [Fintype.sum_sum_type,Fintype.sum_option]
    simp only [A,Sum.elim_inl,Sum.elim_inr,Option.elim_none,Option.elim_some,idle,direct,
      weighted,inc_zero,sum_const_zero,zero_add]
    rw [← hs v]
    exact support_sum w hw (fun r => inc r.val.1 r.val.2.1 v (w r * use g r))
      (fun r h => by rw [h,zero_mul,inc_zero])
  · intro a v
    rw [Fintype.sum_sum_type,Fintype.sum_option]
    simp only [A,Sum.elim_inl,Sum.elim_inr,Option.elim_none,Option.elim_some,idle,direct,
      weighted,flat,Pi.zero_apply,mul_zero,mul_one,inc_zero,sum_const_zero,zero_add]
    rw [inc_add,← hd a v,add_comm]
    congr 1
    exact support_sum w hw (fun r => inc r.val.1 r.val.2.1 v (w r * pattern g r a))
      (fun r h => by rw [h,zero_mul,inc_zero])
  · rw [Fintype.sum_sum_type,Fintype.sum_option]
    simp only [A,Sum.elim_inl,Sum.elim_inr,Option.elim_none,Option.elim_some,idle,direct,
      weighted,mul_zero,sum_const_zero,zero_add]
    rw [support_sum w hw (fun r => lag g r * (w r * use g r))
      (fun r h => by rw [h,zero_mul,mul_zero])]
    exact win

theorem primal {H : ℝ} (w : I g → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hc : ∀ d, ∑ i, w i * column g d i = 0)
    (hn : ∑ i, w i * base g H i < 0) :
    ∃ G : Network, G.rate = 1/g.s ∧ Phases G g.m ∧ G.Beats H := by
  apply assemble (fun r => w (some (some r))) (fun _ => hw _) (w none) (w (some none)) H
    (hw _) (hw _)
  · intro v
    have h := hc (none,v)
    rw [Fintype.sum_option,Fintype.sum_option] at h
    simp only [column,tail,head,amount,← inc_mul,mul_neg,mul_one,mul_zero,
      inc_neg,inc_zero,zero_add] at h
    exact (neg_add_eq_zero.mp h).symm
  · intro a v
    have h := hc (some a,v)
    rw [Fintype.sum_option,Fintype.sum_option] at h
    simp only [column,tail,head,amount,← inc_mul,mul_neg,mul_one,mul_zero,
      inc_neg,inc_zero,zero_add,sum_neg_distrib] at h
    exact (sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact h)).symm
  · rw [Fintype.sum_option,Fintype.sum_option] at hn
    simp only [base,mul_one] at hn
    have cost : (∑ r : R g, lag g r * (w (some (some r)) * use g r)) =
        ∑ r : R g, w (some (some r)) * (lag g r * use g r) :=
      sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [cost]
    linarith

end
end Traffic.RoadDual

theorem Traffic.roadDual : Traffic.Alternative := by
  intro g H _
  rcases Traffic.RoadDual.system g H with ⟨_,hy⟩ | ⟨w,hw,hc,hn⟩
  · exact Or.inl (Traffic.RoadDual.dual hy)
  · exact Or.inr (Traffic.RoadDual.primal w hw hc hn)

#print axioms Traffic.RoadDual.realize
#print axioms Traffic.RoadDual.assemble
#print axioms Traffic.RoadDual.primal
#print axioms Traffic.roadDual
