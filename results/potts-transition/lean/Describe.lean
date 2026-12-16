/- Finite Potts estimates. -/
import DescribeGeometry

namespace Potts
namespace Describe

variable {d q N : Nat}

/-- The starts, exceptional centres and bonds already recorded by the search. -/
structure Record (d : Nat) where
  starts : List (V d)
  centres : List (V d)
  bonds : List (V d × Fin d)

def Record.writeStep (w : Record d) (x : V d) (e : Direction d) : Record d :=
  ⟨x :: w.starts, w.centres, directionBond x e :: w.bonds⟩

def Record.writeSkip (w : Record d) (c : V d) : Record d :=
  ⟨w.starts, c :: w.centres, w.bonds⟩

def Record.tests (w : Record d) (f : State d q) : Prop :=
  Tests w.starts w.centres f ∧ ∀ e ∈ w.bonds, (f e.1).2 e.2 = true

theorem testStep {w : Record d} {f : State d q} {x : V d} {e : Direction d}
    (h : w.tests f) (hx : (f x).1.val = 0) (hn : ¬ Exceptional x f)
    (hb : (f (directionBond x e).1).2 e.1 = true) : (w.writeStep x e).tests f := by
  exact ⟨⟨by simpa [Record.writeStep] using ⟨⟨hx, hn⟩, h.1.1⟩, h.1.2⟩,
    by
      intro b hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hb
      · exact h.2 b hm⟩

theorem testSkip {w : Record d} {f : State d q} {c : V d}
    (h : w.tests f) (hc : Exceptional c f) : (w.writeSkip c).tests f :=
  ⟨⟨h.1.1, by simpa [Record.writeSkip] using ⟨hc, h.1.2⟩⟩, h.2⟩

structure Valid (xs : List (V d)) (N : Nat) (w : Record d) : Prop where
  pack : Pack xs w.centres
  startsNodup : w.starts.Nodup
  startsInside : ∀ x ∈ w.starts, dist (zero d) x < N
  centresInside : ∀ c ∈ w.centres, dist (zero d) c < N
  far : ∀ x ∈ w.starts, ∀ c ∈ w.centres, 20 < dist c x
  count : w.bonds.length = w.starts.length
  bondsNodup : w.bonds.Nodup
  bondsInside : ∀ e ∈ w.bonds, e.1 ∈ cube d N
  incident : ∀ e ∈ w.bonds, e.1 ∈ w.starts ∨ step e.1 e.2 1 ∈ w.starts

theorem validEmpty (xs : List (V d)) (N : Nat) :
    Valid xs N (⟨[], [], []⟩ : Record d) := by
  constructor <;> simp [Pack]

theorem Valid.terminal {xs : List (V d)} {w : Record d} {E : Event d q}
    (hw : Valid xs N w) (hE : ∀ f, E f → w.tests f) :
    Terminal d q N xs w.starts.length w.centres.length E :=
  ⟨w.starts, w.centres, rfl, rfl, hw.pack, hw.startsNodup, hw.startsInside,
    hw.centresInside, hw.far, w.bonds, hw.count, hw.bondsNodup, hw.bondsInside, hE⟩

theorem Valid.writeStep {xs : List (V d)} {w : Record d}
    {x : V d} {e : Direction d} (hw : Valid xs N w)
    (hx : x ∉ w.starts) (hv : directionStep x e ∉ w.starts)
    (hi : dist (zero d) x < N) (hvi : dist (zero d) (directionStep x e) < N)
    (hf : ∀ c ∈ w.centres, 20 < dist c x) :
    Valid xs N (w.writeStep x e) := by
  have he : directionBond x e ∉ w.bonds := by
    intro he
    have h := hw.incident _ he
    rcases bondEnds x e with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [hb, ha] at h
      exact h.elim hx hv
    · rw [hb, ha] at h
      exact h.elim hv hx
  refine ⟨hw.pack, List.nodup_cons.mpr ⟨hx, hw.startsNodup⟩, ?_, hw.centresInside,
    ?_, by simp [Record.writeStep, hw.count], List.nodup_cons.mpr ⟨he, hw.bondsNodup⟩,
    ?_, ?_⟩
  · intro y hy
    exact (List.mem_cons.mp hy).elim (fun h => h.symm ▸ hi) (hw.startsInside y)
  · intro y hy c hc
    exact (List.mem_cons.mp hy).elim (fun h => h.symm ▸ hf c hc) (fun h => hw.far y h c hc)
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · apply cube_dist
      rcases bondEnds x e with ⟨ha, _⟩ | ⟨ha, _⟩
      · rw [ha]; omega
      · rw [ha]; omega
    · exact hw.bondsInside b hb
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · rcases bondEnds x e with ⟨ha, _⟩ | ⟨_, hb⟩
      · exact .inl (by change _ ∈ x :: w.starts; rw [ha]; simp)
      · exact .inr (by change _ ∈ x :: w.starts; rw [hb]; simp)
    · exact (hw.incident b hb).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

def numberIn (w : Record d) (a : V d) : Nat :=
  (w.centres.filter fun c => dist a c ≤ d^2).length

theorem numberInSkip {a c : V d} {w : Record d} (h : dist a c ≤ d^2) :
    numberIn (w.writeSkip c) a = numberIn w a + 1 := by
  simp [numberIn, Record.writeSkip, h]

theorem Valid.writeSkip {xs : List (V d)} {w : Record d} {a c : V d}
    (hw : Valid xs N w) (hsep : xs.Pairwise Separated)
    (ha : a ∈ xs) (hc : dist a c ≤ d^2) (hi : dist (zero d) c < N)
    (hcap : numberIn w a < d^2) (hbs : ∀ b ∈ w.centres, 20 < dist b c)
    (hss : ∀ x ∈ w.starts, 20 < dist c x) :
    Valid xs N (w.writeSkip c) := by
  refine ⟨⟨List.pairwise_cons.mpr ⟨fun b hb => distSymm b c ▸ hbs b hb, hw.pack.1⟩,
    ?_, ?_⟩, hw.startsNodup, hw.startsInside, ?_, ?_,
    hw.count, hw.bondsNodup, hw.bondsInside, hw.incident⟩
  · intro b hb
    exact (List.mem_cons.mp hb).elim (fun h => ⟨a, ha, h.symm ▸ hc⟩) (hw.pack.2.1 b)
  · intro z hz
    change numberIn (w.writeSkip c) z ≤ d^2
    by_cases hza : z = a
    · subst z
      rw [numberInSkip hc]
      omega
    · have hfar : ¬ dist z c ≤ d^2 := by
        intro hbad
        have h := separatedBalls (sepOfMem hsep hz ha hza) hbad hc
        simp [geometry_dist_self] at h
      simpa [numberIn, Record.writeSkip, hfar] using hw.pack.2.2 z hz
  · intro b hb
    exact (List.mem_cons.mp hb).elim (fun h => h.symm ▸ hi) (hw.centresInside b)
  · intro x hx b hb
    exact (List.mem_cons.mp hb).elim (fun h => h.symm ▸ hss x hx) (hw.far x hx b)

/-- All previously recorded sites are far from this unprocessed leaf ball. -/
def Clear (w : Record d) (a : V d) : Prop :=
  ∀ v, dist a v ≤ d^2 →
    (∀ x ∈ w.starts, 20 < dist v x) ∧ ∀ c ∈ w.centres, 20 < dist c v

theorem clearCount {w : Record d} {a : V d} (h : Clear w a) : numberIn w a = 0 := by
  unfold numberIn
  suffices he : (w.centres.filter fun c => dist a c ≤ d^2) = [] by simp [he]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro b hb
  obtain ⟨hb, hba⟩ := List.mem_filter.mp hb
  have hf := (h b (of_decide_eq_true hba)).2 b hb
  simp [geometry_dist_self] at hf

theorem Clear.writeStep {w : Record d} {a b x : V d} {e : Direction d}
    (h : Clear w b) (hab : Separated a b) (hx : dist a x ≤ d^2) :
    Clear (w.writeStep x e) b := by
  intro v hv
  refine ⟨?_, (h v hv).2⟩
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact separatedBalls (separatedSymm hab) hv hx
  · exact (h v hv).1 y hy

theorem Clear.writeSkip {w : Record d} {a b c : V d}
    (h : Clear w b) (hab : Separated a b) (hc : dist a c ≤ d^2) :
    Clear (w.writeSkip c) b := by
  intro v hv
  refine ⟨(h v hv).1, ?_⟩
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact separatedBalls hab hc hv
  · exact (h v hv).2 y hy

/-- The remaining walk avoids used starts and centres. Only its exceptional sites
    need to be far from used starts, since only those sites can become centres. -/
def Clean (w : Record d) (f : State d q) (vs : List (V d)) : Prop :=
  ∀ v ∈ vs, v ∉ w.starts ∧ (∀ c ∈ w.centres, 20 < dist c v) ∧
    (Exceptional v f → ∀ x ∈ w.starts, 20 < dist v x)

theorem Clear.clean {w : Record d} {f : State d q} {a : V d} {vs : List (V d)}
    (h : Clear w a) (hv : ∀ v ∈ vs, dist a v ≤ d^2) : Clean w f vs := by
  intro v hm
  obtain ⟨hs, hc⟩ := h v (hv v hm)
  refine ⟨?_, hc, fun _ => hs⟩
  intro hvs
  have hf := hs v hvs
  simp [geometry_dist_self] at hf

theorem ballInside {xs : List (V d)} {a v : V d}
    (hxs : ∀ a ∈ xs, dist (zero d) a + d^2 < N) (ha : a ∈ xs)
    (hv : dist a v ≤ d^2) : dist (zero d) v < N := by
  have ht := geometry_dist_triangle (zero d) a v
  have hi := hxs a ha
  omega

def Future (w : Record d) (todo : List (V d)) (f : State d q) : Prop :=
  w.tests f ∧ Coherent f ∧ ∀ a ∈ todo, Cross a (d^2) f

structure Trace (w : Record d) (a u : V d) (n : Nat) (f : State d q)
    (vs : List (V d)) (y : V d) : Prop where
  walk : Walk f u vs y
  nodup : (vs ++ [y]).Nodup
  radius : n ≤ dist u y
  inside : ∀ v ∈ vs ++ [y], dist a v ≤ d^2
  colour : ∀ v ∈ vs ++ [y], (f v).1.val = 0
  clean : Clean w f (vs ++ [y])

def Active (w : Record d) (a u : V d) (n : Nat) (todo : List (V d))
    (f : State d q) : Prop :=
  Future w todo f ∧ (0 < n → ∃ vs y, Trace w a u n f vs y)

/-- The current leaf can spend at most its remaining local distance in additional centres. -/
structure Ready (xs todo : List (V d)) (N : Nat) (w : Record d) (a : V d)
    (n : Nat) : Prop where
  valid : Valid xs N w
  clear : ∀ b ∈ todo, Clear w b
  room : numberIn w a + n ≤ d^2

theorem activeStart {w : Record d} {a : V d} {todo : List (V d)} {f : State d q}
    (hc : Clear w a) (h : Future w (a :: todo) f) : Active w a a (d^2) todo f := by
  have hx := h.2.2 a (by simp)
  obtain ⟨vs, y, hw, hn, hy, hi, _⟩ := simpleWalk hx
  exact ⟨⟨h.1, h.2.1, fun b hb => h.2.2 b (List.mem_cons_of_mem _ hb)⟩,
    fun _ => ⟨vs, y, hw, hn, by omega, hi, walkColor hw h.2.1 hx.1, hc.clean hi⟩⟩

theorem activeStep {xs todo : List (V d)} {a u : V d} {n : Nat}
    {w : Record d} {f : State d q}
    (hxs : ∀ a ∈ xs, dist (zero d) a + d^2 < N) (ha : a ∈ xs)
    (htodo : ∀ b ∈ todo, Separated a b) (hr : Ready xs todo N w a (n+1))
    (hf : Active w a u (n+1) todo f)
    (hnear : ∀ vs y, Trace w a u (n+1) f vs y →
      ¬ ∃ c ∈ vs ++ [y], Exceptional c f ∧ dist c u ≤ 20) :
    ∃ e ∈ directions d, Ready xs todo N (w.writeStep u e) a n ∧
      Active (w.writeStep u e) a (directionStep u e) n todo f := by
  obtain ⟨vs, y, ht⟩ := hf.2 (by omega)
  have hnot := hnear vs y ht
  cases vs with
  | nil =>
    have he : u = y := ht.walk
    have h := ht.radius
    subst y
    simp [geometry_dist_self] at h
  | cons z zs =>
    obtain ⟨rfl, v, hv, htail⟩ := ht.walk
    obtain ⟨e, rfl, he⟩ := adjDirection hv
    have huz : z ∈ z :: zs ++ [y] := by simp
    have hvm := walkStart htail
    have hvt : directionStep z e ∈ z :: zs ++ [y] := List.mem_cons_of_mem _ hvm
    have hzi := ht.inside z huz
    obtain ⟨hzu, hzf, _⟩ := ht.clean z huz
    have hn : ¬ Exceptional z f := fun hz =>
      hnot ⟨z, huz, hz, by simp [geometry_dist_self]⟩
    have hw := hr.valid.writeStep hzu (ht.clean _ hvt).1
      (ballInside hxs ha hzi) (ballInside hxs ha (ht.inside _ hvt)) hzf
    refine ⟨e, memDirections e, ⟨hw, fun b hb => (hr.clear b hb).writeStep (htodo b hb) hzi,
      ?_⟩, ⟨⟨testStep hf.1.1 (ht.colour z huz) hn he, hf.1.2⟩, ?_⟩⟩
    · have := hr.room
      change numberIn w a + n ≤ d^2
      omega
    · intro _
      have hnd := List.nodup_cons.mp ht.nodup
      have hdist := geometry_dist_triangle z (directionStep z e) y
      have hstep := directionDist z z e
      rw [geometry_dist_self] at hstep
      have hrad := ht.radius
      refine ⟨zs, y, htail, hnd.2, by omega,
        fun b hb => ht.inside b (List.mem_cons_of_mem _ hb),
        fun b hb => ht.colour b (List.mem_cons_of_mem _ hb), ?_⟩
      intro b hb
      obtain ⟨hbs, hbc, hbf⟩ := ht.clean b (List.mem_cons_of_mem _ hb)
      refine ⟨?_, hbc, ?_⟩
      · intro hmem
        exact (List.mem_cons.mp hmem).elim
          (fun h => hnd.1 (h ▸ hb)) hbs
      · intro hex p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact Nat.lt_of_not_ge (fun h => hnot ⟨b, List.mem_cons_of_mem _ hb, hex, h⟩)
        · exact hbf hex p hp

theorem activeSkip {xs todo : List (V d)} {a u : V d} {n : Nat}
    {w : Record d} {f : State d q}
    (hxs : ∀ a ∈ xs, dist (zero d) a + d^2 < N) (hsep : xs.Pairwise Separated)
    (ha : a ∈ xs) (htodo : ∀ b ∈ todo, Separated a b)
    (hr : Ready xs todo N w a (n+1)) (hf : Future w todo f)
    {vs : List (V d)} {y c : V d} (ht : Trace w a u (n+1) f vs y)
    (hc : c ∈ vs ++ [y]) (hex : Exceptional c f) (hcu : dist c u ≤ 20)
    {pairs : List (V d × V d)}
    (hcover : ∀ c v, dist c u ≤ 20 → dist c v ≤ 21 → (c, v) ∈ pairs) :
    ∃ p ∈ pairs, Ready xs todo N (w.writeSkip p.1) a (n-40) ∧
      Active (w.writeSkip p.1) a p.2 (n-40) todo f := by
  have hca := ht.inside c hc
  obtain ⟨_, hcs, hss⟩ := ht.clean c hc
  have hroom := hr.room
  have hcap : numberIn w a < d^2 := by omega
  have hw := hr.valid.writeSkip hsep ha hca (ballInside hxs ha hca) hcap hcs (hss hex)
  have hready : Ready xs todo N (w.writeSkip c) a (n-40) := by
    refine ⟨hw, fun b hb => (hr.clear b hb).writeSkip (htodo b hb) hca, ?_⟩
    rw [numberInSkip hca]
    omega
  have hfuture : Future (w.writeSkip c) todo f := ⟨testSkip hf.1 hex, hf.2⟩
  have huc := distSymm c u
  by_cases hy : dist c y ≤ 20
  · have hdist := geometry_dist_triangle u c y
    have hrad := ht.radius
    exact ⟨(c,y), hcover c y hcu (by omega), hready, hfuture, by omega⟩
  · obtain ⟨v, ts, hv, hsub, hcv, hfar⟩ :=
      lastExit ht.walk (Nat.lt_of_not_ge hy) ⟨u, walkStart ht.walk, hcu⟩
    have huv := geometry_dist_triangle u c v
    have hvy := geometry_dist_triangle u v y
    have hrad := ht.radius
    refine ⟨(c,v), hcover c v hcu hcv, hready, hfuture, fun _ => ?_⟩
    refine ⟨ts, y, hv, hsub.nodup ht.nodup, by change n-40 ≤ dist v y; omega,
      fun b hb => ht.inside b (hsub.subset hb), fun b hb => ht.colour b (hsub.subset hb), ?_⟩
    intro b hb
    obtain ⟨hs, hc', hx⟩ := ht.clean b (hsub.subset hb)
    refine ⟨hs, ?_, hx⟩
    intro p hp
    exact (List.mem_cons.mp hp).elim (fun he => he.symm ▸ hfar b hb) (hc' p)

theorem weaken {xs : List (V d)} {r a b : Nat} {E F : Event d q}
    (h : Search d q (Terminal d q N xs) r a b E) (hFE : ∀ f, F f → E f) :
    Search d q (Terminal d q N xs) r a b F := by
  cases h with
  | stop ht =>
    obtain ⟨ss, bs, hs, hb, hp, hn, hi, hj, hf, es, he, hne, hcu, htests⟩ := ht
    exact .stop ⟨ss, bs, hs, hb, hp, hn, hi, hj, hf, es, he, hne, hcu,
      fun f h => htests f (hFE f h)⟩
  | fork short skip hs hk hcover hshort hskip =>
    exact .fork short skip hs hk (fun f hf => hcover f (hFE f hf)) hshort hskip

noncomputable def eligible {α : Type} (xs : List α) (P : α → Prop) (E : α → Event d q) :
    List (Event d q) :=
  (xs.filter fun l => @decide (P l) (Classical.propDecidable _)).map E

theorem eligibleLength {α : Type} (xs : List α) (P : α → Prop) (E : α → Event d q) :
    (eligible xs P E).length ≤ xs.length := by
  unfold eligible
  rw [List.length_map]
  exact List.length_filter_le _ _

theorem eligibleMem {α : Type} {xs : List α} {P : α → Prop} {E : α → Event d q} {F : Event d q} :
    F ∈ eligible xs P E ↔ ∃ l ∈ xs, P l ∧ E l = F := by
  simp [eligible, List.mem_map, List.mem_filter, and_assoc]

/-- Finish the active leaf, then continue with the remaining leaves. The global
    distance can reach zero first because a skip can spend up to 41 units at once. -/
theorem searchActive {xs todo : List (V d)} {a : V d} (hd : 0 < d)
    (hxs : ∀ b ∈ xs, dist (zero d) b + d^2 < N) (hsep : xs.Pairwise Separated)
    (ha : a ∈ xs) (htodo : ∀ b ∈ todo, Separated a b)
    (next : ∀ w : Record d, Valid xs N w → (∀ b ∈ todo, Clear w b) →
      ∀ r ≤ d^2 * todo.length,
      Search d q (Terminal d q N xs) r w.starts.length w.centres.length (Future w todo))
    (n : Nat) : ∀ (w : Record d) (u : V d) (r : Nat), r ≤ n + d^2 * todo.length →
      Ready xs todo N w a n →
      Search d q (Terminal d q N xs) r w.starts.length w.centres.length (Active w a u n todo) := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro w u r hr hready
    cases n with
    | zero =>
      exact weaken (next w hready.valid hready.clear r (by simpa using hr)) (fun _ hf => hf.1)
    | succ n =>
      cases r with
      | zero =>
        exact .stop (hready.valid.terminal (fun _ hf => hf.1.1))
      | succ r =>
        let okStep (e : Direction d) := Ready xs todo N (w.writeStep u e) a n
        let stepEvent (e : Direction d) : Event d q := Active (w.writeStep u e) a (directionStep u e) n todo
        let okSkip (p : V d × V d) := Ready xs todo N (w.writeSkip p.1) a (n-40)
        let skipEvent (p : V d × V d) : Event d q := Active (w.writeSkip p.1) a p.2 (n-40) todo
        let short := eligible (directions d) okStep stepEvent
        obtain ⟨pairs, hpairs, hcover⟩ := skipChoices hd u
        let skip := eligible pairs okSkip skipEvent
        refine .fork short skip ?_ ?_ ?_ ?_ ?_
        · exact Nat.le_trans (eligibleLength _ _ _) (Nat.le_of_eq directionsLength)
        · exact Nat.le_trans (eligibleLength _ _ _) hpairs
        · intro f hf
          by_cases hnear : ∃ vs y, Trace w a u (n+1) f vs y ∧
              ∃ c ∈ vs ++ [y], Exceptional c f ∧ dist c u ≤ 20
          · obtain ⟨vs, y, ht, c, hc, hex, hcu⟩ := hnear
            obtain ⟨p, hp, hr', hf'⟩ :=
              activeSkip hxs hsep ha htodo hready hf.1 ht hc hex hcu hcover
            exact ⟨skipEvent p, List.mem_append_right _ (eligibleMem.mpr ⟨p, hp, hr', rfl⟩), hf'⟩
          · obtain ⟨e, he, hr', hf'⟩ := activeStep hxs ha htodo hready hf
              (fun vs y ht hn => hnear ⟨vs, y, ht, hn⟩)
            exact ⟨stepEvent e, List.mem_append_left _ (eligibleMem.mpr ⟨e, he, hr', rfl⟩), hf'⟩
        · intro F hF
          obtain ⟨e, _, he, rfl⟩ := eligibleMem.mp hF
          exact ih n (by omega) (w.writeStep u e) (directionStep u e) r (by omega) he
        · intro F hF
          obtain ⟨p, _, hp, rfl⟩ := eligibleMem.mp hF
          exact ih (n-40) (by omega) (w.writeSkip p.1) p.2 (r-40) (by omega) hp

theorem searchLeaves {xs : List (V d)} (hd : 0 < d)
    (hxs : ∀ b ∈ xs, dist (zero d) b + d^2 < N) (hsep : xs.Pairwise Separated)
    (todo : List (V d)) (hsub : ∀ b ∈ todo, b ∈ xs) (htsep : todo.Pairwise Separated)
    (w : Record d) (hw : Valid xs N w) (hclear : ∀ b ∈ todo, Clear w b)
    (r : Nat) (hr : r ≤ d^2 * todo.length) :
    Search d q (Terminal d q N xs) r w.starts.length w.centres.length (Future w todo) := by
  induction todo generalizing w r with
  | nil =>
    have hzero : r = 0 := by simpa using hr
    subst r
    exact .stop (hw.terminal (fun _ hf => hf.1))
  | cons a todo ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp htsep
    have ha := hsub a (by simp)
    have hc := hclear a (by simp)
    have hb : r ≤ d^2 + d^2 * todo.length := by
      simpa [List.length_cons, Nat.mul_add, Nat.add_comm] using hr
    refine weaken (searchActive hd hxs hsep ha hhead ?_ (d^2) w a r hb
      ⟨hw, fun b hb => hclear b (List.mem_cons_of_mem _ hb), by rw [clearCount hc]; simp⟩)
      (fun _ hf => activeStart hc hf)
    intro w hw hc r hr
    exact ih (fun b hb => hsub b (List.mem_cons_of_mem _ hb)) htail w hw hc r hr

end Describe
end Potts

namespace Potts

theorem descriptions {d q k N : Nat} (hd : 1000000000 ≤ d) (hN : 2 * R d k < N) :
    Descriptions d q k N := by
  intro xs hx
  have hd' : 11 ≤ d^2 := by
    have h := Nat.pow_le_pow_left (show 4 ≤ d by omega) 2
    omega
  have hsep := Describe.leavesSeparated hd' hx
  have hxs : ∀ a ∈ xs, dist (zero d) a + d^2 < N := by
    intro a ha
    have := Describe.leavesRadius hx a ha
    omega
  let w : Describe.Record d := ⟨[], [], []⟩
  have hclear : ∀ b ∈ xs, Describe.Clear w b := by
    intro b hb v hv
    simp [w]
  refine Describe.weaken (Describe.searchLeaves (by omega) hxs hsep xs (fun _ h => h)
    hsep w (Describe.validEmpty xs N) hclear _ (Nat.le_refl _)) ?_
  intro f hf
  exact ⟨by simp [w, Describe.Record.tests, Tests], hf⟩

#print axioms descriptions

end Potts
