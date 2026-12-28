import Challenge

/-!
A coordinated schedule in physical time from a feasible static comparison.
A walk can repeat an arc. We charge capacity once per occurrence.
-/
namespace Routing
open Traffic Finset
noncomputable section

/-- A coordinated flow has the same empty queues and delays, with the source
free to vary its rate up to the bound. One unit leaves and arrives by T. -/
def feasible (G : Network) (T : ℝ) : Prop :=
  0 ≤ T ∧ ∃ (A B : G.Curves) (S : ℝ → ℝ), queues G A B ∧
    S 0 = 0 ∧ (∀ x y, 0 ≤ x → x ≤ y →
      0 ≤ S y - S x ∧ S y - S x ≤ G.rate * (y - x)) ∧
    S T = 1 ∧ (∀ t, T ≤ t → S t = 1) ∧
    (∀ t, 0 ≤ t → ∀ v, v ≠ G.dst →
      (∑ e, ((if G.tail e = v then A e t else 0) -
             (if G.head e = v then B e t else 0))) =
        if v = G.src then S t else 0) ∧
    (∑ e, if G.head e = G.dst then B e T else 0) = 1

namespace Repetition
variable {G : Network}

/-- Outgoing and incoming quantities may be sampled at different times. -/
def net (G : Network) (f g : G.E → ℝ) (v : G.V) : ℝ :=
  ∑ e, ((if G.tail e = v then f e else 0) - (if G.head e = v then g e else 0))

theorem net_add (G : Network) (f g f' g' : G.E → ℝ) (v : G.V) :
    net G (fun i => f i + f' i) (fun i => g i + g' i) v =
    net G f g v + net G f' g' v := by
  unfold net
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  split_ifs <;> ring

theorem net_scale (G : Network) (b : ℝ) (f g : G.E → ℝ) (v : G.V) :
    net G (fun i => b * f i) (fun i => b * g i) v = b * net G f g v := by
  unfold net
  rw [mul_sum]
  apply sum_congr rfl
  intro e _
  split_ifs <;> ring

def single {ι : Type} [DecidableEq ι] (e : ι) (b : ℝ) (i : ι) : ℝ := if i = e then b else 0

theorem net_single (G : Network) (e : G.E) (a b : ℝ) (v : G.V) :
    net G (single e a) (single e b) v =
    (if v = G.tail e then a else 0) - (if v = G.head e then b else 0) := by
  unfold net
  rw [sum_eq_single e]
  · simp [single, eq_comm]
  · intro i _ hi
    simp [single, hi]
  · simp

def cost (G : Network) (f : G.E → ℝ) : ℝ := ∑ e, G.delay e * f e

theorem cost_nn {f : G.E → ℝ} (hf : ∀ e, 0 ≤ f e) : 0 ≤ cost G f :=
  sum_nonneg (fun e _ => mul_nonneg (G.delayNN e) (hf e))

theorem cost_step (G : Network) (m : G.E → ℝ) (e : G.E) :
    cost G (fun i => m i + single e 1 i) = cost G m + G.delay e := by
  simp [cost, mul_add, sum_add_distrib, single, mul_ite]

/-- Counts of traversals along an s-to-v walk on the positive support. -/
inductive Walk (G : Network) (f : G.E → ℝ) : G.V → (G.E → ℝ) → Prop
  | start : Walk G f G.src (fun _ => 0)
  | step {e : G.E} {m : G.E → ℝ} : Walk G f (G.tail e) m → 0 < f e →
      Walk G f (G.head e) (fun i => m i + single e 1 i)

variable {f m : G.E → ℝ} {v : G.V}

theorem Walk.counts (h : Walk G f v m) :
    ∀ i, 0 ≤ m i ∧ (0 < m i → 0 < f i) := by
  induction h with
  | start => simp
  | @step e m _ he ih =>
    intro i
    by_cases hi : i = e
    · subst i
      exact ⟨add_nonneg (ih e).1 (by simp [single]), fun _ => he⟩
    · simpa [single, hi] using ih i

theorem Walk.div (h : Walk G f v m) (w : G.V) :
    net G m m w = (if w = G.src then 1 else 0) - (if w = v then 1 else 0) := by
  induction h with
  | start => simp [net]
  | step _ _ ih =>
    rw [net_add, ih, net_single]
    ring


/-- A positive value forces a positive walk to the sink by summing net
outflow over all vertices reachable from the source. -/
theorem walk_exists {F : ℝ} (hF : 0 < F) (hf : ∀ i, 0 ≤ f i)
    (hd : ∀ v, net G f f v = G.flux F v) : ∃ m, Walk G f G.dst m := by
  classical
  by_contra h
  let U := univ.filter (fun v => ∃ m, Walk G f v m)
  have hs : G.src ∈ U := mem_filter.mpr ⟨mem_univ _, _, .start⟩
  have ht : G.dst ∉ U := fun e => h (mem_filter.mp e).2
  have he : ∑ v ∈ U, net G f f v = F := by
    rw [sum_eq_single_of_mem G.src hs]
    · simp [hd, Network.flux, G.distinct]
    · intro w hw hw'
      have hwt : w ≠ G.dst := ne_of_mem_of_not_mem hw ht
      simp [hd, Network.flux, hw', hwt]
  apply hF.not_ge
  rw [← he]
  unfold net
  rw [sum_comm]
  apply sum_nonpos
  intro e _
  rw [sum_sub_distrib]
  simp only [sum_ite_eq]
  by_cases htail : G.tail e ∈ U
  · by_cases hp : 0 < f e
    · obtain ⟨m, hm⟩ := (mem_filter.mp htail).2
      have he' : G.head e ∈ U := mem_filter.mpr ⟨mem_univ _, _, Walk.step hm hp⟩
      simp [htail, he']
    · simp [(hf e).antisymm (le_of_not_gt hp) |>.symm]
  · split_ifs <;> first | contradiction | linarith [hf e]


/-- A cumulative volume curve, extended by zero at all negative times. -/
structure Bound (a : ℝ) (X : ℝ → ℝ) : Prop where
  zero : ∀ t, t ≤ 0 → X t = 0
  inc : ∀ x y, x ≤ y → 0 ≤ X y - X x ∧ X y - X x ≤ a * (y - x)

variable {a b : ℝ} {X Y : ℝ → ℝ}

theorem Bound.add (hx : Bound a X) (hy : Bound b Y) : Bound (a + b) (fun t => X t + Y t) := by
  constructor
  · intro t ht
    simp [hx.zero t ht, hy.zero t ht]
  · intro x y h
    obtain ⟨h1, h2⟩ := hx.inc x y h
    obtain ⟨h3, h4⟩ := hy.inc x y h
    constructor <;> linarith

theorem Bound.scale (hx : Bound a X) (hb : 0 ≤ b) : Bound (b * a) (fun t => b * X t) := by
  constructor
  · intro t ht
    simp [hx.zero t ht]
  · intro x y h
    rw [← mul_sub, mul_assoc]
    exact ⟨mul_nonneg hb (hx.inc x y h).1, mul_le_mul_of_nonneg_left (hx.inc x y h).2 hb⟩

theorem Bound.shift (hx : Bound a X) (hb : 0 ≤ b) : Bound a (fun t => X (t - b)) := by
  constructor
  · intro t ht
    exact hx.zero _ (sub_nonpos.mpr (ht.trans hb))
  · intro x y h
    simpa using hx.inc (x-b) (y-b) (sub_le_sub_right h b)

theorem Bound.weaken (hx : Bound a X) (hb : a ≤ b) : Bound b X :=
  ⟨hx.zero, fun x y h => ⟨(hx.inc x y h).1, (hx.inc x y h).2.trans
    (mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr h))⟩⟩

theorem Bound.empty (ha : 0 ≤ a) : Bound a (fun _ => 0) := by
  refine ⟨fun _ _ => rfl, fun x y h => ?_⟩
  rw [sub_self]
  exact ⟨le_rfl, mul_nonneg ha (sub_nonneg.mpr h)⟩

/-- Send at constant rate a for the interval from zero to l. -/
def pulse (a l t : ℝ) := a * min l (max 0 t)

theorem pulse_bound (ha : 0 ≤ a) (hl : 0 ≤ b) : Bound a (pulse a b) := by
  constructor
  · intro t ht
    simp [pulse, max_eq_left ht, min_eq_right hl]
  · intro x y h
    unfold pulse
    rw [← mul_sub]
    refine ⟨mul_nonneg ha (sub_nonneg.mpr (min_le_min_left _ (max_le_max_left _ h))), ?_⟩
    apply mul_le_mul_of_nonneg_left _ ha
    simp only [min_def, max_def]
    split_ifs <;> linarith

def transit (G : Network) (X : G.Curves) (v : G.V) (t : ℝ) :=
  net G (fun i => X i t) (fun i => X i (t - G.delay i)) v

theorem transit_add (G : Network) (X Y : G.Curves) (v : G.V) (t : ℝ) :
    transit G (fun i x => X i x + Y i x) v t = transit G X v t + transit G Y v t :=
  net_add G _ _ _ _ _

/-- Send a single pulse along one walk. Transit times add. At intermediate
vertices the exit pulse of one arc cancels the entrance pulse of the next. -/
theorem Walk.send (h : Walk G f v m) (ha : 0 ≤ a) (hl : 0 ≤ b) :
    ∃ X : G.Curves, (∀ i, Bound (a * m i) (X i)) ∧ ∀ w t,
      transit G X w t = (if w = G.src then pulse a b t else 0) -
        (if w = v then pulse a b (t - cost G m) else 0) := by
  induction h with
  | start =>
    refine ⟨fun _ _ => 0, fun i => Bound.empty (by simp), ?_⟩
    intro w t
    simp [transit, net, cost]
  | @step e m h _ ih =>
    obtain ⟨X, hX, hnet⟩ := ih
    let Y : G.Curves := fun i t => single e (pulse a b (t - cost G m)) i
    have hY (i : G.E) : Bound (a * single e 1 i) (Y i) := by
      by_cases hi : i = e
      · subst i
        simpa [Y, single] using (pulse_bound ha hl).shift (cost_nn (G := G) (fun j =>
          (h.counts j).1))
      · simpa [Y, single, hi] using Bound.empty (a := 0) le_rfl
    refine ⟨fun i t => X i t + Y i t, ?_, ?_⟩
    · intro i
      rw [mul_add]
      exact (hX i).add (hY i)
    · intro w t
      have he : (fun i => Y i (t - G.delay i)) =
          single e (pulse a b (t - (cost G m + G.delay e))) := by
        funext i
        by_cases hi : i = e
        · subst i
          simp [Y, single, sub_sub, add_comm]
        · simp [Y, single, hi]
      rw [transit_add, hnet, cost_step]
      unfold transit
      rw [he]
      change _ + net G (single e _) (single e _) w = _
      rw [net_single]
      ring


/-- A schedule before scaling. The sent volume S stops increasing by the
deadline T and all of it arrives by T. A static circulation may be unused. -/
def produces (G : Network) (T F : ℝ) (f : G.E → ℝ) : Prop :=
  ∃ (X : G.Curves) (S : ℝ → ℝ),
    (∀ i, Bound (f i) (X i)) ∧ Bound F S ∧ (∀ t, T ≤ t → S t = S T) ∧
    (∀ w, w ≠ G.dst → ∀ t, transit G X w t = if w = G.src then S t else 0) ∧
    transit G X G.dst T = -S T ∧ T * F - cost G f ≤ S T

variable {T F : ℝ}

theorem produce_zero (T : ℝ) (hf : ∀ i, 0 ≤ f i) :
    produces G T 0 f := by
  refine ⟨fun _ _ => 0, fun _ => 0, fun i => Bound.empty (hf i), Bound.empty le_rfl,
    fun _ _ => rfl, ?_, ?_, ?_⟩
  · simp [transit, net]
  · simp [transit, net]
  · simpa using cost_nn (G := G) hf

/-- Run a walk at rate a up to time T minus its delay. It may be too long
even for one traversal, in which case the pulse has duration zero. -/
theorem produce_walk (h : Walk G f G.dst m) (ha : 0 ≤ a) :
    produces G T a (fun i => a * m i) := by
  let d := cost G m
  let l := max 0 (T - d)
  have hd : 0 ≤ d := cost_nn (G := G) (fun i => (h.counts i).1)
  obtain ⟨X, hX, hnet⟩ := h.send ha (show 0 ≤ l from le_max_left _ _)
  have hp (t : ℝ) (ht : T ≤ t) : pulse a l t = a * l := by
    have hl : l ≤ max 0 t := max_le_max_left _ ((sub_le_self _ hd).trans ht)
    simp [pulse, min_eq_left hl]
  refine ⟨X, pulse a l, hX, pulse_bound ha (le_max_left _ _),
    fun t ht => (hp t ht).trans (hp T le_rfl).symm, ?_, ?_, ?_⟩
  · intro w hw t
    simp [hnet, hw]
  · rw [hnet, hp T le_rfl]
    simp [G.distinct.symm, pulse, l, d]
  · have hc : cost G (fun i => a * m i) = a * d := by
      unfold d cost
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    rw [hp T le_rfl, hc]
    have hl : T-d ≤ l := le_max_right _ _
    linarith only [mul_le_mul_of_nonneg_left hl ha]

theorem produces.add {g : G.E → ℝ} (h : produces G T F f) (k : produces G T a g) :
    produces G T (F + a) (fun i => f i + g i) := by
  obtain ⟨X, S, hX, hS, hs, hv, ht, hc⟩ := h
  obtain ⟨Y, R, hY, hR, hr, hw, hu, hd⟩ := k
  refine ⟨fun i t => X i t + Y i t, fun t => S t + R t, fun i => (hX i).add (hY i),
    hS.add hR, fun t h' => congrArg₂ (· + ·) (hs t h') (hr t h'), ?_, ?_, ?_⟩
  · intro w h' t
    rw [transit_add, hv w h', hw w h']
    split_ifs <;> simp
  · rw [transit_add, ht, hu, neg_add]
  · have he : cost G (fun i => f i + g i) = cost G f + cost G g := by
      simp [cost, mul_add, sum_add_distrib]
    rw [he]
    linarith only [hc, hd]

def support (G : Network) (f : G.E → ℝ) := univ.filter fun i => 0 < f i

/-- Subtract the bottleneck rate per traversal, capped at the static
flow value. Either we finish or at least one positive edge disappears. -/
theorem bottleneck (h : Walk G f G.dst m) (hF : 0 < F) (hf : ∀ i, 0 ≤ f i) :
    ∃ a, 0 < a ∧ a ≤ F ∧ (∀ i, a * m i ≤ f i) ∧
      (a = F ∨ (support G (fun i => f i - a * m i)).card < (support G f).card) := by
  have hne : (support G m).Nonempty := by
    by_contra hn
    have hz (i : G.E) : m i = 0 := (le_of_not_gt fun hi =>
      hn ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩).antisymm (h.counts i).1
    have hs := h.div G.src
    simp [net, hz, G.distinct] at hs
  obtain ⟨e, he, hmin⟩ := exists_min_image (support G m) (fun i => f i / m i) hne
  have he' := (mem_filter.mp he).2
  let a := min F (f e / m e)
  have ha : 0 < a := lt_min hF (div_pos ((h.counts e).2 he') he')
  refine ⟨a, ha, min_le_left _ _, ?_, ?_⟩
  · intro i
    rcases (h.counts i).1.eq_or_lt with hi|hi
    · rw [← hi, mul_zero]; exact hf i
    · apply (le_div_iff₀ hi).mp
      exact (min_le_right _ _).trans (hmin i (mem_filter.mpr ⟨mem_univ _, hi⟩))
  · by_cases hle : F ≤ f e / m e
    · exact .inl (min_eq_left hle)
    right
    apply card_lt_card
    constructor
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _, (mul_nonneg ha.le (h.counts i).1).trans_lt
        (sub_pos.mp (mem_filter.mp hi).2)⟩
    · intro hin
      have hpos := (mem_filter.mp (hin (mem_filter.mpr
        ⟨mem_univ e, (h.counts e).2 he'⟩))).2
      simp [a, min_eq_right (le_of_not_ge hle), div_mul_cancel₀ _ he'.ne'] at hpos


theorem produce (T : ℝ) (hF : 0 ≤ F) (hf : ∀ i, 0 ≤ f i)
    (hd : ∀ w, net G f f w = G.flux F w) : produces G T F f := by
  induction hn : (support G f).card using Nat.strong_induction_on generalizing f F with
  | h n ih =>
    rcases hF.eq_or_lt with hF|hF
    · subst F; exact produce_zero T hf
    obtain ⟨m, hm⟩ := walk_exists hF hf hd
    obtain ⟨a, ha, haF, ham, hlt⟩ := bottleneck hm hF hf
    let g := fun i => f i - a * m i
    have hg : ∀ i, 0 ≤ g i := fun i => sub_nonneg.mpr (ham i)
    have he : (fun i => g i + a * m i) = f := by
      funext i
      exact sub_add_cancel _ _
    have hres : produces G T (F-a) g := by
      rcases hlt with hlt|hlt
      · rw [hlt, sub_self]
        exact produce_zero T hg
      · have hdiv (w : G.V) : net G g g w = G.flux (F-a) w := by
          have eq := net_add G g g (fun i => a * m i) (fun i => a * m i) w
          rw [he, hd, net_scale, hm.div] at eq
          unfold Network.flux at eq ⊢
          split_ifs at eq ⊢ <;> linarith
        exact ih _ (hlt.trans_eq hn) (sub_nonneg.mpr haF) hg hdiv rfl
    have hsum := hres.add (produce_walk hm ha.le)
    rwa [he, sub_add_cancel] at hsum

/-- No queue forms along these walks. For an entrance curve of slope at most
capacity, the service minimum is attained at the right endpoint. -/
theorem empty_queues {X : G.Curves} (hx : ∀ e, Bound (G.cap e) (X e)) :
    queues G X (fun e t => X e (t - G.delay e)) := by
  have hcum (e : G.E) {Z : ℝ → ℝ} (hz : Bound (G.cap e) Z) : cumulative Z :=
    ⟨hz.zero 0 le_rfl, G.cap e, (G.capPos e).le, fun x y _ hxy => hz.inc x y hxy⟩
  intro e
  refine ⟨hcum e (hx e), hcum e ((hx e).shift (G.delayNN e)),
    fun t _ ht => (hx e).zero _ (sub_nonpos.mpr ht), ?_⟩
  intro t ht
  simp only [add_sub_cancel_right]
  refine ⟨?_, t, ht, le_rfl, by simp⟩
  intro a _ ha
  linarith only [(hx e).inc a t ha |>.2]

end Repetition
open Repetition


variable {G : Network} {T H : ℝ}

theorem repeat_flow {F : ℝ} {f : G.E → ℝ} (hT : 0 ≤ T)
    (hF : 0 ≤ F) (hFu : F ≤ G.rate) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ G.cap i)
    (hd : ∀ v, G.div f v = G.flux F v) (hc : 1 ≤ T * F - cost G f) :
    feasible G T := by
  obtain ⟨X, S, hX, hS, hs, hv, ht, hvol⟩ :=
    produce (G := G) T hF (fun i => (hf i).1) hd
  have h1 := hc.trans hvol
  have hpos := zero_lt_one.trans_le h1
  let b := (S T)⁻¹
  have hb : 0 ≤ b := inv_nonneg.mpr hpos.le
  have hle : b ≤ 1 := inv_le_one_of_one_le₀ h1
  have he : b * S T = 1 := inv_mul_cancel₀ hpos.ne'
  let A : G.Curves := fun e t => b * X e t
  have cap (e : G.E) : Bound (G.cap e) (A e) :=
    ((hX e).scale hb).weaken ((mul_le_of_le_one_left (hf e).1 hle).trans (hf e).2)
  have rate := (hS.scale hb).weaken ((mul_le_of_le_one_left hF hle).trans hFu)
  have hnet (v : G.V) (t : ℝ) : transit G A v t = b * transit G X v t :=
    net_scale G b (fun e => X e t) (fun e => X e (t - G.delay e)) v
  refine ⟨hT, A, fun e t => A e (t - G.delay e), fun t => b * S t, empty_queues cap,
    rate.zero _ le_rfl, fun x y _ hxy => rate.inc x y hxy, he, ?_, ?_, ?_⟩
  · intro t ht'
    simp only [hs t ht', he]
  · intro t _ w hw
    change transit G A w t = _
    rw [hnet, hv w hw]
    split_ifs <;> simp
  · have eq := hnet G.dst T
    rw [ht, mul_neg, he] at eq
    simpa [transit, net, G.noLeave] using eq

theorem faster (h : benchmark G H) : ∃ T, feasible G T ∧ T < H := by
  obtain ⟨F, f, hF, hFu, hf, hd, hcost⟩ := h
  change 1 < H * F - cost G f at hcost
  have hc := cost_nn (G := G) (fun i => (hf i).1)
  have hp : 0 < F := hF.lt_of_ne (by intro he; rw [← he, mul_zero] at hcost; linarith)
  let T := (1 + cost G f) / F
  have he : T * F = 1 + cost G f := div_mul_cancel₀ _ hp.ne'
  exact ⟨T, repeat_flow (div_nonneg (by linarith) hF) hF hFu hf hd (by linarith),
    (div_lt_iff₀ hp).mpr (by linarith)⟩

end
end Routing
