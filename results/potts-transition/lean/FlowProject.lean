import Std

namespace Potts
namespace Network

variable {α ε : Type}

def grad (a b : ε → α) (p : α → Rat) (e : ε) := p (b e) - p (a e)

def dot (es : List ε) (u v : ε → Rat) := (es.map fun e => u e * v e).sum

private def combine (u : α → Rat) (c : Rat) (v : α → Rat) : α → Rat :=
  fun i => u i + c * v i

private theorem grad_combine (a b : ε → α) (u v : α → Rat) (c : Rat) :
    grad a b (combine u c v) = combine (grad a b u) c (grad a b v) := by
  funext e
  unfold grad combine
  grind

private theorem dot_comm (es : List ε) (u v : ε → Rat) :
    dot es u v = dot es v u := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [dot, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Rat.mul_comm (u e) (v e)]

private theorem dot_combine_left (es : List ε) (u v t : ε → Rat) (c : Rat) :
    dot es (combine u c v) t = dot es u t + c * dot es v t := by
  induction es with
  | nil =>
    change 0 = 0 + c * 0
    grind
  | cons e es ih =>
    simp only [dot, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    unfold combine
    grind

private theorem dot_combine_right (es : List ε) (t u v : ε → Rat) (c : Rat) :
    dot es t (combine u c v) = dot es t u + c * dot es t v := by
  rw [dot_comm es t (combine u c v), dot_combine_left, dot_comm es u t, dot_comm es v t]

private theorem dot_congr_right (es : List ε) (t u v : ε → Rat)
    (h : ∀ e ∈ es, u e = v e) : dot es t u = dot es t v := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have htail := ih fun i hi => h i (List.mem_cons_of_mem e hi)
    simp only [dot, List.map_cons, List.sum_cons] at htail ⊢
    rw [h e List.mem_cons_self, htail]

private theorem dot_zero_right (es : List ε) (u : ε → Rat) :
    dot es u (fun _ => 0) = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change u e * 0 + dot es u (fun _ => 0) = 0
    rw [Rat.mul_zero, Rat.zero_add, ih]

private theorem square_nonneg (x : Rat) : 0 ≤ x * x := by
  rcases Rat.le_total (a := 0) (b := x) with hx | hx
  · exact Rat.mul_nonneg hx hx
  · have hneg : 0 ≤ -x := by grind
    have hsq := Rat.mul_nonneg hneg hneg
    grind

private theorem dot_nonneg (es : List ε) (u : ε → Rat) : 0 ≤ dot es u u := by
  induction es with
  | nil =>
    change (0 : Rat) ≤ 0
    decide
  | cons e es ih =>
    change 0 ≤ u e * u e + dot es u u
    exact Rat.add_nonneg (square_nonneg (u e)) ih

private theorem eq_zero_on_edges (es : List ε) (u : ε → Rat)
    (h : dot es u u = 0) : ∀ e ∈ es, u e = 0 := by
  induction es with
  | nil => simp
  | cons e es ih =>
    change u e * u e + dot es u u = 0 at h
    have hs := square_nonneg (u e)
    have ht := dot_nonneg es u
    have hz : u e * u e = 0 ∧ dot es u u = 0 := by grind
    intro i hi
    rcases List.mem_cons.mp hi with he | he
    · subst i
      exact (Rat.mul_eq_zero.mp hz.1).elim id id
    · exact ih hz.2 i he

-- Each cons adds an arbitrary rational multiple of its head generator.
private def Span (gs : List (α → Rat)) (p : α → Rat) : Prop :=
  match gs with
  | [] => p = fun _ => 0
  | g :: gs => ∃ q, Span gs q ∧ ∃ c, p = combine q c g

private theorem span_zero (gs : List (α → Rat)) : Span gs (fun _ => 0) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    refine ⟨fun _ => 0, ih, 0, ?_⟩
    funext i
    unfold combine
    grind

private theorem span_head (g : α → Rat) (gs : List (α → Rat)) : Span (g :: gs) g := by
  refine ⟨fun _ => 0, span_zero gs, 1, ?_⟩
  funext i
  unfold combine
  grind

private theorem span_weaken {gs : List (α → Rat)} {p : α → Rat}
    (g : α → Rat) (hp : Span gs p) : Span (g :: gs) p := by
  refine ⟨p, hp, 0, ?_⟩
  funext i
  unfold combine
  grind

private theorem span_combine {gs : List (α → Rat)} {u v : α → Rat}
    (hu : Span gs u) (hv : Span gs v) (c : Rat) : Span gs (combine u c v) := by
  induction gs generalizing u v with
  | nil =>
    change u = (fun _ => 0) at hu
    change v = (fun _ => 0) at hv
    subst u
    subst v
    change combine (fun _ => 0) c (fun _ => 0) = (fun _ => 0)
    funext i
    unfold combine
    grind
  | cons g gs ih =>
    obtain ⟨u₀, hu₀, s, rfl⟩ := hu
    obtain ⟨v₀, hv₀, t, rfl⟩ := hv
    refine ⟨combine u₀ c v₀, ih hu₀ hv₀, s + c * t, ?_⟩
    funext i
    unfold combine
    grind

private theorem project_span (es : List ε) (a b : ε → α)
    (gs : List (α → Rat)) (w : ε → Rat) :
    ∃ p, Span gs p ∧
      ∀ x, Span gs x → dot es (grad a b p) (grad a b x) = dot es w (grad a b x) := by
  induction gs generalizing w with
  | nil =>
    refine ⟨fun _ => 0, rfl, ?_⟩
    intro x hx
    change x = (fun _ => 0) at hx
    subst x
    have hzero : grad a b (fun _ => 0) = (fun _ => 0) := by
      funext e
      change (0 : Rat) - 0 = 0
      grind
    rw [hzero, dot_zero_right, dot_zero_right]
  | cons g gs ih =>
    obtain ⟨p, hp, p_spec⟩ := ih w
    obtain ⟨q, hq, q_spec⟩ := ih (grad a b g)
    -- Subtract the old projection of g to get a direction orthogonal to the old span.
    let d := combine g (-1) q
    have d_mem : Span (g :: gs) d :=
      span_combine (span_head g gs) (span_weaken g hq) (-1)
    have d_grad : grad a b d = combine (grad a b g) (-1) (grad a b q) :=
      grad_combine a b g q (-1)
    have d_orthogonal (x : α → Rat) (hx : Span gs x) :
        dot es (grad a b d) (grad a b x) = 0 := by
      rw [d_grad, dot_combine_left, q_spec x hx]
      grind
    have d_test : dot es (grad a b d) (grad a b d) = dot es (grad a b d) (grad a b g) := by
      calc
        _ = dot es (grad a b d) (combine (grad a b g) (-1) (grad a b q)) :=
          congrArg (dot es (grad a b d)) d_grad
        _ = _ := by
          rw [dot_combine_right, d_orthogonal q hq]
          grind
    -- Project the residual of w onto the new direction.
    let r := combine w (-1) (grad a b p)
    let c := if dot es (grad a b d) (grad a b d) = 0 then 0
      else dot es r (grad a b d) / dot es (grad a b d) (grad a b d)
    have c_test : c * dot es (grad a b d) (grad a b g) = dot es r (grad a b d) := by
      rw [← d_test]
      by_cases hd : dot es (grad a b d) (grad a b d) = 0
      · rw [hd, Rat.mul_zero, dot_congr_right es r _ (fun _ => 0)
          (eq_zero_on_edges es _ hd), dot_zero_right]
      · rw [show c = _ from ite_eq_right hd, Rat.div_mul_cancel hd]
    have r_orthogonal : dot es r (grad a b q) = 0 := by
      change dot es (combine w (-1) (grad a b p)) (grad a b q) = 0
      rw [dot_combine_left, p_spec q hq]
      grind
    have r_test : dot es r (grad a b d) =
        dot es w (grad a b g) - dot es (grad a b p) (grad a b g) := by
      rw [d_grad, dot_combine_right, r_orthogonal]
      change dot es (combine w (-1) (grad a b p)) (grad a b g) + (-1) * 0 = _
      rw [dot_combine_left]
      grind
    refine ⟨combine p c d, span_combine (span_weaken g hp) d_mem c, ?_⟩
    have old_test (x : α → Rat) (hx : Span gs x) :
        dot es (grad a b (combine p c d)) (grad a b x) = dot es w (grad a b x) := by
      rw [grad_combine, dot_combine_left, d_orthogonal x hx, p_spec x hx]
      grind
    have new_test :
        dot es (grad a b (combine p c d)) (grad a b g) = dot es w (grad a b g) := by
      rw [grad_combine, dot_combine_left, c_test, r_test]
      grind
    rintro x ⟨y, hy, t, rfl⟩
    rw [grad_combine a b y g t, dot_combine_right, dot_combine_right, old_test y hy, new_test]

private noncomputable def indicator (z y : α) : Rat := by
  classical
  exact if y = z then 1 else 0

-- The coefficient at the head corrects its value and preserves agreement elsewhere.
private theorem span_interpolates (vs : List α) (x : α → Rat) :
    ∃ q, Span (vs.map indicator) q ∧ ∀ y ∈ vs, q y = x y := by
  induction vs with
  | nil => exact ⟨fun _ => 0, rfl, by simp⟩
  | cons z vs ih =>
    obtain ⟨q, hq, agrees⟩ := ih
    let c := x z - q z
    refine ⟨combine q c (indicator z), ⟨q, hq, c, rfl⟩, ?_⟩
    intro y hy
    by_cases hyz : y = z
    · subst y
      simp only [combine, indicator, c]
      grind
    · have hy' : y ∈ vs := (List.mem_cons.mp hy).resolve_left hyz
      simp only [combine, indicator, ite_eq_right hyz]
      rw [agrees y hy']
      grind

theorem project (es : List ε) (a b : ε → α) (w : ε → Rat) :
    ∃ p : α → Rat, dot es (grad a b p) (grad a b p) ≤ dot es w w ∧
      ∀ x : α → Rat, dot es (grad a b p) (grad a b x) = dot es w (grad a b x) := by
  let vs := es.map a ++ es.map b
  obtain ⟨p, _, p_spec⟩ := project_span es a b (vs.map indicator) w
  have orthogonal (x : α → Rat) :
      dot es (grad a b p) (grad a b x) = dot es w (grad a b x) := by
    obtain ⟨q, hq, agrees⟩ := span_interpolates vs x
    have edge_agrees (e : ε) (he : e ∈ es) : grad a b q e = grad a b x e := by
      have ha : a e ∈ vs := List.mem_append_left _ (List.mem_map_of_mem (f := a) he)
      have hb : b e ∈ vs := List.mem_append_right _ (List.mem_map_of_mem (f := b) he)
      unfold grad
      rw [agrees (a e) ha, agrees (b e) hb]
    rw [← dot_congr_right es (grad a b p) _ _ edge_agrees,
      ← dot_congr_right es w _ _ edge_agrees]
    exact p_spec q hq
  refine ⟨p, ?_, orthogonal⟩
  let v := grad a b p
  have self_test : dot es v v = dot es w v := orthogonal p
  have hs : 0 ≤ dot es (combine w (-1) v) (combine w (-1) v) :=
    dot_nonneg es (combine w (-1) v)
  rw [dot_combine_left, dot_combine_right, dot_combine_right,
    ← dot_comm es w v, ← self_test] at hs
  change dot es v v ≤ dot es w w
  grind

end Network
end Potts
