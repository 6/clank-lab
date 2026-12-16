import World
import Edges
import Counting
import Deletion
import Tilt

/- Reduce the path field to finite local laws
   and a purely combinatorial covering by path descriptions. -/
namespace Potts
variable {d q N k : Nat} {t : Odds}

def Terminal (d q N : Nat) (xs : List (V d)) (a b : Nat) (F : Event d q) : Prop :=
  ∃ ss bs : List (V d), ss.length = a ∧ bs.length = b ∧ Pack xs bs ∧ ss.Nodup ∧
    (∀ x ∈ ss, dist (zero d) x < N) ∧ (∀ z ∈ bs, dist (zero d) z < N) ∧
    (∀ x ∈ ss, ∀ z ∈ bs, 20 < dist z x) ∧
    ∃ es : List (V d × Fin d), es.length = a ∧ es.Nodup ∧
      (∀ e ∈ es, e.1 ∈ cube d N) ∧
      ∀ f, F f → Tests ss bs f ∧ ∀ e ∈ es, (f e.1).2 e.2 = true

def Descriptions (d q : Nat) (k N : Nat) : Prop :=
  ∀ xs, Leaves (zero d) k xs →
    Search d q (Terminal d q N xs) (d^2 * xs.length) 0 0
      (fun f => (∀ x y, Path f x y → (f x).1 = (f y).1) ∧
        ∀ x ∈ xs, Cross x (d^2) f)

private theorem spinOnly (ss bs : List (V d)) :
    ∀ f g : State d q, (∀ x, (f x).1 = (g x).1) → Tests ss bs f → Tests ss bs g := by
  intro f g h
  unfold Tests Exceptional
  simp only [h, imp_self]

/- Specialize the budget only after counting. -/
def PackedAt (d q : Nat) (t : Odds) (k N D M : Nat) :=
  ∀ xs bs, Leaves (zero d) k xs → Pack xs bs →
    D^bs.length * mass d q t N (fun f => ∀ b ∈ bs, Exceptional b f)
      ≤ M

theorem terminalBoundAt {D M : Nat} (hc : SiteBound d q t N) (hb : BondPrice d q t N)
    {xs : List (V d)}
    (hs : ∀ bs, Pack xs bs → D^bs.length * mass d q t N (fun f => ∀ b ∈ bs, Exceptional b f)
      ≤ M)
    (a b : Nat) (F : Event d q) (h : Terminal d q N xs a b F) :
    (100*(2*d))^a * D^b * mass d q t N F ≤
      99^a * M := by
  obtain ⟨ss,bs,ha,hb',hp,hn,hx',hz,hfar,es,he,hne,hcu,hF⟩ := h
  have hh := deleteTestsAt hc hn hx' hz hfar (hs bs hp)
  rw [ha, hb'] at hh
  have he' := hb es (Tests ss bs) hne hcu (spinOnly ss bs)
  rw [he] at he'
  have hf := Nat.le_trans (Nat.mul_le_mul_left ((t.u+t.v)^a)
    (eventBound (t := t) (N := N) (fun f _ _ => hF f))) he'
  let A := (100*(2*d))^a * D^b
  apply Nat.le_of_mul_le_mul_left (c := (t.u+t.v)^a) _ (Nat.pow_pos (by have := t.hu; omega))
  refine Nat.le_trans ?_ (Nat.le_trans (Nat.mul_le_mul_left A hf) (Nat.le_trans ?_ (Nat.le_trans hh ?_)))
  · unfold A
    apply Nat.le_of_eq
    ac_rfl
  · unfold A
    rw [Nat.mul_assoc 100 2 d, Nat.mul_pow (100*(2*d)) t.u]
    apply Nat.le_of_eq
    ac_rfl
  · rw [Nat.mul_pow]
    apply Nat.le_of_eq
    ac_rfl

theorem terminalBound (hc : SiteBound d q t N) (hb : BondPrice d q t N)
    (hs : Sparse d q t k N) {xs : List (V d)} (hx : Leaves (zero d) k xs)
    (a b : Nat) (F : Event d q) (h : Terminal d q N xs a b F) :
    (100*(2*d))^a * (2^(d/125000))^b * mass d q t N F ≤
      99^a * mass d q t N (fun _ => True) :=
  terminalBoundAt hc hb (hs xs · hx) a b F h

theorem pathsAt {D M : Nat} (hd : 1000000000 ≤ d) (hp : SkipFits d D)
    (hc : SiteBound d q t N)
    (hb : BondPrice d q t N) (hs : PackedAt d q t k N D M) (h : Descriptions d q k N) :
    ∀ xs, Leaves (zero d) k xs →
      (2^(d^2/1000))^xs.length *
        mass d q t N (fun f => ∀ x ∈ xs, Cross x (d^2) f) ≤ M := by
  intro xs hx
  have H := countSearchAt (by omega) hp (terminalBoundAt hc hb (hs xs · hx)) (h xs hx)
  simp only [Nat.pow_zero, Nat.mul_one] at H
  have h' := Nat.pow_le_pow_left (tiltLong (d^2)) xs.length
  rw [Nat.mul_pow, ← Nat.pow_mul 999, ← Nat.pow_mul 1000] at h'
  apply Nat.le_of_mul_le_mul_left (c := 999^(d^2*xs.length)) _ (Nat.pow_pos (by decide))
  rw [← Nat.mul_assoc, Nat.mul_comm (999^_)]
  apply Nat.le_trans _ H
  exact Nat.mul_le_mul h' (eventBound (fun f hw hw' hy => ⟨fun _ _ hp => path_color hw hw' hp,hy⟩))

theorem paths_of_descriptions (hd : 1000000000 ≤ d) (hc : SiteBound d q t N)
    (hb : BondPrice d q t N) (hs : Sparse d q t k N) (h : Descriptions d q k N) :
    AlongLeaves d q t k N :=
  pathsAt hd (fits_of_price (skipCost hd) tiltShort) hc hb hs h
end Potts
