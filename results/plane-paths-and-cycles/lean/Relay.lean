import Rotor
import Grid
import Trace

namespace TwoAnchors
open Letter

def hue (u : Bool) := if u then M else A

def mirror : Letter → Letter
  | O => O
  | A => Z
  | M => M
  | Z => A

/-- Two initial vertices, followed by a target and an anchor in the
    order indicated by u. The test with the anchor is hue u. -/
def Face (u : Bool) (e l r : Letter) : Prop :=
  if u then (fans M e l r).ok else (fans e A l r).ok

def outer (u : Bool) (a : Letter) := if u then MZ a else a = O ∨ a = A
def inner (u : Bool) (a : Letter) := if u then OM a else a = A ∨ a = Z

theorem propagate {u : Bool} {e l r : Letter} (h : Face u e l r) :
    (MZ l → outer u e) ∧ (MZ r → inner u e) ∧ (MZ l → MZ r → e = hue u) := by
  cases u
  · obtain ⟨_, _, _, _, hl, hr, hb, _⟩ := local_rules e A l r h
    exact ⟨hl rfl, hr rfl, hb rfl⟩
  · obtain ⟨_, _, _, _, _, _, _, hb, hl, hr, _⟩ := local_rules M e l r h
    exact ⟨hl rfl, hr rfl, hb rfl⟩

theorem row {u : Bool} {a b : Letter} (ha : inner u a) (hb : outer u b) :
    Row a b := by
  cases u
  · exact Or.inl ⟨ha, hb⟩
  · exact Or.inr ⟨ha, hb⟩

theorem col {v : Bool} {c d : Letter} (hc : outer v c) (hd : inner v d) :
    Column (mirror c) (mirror d) := by
  cases v
  · rcases (show c = O ∨ c = A from hc) with rfl | rfl <;>
      rcases (show d = A ∨ d = Z from hd) with rfl | rfl <;>
      simp [Column, mirror]
  · rcases (show MZ c from hc) with rfl | rfl <;>
      rcases (show OM d from hd) with rfl | rfl <;>
      simp [Column, mirror, OM, AM]

variable {α β : Type} [LinearOrder α] [LinearOrder β]

/-- Column order is dual. The column test is read in that reversed
    order, so that a middle crossed spoke is still M, and a crossed
    spoke to the last vertex in the original order is written A. -/
structure Sector (α β : Type) where
  base : α → α → Letter
  link : α → β → Letter
  r : α → α → β → Letter
  t : β → β → α → Letter

def Sector.eligible (D : Sector α β) (x : α) (y : β) := MZ (D.link x y)
def Sector.atRow (D : Sector α β) (x a : α) (y : β) :=
  mirror (D.r (min x a) (max x a) y)
def Sector.box (D : Sector α β) (i j : α) (y z : β) :=
  fans (D.r i j z) (D.r i j y) (mirror (D.t y z i)) (mirror (D.t y z j))

/-- The crossing test is queried only for strictly increasing pairs. -/
def Sector.cross (D : Sector α β) (e f : α × β) :=
  (D.box e.1 f.1 e.2 f.2).kind = Z

def spokeTest {γ δ : Type} [LinearOrder γ] (r : γ → γ → δ → Letter)
    (i x : γ) (y : δ) : Prop :=
  (i < x ∧ r i x y = A) ∨ (x < i ∧ r x i y = M)

def Sector.spoke (D : Sector α β) (a : α ⊕ β) (e : α × β) :=
  match a with
  | .inl i => spokeTest D.r i e.1 e.2
  | .inr j => spokeTest D.t j e.2 e.1

/-- Conditions on individual five-vertex restrictions only. -/
structure Local (D : Sector α β) (S : Finset α) (T : Finset β) (u : Bool) : Prop where
  rows : ∀ i ∈ S, ∀ j ∈ S, ∀ y ∈ T, i < j → D.base i j = hue u →
    Face u (D.r i j y) (D.link i y) (D.link j y)
  cols : ∀ a ∈ S, ∀ x ∈ S, ∀ y ∈ T, ∀ z ∈ T, y < z →
    ∀ v, side v x a → D.t y z a = hue v →
    Face v (D.t y z x) (D.atRow x a y) (D.atRow x a z)
  square : ∀ i ∈ S, ∀ j ∈ S, ∀ y ∈ T, ∀ z ∈ T, i < j → y < z →
    (D.box i j y z).ok

structure Support (D : Sector α β) (X : Finset α) (Y : Finset β)
    (u v : Bool) (a : α) (F : Finset (α × β)) : Prop where
  rules : Local D X Y u
  hom : Homogeneous X (fun i j => D.base i j = hue u)
  dual : Homogeneous Y (fun y z => D.t y z a = hue v)
  anchor : a ∈ X
  kept : ∀ e ∈ F, e.1 ∈ X ∧ e.2 ∈ Y ∧ D.eligible e.1 e.2 ∧ D.eligible a e.2 ∧ side v e.1 a

variable {D : Sector α β} {X : Finset α} {Y : Finset β} {u v : Bool} {a : α}
    {F : Finset (α × β)} {i j : α} {y z : β}

theorem Support.promote (h : Support D X Y u v a F) {e : α × β} (he : e ∈ F) :
    MZ (D.atRow e.1 a e.2) := by
  obtain ⟨hx, hy, h₁, h₂, h₃⟩ := h.kept e he
  have get (p) (hp : p ∈ X) (q) (hq : q ∈ X) (h' : p < q)
      (pl : D.eligible p e.2) (ql : D.eligible q e.2) :
      D.r p q e.2 = hue u :=
    (propagate (h.rules.rows _ hp _ hq _ hy h' (h.hom _ hp _ hq h'))).2.2 pl ql
  unfold Sector.atRow
  cases v
  · have l : a < e.1 := h₃
    rw [min_eq_right l.le, max_eq_left l.le, get _ h.anchor _ hx l h₂ h₁]
    cases u <;> simp [MZ, hue, mirror]
  · have l : e.1 < a := h₃
    rw [min_eq_left l.le, max_eq_right l.le, get _ hx _ h.anchor l h₁ h₂]
    cases u <;> simp [MZ, hue, mirror]

theorem Support.rowPair (h : Support D X Y u v a F) (hi : i ∈ X) (hj : j ∈ X)
    (hy : y ∈ Y) (hij : i < j) :
    ((i, y) ∈ F → outer u (D.r i j y)) ∧ ((j, y) ∈ F → inner u (D.r i j y)) := by
  have p := propagate (h.rules.rows _ hi _ hj _ hy hij (h.hom _ hi _ hj hij))
  exact ⟨fun e => p.1 (h.kept _ e).2.2.1, fun e => p.2.1 (h.kept _ e).2.2.1⟩

theorem Support.colPair (h : Support D X Y u v a F) (hi : i ∈ X) (hy : y ∈ Y)
    (hz : z ∈ Y) (hyz : y < z) :
    ((i, y) ∈ F → outer v (D.t y z i)) ∧ ((i, z) ∈ F → inner v (D.t y z i)) := by
  have p := h.rules.cols _ h.anchor _ hi _ hy _ hz hyz v
  have q := h.dual _ hy _ hz hyz
  exact ⟨fun e => (propagate (p (h.kept _ e).2.2.2.2 q)).1 (h.promote e),
    fun e => (propagate (p (h.kept _ e).2.2.2.2 q)).2.1 (h.promote e)⟩

theorem Support.nested (h : Support D X Y u v a F) :
    ∀ e ∈ F, ∀ f ∈ F, e.1 < f.1 → e.2 < f.2 → ¬ D.cross e f := by
  rintro ⟨i,y⟩ he ⟨j,z⟩ hf hij hyz
  obtain ⟨hi, hy, _⟩ := h.kept _ he
  obtain ⟨hj, hz, _⟩ := h.kept _ hf
  obtain ⟨_, _, _, _, _, _, _, _, _, _, safe⟩ :=
    local_rules _ _ _ _ (h.rules.square _ hi _ hj _ hy _ hz hij hyz)
  have ha := (h.rowPair hi hj hz hij).2 hf
  have hb := (h.rowPair hi hj hy hij).1 he
  have hc := (h.colPair hi hy hz hyz).1 he
  have hd := (h.colPair hj hy hz hyz).2 hf
  exact safe (row ha hb) (col hc hd)

theorem extreme {γ δ : Type} [LinearOrder γ] {r : γ → γ → δ → Letter}
    {i x : γ} {y : δ} (lo : i < x → inner u (r i x y))
    (hi : x < i → outer u (r x i y))
    (endpt : if u then i ≤ x else x ≤ i) : ¬spokeTest r i x y := by
  rintro (⟨lt, eq⟩ | ⟨lt, eq⟩)
  · cases u
    · exact lt.not_ge endpt
    · have hm : OM (r i x y) := lo lt
      simp [OM, eq] at hm
  · cases u
    · have hm : r x i y = O ∨ r x i y = A := hi lt
      simp [eq] at hm
    · exact lt.not_ge endpt

theorem Support.exposed (h : Support D X Y u v a F) : Exposed F D.spoke u v := by
  rintro ⟨i,y⟩ he ⟨j,z⟩ hf
  obtain ⟨hi, hy, _⟩ := h.kept _ he
  obtain ⟨hj, hz, _⟩ := h.kept _ hf
  constructor
  · exact extreme (r := D.r) (i := i) (x := j) (y := z) (u := u)
      (fun hl => (h.rowPair hi hj hz hl).2 hf)
      (fun hl => (h.rowPair hj hi hz hl).1 hf)
  · exact extreme (r := D.t) (i := y) (x := z) (y := j) (u := v)
      (fun hl => (h.colPair hj hy hz hl).2 hf)
      (fun hl => (h.colPair hj hz hy hl).1 hf)

theorem Local.restrict {S : Finset α} {T : Finset β} (h : Local D S T u)
    (hx : X ⊆ S) (hy : Y ⊆ T) : Local D X Y u := by
  exact ⟨fun i hi j hj y h' => h.rows i (hx hi) j (hx hj) y (hy h'),
    fun a ha x h' y h'' z h''' => h.cols a (hx ha) x (hx h') y (hy h'') z (hy h'''),
    fun i hi j hj y h' z h'' => h.square i (hx hi) j (hx hj) y (hy h') z (hy h'')⟩

def rowOrder (D : Bool → Sector α β) (u : Bool) (i j : α) := (D u).base i j = hue u
def colOrder (D : Bool → Sector α β) (u : Bool) (x : α) (v : Bool) (y z : β) :=
  (D u).t y z x = hue v

def Witness (D : Bool → Sector α β) (S : Finset α) (T : Bool → Finset β)
    (p q : ℕ) : Prop :=
  ∃ (u : Bool) (k : ℕ) (verts : ℕ → α ⊕ β) (edges : ℕ → α × β),
    (∀ i ≤ k, (edges i).1 ∈ S ∧ (edges i).2 ∈ T u) ∧
    PlanePath (D u).cross k verts edges ∧
    (∀ i j, i+2 ≤ j → j ≤ k → (edges i).1 < (edges j).1 ∧ (edges i).2 < (edges j).2) ∧
    (k = p ∨ k = 2*q ∧ Closed (D u).spoke k verts edges)

theorem realize {D : Bool → Sector α β} {S : Finset α} {T : Bool → Finset β}
    {E : Bool → α → β → Prop} {p q : ℕ}
    (locality : ∀ u, Local (D u) S (T u) u)
    (ok : ∀ u x, x ∈ S → ∀ y ∈ T u, E u x y → (D u).eligible x y)
    (grid : Grid S T (rowOrder D) (colOrder D) E p (2*q)) :
    Witness D S T p q := by
  obtain ⟨u, v, a, X, Y, hx, ha, hy, hom, dual, walks⟩ := grid
  obtain ⟨G, ⟨w⟩, kept⟩ := walks u
  have h : Support (D u) X Y u v a G := by
    refine ⟨(locality u).restrict hx hy, hom, dual, ha, ?_⟩
    intro e he
    obtain ⟨hi, hj, pl, pr, hs⟩ := kept _ he
    exact ⟨hi, hj, ok u _ (hx hi) _ (hy hj) pl, ok u _ (hx ha) _ (hy hj) pr, hs⟩
  refine ⟨u, _, w.verts, w.edges, ?_, w.plane h.nested, fun _ _ ij hj => w.nested ij hj, ?_⟩
  · intro i hi
    obtain ⟨h₁, h₂, _⟩ := h.kept _ (w.mem i hi)
    exact ⟨hx h₁, hy h₂⟩
  by_cases eq : u = v
  · exact Or.inl (by simp [steps, eq])
  · have eq' : v = !u := by cases u <;> cases v <;> simp_all
    subst v
    have hh : steps p (2*q) u (!u) = 2*q := by simp [steps]
    right
    refine ⟨hh, ?_⟩
    revert w
    rw [hh]
    exact fun w => w.close h.exposed

#print axioms Support.nested
#print axioms Support.exposed
#print axioms realize

end TwoAnchors
