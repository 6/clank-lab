import Main
open Std Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast
namespace Cage.Transport
variable {K : Type} [Field K] {U V : Type}

def agg (l : List U) (f : U → K) := (l.map f).sum

theorem add (l : List U) (f g : U → K) :
    agg l (fun x => f x + g x) = agg l f + agg l g := by
  induction l with
  | nil => simp [agg]; grind
  | cons u l ih =>
    simp only [agg,List.map_cons,List.sum_cons] at *
    grind

theorem zero (l : List U) : agg l (fun _ => (0 : K)) = 0 := by
  induction l <;> simp [agg] at * <;> grind

theorem transpose (l : List U) (s : List V) (f : U → V → K) :
    agg l (fun u => agg s (f u)) = agg s (fun v => agg l (fun u => f u v)) := by
  induction l with
  | nil =>
    change 0 = agg s (fun _ => (0 : K))
    rw [zero]
  | cons u l ih =>
    change agg s (f u) + agg l _ = agg s (fun v => f u v + agg l (fun w => f w v))
    rw [add,ih]

variable [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

theorem cancel (l : List U) (f : U → U → K) (h : ∀ i j, f i j = -f j i) :
    agg l (fun i => agg l (f i)) = 0 := by
  have sum := add l (fun i => agg l (f i)) (fun i => agg l (fun j => f j i))
  have z : (fun i => agg l (f i) + agg l (fun j => f j i)) = fun _ => 0 := by
    funext i
    rw [← add]
    have e : (fun j => f i j + f j i) = fun _ => 0 := by
      funext j
      rw [h i j]; grind
    rw [e,zero]
  rw [z,zero,← transpose l l f] at sum
  grind

section
omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

theorem constant (l : List U) (a : K) : agg l (fun _ => a) = (l.length : K) * a := by
  induction l with
  | nil => simp [agg]; grind
  | cons x l ih =>
    simp only [agg,List.map_cons,List.sum_cons,List.length_cons] at *
    grind

theorem atom [DecidableEq U] (l : List U) (hl : l.Nodup) (a : K) (x : U) :
    agg l (fun u => if u = x then a else 0) = if x ∈ l then a else 0 := by
  induction l with
  | nil => simp [agg]
  | cons y l ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hl
    change (if y = x then a else 0) + agg l _ = _
    rw [ih hd]
    grind

theorem occupied {n : Nat} (s : List (Fin n)) (hs : s.Nodup) (a : K) :
    agg (List.finRange n) (fun i => if i ∈ s then a else 0) = (s.length : K) * a := by
  have e := transpose s (List.finRange n) (fun i j => if i = j then a else 0)
  simp only [atom s hs] at e
  rw [← e]
  have h : (fun i => agg (List.finRange n) (fun j => if i = j then a else 0)) =
      fun _ => a := by
    funext i
    simp only [eq_comm (a := i),atom _ (List.nodup_finRange n), List.mem_finRange, ↓reduceIte]
  rw [h,constant]

theorem sub {l s : List U} (h : s ∈ powers l) : s.Sublist l := by
  induction l generalizing s with
  | nil => simp [powers] at h; simp [h]
  | cons a l ih =>
    simp only [powers,List.mem_append,List.mem_map] at h
    rcases h with h|⟨t,ht,rfl⟩
    · exact List.Sublist.cons a (ih h)
    · exact List.Sublist.cons_cons a (ih ht)

def sets {n : Nat} (G : Graph n) :=
  (powers (List.finRange n)).filter (fun s =>
    s.all fun i => s.all fun j => !(G.adj i j))

theorem distinct {n : Nat} (G : Graph n) (s : List (Fin n)) (hs : s ∈ sets G) :
    s.Nodup := (sub (List.mem_filter.mp hs).1).nodup (List.nodup_finRange n)

theorem scale (l : List U) (a : K) (f : U → K) :
    agg l (fun u => a*f u) = a*agg l f := by
  induction l with
  | nil => simp [agg]; grind
  | cons x l ih =>
    simp only [agg,List.map_cons,List.sum_cons] at *
    grind

end

variable {n : Nat}

def root (x A B : K) (f : List (Fin n) → Fin n → Fin n → K)
    (v : Fin n) (s : List (Fin n)) :=
  x^s.length * (3*A + (if v ∈ s then -(3*B) else 0) + agg (List.finRange n) (f s v))

theorem sum_roots (x A B : K) (f : List (Fin n) → Fin n → Fin n → K)
    (hf : ∀ s i j, f s i j = -f s j i) (s : List (Fin n)) (hs : s.Nodup) :
    agg (List.finRange n) (fun v => root x A B f v s) =
      (3*(n : K)*A)*x^s.length + (-(3*B))*((s.length : K)*x^s.length) := by
  unfold root
  rw [scale,add,cancel _ _ (hf s),add,constant,occupied _ hs,List.length_finRange]
  grind

def parts (G : Graph n) (x : K) := ((sizes G).map (fun k => x^k)).sum
def mass (G : Graph n) (x : K) := ((sizes G).map (fun (k : Nat) => (k : K)*x^k)).sum
def cageZ (x : K) := (tc.zipIdx.map (fun (c,k) => (c : K)*x^k)).sum
def cageM (x : K) := (tc.zipIdx.map (fun (c,k) => (k : K)*(c : K)*x^k)).sum

theorem sum_sets (G : Graph n) (x A B : K) (f : List (Fin n) → Fin n → Fin n → K)
    (hf : ∀ s i j, f s i j = -f s j i) :
    agg (List.finRange n) (fun v => agg (sets G) (root x A B f v)) =
      3*((n : K)*A*parts G x - B*mass G x) := by
  rw [transpose]
  have change_order :
      agg (sets G) (fun s => agg (List.finRange n) (fun v => root x A B f v s)) =
      agg (sets G) (fun s => (3*(n : K)*A)*x^s.length + (-(3*B))*((s.length : K)*x^s.length)) := by
    unfold agg
    exact congrArg List.sum (List.map_congr_left fun s hs => sum_roots x A B f hf s (distinct G s hs))
  rw [change_order,add,scale]
  rw [scale]
  unfold parts mass sizes
  rw [List.map_map,List.map_map]
  simp only [Function.comp_def,agg,sets]
  grind

theorem transport (G : Graph n) (x A B : K) (f : List (Fin n) → Fin n → Fin n → K)
    (hf : ∀ s i j, f s i j = -f s j i)
    (t : Table K) (localSum : (t.rows.map (total t)).sum =
      agg (List.finRange n) (fun v => agg (sets G) (root x A B f v)))
    (hz : 0 < cageZ x) (ratio : 30*cageZ x*A = B*cageM x)
    (den : 10*cageZ x*t.scale = B) :
    (t.rows.map (total t)).sum = t.scale * gap G x := by
  rw [localSum,sum_sets G x A B f hf]
  change _ = t.scale * ((n : K)*parts G x*cageM x - 30*cageZ x*mass G x)
  have h : cageZ x * (3*((n : K)*A*parts G x - B*mass G x) -
      t.scale * ((n : K)*parts G x*cageM x - 30*cageZ x*mass G x)) = 0 := by grind
  grind

#print axioms transport
end Cage.Transport
