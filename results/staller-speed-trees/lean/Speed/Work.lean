import Speed.Game
open T

-- Cost in list positions scanned, with at least one unit per scan.
def slots (ds : List Nat) := max 1 ds.length

def gWork : Nat → List Nat → Nat
  | 0, ds => slots ds
  | k+1, ds => slots ds + gWork k (pay (2^k) ds)

def lWork : Nat → List Nat → Nat
  | 0, _ => 0
  | k+1, ds => gWork k ds +
    if greedy k ds then lWork k ds else slots ds + lWork k (pay (2^k) ds)

def pWork (k : Nat) (ds : List Nat) :=
  gWork k ds + if greedy k ds then lWork k ds else 0

theorem paySlots (h : Nat) (ds : List Nat) : slots (pay h ds) = slots ds := by
  by_cases e : ds = []
  · subst ds; rfl
  have eq := (largestOK ds e).1.length_eq
  simp only [List.length_cons] at eq
  simp only [slots,pay,List.length_cons,eq]

theorem gCost (k : Nat) (ds : List Nat) : gWork k ds = (k+1)*slots ds := by
  induction k generalizing ds with
  | zero => simp [gWork]
  | succ k ih => rw [gWork,ih,paySlots,Nat.succ_mul (k+1),Nat.add_comm]

theorem lCost (k : Nat) (ds : List Nat) : lWork k ds ≤ k*(k+1)*slots ds := by
  induction k generalizing ds with
  | zero => simp [lWork]
  | succ k ih =>
    have a := ih ds
    have b := ih (pay (2^k) ds)
    rw [paySlots] at b
    have eq : (k+1)*(k+1+1) = k*(k+1)+(k+1)+(k+1) := by
      rw [Nat.mul_succ (k+1),Nat.succ_mul k]
    rw [lWork,gCost,eq,Nat.add_mul (k*(k+1)+(k+1)),Nat.add_mul (k*(k+1))]
    have l : slots ds ≤ (k+1)*slots ds := by rw [Nat.succ_mul]; omega
    split <;> omega

def unitCost (k : Nat) := (k+1)*(k+1)

theorem pCost (k : Nat) (ds : List Nat) : pWork k ds ≤ unitCost k * slots ds := by
  rw [pWork,gCost,unitCost,Nat.succ_mul k (k+1),Nat.add_mul (k*(k+1))]
  have := lCost k ds
  split <;> omega

-- Count every price call, even on choices which short-circuit evaluation may skip.
mutual
def childWork (k : Nat) : Host → Nat
  | .leaf => 0
  | .more a bs => childWork k a + choiceWork k bs
def choiceWork (k : Nat) : Choices → Nat
  | .nil => 0
  | .cons b bs => childWork k b + localWork k b + choiceWork k bs
def localWork (k : Nat) (h : Host) : Nat :=
  match demands k h with
  | none => 0
  | some ds => pWork k ds
end

def degree : Host → Nat
  | .leaf => 0
  | .more a _ => degree a + 1

theorem demandLength (k : Nat) (h : Host) :
    ∀ ds, demands k h = some ds → ds.length = degree h := by
  induction h using Host.rec (motive_2 := fun _ => True) with
  | nil | cons => trivial
  | leaf => simp [demands,degree]
  | more a bs ia _ =>
    intro ds eq
    cases ha : demands k a <;> cases hb : best k bs <;>
      simp [demands,ha,hb] at eq
    subst ds
    rw [List.length_cons,degree,ia _ ha]

theorem localCost (k : Nat) (h : Host) : localWork k h ≤ unitCost k * (degree h + 1) := by
  rw [localWork]
  split
  · exact Nat.zero_le _
  · rename_i ds e
    apply Nat.le_trans (pCost k ds)
    apply Nat.mul_le_mul_left
    rw [slots,demandLength k h ds e]
    omega

theorem vertexCost (k : Nat) (t : T) :
    childWork k (black t) + unitCost k * (degree (black t)+1) ≤ unitCost k * (edges t+1) ∧
    choiceWork k (white t) ≤ unitCost k * edges t := by
  induction t with
  | tip => simp [childWork,choiceWork,degree,black,white,edges]
  | add a b ia ib =>
    have := localCost k (black b)
    simp only [black,white,edges,childWork,choiceWork,degree,Nat.mul_add,Nat.mul_one] at *
    omega

-- The two functions that call each other, together.
abbrev works (k : Nat) : (Host → Nat) × (Choices → Nat) := (childWork k, choiceWork k)

def totalWork (k : Nat) (roots : List T) :=
  (roots.map fun t => (works k).1 (black t) + localWork k (black t)).sum

theorem sumBound (k n : Nat) (roots : List T) (h : ∀ t ∈ roots, edges t = n) :
    totalWork k roots ≤ roots.length * (unitCost k * (n+1)) := by
  induction roots with
  | nil => simp [totalWork]
  | cons a as ih =>
    have l := (vertexCost k a).1
    rw [h a (by simp)] at l
    have := localCost k (black a)
    have p := ih (fun t ht => h t (by simp [ht]))
    rw [List.length_cons,Nat.succ_mul]
    simp only [totalWork,List.map_cons,List.sum_cons] at *
    omega

def scans (t : T) (k : Nat) := totalWork (min k (edges t)) (orientations t id)

theorem polynomial (t : T) (k : Nat) :
    scans t k ≤ (edges t+1)*(((min k (edges t)+1)*(min k (edges t)+1))*(edges t+1)) := by
  have h : ∀ r ∈ orientations t id, edges r = edges t := by
    intro r hr
    obtain ⟨v,rfl⟩ := (enumerates ..).mp hr
    exact sizeFocus v id 0 (fun _ => rfl)
  have b := sumBound (min k (edges t)) _ _ h
  rw [lengths] at b
  exact b

