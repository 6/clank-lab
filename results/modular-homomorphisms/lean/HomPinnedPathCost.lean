import HomPinnedPathQuery
import HomOperational
namespace HomHardness.Blocks.PinnedPathMachine
open BipartiteInput GeneralPathEncoding Serialize

theorem loopCost_const (c k : ℕ) : loopCost (fun _ => c) k=1+k*(c+1) := by
  induction k with
  | zero => simp [loopCost]
  | succ k ih => rw [loopCost,ih]; ring

theorem fillWork_eq (v : PinnedPath.Reg → ℕ) (cs : List PinnedPath.Reg) (w : Word) :
    PinnedPath.fillWork v cs w=(w.length+7)*value v cs+2*cs.length+2 := by
  rw [PinnedPath.fillWork,loopCost_const]; ring

theorem pinsWork_eq (n l r e a d : ℕ) :
    PinnedPath.pinsWork n l r e a d=8*n*e+(a+17)*l+(d+17)*r+2*n+16 := by
  simp only [PinnedPath.pinsWork,fillWork_eq,value,PinnedPath.vals,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,List.map_replicate,List.sum_replicate,List.length_cons,
    List.length_nil,List.length_replicate,unary,List.length_append,List.length_replicate,Nat.add_zero]
  ring

theorem parseWork_bound (es : List (ℕ × ℕ)) (M : ℕ)
    (h : ∀ z ∈ es, z.1 ≤ M ∧ z.2 ≤ M) :
    PinnedPath.parseWork es ≤ 1+es.length*(32*M+29) := by
  induction es with
  | nil => simp [PinnedPath.parseWork]
  | cons z zs ih =>
    have hz := h z (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [PinnedPath.parseWork,List.length_cons]
    nlinarith

theorem pathPairs_bound (g : BipartiteInput) (n : ℕ) :
    ∀ z ∈ pathPairs g n, z.1 ≤ N g n ∧ z.2 ≤ N g n := by
  intro z hz
  simp only [pathPairs,List.mem_flatten,List.mem_reverse] at hz
  obtain ⟨ls,hls,hz⟩ := hz
  obtain ⟨e,rfl⟩ := List.mem_ofFn.mp hls
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
  exact ⟨Nat.le_of_lt (Fin.isLt _),Nat.le_of_lt (Fin.isLt _)⟩

theorem postWork_bound (g : BipartiteInput) (n a d : ℕ) :
    PinnedPath.postWork n g.left g.right (edges g).length a d (pathPairs g n) ≤
      30*(g.left+g.right)^2+(a+67)*g.left+(d+67)*g.right+
      28*n*(edges g).length+15*(edges g).length+10*n+50+
      (n+1)*(edges g).length*(32*(N g n)+29) := by
  have hp := parseWork_bound (pathPairs g n) (N g n) (pathPairs_bound g n)
  rw [pathPairs_length] at hp
  have hl := loopCost_bound (fun k => 10*(g.left+g.right)+20*k+24)
    (g.left+g.right) (30*(g.left+g.right)+24) (by intro k hk; dsimp; omega)
  unfold PinnedPath.postWork PinnedPath.leavesWork PinnedPath.headersWork
  rw [pinsWork_eq]
  nlinarith
def postPoly (n a d t : ℕ) :=
  30*t^2+(a+67)*t+(d+67)*t+28*n*t+15*t+10*n+50+
    (n+1)*t*(32*((n+2)*t)+29)
def scanPoly (n t : ℕ) :=
  14+t*(5*(2*(t+1))+21+PathMatrix.unit n (2*(t+1)))
def coefA (n : ℕ) := 40+20*(n+1)*(n+4)+32*(n+1)*(n+2)
def coefB (n a d : ℕ) := a+d+214+57*n+26*(n+1)*(n+4)
def coefC (n : ℕ) := 10*n+64
def coefficient (n a d : ℕ) := coefA n+coefB n a d+coefC n

theorem input_bounds (g : BipartiteInput) :
    g.left+g.right ≤ g.encode.length ∧ (edges g).length ≤ g.encode.length := by
  have h := EdgeStream.encoded_length g
  rw [EdgeStream.matrix_length] at h
  have he := edges_length_le g
  omega

theorem post_polynomial (g : BipartiteInput) (n a d : ℕ) :
    PinnedPath.postWork n g.left g.right (edges g).length a d (pathPairs g n) ≤
      postPoly n a d g.encode.length := by
  obtain ⟨hs,he⟩ := input_bounds g
  have hl : g.left ≤ g.encode.length := by omega
  have hr : g.right ≤ g.encode.length := by omega
  have hN : N g n ≤ (n+2)*g.encode.length := by
    unfold N
    have hh := Nat.mul_le_mul_right n he
    nlinarith
  apply (postWork_bound g n a d).trans
  unfold postPoly
  gcongr; omega

theorem work_polynomial (g : BipartiteInput) (n a d : ℕ) :
    work n a d g+1 ≤ coefficient n a d*(1+g.encode.length)^2 := by
  have hs := PathMatrix.machine_work_bound n g
  change scanWork n g+1 ≤ scanPoly n g.encode.length at hs
  have hp := post_polynomial g n a d
  have hpoly : scanPoly n g.encode.length+postPoly n a d g.encode.length =
      coefA n*g.encode.length^2+coefB n a d*g.encode.length+coefC n := by
    unfold scanPoly postPoly PathMatrix.unit coefA coefB coefC
    ring
  have ht : g.encode.length ≤ (1+g.encode.length)^2 := by nlinarith
  have ht2 : g.encode.length^2 ≤ (1+g.encode.length)^2 := by nlinarith
  have h1 : 1 ≤ (1+g.encode.length)^2 := by nlinarith
  have hA := Nat.mul_le_mul_left (coefA n) ht2
  have hB := Nat.mul_le_mul_left (coefB n a d) ht
  have hC := Nat.mul_le_mul_left (coefC n) h1
  unfold work coefficient
  nlinarith

theorem polyWordMap {h : ℕ} (n : ℕ) (a d : Fin h) :
    PolyWordMap BipartiteInput.encode (fun q => q.encode [()])
      (fun g => outputQuery g n a d) := by
  refine ⟨machine n a.val d.val,coefficient n a.val d.val,2,?_⟩
  intro g
  have hb := work_polynomial g n a.val d.val
  have hx := Machine.execute_mono (machine n a.val d.val) (fun _ => none)
    (work n a.val d.val g+1)
    (coefficient n a.val d.val*(1+g.encode.length)^2-(work n a.val d.val g+1))
    g.encode _ (machine_query n a d g)
  simpa only [Nat.add_sub_of_le hb] using hx
open HomTransfer HomRelCode HomExplicitSAT HomPathQueries
local instance : Fintype simpleGraphSignature.Symbol := inferInstanceAs (Fintype Unit)
theorem output_value {h : ℕ} (g : BipartiteInput)
    (H : SimpleGraph (Fin h)) [DecidableRel H.Adj] (p : ℕ) (hH : H.IsAcyclic)
    (bad : ∀ r, List (Row simpleGraphSignature r h)) (hbad : target bad = simpleGraphRelations H)
    {a b c d : Fin h} (hL : H.Adj a b) (hR : H.Adj c d) (q : H.Walk b c)
    (hp : ((q.cons hL).concat hR).IsPath)
    (hdeg : ∀ z ∈ q.support, (H.degree z : ZMod p) = 1) :
    (pinnedProblem [()] bad p).value (outputQuery g (q.length+1) a d) =
      weightedBIS p ((H.degree a : ZMod p)-1) ((H.degree d : ZMod p)-1) g := by
  change Nat.card (PinnedHom (source (fun _ => (outputRows g (q.length+1)).map pairRow))
    (target bad) (pinValue (fixAt g (q.length+1) a d))) % p = _
  rw [hbad,outputRows_source]
  change Nat.card (PinnedHom (source (encoded g (q.length+1) a d).query.rows)
    (simpleGraphRelations H) (pinValue (encoded g (q.length+1) a d).fixAt)) % p = _
  rw [Nat.card_congr (encodedEquiv g (q.length+1) H a d)]
  exact answer_eq_weightedBIS g H p hH hL hR q hp hdeg

#print axioms machine_query
#print axioms output_value
#print axioms work_polynomial
#print axioms polyWordMap
end HomHardness.Blocks.PinnedPathMachine
