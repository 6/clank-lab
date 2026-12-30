# Why deleting a spoke suffices

[Challenge.lean](Challenge.lean) states Theorem 1 as `Challenge.fullTwist`.
Its first equivalence is `Spokes.increasing_full_twist_iff` and its
second is `Spokes.full_twist_iff`, both in [Converse.lean](Converse.lean).
Start with the second product. The key step is to put the contribution
of the last strand in a coset where forgetting one generator is injective.
Section 4 explains that step. Sections 1–3 prove that the contribution
really belongs to the coset.

[Spokes.lean](Spokes.lean) defines the word relations, the induction
and the statements it uses. A letter is an index and a sign. The Artin
moves use indices from 1 through n−1. Cancellation allows arbitrary
indices, which makes no difference on words in range. Erase all other
letters throughout a derivation and every step is still valid or becomes
an equality. In the opposite direction every ordinary Artin move is
available. [Complete.lean](Complete.lean) combines the proofs of all
the auxiliary statements in `Spokes.cyclic_full_twist`.

[Observations.lean](Observations.lean) proves the equivalence with braid
equality, identifies the unique dual lift in the Hurwitz orbit and proves
minimality by exponent sums and linking numbers.
[ObservationAxioms.lean](ObservationAxioms.lean) applies the equivalence
to state minimality in the braid group and checks the axiom reports.

## Conventions and an example

Let n ≥ 1 and w list each unordered pair of distinct vertices of [n]
exactly once. Write ij with i < j. For each i < j < k the desired local
condition is that ij, jk, ik appear in that cyclic order. Write σᵢ
for the positive Artin generator. A product over an empty interval is 1.

| Word | Conjugator U | Squared lift | Order of factors |
| --- | --- | --- | --- |
| P(w) | σⱼ₋₁ ⋯ σᵢ₊₁ | Aᵢⱼ = U σᵢ² U⁻¹ | last edge first |
| Q(w) | σᵢ ⋯ σⱼ₋₂ | Bᵢⱼ = U σⱼ₋₁² U⁻¹ | first edge first |

For c = s₁ ⋯ sₙ₋₁ = (1 2 ⋯ n), Q is the convention of
[Defant–Williams](https://arxiv.org/abs/2608.06225), §§3.2, 5.1, 5.3.
In the simple braid list for c, move σⱼ₋₁ left to position i, replacing
each adjacent pair (x,y) by (xyx⁻¹,x). The resulting entry is the lift
of (ij) whose square is Bᵢⱼ, by their Hurwitz definition (Theorem 3.2).
The inversion sequence of the c-sorting word for the longest element
reads pairs in lexicographic order. Indeed each pass s₁ ⋯ sₙ₋ₐ moves a
past a+1 through n, with the already placed suffix untouched. Skipped
comparisons with that suffix would decrease length. Reversing the list
restricts on every triple to jk, ik, ij, a rotation of ij, jk, ik.
Disjoint pairs impose no condition on a cyclic order. This is also the
linear type A specialization of [Williams, Conjecture 9.1](https://arxiv.org/abs/2612.32697).
The checked statement uses this explicit triangle condition. It requires
no EL-shellability theorem as an axiom.

Reverse a word, preserving each letter's sign. The defining relations
are stable under reversal. For j > i+1 the braid relation gives
σᵢ Aᵢⱼ σᵢ⁻¹ = Aᵢ₊₁,ⱼ. Thus reversing Aᵢⱼ gives Bᵢⱼ by induction from the
adjacent case. Reversing the positive half twist Δₙ also gives Δₙ by its
two row recurrences. Therefore rev(P(w)) = Q(w) and rev(Δₙ²) = Δₙ².
[Convention.lean](Convention.lean) proves these identities. Mixing orders
and lifts fails already for w = 12,23,13. With the A factors in increasing
order this gives P(13,23,12), excluded below.

On four vertices take the list 12, 34, 24, 14, 23, 13. On triangles
123, 124, 134 and 234 it reads respectively 12,23,13 and 12,24,14
and 34,14,13 and 34,24,23. All four pass. With 4 as the last strand,
the spokes in order are 34, 24, 14. The only internal edge preceding
each is 12. Its action fixes the product of the generators in descending
order, as we will see below.

## The forward implication

Write ij for an unordered pair, and use *cyclic word* to mean a list
of all pairs, once each, restricting to ij, jk, ik in that cyclic order
whenever i < j < k. This condition is also invariant under cyclic
renumbering of the vertices. Put

    Aᵢⱼ = σⱼ₋₁ ⋯ σᵢ₊₁ σᵢ² σᵢ₊₁⁻¹ ⋯ σⱼ₋₁⁻¹       (i < j).
    P(e₁ ⋯ eᵣ) = A_{eᵣ} ⋯ A_{e₁}.

**Claim.** For every n ≥ 1 and every cyclic word w on 1,…,n,
P(w) = Δₙ². Here Δₙ is the positive Garside half twist.

We will keep two kinds of pairs of spokes in the induction. The second
kind uses an extra vertex. This lets us prove that transport of one
spoke past an interval of edges can avoid a specified extreme generator.

## 1. Free words

On Fₘ with free generators c₁,…,cₘ write Dₘ = cₘ ⋯ c₁.
Use the Artin action in the basis in which σᵢ replaces the images of
x = cᵢ and y = cᵢ₊₁ by y and y x y⁻¹, respectively, fixing the other
generators. These substitutions obey the braid relations, preserve Dₘ
and act on the left. The full twist acts by conjugation by Dₘ.
For example σ₁ ⋯ σₘ₋₁ sends cᵢ to cᵢ₊₁ for i < m and cₘ to
Dₘ c₁ Dₘ⁻¹, and its mth power is Δₘ².

For an edge list S let T_S be the action of P(S), so T_{LR} = T_R T_L.
For a single edge ij with i < j, Tᵢⱼ sends cₖ to its conjugate by
the indicated word on the left.

| k | word |
|---|---|
| outside [i,j] | 1 |
| i | cⱼ |
| strictly inside | cⱼ cᵢ cⱼ⁻¹ cᵢ⁻¹ |
| j | cⱼ cᵢ |

Conjugate σᵢ² by σⱼ₋₁ ⋯ σᵢ₊₁, which sends cᵢ₊₁ to cⱼ and sends
cₖ₊₁ to cⱼ cₖ cⱼ⁻¹ for i < k < j. This gives the table.
Erasing cₖ intertwines T_S with the action that deletes all edges
incident with k. Retained vertices always keep their relative order.

For x = cₖ define two free factors

    Hₖ = ⟨ cₗ for l < k, x⁻¹ cₗ x for l > k ⟩,
    Jₖ = x Hₖ x⁻¹ = ⟨ x cₗ x⁻¹ for l < k, cₗ for l > k ⟩.

Each displayed basis together with x is a basis of Fₘ. Erasing x maps
each factor isomorphically to F on the remaining vertices. Two direct
consequences of the table will be useful.

* T_{k,m} fixes Hₖ on labels 1,…,m−1 pointwise for k < m.
* T_{1,k} fixes Jₖ on labels 2,…,m pointwise for 1 < k.

The factors in these two assertions are built **after excluding** the
indicated extreme label and then included by the remaining generators.

## 2. A test for deleting an intermediate vertex

Use a Fox pairing E on free words with values in the integral group
ring of Fₘ. With letters x = cᵢ, y = cⱼ, put

    E(x,y) = 0                 if i > j,
             1−x               if i = j,
             (1−y)(1−x)        if i < j.
    E(uv,w) = E(u,w)v + E(v,w),
    E(u,vw) = E(u,v) + v E(u,w).

Here group elements also denote their group ring monomials. The rules
extend uniquely. They give zero against 1 and give a minus sign and
multiplication by the inverse on the appropriate side for an inverse.
Expansion in the two arguments commutes and adjacent inverses cancel.

**Invariance.** E(Tu,Tv) = T E(u,v) for the braid action T. Indeed on
consecutive x,y put t = y x y⁻¹. The rules give

    E(t,y) = 0,   E(y,t) = (1−t)(1−y),   E(t,t) = 1−t.

For the last identity expand in the second argument using E(t,y) = 0
and E(t,x) = (1−x)y⁻¹. For z below x,y and any word w in x,y,
E(w,z) = 0 and E(z,w) = (1−w)(1−z) by the product rules.
For z above x,y these become E(z,w) = 0 and E(w,z) = (1−z)(1−w). This checks σᵢ on all generators.

**Kernels.** For x = cₖ,

    E(x,v) = 0  iff  v ∈ Hₖ,       E(u,x) = 0  iff  u ∈ Jₖ.

For the first, E(x,−) vanishes on the displayed Hₖ basis by substitution.
In the basis with x adjoined, E(x,v) is the left Fox derivative in x
(the sum of prefixes before x, minus prefixes through x⁻¹) times 1−x
on the right. A reduced word traces a simple path in the basis tree.
The derivative records signed traversals of distinct x-edges, so it
vanishes precisely in the absence of x. Multiplication by 1−x is
injective since a nonzero finite support cannot be invariant under
translation by x. For E(−,x) use the Jₖ basis, suffixes in place of
prefixes, and 1−x on the left. The same tree argument reads the word
from the other end.

**Deletion rule.** Suppose E(u,x) = E(x,v) = 0. Write bars for
erasure of x and h for the inverse of erasure into Hₖ, extended to
group rings. Then

    E(u,v) = h(E(ū,v̄)) x⁻¹.

Indeed u = x h(ū) x⁻¹ and v = h(v̄). On remaining letters a,b,
expand E(x h(a) x⁻¹,h(b)). The four values by side of k are

| a | b | value |
|---|---|---|
| below | below | E(a,b) x⁻¹ |
| above | above | x⁻¹ E(a,b) |
| above | below | 0 |
| below | above | x⁻¹(1−b)x(1−a)x⁻¹ |

For instance in the last row put u = x a x⁻¹. Since E(u,x) = 0,
E(u,x⁻¹ b x) = x⁻¹ E(u,b) = x⁻¹(1−b)(1−u).
The four values give the required formula, including a = b. The two product rules
extend it to words since x⁻¹ times the lift of the first argument into
Jₖ equals its lift into Hₖ times x⁻¹. In particular a zero pairing
after deletion suffices.

## 3. The induction

Call the vertices 1,…,m internal. Add either one hub p or two hubs
a,b at the end of this order. A spoke joins a hub to an internal vertex.
An interval of the circle of events means the events strictly between
its two specified ends in the forward direction. In T_S only the
internal edges of the interval S are used.

We prove the following two statements for each m.

1. In any cyclic word with one hub take spokes ip then jp, i ≠ j,
   along the circle. Then E(T_S cᵢ,cⱼ) = 0.
2. In any cyclic word with two hubs start with ab. Take ia then jb,
   **in that linear order** after ab. Then E(T_S cᵢ,cⱼ) = 0.

In (2) each kb precedes ka by its triangle with ab. Thus i ≠ j.
Both statements are vacuous at m = 1. For each m assume both at all
smaller sizes, and the full twist claim on at most m vertices.
Section 4 will give the full twist on m+1 vertices after this step.
Thus the primary parameter is m. At fixed m prove the two statements
together by increasing number of interior spokes, counted at the one
hub in (1) and both hubs in (2).

### Two consequences already available from the smaller sizes

Use a one-hub word on m internal vertices.

* For any interval ending at jp with j ≠ m and **avoiding mp**,
  T_S⁻¹ cⱼ contains no cₘ after reduction.
* For any interval starting at ip with i ≠ 1 and **avoiding 1p**,
  T_S cᵢ contains no c₁ after reduction.

Here the other end can be an arbitrary gap and avoidance includes all
events traversed. For the first assertion read backwards from jp. After processing any
terminal segment, the running word equals its projection with m deleted,
included back by the remaining generators. This holds initially for
cⱼ. To preserve the invariant, consider the next internal edge. An
edge km encountered lies after mp and before jp in the cut at mp.
It has k ≠ j since mp, jp, jm occur in that order. Apply (2) at m−1
with hubs m,p to km then jp. If R lies between them with m and p
deleted, the conclusion by invariance is E(cₖ,T_R⁻¹ cⱼ) = 0 on the
remaining labels. Thus the current word with cₘ erased lies in Hₖ.
By backward induction it already has no cₘ, so T_{k,m}⁻¹ fixes it by
Section 1. Other internal edges preserve absence of cₘ. This proves the
first assertion.

For the second read forwards, maintaining the same equality with
the projection deleting 1, initially true for cᵢ. Cyclically order
the vertices 2,…,m,p,1.
An encountered 1k lies after ip in the cut at p1, and k ≠ i.
Use (2) at m−1 with hubs p,1 to ip then k1. It gives
E(T_R cᵢ,cₖ) = 0 on labels 2,…,m for the interval so far with p,1
deleted. This places the current word in Jₖ, fixed by T_{1,k}.
This proves the second assertion. Neither assertion uses (1) or (2)
at the current size.

### An interior spoke

Split at such a spoke with internal endpoint k. It differs from both
i and j. In (2) this follows from ib before ia and jb before ja.
Let L,R be the internal lists before and after this spoke, respectively.
Put u = T_L cᵢ and v = T_R⁻¹ cⱼ. We want E(u,v) = 0 by invariance.

The two shorter pairs give E(u,cₖ) = E(cₖ,v) = 0. In (1) both use
(1). In (2) a spoke ka uses (1) on the left after deleting b, and (2)
on the right. A spoke kb uses (2) on the left and (1) after deleting
a on the right. Each interval has fewer interior spokes. Deleting k
from the original pair gives E(ū,v̄) = 0 at size m−1. The deletion rule
finishes this case.

### No interior spoke

If neither endpoint equals m, the first consequence above gives
v = T_S⁻¹ cⱼ free of cₘ. In (2) use the word retaining b and deleting
a, taking the start at the gap left by ia. Thus E(v,cₘ) need not
vanish, but E(cᵢ,v) uses only labels below m. Erase m, apply the
induction hypothesis and include the resulting zero back into the
larger group ring. If neither endpoint is 1, use the second consequence
on the starting hub instead. Now E(T_S cᵢ,cⱼ) uses only labels above 1.

There are just two remaining cases.

* If i = m and j = 1, no edge km can occur inside. In the triangle
  with the starting hub the spoke at k would have to intervene before
  km. Thus the table fixes cₘ throughout, and E(cₘ,c₁) = 0.
* If i = 1 and j = m, edge 1m is inside. In (1) this is its triangle
  with the hub. In (2) the order 1b,1a,mb,ma forces 1m between 1a
  and ma and also between 1b and mb. Let R be the complementary
  internal list, so SR is cyclic on m vertices. Make an auxiliary
  one-hub word by inserting 1p just before S and inserting kp just
  after each 1k for 2 ≤ k ≤ m. Triangles through 1,p are immediate,
  and those through k,l,p with 1 < k < l copy the order on 1,k,l.
  Now mp occurs in the S portion and the R portion ends at 1p.
  The first consequence gives T_R⁻¹ c₁ free of cₘ. By the m-vertex
  full twist, T_R T_S is conjugation by Dₘ. Since T_R fixes Dₘ,
  T_S c₁ = Dₘ (T_R⁻¹ c₁) Dₘ⁻¹. Write Dₘ = cₘ d. Both d and the
  middle word contain only smaller letters, giving membership in Jₘ.
  The kernel test gives the required zero.

This proves both pair assertions.

## 4. Closing the induction

For a one-hub word on m+1 vertices form W by multiplying in chronological
order, once per spoke ip, the words T_L⁻¹ cᵢ, where L consists of the
internal edges earlier than that spoke. We prove W = Dₘ alongside the
braid claim. With one internal vertex this is immediate. We may start
at the first spoke. Moving an initial list K of internal edges to the
end applies T_K to every factor of W and fixes Dₘ.

If the first spoke is ip, (1) and invariance put every later factor in
Hᵢ. Thus W ∈ cᵢ Hᵢ, and Dₘ also lies in this coset since
cᵢ⁻¹ Dₘ is the product of the displayed Hᵢ generators in descending
index order. Erasing cᵢ removes the first factor. On every remaining
factor the table intertwines the transport with deletion of vertex i.
This gives W for the cyclic word with i deleted, hence D on the
remaining vertices by induction. Erasure
is injective on cᵢ Hᵢ, proving the assertion.

Finally let λ be the anti-homomorphism sending cᵢ to A_{i,p}.
For g on the internal vertices, g λ(v) g⁻¹ = λ(T_g v), where T_g
here denotes the Artin action of the braid g. To see this on σᵢ,
conjugation fixes A_{k,p} for k outside i,i+1, sends A_{i,p} to
A_{i+1,p} and preserves A_{i,p} A_{i+1,p}. For the outside indices
the chord kp and the boundary side i,i+1 have disjoint supports.
For the other two, strip off the common conjugation by
σ_{p−1} ⋯ σ_{i+2}, which commutes with s = σᵢ. Putting t = σᵢ₊₁,
the squares become α = t s² t⁻¹ and β = t². Now s t s = t s t
gives s(t s t⁻¹)s⁻¹ = t, so s α s⁻¹ = β. Also

    s α β = s t s² t = t s t s t = t s² t s = α β s.

Thus s β s⁻¹ = β⁻¹ α β. This is the image of y x y⁻¹ in the
anti-homomorphism convention after restoring the conjugation.

Move the internal braid factors left in P(w). Each spoke is conjugated
by the inverse of its earlier internal product, by writing
λ(cᵢ) g = g λ(T_g⁻¹ cᵢ). The remaining λ factors occur from latest
to earliest and combine to λ(W). Hence

    P(w) = Δₘ² λ(W) = Δₘ² A_{1,p} A_{2,p} ⋯ A_{m,p} = Δ_{m+1}².

For the last equality, stripping the outer σₘ from the first m−1
squares gives the recursion λ(Dₘ) = σₘ λₘ₋₁(Dₘ₋₁) σₘ, with the
smaller map based at hub m. Thus λ(Dₘ) = (σₘ ⋯ σ₁)(σ₁ ⋯ σₘ).
Use the two standard factorizations
Δ_{m+1} = Δₘ(σₘ ⋯ σ₁) = (σ₁ ⋯ σₘ)Δₘ and the invariance of the
telescoped product under conjugation by the internal generators.
This closes the induction, starting from the trivial one-strand braid.

## Recovering each triangle

The converse is known. Here is the direct check in
[Triangle.lean](Triangle.lean) and [Converse.lean](Converse.lean).

Compare w with any cyclic list v on n vertices. Such a list exists by
starting with one vertex and repeatedly copying the first vertex as in
[Copy.lean](Copy.lean). If P(w) = Δₙ², the forward theorem gives
P(w) = P(v), hence their actions on the free group agree. Kill a generator
and renumber in order. The action table in §1 of the hand argument shows
that the induced action on surviving generators drops exactly the incident
edges. The restricted reference list stays cyclic. Thus on any three
vertices the surviving list acts as the full twist by the forward theorem
in size three. This uses only that braid equality implies equal actions.

Write a = 12, b = 23, d = 13. Evaluate the image of the first free
generator under this action by sending c₁ and c₂ to (0 1) and c₃ to (0 2)
in the symmetric group on {0,1,2}, then apply the resulting permutation
to 0. The four values follow by direct substitution.

| Action | Full twist | adb | dba | bad |
| --- | --- | --- | --- | --- |
| Value | 0 | 2 | 1 | 1 |

Here the full twist sends c₁ to D₃ c₁ D₃⁻¹ with D₃ = c₃ c₂ c₁.
The three other entries exhaust the forbidden orders. Thus every triple
in w has the required orientation. For n < 3 there is nothing to test.
Reversal transfers the converse to Q as well.

## Following the induction in Lean

* [ArtinAction.lean](ArtinAction.lean) and [Transports.lean](Transports.lean)
  implement the free group action. [Fox.lean](Fox.lean),
  [Invariance.lean](Invariance.lean) and [Kernels.lean](Kernels.lean)
  give the pairing calculations.
* The two kinds of intervals are the alternatives in `Spokes.Frame`.
  The subgroup test is `Spokes.Good`. [Split.lean](Split.lean) and
  [Bridge.lean](Bridge.lean) handle the interior split and deletion.
  [Extreme.lean](Extreme.lean), [Copy.lean](Copy.lean) and
  [Complement.lean](Complement.lean) treat intervals with no interior spoke.
* [Coset.lean](Coset.lean) and [Combing.lean](Combing.lean) finish
  the induction. [Rows.lean](Rows.lean) gives the half-twist identities.
  The finite test above proves the converse without using faithfulness
  of the action.
