module

public import BGW.Combinatorics.Dissection.DualTree
public import BGW.Combinatorics.NonCrossingTree.ShapeLaw
public import BGW.ContinuumTrees.StandardBrownianExcursion
public import BGW.Laminations.Brownian
public import BGW.Laminations.NoncrossingTreeCodingAux
public import BGW.Laminations.SimplyGeneratedNoncrossingTree
public import BGW.Laminations.UniformDissection
public import BGW.LocallyFinite.FiniteTreeEvent
public import BGW.LocallyFinite.RootModified
public import BGW.LocallyFinite.Unique
public import BGW.Spine.Construction
public import BGW.StableTrees.LeafConditioning.Coding.Defs
public import BGW.Tree.ContourVertices
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Topology.MetricSpace.Closeds

/-!
# Definitions for *Random non-crossing plane configurations*

Definitions used by the statements of the numbered results of N. Curien and I. Kortchemski,
*Random non-crossing plane configurations: A conditioned Galton-Watson tree approach*
(`NoncrossingConfigurations.Statements`), beyond those of the random-trees library (`bgw`).

Conventions.

* `PolygonDissection n` (library) is the paper's `𝐃_n`, the set of dissections of `P_{n+1}`,
  encoded by its noncrossing diagonals on the labels `Fin (n + 1)`, counterclockwise from `0`
  (the vertex `1`); the root side `s(0, 1)` is the side `[1, e^{2iπ/(n+1)}]`. The library realises
  a dissection as a compact subset of the closed disk with the label `j` at `e^{-2iπ j/(n+1)}`
  (clockwise); the set of dissections of `P_{n+1}`, hence the uniform law on it, is invariant
  under this complex conjugation.
* `NoncrossingTree n` (library) is the set of non-crossing trees of `P_n`, on the labels `Fin n`,
  the label `a` being the vertex `e^{-2iπ a/n}` (clockwise, as in Lemma 2.5).
* Plane trees are the library's `PlaneTree` (finite) and `LocallyFinite.Tree` (finite or
  infinite); addresses of `PlaneTree` are zero-based (the paper's child `uj` is `u ++ [j - 1]`).
* Junk values outside the paper's range (sizes below `2` or `3`) are documented at each
  definition.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Combinatorics.Dissection BGW.Combinatorics.NonCrossingTree
open scoped ENNReal NNReal

namespace NoncrossingConfigurations

noncomputable section

/-! ### Polygons, dissections and non-crossing trees (Definitions 1.1 and 1.7) -/

/-- The vertex `e^{2iπk/m}` of the polygon `P_m` (the `m`-th roots of unity). -/
def polygonVertex (m k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ))

/-- The union of the sides of `P_m`. -/
def polygonSides (m : ℕ) : Set ℂ :=
  ⋃ k ∈ Finset.range m, segment ℝ (polygonVertex m k) (polygonVertex m (k + 1))

/-- The pair `(a, b)` labels a diagonal of `P_m`: two distinct, non-adjacent vertices. -/
def IsDiagonalPair (m : ℕ) (p : ℕ × ℕ) : Prop :=
  p.1 + 1 < p.2 ∧ p.2 < m ∧ ¬ (p.1 = 0 ∧ p.2 + 1 = m)

/-- Definition 1.1, literally: `K` is a dissection of `P_m`, i.e. the union of the sides of `P_m`
and of a collection of diagonals that may intersect only at their endpoints. -/
def IsPolygonDissection (m : ℕ) (K : Set ℂ) : Prop :=
  ∃ S : Finset (ℕ × ℕ), (∀ p ∈ S, IsDiagonalPair m p) ∧
    (∀ p ∈ S, ∀ p' ∈ S, p ≠ p' →
      segment ℝ (polygonVertex m p.1) (polygonVertex m p.2) ∩
          segment ℝ (polygonVertex m p'.1) (polygonVertex m p'.2) ⊆
        ({polygonVertex m p.1, polygonVertex m p.2} : Set ℂ) ∩
          {polygonVertex m p'.1, polygonVertex m p'.2}) ∧
    K = polygonSides m ∪ ⋃ p ∈ S, segment ℝ (polygonVertex m p.1) (polygonVertex m p.2)

/-- Definition 1.1, faces: the connected components of the complement of `K` inside the polygon
`P_m`. -/
def polygonFaces (m : ℕ) (K : Set ℂ) : Set (Set ℂ) :=
  let P := interior (convexHull ℝ (polygonVertex m '' Set.Iio m))
  {f | ∃ z ∈ P \ K, f = connectedComponentIn (P \ K) z}

/-- Definition 1.1, degree of a face `f` of `K`: the number of sides (segments of `K` joining two
distinct vertices of `P_m`) that surround `f`. -/
def polygonFaceDegree (m : ℕ) (K f : Set ℂ) : ℕ :=
  {e : Set ℂ | ∃ x ∈ polygonVertex m '' Set.Iio m, ∃ y ∈ polygonVertex m '' Set.Iio m,
    x ≠ y ∧ e = segment ℝ x y ∧ e ⊆ K ∩ closure f}.ncard

/-- The underlying subset of the complex plane of a compact subset of the closed disk. -/
def toPlane (K : NonemptyCompacts ClosedDisk) : Set ℂ :=
  Subtype.val '' (K : Set ClosedDisk)

/-- Definition 1.7, literally: `K` is a non-crossing tree of `P_m`, i.e. a tree drawn in the plane
whose vertices are all the vertices of `P_m` and whose edges are line segments that do not
intersect except possibly at their endpoints. The edges are the pairs `(a, b)`, `a < b < m`, of
`E`; `K` is the union of the edge segments. -/
def IsPolygonNoncrossingTree (m : ℕ) (K : Set ℂ) : Prop :=
  ∃ E : Finset (ℕ × ℕ), (∀ p ∈ E, p.1 < p.2 ∧ p.2 < m) ∧
    (SimpleGraph.fromRel fun a b : Fin m => ((a : ℕ), (b : ℕ)) ∈ E).IsTree ∧
    (∀ p ∈ E, ∀ p' ∈ E, p ≠ p' →
      segment ℝ (polygonVertex m p.1) (polygonVertex m p.2) ∩
          segment ℝ (polygonVertex m p'.1) (polygonVertex m p'.2) ⊆
        ({polygonVertex m p.1, polygonVertex m p.2} : Set ℂ) ∩
          {polygonVertex m p'.1, polygonVertex m p'.2}) ∧
    K = ⋃ p ∈ E, segment ℝ (polygonVertex m p.1) (polygonVertex m p.2)

/-- The shape `S(C)` (paragraph after Definition 1.7): `ψ` maps the depth-first index `i` of each
vertex of the plane tree `τ` (its address `τ.vertices[i]`) to the boundary label of the
corresponding vertex of the non-crossing tree `θ` of `P_n` (label `a` = vertex `e^{-2iπ a/n}`),
and:
* `τ` has `n` vertices and `ψ` is a bijection;
* the root goes to the vertex `1` (label `0`);
* the edges of `θ` are exactly the images of the parent–child pairs of `τ`;
* the children of the root are ordered clockwise around `1` starting from the direction of
  `e^{-2iπ/n}`, i.e. by increasing label; the children of a vertex `u ≠ ∅` are ordered clockwise
  around `u` starting from the edge to its parent `p`, i.e. by increasing `(label - label p) mod n`.
For the root the reference vertex `p` is the root itself (label `0`). -/
def IsShapeLabelling {n : ℕ} (θ : NoncrossingTree n) (τ : PlaneTree) (ψ : Fin n → Fin n) :
    Prop :=
  τ.size = n ∧ Function.Bijective ψ ∧
    (∀ i : Fin n, (i : ℕ) = 0 → (ψ i : ℕ) = 0) ∧
    (∀ a b : Fin n, s(a, b) ∈ θ.edges ↔
      ∃ (i j : Fin n) (u : List ℕ) (k : ℕ), τ.vertices[(i : ℕ)]? = some u ∧
        τ.vertices[(j : ℕ)]? = some (u ++ [k]) ∧ s(a, b) = s(ψ i, ψ j)) ∧
    (∀ (i p j j' : Fin n) (u : List ℕ) (k k' : ℕ), τ.vertices[(i : ℕ)]? = some u →
      ((u = [] ∧ p = i) ∨ (u ≠ [] ∧ τ.vertices[(p : ℕ)]? = some u.dropLast)) →
      τ.vertices[(j : ℕ)]? = some (u ++ [k]) → τ.vertices[(j' : ℕ)]? = some (u ++ [k']) →
      k < k' → ((ψ j : ℕ) + n - (ψ p : ℕ)) % n < ((ψ j' : ℕ) + n - (ψ p : ℕ)) % n)

/-! ### Galton–Watson trees (Definition 1.3, Proposition 1.4, Section 3) -/

/-- The critical offspring distribution `μ = μ^{(1 - 1/√2)}` of Section 1.2:
`μ_0 = 2 - √2`, `μ_1 = 0`, `μ_i = ((2 - √2)/2)^{i-1}` for `i ≥ 2` (Proposition 1.4 states these
values). The library's `geometricTailOffspring hc` is `μ^{(c)}`. -/
def mu : PMF ℕ := geometricTailCriticalOffspring

/-- The law `P̂_ν` of the critical `ν`-Galton–Watson tree conditioned to survive (Section 3.1):
the library's size-biased spinal construction `Spine.treeLaw`, as described in Section 3.1 (spine
with i.i.d. size-biased degrees `D_i`, uniform spine child among `{1, …, D_k}`, other subtrees
i.i.d. `ν`-Galton–Watson). Junk value `0` when the mean of `ν` is `0` or infinite (never used:
the paper's `ν` are critical). -/
def kestenLaw (ν : PMF ℕ) : Measure LocallyFinite.Tree :=
  if h : LocallyFinite.offspringMean ν.toMeasure ≠ 0 ∧ LocallyFinite.offspringMean ν.toMeasure ≠ ⊤
  then Spine.treeLaw ν.toMeasure h.1 h.2 else 0

/-- `{λ(𝔣) = n}` for a forest `𝔣 = (τ_1, …, τ_j) ∈ 𝐓^j` (Definition 1.3): every tree is finite
and the total number of leaves is `n`. -/
def forestLeafCountEvent (j n : ℕ) : Set (Fin j → LocallyFinite.Tree) :=
  {f | ∃ m : Fin j → ℕ, (∀ a, f a ∈ LocallyFinite.leafCountEvent (m a)) ∧ ∑ a, m a = n}

/-! ### The Brownian triangulation and chord intersections (Section 2) -/

/-- The boundary point `e^{-2iπα}`. -/
def circlePoint (α : ℝ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ))

/-- The law of the Brownian triangulation `𝓑` (formula (defbl) of the Introduction):
`𝓑 = ⋃_{s ~ t} [e^{-2iπs}, e^{-2iπt}]`, with `s ~ t` iff `e(s) = e(t) = min_{[s ∧ t, s ∨ t]} e`,
for the normalized Brownian excursion `e` (the library's `StandardBrownianExcursion.law`). The
library's `continuousCompacts e` is this union of chords (Theorem 2.1, `theorem_2_1_limit`). -/
def brownianTriangulationLaw' : ProbabilityMeasure (NonemptyCompacts ClosedDisk) :=
  BGW.ContinuumTrees.StandardBrownianExcursion.law.map continuousCompacts

/-- `I^{α,β}` (before Proposition 2.3) for a configuration `K ⊆ ℂ`: the number of intersection
points of `K` with the chord `[e^{-2iπα}, e^{-2iπβ}]`, with the convention `0` if the chord is
contained in `K`. -/
def chordIntersections (K : Set ℂ) (α β : ℝ) : ℕ := by
  classical
  exact if segment ℝ (circlePoint α) (circlePoint β) ⊆ K then 0
    else (K ∩ segment ℝ (circlePoint α) (circlePoint β)).ncard

/-- The law of `I_n^{α,β}/√n` for the uniform dissection `𝒟_n` of `P_{n+1}`, viewed as a closed
subset of the disk (Proposition 2.3). -/
def intersectionLaw (n : ℕ) (α β : ℝ) : ProbabilityMeasure ℝ :=
  ⟨((uniformDissectionPMF n).map fun D =>
      (chordIntersections (toPlane (polygonDissectionCompact D)) α β : ℝ) / Real.sqrt n).toMeasure,
    inferInstance⟩

/-- The law of `a · e(t)` for the normalized Brownian excursion `e` (`t` is clamped to `[0,1]`). -/
def excursionValueLaw (a t : ℝ) : ProbabilityMeasure ℝ :=
  BGW.ContinuumTrees.StandardBrownianExcursion.law.map
    fun e => a * e (Set.projIcc 0 1 zero_le_one t)

/-- `e(α) + e(β) - 2 inf_{[α ∧ β, α ∨ β]} e` (Remark 2.4). -/
def excursionDistance (f : C(unitInterval, ℝ)) (s t : unitInterval) : ℝ :=
  f s + f t - 2 * sInf (f '' Set.Icc (min s t) (max s t))

/-! ### Contour functionals (Lemmas 2.2 and 2.6) -/

/-- Whether the vertex at address `u` of `τ` is a leaf. -/
def IsLeafAddress (τ : PlaneTree) (u : List ℕ) : Prop :=
  (τ.fringe? u).map PlaneTree.rootDegree = some 0

instance (τ : PlaneTree) (u : List ℕ) : Decidable (IsLeafAddress τ u) := by
  unfold IsLeafAddress
  infer_instance

/-- `Λ_τ(t)` (before Lemma 2.2): for `0 ≤ t ≤ 2ζ(τ) - 2`, the number of leaves among the vertices
of `τ` visited by the contour process up to time `t` (the contour visits the vertex
`τ.vertexContour[m]` at the integer time `m`), and `λ(τ)` for `t > 2ζ(τ) - 2`. -/
def leafCountingFunction (τ : PlaneTree) (t : ℝ) : ℕ :=
  if t ≤ 2 * (τ.size : ℝ) - 2 then
    ((τ.vertexContour.take (⌊t⌋₊ + 1)).dedup.filter fun u => decide (IsLeafAddress τ u)).length
  else τ.degreeCount 0

/-- `𝒵_τ(j)` (before (etoile)): for `0 ≤ j ≤ 2ζ(τ) - 2`, the number of distinct vertices of `τ`
visited by the contour process up to time `j`, and `ζ(τ)` for `j > 2ζ(τ) - 2`. -/
def visitedCount (τ : PlaneTree) (j : ℕ) : ℕ :=
  if j ≤ 2 * τ.size - 2 then (τ.vertexContour.take (j + 1)).dedup.length else τ.size

/-- `𝒵_τ(s)` for real `s ≥ 0`: the linear interpolation of `visitedCount`. -/
def visitedCountLin (τ : PlaneTree) (s : ℝ) : ℝ :=
  (1 - (s - ⌊s⌋₊)) * (visitedCount τ ⌊s⌋₊ : ℝ) + (s - ⌊s⌋₊) * (visitedCount τ (⌊s⌋₊ + 1) : ℝ)

/-! ### Dissections with constrained face degrees (Theorem 2.7) -/

/-- `𝐃^{(𝒜)}_n`: the dissections of `P_{n+1}` all of whose faces have degree in `A`. -/
def dissectionsWithFaceDegrees (A : Set ℕ) (n : ℕ) : Finset (PolygonDissection n) := by
  classical
  exact Finset.univ.filter fun D => ∀ F ∈ faces D, faceDegree F ∈ A

/-- `∑_{i ∈ 𝒜 - 1} i c^{i-1}` (proof of Theorem 2.7). -/
def degreeMeanSeries (A : Set ℕ) (c : ℝ) : ℝ := by
  classical
  exact ∑' i : ℕ, if i + 1 ∈ A then (i : ℝ) * c ^ (i - 1) else 0

/-- `c_𝒜`: the root in `(0,1)` of `∑_{i ∈ 𝒜 - 1} i c^{i-1} = 1` (proof of Theorem 2.7; the
infimum of the roots, which Theorem 2.7 (i) shows to be the unique one). -/
def cA (A : Set ℕ) : ℝ :=
  sInf {c : ℝ | c ∈ Set.Ioo 0 1 ∧ degreeMeanSeries A c = 1}

/-- `ν_𝒜` (proof of Theorem 2.7): `ν_𝒜(0) = 1 - ∑_{i ∈ 𝒜-1} c_𝒜^{i-1}`,
`ν_𝒜(i) = c_𝒜^{i-1}` for `i ∈ 𝒜 - 1`, and `0` otherwise. -/
def nuA (A : Set ℕ) (i : ℕ) : ℝ := by
  classical
  exact if i = 0 then 1 - ∑' j : ℕ, (if j + 1 ∈ A then cA A ^ (j - 1) else 0)
    else if i + 1 ∈ A then cA A ^ (i - 1) else 0

/-- `p_𝒜 = ν_𝒜(0)`. -/
def pA (A : Set ℕ) : ℝ := nuA A 0

/-- `σ_𝒜²`, the variance of `ν_𝒜`. -/
def sigmaSqA (A : Set ℕ) : ℝ :=
  (∑' i : ℕ, (i : ℝ) ^ 2 * nuA A i) - (∑' i : ℕ, (i : ℝ) * nuA A i) ^ 2

/-- `d = gcd {a - 2 : a ∈ 𝒜}` (the span of the leaf counts; corrected Theorem 2.7 (i)). -/
def spanA (A : Set ℕ) : ℕ :=
  sSup {d : ℕ | ∀ a ∈ A, d ∣ a - 2}

/-- `H`, the additive semigroup of finite sums of the `a - 2`, `a ∈ 𝒜` (corrected Theorem 2.7
(i)); for `n ≥ 3`, `𝐃^{(𝒜)}_{n-1} ≠ ∅` iff `n - 2 ∈ H`. -/
def semigroupA (A : Set ℕ) : AddSubmonoid ℕ :=
  AddSubmonoid.closure ((fun a => a - 2) '' A)

/-- The uniform probability distribution on a nonempty finite set `s`. -/
def uniformOnFinset {α : Type*} (s : Finset α) (h : s.Nonempty) : PMF α := by
  classical
  exact PMF.ofFinset (fun a => if a ∈ s then ((s.card : ℝ≥0∞))⁻¹ else 0) s
    (by
      rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (by simpa using h.ne_empty) (ENNReal.natCast_ne_top _))
    (fun a ha => by simp [ha])

/-- The law of a uniform element `𝒟^{(𝒜)}_n` of `𝐃^{(𝒜)}_n`, viewed as a closed subset of the
disk (Theorem 2.7 (ii)). Junk value: the uniform dissection law when `𝐃^{(𝒜)}_n = ∅`. -/
def constrainedDissectionLaw (A : Set ℕ) (n : ℕ) :
    ProbabilityMeasure (NonemptyCompacts ClosedDisk) :=
  if h : (dissectionsWithFaceDegrees A n).Nonempty then
    ⟨((uniformOnFinset _ h).map polygonDissectionCompact).toMeasure, inferInstance⟩
  else uniformDissectionLaw n

/-! ### Degrees in dissections (Section 3.2) -/

/-- `δ^{(n)}`: the degree of the face adjacent to the side `[1, e^{2iπ/(n+1)}]` (the root side
`s(0, 1)`). Junk for `n < 2`. -/
def rootFaceDegree {n : ℕ} (D : PolygonDissection n) : ℕ :=
  faceDegree (rootFace D)

/-- `D^{(n)}`: the maximal degree of a face. Junk for `n < 2`. -/
def maxFaceDegree {n : ℕ} (D : PolygonDissection n) : ℕ :=
  (faces D).sup faceDegree

/-- The number of diagonals of `D` adjacent to the vertex `v`. -/
def vertexDiagonalDegree {n : ℕ} (D : PolygonDissection n) (v : Fin (n + 1)) : ℕ := by
  classical
  exact (D.diagonals.filter fun e => v ∈ e).card

/-- `∂^{(n)}`: the number of diagonals adjacent to the vertex `1` (label `0`). -/
def rootVertexDegree {n : ℕ} (D : PolygonDissection n) : ℕ :=
  vertexDiagonalDegree D 0

/-- `Δ^{(n)}`: the maximal number of diagonals adjacent to a vertex of `P_{n+1}`. -/
def maxVertexDegree {n : ℕ} (D : PolygonDissection n) : ℕ :=
  Finset.univ.sup (vertexDiagonalDegree D)

/-- **Conjecture 3.9.** With `b = 1/(1 - μ_0) = √2 + 1`, for every `c > 0`,
`P(|Δ^{(n)} - (log_b n + log_b log_b n)| > c log_b log_b n) → 0`. Stated only in this
formalization, not proved here. It has since been proved by K. Rivera-Lopez and D. Rizzolo
(arXiv:2204.01687, Theorem 1), whose vertex degree also counts the two sides at the vertex, a
difference of 2 that does not affect the statement. -/
def conjecture_3_9 : Prop :=
  ∀ c : ℝ, 0 < c → Tendsto (fun n : ℕ =>
    ((uniformDissectionPMF n).toOuterMeasure
      {D | c * Real.logb (Real.sqrt 2 + 1) (Real.logb (Real.sqrt 2 + 1) n) <
        |(maxVertexDegree D : ℝ) - (Real.logb (Real.sqrt 2 + 1) n +
          Real.logb (Real.sqrt 2 + 1) (Real.logb (Real.sqrt 2 + 1) n))|}).toReal)
    atTop (𝓝 0)

end

end NoncrossingConfigurations
