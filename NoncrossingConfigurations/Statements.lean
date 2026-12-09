module

public import NoncrossingConfigurations.Defs
public import NoncrossingConfigurations.Proofs.Numbered.Definition1_1Dissection
public import NoncrossingConfigurations.Proofs.Numbered.Definition1_1Faces
public import NoncrossingConfigurations.Proofs.Numbered.Proposition1_2
public import NoncrossingConfigurations.Proofs.Numbered.Definition1_3
public import NoncrossingConfigurations.Proofs.Numbered.Proposition1_4Offspring
public import NoncrossingConfigurations.Proofs.Numbered.Proposition1_4
public import NoncrossingConfigurations.Proofs.Numbered.Lemma1_5
public import NoncrossingConfigurations.Proofs.Numbered.Corollary1_6
public import NoncrossingConfigurations.Proofs.Numbered.Definition1_7
public import NoncrossingConfigurations.Proofs.Numbered.Definition1_7Shape
public import NoncrossingConfigurations.Proofs.Numbered.Theorem1_8
public import NoncrossingConfigurations.Proofs.Numbered.Theorem2_1Limit
public import NoncrossingConfigurations.Proofs.Numbered.Theorem2_1I
public import NoncrossingConfigurations.Proofs.Numbered.Theorem2_1Ii
public import NoncrossingConfigurations.Proofs.Numbered.Lemma2_2
public import NoncrossingConfigurations.Proofs.Numbered.Proposition2_3
public import NoncrossingConfigurations.Proofs.Numbered.Remark2_4
public import NoncrossingConfigurations.Proofs.Numbered.Lemma2_5
public import NoncrossingConfigurations.Proofs.Numbered.Lemma2_6
public import NoncrossingConfigurations.Proofs.Numbered.Theorem2_7I
public import NoncrossingConfigurations.Proofs.Numbered.Theorem2_7Ii
public import NoncrossingConfigurations.Proofs.Numbered.Theorem3_1
public import NoncrossingConfigurations.Proofs.Numbered.Remark3_2
public import NoncrossingConfigurations.Proofs.Numbered.Lemma3_3
public import NoncrossingConfigurations.Proofs.Numbered.Proposition3_4
public import NoncrossingConfigurations.Proofs.Numbered.Proposition3_5
public import NoncrossingConfigurations.Proofs.Numbered.Proposition3_6
public import NoncrossingConfigurations.Proofs.Numbered.Theorem3_7
public import NoncrossingConfigurations.Proofs.Numbered.Remark3_8

/-!
# Statements of the numbered results of *Random non-crossing plane configurations*

The definitions, lemmas, propositions, corollary, theorems and remarks of N. Curien and
I. Kortchemski, *Random non-crossing plane configurations: A conditioned Galton-Watson tree
approach*, in the paper's order, stated with the definitions of `NoncrossingConfigurations.Defs`
and of the random-trees library (`bgw`). Conjecture 3.9 is the proposition
`NoncrossingConfigurations.conjecture_3_9`, stated only (it has since been proved by
Rivera-Lopez and Rizzolo, arXiv:2204.01687). Statements marked "corrected"
formalize the corrected versions approved by the author.

Conventions (see `NoncrossingConfigurations.Defs`): `PolygonDissection n` is `𝐃_n` (dissections of
`P_{n+1}`), realised clockwise as compact subsets of the closed disk; `NoncrossingTree n` is the set
of non-crossing trees of `P_n`; `𝒯_n`, the dual tree of the uniform dissection, has law
`P_μ(· | λ(τ) = n)` (Proposition 1.4), written `cond (bienaymeLaw mu.toMeasure) (leafCountEvent n)`;
probabilities under the uniform dissection are outer measures of `uniformDissectionPMF n`.
Convergence in distribution of compact sets is weak convergence in
`ProbabilityMeasure (NonemptyCompacts ClosedDisk)` for the Hausdorff metric; convergence in
distribution of integer-valued variables is convergence of every atom.

The statements are frozen: each proof refers to the declarations of the matching module
`NoncrossingConfigurations.Proofs.Numbered.*`, where the proof is developed.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set Asymptotics
open BGW BGW.Laminations BGW.Combinatorics.Dissection BGW.Combinatorics.NonCrossingTree
open BGW.StableTrees.LeafConditioning (toPlaneTree)
open scoped ENNReal NNReal

namespace NoncrossingConfigurations

/-! ## Section 1 -/

/-- **Definition 1.1** (dissections). The geometric realisation of the combinatorial dissections
`PolygonDissection n` (union of the sides and of the chosen diagonals) is a bijection onto the
dissections of the polygon `P_{n+1}`, `n ≥ 2`. The realisation puts the label `j` at
`e^{-2iπ j/(n+1)}`; the set of dissections of `P_{n+1}` does not depend on this orientation.
The first conjunct says what the realisation draws: for each `D`, exactly the union of the
segments `[e^{-2iπ i/(n+1)}, e^{-2iπ j/(n+1)}]` over the edges `s(i, j)` of `D` (the `n + 1` sides
and the diagonals of `D`). -/
theorem definition_1_1_dissection {n : ℕ} (hn : 2 ≤ n) :
    (∀ D : PolygonDissection n, toPlane (polygonDissectionCompact D) =
      ⋃ (i : Fin (n + 1)) (j : Fin (n + 1)) (_ : IsEdge D s(i, j)),
        segment ℝ (circlePoint ((i : ℝ) / (n + 1))) (circlePoint ((j : ℝ) / (n + 1)))) ∧
    Function.Injective (fun D : PolygonDissection n => toPlane (polygonDissectionCompact D)) ∧
      Set.range (fun D : PolygonDissection n => toPlane (polygonDissectionCompact D)) =
        {K | IsPolygonDissection (n + 1) K} := by
  exact Proofs.Numbered.Definition1_1Dissection.main hn

/-- **Definition 1.1** (faces and degrees). The faces of `D` (next-dart orbits) correspond
bijectively to the connected components of the complement of the dissection inside the polygon:
each face `F` goes to the component `φ F` whose closure contains the drawn segment of every dart
of `F` (the segment `[e^{-2iπ i/(n+1)}, e^{-2iπ j/(n+1)}]` of the dart `(i, j)`), and
`faceDegree F` is the number of sides surrounding `φ F`. -/
theorem definition_1_1_faces {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n) :
    ∃ φ : Finset (Dart n) → Set ℂ,
      Set.BijOn φ (faces D : Set (Finset (Dart n)))
          (polygonFaces (n + 1) (toPlane (polygonDissectionCompact D))) ∧
        ∀ F ∈ faces D,
          (∀ d ∈ F, segment ℝ (circlePoint ((d.1 : ℝ) / (n + 1)))
              (circlePoint ((d.2 : ℝ) / (n + 1))) ⊆ closure (φ F)) ∧
          faceDegree F = polygonFaceDegree (n + 1) (toPlane (polygonDissectionCompact D)) (φ F) := by
  exact Proofs.Numbered.Definition1_1Faces.main hn D

/-- **Proposition 1.2** (corrected: the trees are finite). The duality application `φ` is well
defined: for each dissection `D` of `P_{n+1}` (`n ≥ 2`), `dualTree hn D` is the unique plane tree
`t` satisfying `IsFaceSuccessorDual hn D t` (its vertices are labelled bijectively by the faces of
`D` and the `n` sides other than `[1, e^{2iπ/(n+1)}]`, the root by the face adjacent to that side,
adjacency is sharing an edge, and the children are ordered by the face order starting from the
root side, resp. from the parent edge); and `φ` is a bijection from `𝐃_n` onto `𝐓^{(ℓ)}_n`, the
(finite) plane trees with `n` leaves and no vertex with exactly one child.
Convention: the children are taken in the order in which the face successor `nextDart` meets them
(the library's convention), which is the mirror image of the planar order of the paper's figures
(its leftmost path is the library's rightmost one). Mirroring is a bijection of
`𝐓^{(ℓ)}_n` that preserves Galton–Watson laws, so the bijection and every law statement are
unaffected, and the degree statements are stated directly on the dissection. -/
theorem proposition_1_2 {n : ℕ} (hn : 2 ≤ n) :
    (∀ (D : PolygonDissection n) (t : PlaneTree), IsFaceSuccessorDual hn D t ↔ t = dualTree hn D) ∧
      Set.BijOn (dualTree hn) Set.univ
        {t : PlaneTree | t.degreeCount 0 = n ∧ t.degreeCount 1 = 0} := by
  exact Proofs.Numbered.Proposition1_2.main hn

/-- **Definition 1.3.** For an offspring distribution `ρ` with `ρ(1) < 1`, the law
`bienaymeLaw ρ` on (finite or infinite) plane trees has the branching property (1)–(2) of the
definition (`IsBienayme`: the root has `j` children with probability `ρ(j)`, and given this the
`j` subtrees are i.i.d. with the same law) and is the unique probability measure with it; if `ρ`
has mean at most `1`, it is carried by finite trees. -/
theorem definition_1_3 (ρ : PMF ℕ) (h1 : ρ 1 < 1) :
    LocallyFinite.IsBienayme (LocallyFinite.bienaymeLaw ρ.toMeasure) ρ.toMeasure ∧
      (∀ P : Measure LocallyFinite.Tree, IsProbabilityMeasure P →
        LocallyFinite.IsBienayme P ρ.toMeasure → P = LocallyFinite.bienaymeLaw ρ.toMeasure) ∧
      ((∑' j : ℕ, (j : ℝ≥0∞) * ρ j ≤ 1) →
        LocallyFinite.bienaymeLaw ρ.toMeasure (Set.range PlaneTree.toLocallyFinite)ᶜ = 0) := by
  exact Proofs.Numbered.Definition1_3.main ρ h1

/-- **The offspring laws `μ^{(c)}` and `μ`** (Section 1.2, before Proposition 1.4). For
`c ∈ (0, 1/2)`, `μ^{(c)} = geometricTailOffspring hc` has `μ^{(c)}_0 = (1-2c)/(1-c)`,
`μ^{(c)}_1 = 0`, `μ^{(c)}_i = c^{i-1}` (`i ≥ 2`); `μ = μ^{(1 - 1/√2)}` has mean `1`, with
`μ_0 = 2 - √2` and `μ_i = ((2 - √2)/2)^{i-1}` for `i ≥ 2`. -/
theorem proposition_1_4_offspring :
    (∀ (c : ℝ) (hc : c ∈ Set.Ioo 0 (1 / 2 : ℝ)),
      geometricTailOffspring hc 0 = ENNReal.ofReal ((1 - 2 * c) / (1 - c)) ∧
        geometricTailOffspring hc 1 = 0 ∧
        ∀ i, 2 ≤ i → geometricTailOffspring hc i = ENNReal.ofReal (c ^ (i - 1))) ∧
      (∃ hc : 1 - 1 / Real.sqrt 2 ∈ Set.Ioo 0 (1 / 2 : ℝ), mu = geometricTailOffspring hc) ∧
      BGW.StableTrees.IsCritical mu ∧
      mu 0 = ENNReal.ofReal (2 - Real.sqrt 2) ∧ mu 1 = 0 ∧
      ∀ i, 2 ≤ i → mu i = ENNReal.ofReal (((2 - Real.sqrt 2) / 2) ^ (i - 1)) := by
  exact Proofs.Numbered.Proposition1_4Offspring.main

/-- **Proposition 1.4.** For every `c ∈ (0, 1/2)` and `n ≥ 2`, the dual tree `𝒯_n = φ(𝒟_n)` of a
uniform dissection of `P_{n+1}` has law `P_{μ^{(c)}}(· | λ(τ) = n)`; in particular this
conditional law does not depend on `c`. -/
theorem proposition_1_4 {c : ℝ} (hc : c ∈ Set.Ioo 0 (1 / 2 : ℝ)) {n : ℕ} (hn : 2 ≤ n) :
    ((uniformDissectionPMF n).map fun D => (dualTree hn D).toLocallyFinite).toMeasure =
      ProbabilityTheory.cond (LocallyFinite.bienaymeLaw (geometricTailOffspring hc).toMeasure)
        (LocallyFinite.leafCountEvent n) := by
  exact Proofs.Numbered.Proposition1_4.main hc hn

/-- **Lemma 1.5** ([K:leaves, Theorem 3.1]).
`P_μ(λ(τ) = n) ~ n^{-3/2} / (2 √(π √2))` as `n → ∞`. -/
theorem lemma_1_5 :
    (fun n : ℕ => (LocallyFinite.bienaymeLaw mu.toMeasure).real (LocallyFinite.leafCountEvent n))
      ~[atTop] fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ)) / (2 * Real.sqrt (Real.pi * Real.sqrt 2)) := by
  exact Proofs.Numbered.Lemma1_5.main

/-- **Corollary 1.6** (Flajolet–Noy). The number `#𝐃_{n-1}` of dissections of `P_n` satisfies
`#𝐃_{n-1} ~ (1/4) √((99√2 - 140)/π) n^{-3/2} (3 + 2√2)^n`. -/
theorem corollary_1_6 :
    (fun n : ℕ => (Fintype.card (PolygonDissection (n - 1)) : ℝ)) ~[atTop]
      fun n : ℕ => 1 / 4 * Real.sqrt ((99 * Real.sqrt 2 - 140) / Real.pi) *
        (n : ℝ) ^ (-(3 / 2 : ℝ)) * (3 + 2 * Real.sqrt 2) ^ n := by
  exact Proofs.Numbered.Corollary1_6.main

/-- **Definition 1.7** (non-crossing trees). The geometric realisation of the combinatorial
non-crossing trees `NoncrossingTree n` (union of the edge segments, the label `a` at
`e^{-2iπ a/n}`) is a bijection onto the non-crossing trees of `P_n`, `n ≥ 3`. The first conjunct
says what the realisation draws: for each `θ`, exactly the union of the segments
`[e^{-2iπ a/n}, e^{-2iπ b/n}]` over the edges `s(a, b)` of `θ`. -/
theorem definition_1_7 {n : ℕ} (hn : 3 ≤ n) :
    (∀ θ : NoncrossingTree n, toPlane (noncrossingTreeCompacts θ) =
      ⋃ (a : Fin n) (b : Fin n) (_ : s(a, b) ∈ θ.edges),
        segment ℝ (circlePoint ((a : ℝ) / n)) (circlePoint ((b : ℝ) / n))) ∧
    Function.Injective (fun θ : NoncrossingTree n => toPlane (noncrossingTreeCompacts θ)) ∧
      Set.range (fun θ : NoncrossingTree n => toPlane (noncrossingTreeCompacts θ)) =
        {K | IsPolygonNoncrossingTree n K} := by
  exact Proofs.Numbered.Definition1_7.main hn

/-- **The shape `S(𝒞)`** (paragraph after Definition 1.7). The library's `shape hn θ` is the
shape of the non-crossing tree `θ`: the unique plane tree admitting a labelling of its vertices by
the vertices of `θ` as in `IsShapeLabelling` (rooted at `1`, edges preserved, children ordered
clockwise starting from `e^{-2iπ/n}` at the root and from the parent edge elsewhere). -/
theorem definition_1_7_shape {n : ℕ} (hn : 0 < n) (θ : NoncrossingTree n) :
    (∃ ψ, IsShapeLabelling θ (shape hn θ) ψ) ∧
      ∀ τ ψ, IsShapeLabelling θ τ ψ → τ = shape hn θ := by
  exact Proofs.Numbered.Definition1_7Shape.main hn θ

/-- **Theorem 1.8** (Marckert–Panholzer). For `n ≥ 3`, the shape `𝒯_n = S(𝒞_n)` of a uniform
non-crossing tree of `P_n` has law `P̃_ν(· | ζ(τ) = n)`, where `P̃_ν` is the Galton–Watson law
whose root has offspring distribution `ν_∅(k) = 2 · 3^{-k}` (`k ≥ 1`) and whose other vertices have
offspring distribution `ν(k) = 4(k+1) 3^{-k-2}` (`k ≥ 0`). The first conjunct says that these
two formulas define probability distributions. -/
theorem theorem_1_8 :
    (∃ ν₀ ν : PMF ℕ, (∀ k, ν₀ k = if k = 0 then 0 else 2 / (3 : ℝ≥0∞) ^ k) ∧
      ∀ k, ν k = 4 * (k + 1 : ℝ≥0∞) / (3 : ℝ≥0∞) ^ (k + 2)) ∧
    ∀ (ν₀ ν : PMF ℕ), (∀ k, ν₀ k = if k = 0 then 0 else 2 / (3 : ℝ≥0∞) ^ k) →
      (∀ k, ν k = 4 * (k + 1 : ℝ≥0∞) / (3 : ℝ≥0∞) ^ (k + 2)) → ∀ {n : ℕ} (hn : 3 ≤ n),
      ((uniformNoncrossingTreePMF n (by omega)).map fun θ =>
          (shape (by omega) θ).toLocallyFinite).toMeasure =
        LocallyFinite.rootModifiedCondSize ν₀.toMeasure ν.toMeasure n := by
  exact Proofs.Numbered.Theorem1_8.main

/-! ## Section 2 -/

/-- **The Brownian triangulation `𝓑`** (formula (defbl), limit of Theorem 2.1). For every
continuous `e : [0,1] → ℝ`, the compact set `continuousCompacts e` is
`⋃_{s ~ t} [e^{-2iπs}, e^{-2iπt}]`, where `s ~ t` iff `e(s) = e(t) = min_{[s ∧ t, s ∨ t]} e`. Hence
`brownianTriangulationLaw'`, its image under the normalized excursion law, is the law of `𝓑`. -/
theorem theorem_2_1_limit (e : C(unitInterval, ℝ)) :
    toPlane (continuousCompacts e) =
      ⋃ p ∈ {p : unitInterval × unitInterval | e p.1 = e p.2 ∧
          ∀ r, min p.1 p.2 ≤ r → r ≤ max p.1 p.2 → e p.1 ≤ e r},
        segment ℝ (circlePoint p.1) (circlePoint p.2) := by
  exact Proofs.Numbered.Theorem2_1Limit.main e

/-- **Theorem 2.1 (i).** The uniform dissection `𝒟_n` of `P_{n+1}` converges in distribution to the
Brownian triangulation `𝓑`, for the Hausdorff metric on compact subsets of the closed disk. -/
theorem theorem_2_1_i : Tendsto uniformDissectionLaw atTop (𝓝 brownianTriangulationLaw') := by
  exact Proofs.Numbered.Theorem2_1I.main

/-- **Theorem 2.1 (ii).** The uniform non-crossing tree `𝒞_n` of `P_n` converges in distribution to
the Brownian triangulation `𝓑`, for the Hausdorff metric (indexed by `n + 1`, to avoid `n = 0`). -/
theorem theorem_2_1_ii :
    Tendsto (fun n : ℕ => uniformNoncrossingTreeCompactLaw (n + 1) n.succ_pos) atTop
      (𝓝 brownianTriangulationLaw') := by
  exact Proofs.Numbered.Theorem2_1Ii.main

/-- **Lemma 2.2** ([K:leaves, Corollary 3.3]). For `𝒯_n` with law `P_μ(· | λ(τ) = n)`,
`sup_{0 ≤ t ≤ 1} |Λ_{𝒯_n}(2 ζ(𝒯_n) t)/n - t| → 0` in probability. -/
theorem lemma_2_2 {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      ProbabilityTheory.cond (LocallyFinite.bienaymeLaw mu.toMeasure)
        (LocallyFinite.leafCountEvent n)
        {τ | ε < ⨆ t : unitInterval,
          |(leafCountingFunction (toPlaneTree τ) (2 * ((toPlaneTree τ).size : ℝ) * t) : ℝ) / n -
            t|}) atTop (𝓝 0) := by
  exact Proofs.Numbered.Lemma2_2.main hε

/-- **Proposition 2.3.** For `0 < α < β < 1`, `I_n^{α,β}/√n` converges in distribution to
`e(β - α)/√(3√2 - 4)`, where `e` is the normalized Brownian excursion. Here `I_n^{α,β}` is the
number of intersection points of `𝒟_n` with the chord `[e^{-2iπα}, e^{-2iπβ}]` (`0` if the chord is
contained in `𝒟_n`), `𝒟_n` being realised clockwise; the law of `𝒟_n` as a subset of the disk
does not depend on the orientation. -/
theorem proposition_2_3 {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β < 1) :
    Tendsto (fun n : ℕ => intersectionLaw n α β) atTop
      (𝓝 (excursionValueLaw (1 / Real.sqrt (3 * Real.sqrt 2 - 4)) (β - α))) := by
  exact Proofs.Numbered.Proposition2_3.main_of hα hαβ hβ Proofs.Numbered.Remark2_4.main

/-- **Remark 2.4.** Functional convergence in distribution, for the uniform norm on `[0,1]²`, of
`(I_n^{α,β}/√n)_{α,β}` to `(3√2 - 4)^{-1/2} (e(α) + e(β) - 2 inf_{[α ∧ β, α ∨ β]} e)_{α,β}`,
stated in its Skorokhod form: there are, on one probability space, uniform dissections `K n` of
`P_{n+1}` (as compact subsets of the disk) and a normalized excursion `e` such that, almost surely,
`sup_{α,β ∈ [0,1]} |I^{α,β}(K n)/√n - (3√2 - 4)^{-1/2} d_e(α, β)| → 0`. Since the limit is
continuous (separable support), this is equivalent to convergence in distribution in `ℓ^∞([0,1]²)`
(Skorokhod–Dudley–Wichura). -/
theorem remark_2_4 :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (K : ℕ → Ω → NonemptyCompacts ClosedDisk) (e : Ω → C(unitInterval, ℝ)),
      (∀ n, P.map (K n) = (uniformDissectionLaw n : Measure (NonemptyCompacts ClosedDisk))) ∧
        P.map e = (BGW.ContinuumTrees.StandardBrownianExcursion.law :
          Measure C(unitInterval, ℝ)) ∧
        ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => ⨆ p : unitInterval × unitInterval,
          |(chordIntersections (toPlane (K n ω)) p.1 p.2 : ℝ) / Real.sqrt n -
            1 / Real.sqrt (3 * Real.sqrt 2 - 4) * excursionDistance (e ω) p.1 p.2|)
          atTop (𝓝 0) := by
  exact Proofs.Numbered.Remark2_4.main

/-- **Lemma 2.5** (corrected: bound `max(1, |u|)`). Let `𝒞` be a non-crossing tree of `P_n` with
shape `τ`, the vertex of depth-first index `i` and address `u` of `τ` corresponding to the vertex
`e^{-2iπ a/n}`, `a = ψ i`. Then for some `i₀ ∈ {1, …, k_u + 1}` (here zero-based, `0 ≤ i₀ ≤ k_u`),
`|a - #{v ∈ τ : v ≺ u i₀}| ≤ max(1, |u|)`, `≺` the strict lexicographic order. -/
theorem lemma_2_5 {n : ℕ} (hn : 3 ≤ n) (θ : NoncrossingTree n) (τ : PlaneTree)
    (ψ : Fin n → Fin n) (hψ : IsShapeLabelling θ τ ψ) (i : Fin n) (u : List ℕ)
    (hu : τ.vertices[(i : ℕ)]? = some u) :
    ∃ i₀ ≤ ((τ.fringe? u).map PlaneTree.rootDegree).getD 0,
      |((ψ i : ℕ) : ℤ) - ((τ.vertices.filter fun v => decide (v < u ++ [i₀])).length : ℤ)| ≤
        ((max 1 u.length : ℕ) : ℤ) := by
  exact Proofs.Numbered.Lemma2_5.main hn θ τ ψ hψ i u hu

/-- **Lemma 2.6.** For the shape `𝒯_n` of a uniform non-crossing tree of `P_n`,
`sup_{0 ≤ t ≤ 1} |𝒵_{𝒯_n}(2nt)/n - t| → 0` in probability (indexed by `n + 1`). -/
theorem lemma_2_6 {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (uniformNoncrossingTreePMF (n + 1) n.succ_pos).toOuterMeasure
      {θ | ε < ⨆ t : unitInterval,
        |visitedCountLin (shape n.succ_pos θ) (2 * ((n : ℝ) + 1) * t) / ((n : ℝ) + 1) - t|})
      atTop (𝓝 0) := by
  exact Proofs.Numbered.Lemma2_6.main hε

/-- **Theorem 2.7 (i)** (corrected). Let `𝒜 ⊆ {3, 4, …}` be nonempty. There is a unique
`c_𝒜 ∈ (0,1)` with `∑_{i ∈ 𝒜-1} i c_𝒜^{i-1} = 1`; `ν_𝒜` (`ν_𝒜(0) = p_𝒜 = 1 - ∑_{i ∈ 𝒜-1} c_𝒜^{i-1}`,
`ν_𝒜(i) = c_𝒜^{i-1}` on `𝒜 - 1`) is a probability distribution with finite variance
`σ_𝒜² > 0`; and, with `d = gcd {a - 2 : a ∈ 𝒜}` and `H` the semigroup generated by the `a - 2`,
along `n → ∞` with `n - 2 ∈ H` (equivalently `𝐃^{(𝒜)}_{n-1} ≠ ∅`),
`#𝐃^{(𝒜)}_{n-1} ~ d c_𝒜² p_𝒜^{3/2} n^{-3/2} (c_𝒜 p_𝒜)^{-n} / √(2π σ_𝒜²)`.
The paper's constant `√(ν_𝒜(2)⁴ ν_𝒜(0)³ / (2πσ_𝒜²))` and rate `(ν_𝒜(2) ν_𝒜(0))^{-n}` are the case
`3 ∈ 𝒜`, `d = 1`. -/
theorem theorem_2_7_i {A : Set ℕ} (hA : A.Nonempty) (hA3 : ∀ a ∈ A, 3 ≤ a) :
    (cA A ∈ Set.Ioo 0 1 ∧ degreeMeanSeries A (cA A) = 1 ∧
      ∀ c ∈ Set.Ioo (0 : ℝ) 1, degreeMeanSeries A c = 1 → c = cA A) ∧
    ((∀ i, 0 ≤ nuA A i) ∧ HasSum (nuA A) 1 ∧
      Summable (fun i : ℕ => (i : ℝ) ^ 2 * nuA A i) ∧ 0 < sigmaSqA A) ∧
    (fun n : ℕ => ((dissectionsWithFaceDegrees A (n - 1)).card : ℝ)) ~[atTop ⊓ 𝓟 {n | n - 2 ∈ semigroupA A}]
      fun n : ℕ => (spanA A : ℝ) * cA A ^ 2 * pA A ^ (3 / 2 : ℝ) /
        Real.sqrt (2 * Real.pi * sigmaSqA A) * (n : ℝ) ^ (-(3 / 2 : ℝ)) *
        (cA A * pA A)⁻¹ ^ n := by
  exact Proofs.Numbered.Theorem2_7I.main hA hA3

/-- **Theorem 2.7 (ii).** Let `𝒜 ⊆ {3, 4, …}` be nonempty. A uniform element `𝒟^{(𝒜)}_n` of
`𝐃^{(𝒜)}_n` converges in distribution to the Brownian triangulation, for the Hausdorff metric,
as `n → ∞` along the `n` with `𝐃^{(𝒜)}_n ≠ ∅`. -/
theorem theorem_2_7_ii {A : Set ℕ} (hA : A.Nonempty) (hA3 : ∀ a ∈ A, 3 ≤ a) :
    Tendsto (fun n : ℕ => constrainedDissectionLaw A n)
      (atTop ⊓ 𝓟 {n | (dissectionsWithFaceDegrees A n).Nonempty})
      (𝓝 brownianTriangulationLaw') := by
  exact Proofs.Numbered.Theorem2_7Ii.main hA hA3

/-! ## Section 3 -/

/-- **Theorem 3.1.** For every `k ≥ 0`, `[𝒯_n]_k → [𝒯_∞]_k` in distribution, where `𝒯_n` has law
`P_μ(· | λ(τ) = n)` and `𝒯_∞` is the critical `μ`-Galton–Watson tree conditioned to survive
(`kestenLaw mu`); `[τ]_k = truncate k τ`. Stated setwise (for every set `S` of finite trees), which
on the countable discrete space of finite trees is convergence in distribution (equivalently, of
every atom, the limit being a probability measure). -/
theorem theorem_3_1 (k : ℕ) (S : Set PlaneTree) :
    Tendsto (fun n : ℕ =>
      ProbabilityTheory.cond (LocallyFinite.bienaymeLaw mu.toMeasure)
        (LocallyFinite.leafCountEvent n) {T | LocallyFinite.truncate k T ∈ S}) atTop
      (𝓝 (kestenLaw mu {T | LocallyFinite.truncate k T ∈ S})) := by
  exact Proofs.Numbered.Theorem3_1.main k S

/-- **Remark 3.2** (corrected: criticality added). Theorem 3.1 holds for every critical offspring
distribution `ν` with finite variance such that `P_ν(λ(τ) = n) > 0` for every `n` large enough. -/
theorem remark_3_2 {ν : PMF ℕ} (hc : BGW.StableTrees.IsCritical ν)
    (hfin : MemLp (fun j : ℕ => (j : ℝ)) 2 ν.toMeasure)
    (hpos : ∀ᶠ n in atTop, 0 < LocallyFinite.bienaymeLaw ν.toMeasure
      (LocallyFinite.leafCountEvent n)) (k : ℕ) (S : Set PlaneTree) :
    Tendsto (fun n : ℕ =>
      ProbabilityTheory.cond (LocallyFinite.bienaymeLaw ν.toMeasure)
        (LocallyFinite.leafCountEvent n) {T | LocallyFinite.truncate k T ∈ S}) atTop
      (𝓝 (kestenLaw ν {T | LocallyFinite.truncate k T ∈ S})) := by
  exact Proofs.Numbered.Remark3_2.main hc hfin hpos k S

/-- **Lemma 3.3.** There is `ε > 0` such that for every sequence of positive integers `i_n` with
`i_n ≤ n^ε` (`n ≥ 1`), `P_{μ,i_n}(λ(𝔣) = n) ~ i_n P_μ(λ(τ) = n)`. -/
theorem lemma_3_3 :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i : ℕ → ℕ, (∀ n, 1 ≤ n → 1 ≤ i n ∧ (i n : ℝ) ≤ (n : ℝ) ^ ε) →
      (fun n : ℕ => (Measure.pi fun _ : Fin (i n) =>
          LocallyFinite.bienaymeLaw mu.toMeasure).real (forestLeafCountEvent (i n) n))
        ~[atTop] fun n : ℕ => (i n : ℝ) *
          (LocallyFinite.bienaymeLaw mu.toMeasure).real (LocallyFinite.leafCountEvent n) := by
  exact Proofs.Numbered.Lemma3_3.main

/-- **Proposition 3.4.** The degree `δ^{(n)}` of the face of `𝒟_n` adjacent to the side
`[1, e^{2iπ/(n+1)}]` converges in distribution to `X`,
`P(X = k) = (k-1) μ_{k-1} = (k-1) ((2 - √2)/2)^{k-2}` for `k ≥ 3` (a probability distribution). -/
theorem proposition_3_4 :
    HasSum (fun k : ℕ => if 3 ≤ k then ((k : ℝ) - 1) * ((2 - Real.sqrt 2) / 2) ^ (k - 2) else 0)
        1 ∧
      ∀ k : ℕ, Tendsto (fun n : ℕ =>
        ((uniformDissectionPMF n).toOuterMeasure {D | rootFaceDegree D = k}).toReal) atTop
        (𝓝 (if 3 ≤ k then ((k : ℝ) - 1) * ((2 - Real.sqrt 2) / 2) ^ (k - 2) else 0)) := by
  exact Proofs.Numbered.Proposition3_4.main

/-- **Proposition 3.5** (corrected: the limit is `1`). With `β = 1/μ_2 = 2 + √2`, for every
`c > 0`, `P(log_β n - c log_β log_β n ≤ D^{(n)} ≤ log_β n + c log_β log_β n) → 1`, where
`D^{(n)}` is the maximal face degree of `𝒟_n`. -/
theorem proposition_3_5 {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => ((uniformDissectionPMF n).toOuterMeasure
      {D | Real.logb (2 + Real.sqrt 2) n -
            c * Real.logb (2 + Real.sqrt 2) (Real.logb (2 + Real.sqrt 2) n) ≤ maxFaceDegree D ∧
          (maxFaceDegree D : ℝ) ≤ Real.logb (2 + Real.sqrt 2) n +
            c * Real.logb (2 + Real.sqrt 2) (Real.logb (2 + Real.sqrt 2) n)}).toReal)
      atTop (𝓝 1) := by
  exact Proofs.Numbered.Proposition3_5.main hc

/-- **Proposition 3.6.** The number `∂^{(n)}` of diagonals of `𝒟_n` adjacent to the vertex `1`
converges in distribution to the sum of two independent geometric variables `G` with
`P(G = j) = μ_0 (1 - μ_0)^j` (`1 - μ_0 = √2 - 1`): `P(∂^{(n)} = k) → (k+1) μ_0² (1 - μ_0)^k`. The
first two conjuncts say that `G` is a probability distribution and that the limit is the law of the
sum of two independent copies. -/
theorem proposition_3_6 :
    HasSum (fun j : ℕ => (2 - Real.sqrt 2) * (Real.sqrt 2 - 1) ^ j) 1 ∧
      (∀ k : ℕ, ∑ j ∈ Finset.range (k + 1),
          (2 - Real.sqrt 2) * (Real.sqrt 2 - 1) ^ j * ((2 - Real.sqrt 2) * (Real.sqrt 2 - 1) ^ (k - j)) =
        ((k : ℝ) + 1) * (2 - Real.sqrt 2) ^ 2 * (Real.sqrt 2 - 1) ^ k) ∧
      ∀ k : ℕ, Tendsto (fun n : ℕ =>
        ((uniformDissectionPMF n).toOuterMeasure {D | rootVertexDegree D = k}).toReal) atTop
        (𝓝 (((k : ℝ) + 1) * (2 - Real.sqrt 2) ^ 2 * (Real.sqrt 2 - 1) ^ k)) := by
  exact Proofs.Numbered.Proposition3_6.main

/-- **Theorem 3.7.** With `b = 1/(1 - μ_0) = √2 + 1`, for every `c > 0`,
`P(Δ^{(n)} ≥ log_b n + (1 + c) log_b log_b n) → 0`, where `Δ^{(n)}` is the maximal number of
diagonals of `𝒟_n` adjacent to a vertex of `P_{n+1}`. -/
theorem theorem_3_7 {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => ((uniformDissectionPMF n).toOuterMeasure
      {D | Real.logb (Real.sqrt 2 + 1) n +
          (1 + c) * Real.logb (Real.sqrt 2 + 1) (Real.logb (Real.sqrt 2 + 1) n) ≤
        maxVertexDegree D}).toReal) atTop (𝓝 0) := by
  exact Proofs.Numbered.Theorem3_7.main hc

/-- **Remark 3.8.** There is `C > 0` such that `P_{μ,i}(λ(𝔣) = n) ≤ C i P_μ(λ(τ) = n)` for all
integers `i, n ≥ 1`. -/
theorem remark_3_8 :
    ∃ C : ℝ, 0 < C ∧ ∀ i n : ℕ, 1 ≤ i → 1 ≤ n →
      (Measure.pi fun _ : Fin i => LocallyFinite.bienaymeLaw mu.toMeasure).real
          (forestLeafCountEvent i n) ≤
        C * i * (LocallyFinite.bienaymeLaw mu.toMeasure).real (LocallyFinite.leafCountEvent n) := by
  exact Proofs.Numbered.Remark3_8.main

end NoncrossingConfigurations
