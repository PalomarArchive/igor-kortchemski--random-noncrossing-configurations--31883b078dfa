module

-- Mathlib modules only; none of them is re-exported by another one of the list.
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.MetricSpace.Holder

/-!
# Theorems 2.1, 2.7 and 3.7 of *Random non-crossing plane configurations*

This file restates, importing only Mathlib, results of the Lean formalization of N. Curien and
I. Kortchemski, *Random non-crossing plane configurations: A conditioned Galton-Watson tree
approach*: Theorem 2.1 (i) and (ii), Theorem 2.7 (i) and (ii) and Theorem 3.7, and also Lemma 1.5,
Corollary 1.6 and Propositions 2.3, 3.4, 3.5 and 3.6, together with every definition they reach.
Theorem 2.7 (i) and (ii) and Proposition 3.5 are stated in their corrected form, and
Proposition 3.6 with its geometric law made explicit (marked at each statement). A checker compares
this text mechanically with the formalization, and readers can read it as the statement of what is
proved; the other numbered results of the paper are proved in the development and mapped to the
paper in its report.

Conventions.
* `PolygonDissection n` is the set `𝐃_n` of dissections of the polygon `P_{n+1}`, encoded by the
  noncrossing diagonals on the labels `Fin (n + 1)`; `polygonDissectionCompact` draws it in the
  closed unit disk, the label `j` at `exp(-2iπ j/(n+1))` (the drawing is clockwise, the paper's
  counterclockwise; the uniform law on `𝐃_n` is invariant under complex conjugation).
* `NoncrossingTree n` is the set of non-crossing trees of `P_n` (labels `Fin n`, the label `a` at
  `exp(-2iπ a/n)`); `noncrossingTreeCompacts` draws it in the closed disk.
* Random compact sets are laws on the nonempty compact subsets of the closed unit disk, with the
  Hausdorff topology and its Borel σ-algebra; convergence in distribution is weak convergence.
  Probabilities under the uniform dissection are outer measures of `uniformDissectionPMF n`.
* Trees are `PlaneTree` (finite, zero-based child addresses) and `LocallyFinite.Tree` (finite or
  infinite, positive child indices); `bienaymeLaw μ` is the Galton–Watson law with offspring law
  `μ` and `leafCountEvent n` the event that the tree is finite with `n` leaves.
* The Brownian triangulation is `⋃_{s ~ t} [exp(-2iπs), exp(-2iπt)]` (formalized as the closure
  of this union together with the point `1`, which adds nothing for a continuous `e`), with `s ~ t` iff
  `e(s) = e(t) = min_{[s ∧ t, s ∨ t]} e`, for the normalized Brownian excursion `e`, constructed
  as the Euclidean norm of three independent Brownian bridges (themselves built from the Brownian
  motion obtained by the Kolmogorov extension and Kolmogorov–Chentsov theorems).

Holes. A `sorry` stands for a proof omitted in this statement-only file: for the main results,
for well-definedness facts used inside definitions (the `..._proof_N` construction holes and the
named lemmas reached by definitions), and, once, for a definition: the shape
`BGW.Combinatorics.NonCrossingTree.shape` of a non-crossing tree, characterised by
`NoncrossingConfigurations.definition_1_7_shape` (it is the unique plane tree admitting a shape
labelling) and which, moreover, does not affect the uniform law of non-crossing trees (all its
weights are `1`). Explicit instance arguments and local spellings (`≤ᵣ`, `twoComplex[...]`,
`minU[...]`, and so on) only fix which instance path is used; they change no value.
-/

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.auxLemma false
set_option warn.classDefReducibility false
open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace Asymptotics
open scoped ENNReal NNReal Sym2

noncomputable section

-- The order on `ℝ` through the `Preorder` instance (membership in `Set.Icc`), and through the
-- `LinearOrder` instance (`Set.projIcc`). Only spellings.
local infix:50 " ≤ᵣ " => @LE.le ℝ (@Preorder.toLE ℝ Real.instPreorder)
local infix:50 " ≤ₗ " => @LE.le ℝ (@Preorder.toLE ℝ (@PartialOrder.toPreorder ℝ
  (@SemilatticeInf.toPartialOrder ℝ (@Lattice.toSemilatticeInf ℝ
    (@DistribLattice.toLattice ℝ (@instDistribLatticeOfLinearOrder ℝ Real.linearOrder))))))

-- The disk geometry below uses the normed-ring structure of `ℂ` coming from its normed field
-- structure; the laws use the one coming from `CommCStarAlgebra`, spelled by the notations
-- below. Both give the same metric; this is only a spelling and it changes no value.
attribute [-instance] CommCStarAlgebra.toNormedCommRing

local notation "complexPseudoMetricNF" => @SeminormedRing.toPseudoMetricSpace ℂ
  (@SeminormedCommRing.toSeminormedRing ℂ
    (@NormedCommRing.toSeminormedCommRing ℂ
      (@NormedField.toNormedCommRing ℂ Complex.instNormedField)))
local notation "complexPseudoMetricCStar" => @SeminormedRing.toPseudoMetricSpace ℂ
  (@SeminormedCommRing.toSeminormedRing ℂ
    (@NormedCommRing.toSeminormedCommRing ℂ
      (@CommCStarAlgebra.toNormedCommRing ℂ instCommCStarAlgebraComplex)))
-- The real segment in `ℂ`, with the scalar action of `ℝ` through the `CommCStarAlgebra` path.
local notation "segmentCStar" => @segment ℝ ℂ Real.semiring Real.partialOrder
  Complex.instAddCommMonoid (@Algebra.toSMul ℝ ℂ
    (@Semifield.toCommSemiring ℝ (@Field.toSemifield ℝ (@NormedField.toField ℝ Real.normedField)))
    (@Ring.toSemiring ℂ (@SeminormedRing.toRing ℂ (@SeminormedCommRing.toSeminormedRing ℂ
      (@NormedCommRing.toSeminormedCommRing ℂ
        (@CommCStarAlgebra.toNormedCommRing ℂ instCommCStarAlgebraComplex)))))
    (@NormedAlgebra.toAlgebra ℝ ℂ Real.normedField (@SeminormedCommRing.toSeminormedRing ℂ
      (@NormedCommRing.toSeminormedCommRing ℂ
        (@CommCStarAlgebra.toNormedCommRing ℂ instCommCStarAlgebraComplex)))
      (@RCLike.toNormedAlgebra ℂ Complex.instRCLike)))
-- Numerals `2` with the auxiliary lemma named at each use. Only a spelling.
macro "twoComplex[" h:term "]" : term =>
  `(@OfNat.ofNat ℂ (nat_lit 2) (@instOfNatAtLeastTwo ℂ (nat_lit 2) Complex.instNatCast $h))
macro "twoReal[" h:term "]" : term =>
  `(@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast $h))
macro "twoENNReal[" h:term "]" : term =>
  `(@OfNat.ofNat ℝ≥0∞ (nat_lit 2) (@instOfNatAtLeastTwo ℝ≥0∞ (nat_lit 2) _ $h))
-- `min` and `max` on `unitInterval` through the `Subtype` instances, with the order arguments
-- given by the auxiliary lemmas named at each use. Only a spelling; it changes no value.
macro "minU[" h:term "]" : term =>
  `(@Min.min unitInterval (@Subtype.instMin ℝ Real.instMin $h fun x => x ∈ unitInterval))
macro "maxU[" h:term "]" : term =>
  `(@Max.max unitInterval (@Subtype.instMax ℝ Real.instMax $h fun x => x ∈ unitInterval))

/-! ## Brownian motion and the normalized Brownian excursion -/

namespace MeasureTheory

variable {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {P : ∀ J : Finset ι, Measure (Π j : J, α j)}
variable [∀ i, TopologicalSpace (α i)] [∀ i, SecondCountableTopology (α i)]
  [∀ i, TopologicalSpace.IsCompletelyPseudoMetrizableSpace (α i)] [∀ i, BorelSpace (α i)]
  [∀ I, IsFiniteMeasure (P I)]

/-- The content `projectiveFamilyContent hP` is σ-subadditive. -/
theorem isSigmaSubadditive_projectiveFamilyContent (hP : IsProjectiveMeasureFamily P) :
    (projectiveFamilyContent hP).IsSigmaSubadditive := by
  sorry

/-- The projective limit (Kolmogorov extension) of a projective family of finite measures on
products of second-countable completely pseudo-metrizable spaces. -/
noncomputable def projectiveLimit (P : ∀ J : Finset ι, Measure (Π j : J, α j))
    [∀ i, IsFiniteMeasure (P i)] (hP : IsProjectiveMeasureFamily P) : Measure (Π i, α i) :=
  (projectiveFamilyContent hP).measure isSetSemiring_measurableCylinders
    generateFrom_measurableCylinders.symm.le (isSigmaSubadditive_projectiveFamilyContent hP)

end MeasureTheory

namespace ProbabilityTheory

/-- If `X` is a pre-Brownian process, it has a measurable modification that is locally
`β`-Hölder for `0 < β < 1/2`. -/
theorem IsPreBrownianReal.exists_continuous_modification.{u_2} {Ω : Type u_2}
    {mΩ : MeasurableSpace Ω} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (h : IsPreBrownianReal X P) :
    ∃ Y : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (Y t)) ∧ (∀ t, Y t =ᵐ[P] X t)
      ∧ ∀ ω t (β : ℝ≥0) (_ : 0 < β) (_ : β < ⨆ n, (((n + 2 : ℕ) : ℝ) - 1) / (2 * (n + 2 : ℕ))),
        ∃ U ∈ 𝓝 t, ∃ C, HolderOnWith C β (Y · ω) U := by
  sorry

/-- A continuous modification of a pre-Brownian process. -/
protected noncomputable def IsPreBrownianReal.mk.{u_2} {Ω : Type u_2} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (X : ℝ≥0 → Ω → ℝ) (h : IsPreBrownianReal X P) : ℝ≥0 → Ω → ℝ :=
  h.exists_continuous_modification.choose

/-- The covariance matrix `min s t` of Brownian motion at the times of `I`. -/
def brownianCovMatrix (I : Finset ℝ≥0) : Matrix I I ℝ := Matrix.of fun s t ↦ min s.1 t.1

theorem gaussianProjectiveFamily._proof_1 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry

/-- The centred Gaussian law with covariance `min s t` on `ℝ^I`. -/
noncomputable def gaussianProjectiveFamily (I : Finset ℝ≥0) : Measure (I → ℝ) :=
  multivariateGaussian 0 (brownianCovMatrix I) |>.map
    (MeasurableEquiv.toLp twoENNReal[gaussianProjectiveFamily._proof_1] (I → ℝ)).symm

theorem isProjectiveMeasureFamily_gaussianProjectiveFamily :
    IsProjectiveMeasureFamily (α := fun _ ↦ ℝ) gaussianProjectiveFamily := by
  sorry

theorem gaussianLimit._proof_1 :
    ∀ (i : ℝ≥0), TopologicalSpace.IsCompletelyPseudoMetrizableSpace ℝ := by sorry
theorem gaussianLimit._proof_2 :
    ∀ (i : Finset ℝ≥0), IsFiniteMeasure (gaussianProjectiveFamily i) := by sorry

/-- The law of Brownian motion on `ℝ^{ℝ≥0}`: the projective limit of `gaussianProjectiveFamily`. -/
noncomputable def gaussianLimit : Measure (ℝ≥0 → ℝ) :=
  @projectiveLimit ℝ≥0 (fun _ => ℝ) _ _ _ gaussianLimit._proof_1 _ gaussianProjectiveFamily
    gaussianLimit._proof_2 isProjectiveMeasureFamily_gaussianProjectiveFamily

/-- The canonical process on `ℝ^{ℝ≥0}`. -/
def preBrownian : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun t ω ↦ ω t

theorem isPreBrownianReal_preBrownian : IsPreBrownianReal preBrownian gaussianLimit := by
  sorry

/-- Brownian motion: the continuous modification of the canonical process under `gaussianLimit`. -/
noncomputable def brownian : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := isPreBrownianReal_preBrownian.mk

end ProbabilityTheory

namespace BGW.ContinuumTrees.BrownianBridge

/-- A unit-interval time viewed as a nonnegative real time. -/
def time (t : unitInterval) : ℝ≥0 := ⟨(t : ℝ), unitInterval.nonneg t⟩

theorem path._proof_1 (ω : ℝ≥0 → ℝ) : Continuous fun t : unitInterval =>
    brownian (time t) ω - brownian 0 ω - (t : ℝ) * (brownian 1 ω - brownian 0 ω) := by
  sorry

/-- The Brownian bridge `B t - B 0 - t (B 1 - B 0)` on `[0,1]`. -/
noncomputable def path (ω : ℝ≥0 → ℝ) : C(unitInterval, ℝ) where
  toFun t := brownian (time t) ω - brownian 0 ω - (t : ℝ) * (brownian 1 ω - brownian 0 ω)
  continuous_toFun := path._proof_1 ω

theorem law._proof_1 : IsProbabilityMeasure (Measure.map path gaussianLimit) := by sorry

/-- The law of the standard Brownian bridge on `[0,1]`. -/
noncomputable def law : ProbabilityMeasure C(unitInterval, ℝ) :=
  ⟨Measure.map path gaussianLimit, law._proof_1⟩

end BGW.ContinuumTrees.BrownianBridge

namespace BGW.ContinuumTrees.StandardBrownianExcursion

theorem radialPath._proof_1 (b : Fin 3 → C(unitInterval, ℝ)) :
    Continuous fun t : unitInterval => Real.sqrt ((b 0 t) ^ 2 + (b 1 t) ^ 2 + (b 2 t) ^ 2) := by
  sorry

/-- The Euclidean norm of three real paths. -/
noncomputable def radialPath (b : Fin 3 → C(unitInterval, ℝ)) : C(unitInterval, ℝ) where
  toFun t := Real.sqrt ((b 0 t) ^ 2 + (b 1 t) ^ 2 + (b 2 t) ^ 2)
  continuous_toFun := radialPath._proof_1 b

theorem law._proof_1 : IsProbabilityMeasure
    (Measure.pi fun _ : Fin 3 => (BrownianBridge.law : Measure C(unitInterval, ℝ))) := by
  sorry

/-- The law of the normalized Brownian excursion: the Euclidean norm of three independent
standard Brownian bridges (a BES(3) bridge). -/
noncomputable def law : ProbabilityMeasure C(unitInterval, ℝ) :=
  let bridges : ProbabilityMeasure (Fin 3 → C(unitInterval, ℝ)) :=
    ⟨Measure.pi (fun _ : Fin 3 => (BrownianBridge.law : Measure C(unitInterval, ℝ))),
      law._proof_1⟩
  bridges.map radialPath

end BGW.ContinuumTrees.StandardBrownianExcursion

/-! ## Disk geometry and chord-coded compact sets -/

/-- The minimum of `g` on the interval between `s` and `t`. -/
noncomputable def BGW.ContinuumTrees.Coding.intervalMin
    (g : C(unitInterval, ℝ)) (s t : unitInterval) : ℝ :=
  sInf (g '' Set.uIcc s t)

/-- The closed unit disk of `ℂ`. -/
abbrev BGW.Laminations.ClosedDisk := @Metric.closedBall ℂ complexPseudoMetricNF 0 1

-- Nonempty compact subsets of the closed disk, with the topology of `ℂ` written through the
-- `CommCStarAlgebra` path. Only a spelling.
local notation "compactsCStar" => @NonemptyCompacts BGW.Laminations.ClosedDisk
  (@instTopologicalSpaceSubtype ℂ (fun x : ℂ => x ∈ BGW.Laminations.ClosedDisk)
    (@UniformSpace.toTopologicalSpace ℂ
      (@PseudoMetricSpace.toUniformSpace ℂ complexPseudoMetricCStar)))

namespace BGW.Laminations

/-- The Borel σ-algebra of the Hausdorff topology on nonempty compact subsets of the disk. -/
noncomputable scoped instance instMeasurableSpaceLaminationCompacts :
    MeasurableSpace compactsCStar := borel _

scoped instance instBorelSpaceLaminationCompacts :
    BorelSpace compactsCStar := ⟨rfl⟩

open scoped BGW.Laminations

theorem boundaryPoint._proof_2 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
theorem boundaryPoint._proof_1 : ∀ (t : unitInterval),
    Complex.exp (-2 * Real.pi * Complex.I * ((t : ℝ) : ℂ)) ∈ ClosedDisk := by sorry

/-- The boundary point `exp(-2iπt)`. -/
noncomputable def boundaryPoint (t : unitInterval) : ClosedDisk :=
  ⟨Complex.exp (-twoComplex[boundaryPoint._proof_2] * Real.pi * Complex.I * ((t : ℝ) : ℂ)),
    boundaryPoint._proof_1 t⟩

/-- The chord `[exp(-2iπs), exp(-2iπt)]`. -/
noncomputable def chord (s t : unitInterval) : Set ClosedDisk :=
  {z | (z : ℂ) ∈ segment ℝ (boundaryPoint s : ℂ) (boundaryPoint t : ℂ)}

/-- The union of the chords of the pairs of `E` and of the degenerate chord at time `0` (the point
`1`). -/
noncomputable def codedSet (E : Set (unitInterval × unitInterval)) : Set ClosedDisk :=
  chord 0 0 ∪ ⋃ p ∈ E, chord p.1 p.2

theorem codedCompactsOfRelation._proof_1 : ∀ (E : Set (unitInterval × unitInterval)),
    IsCompact (closure (codedSet E)) := by sorry
theorem codedCompactsOfRelation._proof_2 : ∀ (E : Set (unitInterval × unitInterval)),
    (closure (codedSet E)).Nonempty := by sorry

/-- The compact set coded by a relation: the closure of `codedSet E`. -/
noncomputable def codedCompactsOfRelation
    (E : Set (unitInterval × unitInterval)) : NonemptyCompacts ClosedDisk where
  carrier := closure (codedSet E)
  isCompact' := codedCompactsOfRelation._proof_1 E
  nonempty' := codedCompactsOfRelation._proof_2 E

theorem continuousChordRelation._proof_1 : @Std.MinEqOr ℝ Real.instMin := by sorry
theorem continuousChordRelation._proof_2 : @Std.MaxEqOr ℝ Real.instMax := by sorry

/-- The minimality relation of a continuous path: `f(s ∧ t) = f(s ∨ t) = min_{[s ∧ t, s ∨ t]} f`. -/
def continuousChordRelation (f : C(unitInterval, ℝ)) :
    Set (unitInterval × unitInterval) :=
  {p |
    f (minU[continuousChordRelation._proof_1] p.1 p.2) =
        f (maxU[continuousChordRelation._proof_2] p.1 p.2) ∧
      f (minU[continuousChordRelation._proof_1] p.1 p.2) =
        BGW.ContinuumTrees.Coding.intervalMin f p.1 p.2}

/-- The compact set coded by a continuous path `f`: the closure of the union of the chords
`[exp(-2iπs), exp(-2iπt)]` over the pairs related by the minimality relation of `f`. -/
noncomputable def continuousCompacts (f : C(unitInterval, ℝ)) :
    NonemptyCompacts ClosedDisk :=
  codedCompactsOfRelation (continuousChordRelation f)

end BGW.Laminations

/-! ## Polygon dissections -/

namespace BGW.Combinatorics.Dissection

open BGW.Laminations
open scoped Fin.NatCast

/-- The side `s(i, i+1)` of the polygon (indices mod `n + 1`). -/
def boundarySide {n : ℕ} (i : Fin (n+1)) : Sym2 (Fin (n+1)) := s(i, i+1)

def IsBoundary {n : ℕ} (e : Sym2 (Fin (n+1))) : Prop := ∃ i, e = boundarySide i

/-- A diagonal: a pair of distinct vertices that is not a side. -/
def IsDiagonal {n : ℕ} (e : Sym2 (Fin (n+1))) : Prop := ¬e.IsDiag ∧ ¬IsBoundary e

/-- `b` lies strictly between `a` and `c` in cyclic order. -/
def CyclicBetween {n : ℕ} (a b c : Fin (n+1)) : Prop :=
  0 < (b-a).val ∧ (b-a).val < (c-a).val

/-- Two chords cross when their endpoints strictly alternate on the boundary. -/
def Cross {n : ℕ} (e f : Sym2 (Fin (n+1))) : Prop :=
  ∃ a b c d : Fin (n+1), e = s(a,c) ∧ f = s(b,d) ∧
    CyclicBetween a b c ∧ CyclicBetween c d a

/-- A dissection of the polygon with vertices `Fin (n+1)`: a set of pairwise noncrossing
diagonals. -/
structure PolygonDissection (n : ℕ) where
  diagonals : Finset (Sym2 (Fin (n+1)))
  isDiagonal : ∀ e ∈ diagonals, IsDiagonal e
  noncrossing : ∀ e ∈ diagonals, ∀ f ∈ diagonals, ¬Cross e f

theorem PolygonDissection.ext {n : ℕ} (D D' : PolygonDissection n)
    (h : D.diagonals = D'.diagonals) : D = D' := by sorry

noncomputable def PolygonDissection.instFintype (n : ℕ) : Fintype (PolygonDissection n) :=
  Fintype.ofInjective PolygonDissection.diagonals fun _ _ h => PolygonDissection.ext _ _ h
attribute [instance] PolygonDissection.instFintype

def IsEdge {n : ℕ} (D : PolygonDissection n) (e : Sym2 (Fin (n+1))) : Prop :=
  IsBoundary e ∨ e ∈ D.diagonals

abbrev Dart (n : ℕ) := Fin (n+1) × Fin (n+1)

/-- A valid dart: either orientation of a diagonal, or a side oriented as `(i, i+1)`. -/
def IsDart {n : ℕ} (D : PolygonDissection n) (d : Dart n) : Prop :=
  s(d.1,d.2) ∈ D.diagonals ∨ ∃ i, d = (i,i+1)

noncomputable def darts {n : ℕ} (D : PolygonDissection n) : Finset (Dart n) := by
  classical
  exact Finset.univ.filter (IsDart D)

/-- The next vertex after `u` around `v` (the neighbour `w ≠ u` of `v` minimising `u - w` mod
`n + 1`); `u` itself if there is none. -/
noncomputable def nextVertex {n : ℕ} (D : PolygonDissection n) (v u : Fin (n+1)) : Fin (n+1) := by
  classical
  exact if h : {w | w ≠ u ∧ IsEdge D s(v,w)}.Nonempty then
    Function.argminOn (fun w : Fin (n+1) => (u-w).val) _ h
  else u

/-- The face successor: from the dart `(u, v)`, the next edge at `v`. -/
noncomputable def nextDart {n : ℕ} (D : PolygonDissection n) (d : Dart n) : Dart n :=
  (d.2, nextVertex D d.2 d.1)

/-- The orbit of the dart `d` under the face successor. -/
noncomputable def faceOf {n : ℕ} (D : PolygonDissection n) (d : Dart n) : Finset (Dart n) :=
  (List.iterate (nextDart D) d (Fintype.card (Dart n))).toFinset

/-- The faces of `D`: the orbits of the darts under the face successor `nextDart`. -/
noncomputable def faces {n : ℕ} (D : PolygonDissection n) : Finset (Finset (Dart n)) :=
  (darts D).image (faceOf D)

/-- The degree of a face: its number of sides. -/
def faceDegree {n : ℕ} (F : Finset (Dart n)) : ℕ := F.card

/-- The root dart `0 → 1`. -/
def rootDart (n : ℕ) : Dart n := (0,1)

/-- The face adjacent to the root side `s(0, 1)`. -/
noncomputable def rootFace {n : ℕ} (D : PolygonDissection n) : Finset (Dart n) :=
  faceOf D (rootDart n)

end BGW.Combinatorics.Dissection

namespace BGW.Laminations

open BGW.Combinatorics.Dissection

theorem polygonVertexTime._proof_3 {n : ℕ} (i : Fin (n + 1)) :
    (0 : ℝ) ≤ᵣ (i.val : ℝ) / (n + 1) ∧ (i.val : ℝ) / (n + 1) ≤ᵣ 1 := by sorry

noncomputable def polygonVertexTime {n : ℕ} (i : Fin (n + 1)) : unitInterval :=
  ⟨(i.val : ℝ) / (n + 1), polygonVertexTime._proof_3 i⟩

def polygonDissectionRelation {n : ℕ} (D : PolygonDissection n) :
    Set (unitInterval × unitInterval) :=
  {p | ∃ i j : Fin (n + 1), IsEdge D s(i, j) ∧
    p = (polygonVertexTime i, polygonVertexTime j)}

/-- The dissection `D` drawn in the closed disk: the union of its sides and diagonals, the label
`j` at `exp(-2iπ j/(n+1))`. -/
noncomputable def polygonDissectionCompact {n : ℕ} (D : PolygonDissection n) :
    NonemptyCompacts ClosedDisk :=
  BGW.Laminations.codedCompactsOfRelation (polygonDissectionRelation D)

end BGW.Laminations

namespace BGW.Combinatorics.Dissection

noncomputable def dissectionWeight (w : ℕ → ℝ≥0∞) {n : ℕ} (D : PolygonDissection n) : ℝ≥0∞ :=
  ∏ F ∈ faces D, w (faceDegree F - 1)

noncomputable def dissectionNormalizer (w : ℕ → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  ∑ D : PolygonDissection n, dissectionWeight w D

end BGW.Combinatorics.Dissection

namespace BGW.Probability

noncomputable def weightedFinitePMF {X : Type*} [Fintype X] (W : X → ℝ≥0∞) (h0 : ∑ x, W x ≠ 0)
    (htop : ∑ x, W x ≠ ∞) : PMF X :=
  PMF.normalize W (by rwa [tsum_fintype]) (by rwa [tsum_fintype])

theorem weightedFinitePMFNNReal._proof_1 {X : Type*} [Fintype X] (W : X → ℝ≥0)
    (h : 0 < ∑ x, W x) : ∑ x, (W x : ℝ≥0∞) ≠ 0 := by sorry
theorem weightedFinitePMFNNReal._proof_2 {X : Type*} [Fintype X] (W : X → ℝ≥0) :
    ∑ x, (W x : ℝ≥0∞) ≠ ⊤ := by sorry

noncomputable def weightedFinitePMFNNReal {X : Type*} [Fintype X] (W : X → ℝ≥0)
    (h : 0 < ∑ x, W x) : PMF X :=
  weightedFinitePMF (fun x => (W x : ℝ≥0∞)) (weightedFinitePMFNNReal._proof_1 W h)
    (weightedFinitePMFNNReal._proof_2 W)

end BGW.Probability

namespace BGW.Combinatorics.Dissection

noncomputable def weightedDissectionPMF (w : ℕ → ℝ≥0∞) (n : ℕ) (hpos : 0 < dissectionNormalizer w n)
    (htop : dissectionNormalizer w n ≠ ∞) : PMF (PolygonDissection n) :=
  BGW.Probability.weightedFinitePMF (dissectionWeight w) hpos.ne' htop

theorem uniformDissectionPMF._proof_1 (n : ℕ) : 0 < dissectionNormalizer (fun _ => 1) n := by
  sorry
theorem uniformDissectionPMF._proof_2 (n : ℕ) : dissectionNormalizer (fun _ => 1) n ≠ ⊤ := by
  sorry

/-- The uniform law on the dissections of `P_{n+1}`. -/
noncomputable def uniformDissectionPMF (n : ℕ) : PMF (PolygonDissection n) :=
  weightedDissectionPMF (fun _ => 1) n (uniformDissectionPMF._proof_1 n)
    (uniformDissectionPMF._proof_2 n)

end BGW.Combinatorics.Dissection

namespace BGW.Laminations

open BGW.Combinatorics.Dissection

/-- The law of the uniform dissection of `P_{n+1}`, drawn in the closed disk. -/
noncomputable def uniformDissectionLaw (n : ℕ) : ProbabilityMeasure compactsCStar :=
  ⟨((uniformDissectionPMF n).map polygonDissectionCompact).toMeasure, inferInstance⟩

end BGW.Laminations

/-! ## Non-crossing trees -/

namespace BGW

/-- Finite rooted ordered trees. -/
def PlaneTree : Type := WType (fun n : ℕ => Fin n)

namespace PlaneTree

def equivChildren : PlaneTree ≃ List PlaneTree :=
  (WType.equivSigma (fun n : ℕ => Fin n)).trans List.equivSigmaTuple.symm

/-- The ordered subtrees attached to the root. -/
def children (t : PlaneTree) : List PlaneTree := equivChildren t

def fold {β : Type*} (g : List β → β) : PlaneTree → β :=
  WType.elim β fun ⟨_, f⟩ => g (List.ofFn f)

/-- The number of children of the root. -/
def rootDegree (t : PlaneTree) : ℕ := t.children.length

/-- The number of vertices. (The `Zero ℕ` instance of the sum is spelled explicitly; only a
spelling.) -/
def size : PlaneTree → ℕ := fold fun ns => 1 + @List.sum ℕ instAddNat
  (@AddZero.toZero ℕ (@AddZeroClass.toAddZero ℕ (@AddMonoid.toAddZeroClass ℕ Nat.instAddMonoid))) ns

/-- The numbers of children of the vertices, in depth-first order. -/
def degrees : PlaneTree → List ℕ := fold fun ds => ds.length :: ds.flatten

/-- The addresses (zero-based child indices from the root) of the vertices, in depth-first
order. -/
def vertices : PlaneTree → List (List ℕ) :=
  fold fun vs => [] :: (vs.mapIdx (fun i v => v.map (fun u => i :: u))).flatten

end PlaneTree

end BGW

namespace BGW.Combinatorics.NonCrossingTree

open BGW BGW.Combinatorics.Dissection

def ChordCross {n : ℕ} : Sym2 (Fin n) → Sym2 (Fin n) → Prop :=
  match n with
  | 0 => fun _ _ => False
  | _ + 1 => fun e f => Dissection.Cross e f

def chordGraph {n : ℕ} (edges : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (↑edges : Set (Sym2 (Fin n)))

/-- A tree drawn by noncrossing straight chords on `n` clockwise boundary labels. -/
structure NoncrossingTree (n : ℕ) where
  edges : Finset (Sym2 (Fin n))
  noLoops : ∀ e ∈ edges, ¬e.IsDiag
  isTree : (chordGraph edges).IsTree
  noncrossing : ∀ e ∈ edges, ∀ f ∈ edges, ¬ChordCross e f

theorem NoncrossingTree.ext {n : ℕ} {θ θ' : NoncrossingTree n}
    (h : θ.edges = θ'.edges) : θ = θ' := by
  sorry

noncomputable instance noncrossingTreeFintype (n : ℕ) : Fintype (NoncrossingTree n) := by
  classical
  refine Fintype.ofInjective (fun θ : NoncrossingTree n => θ.edges) ?_
  intro s t h
  exact NoncrossingTree.ext h

/-- The shape of a non-crossing tree (a plane tree): a definition hole, characterised by
`NoncrossingConfigurations.definition_1_7_shape` below. -/
noncomputable def shape {n : ℕ} (hn : 0 < n) (θ : NoncrossingTree n) : PlaneTree := by
  sorry

/-- The weight of a plane-tree shape: `w` of the root degree at the root (`1` if the root has no
child), `w` of the graph degree (children plus one) at the other vertices. -/
def planeShapeWeight (w : ℕ → ℝ≥0) (t : PlaneTree) : ℝ≥0 :=
  (if t.rootDegree = 0 then 1 else w t.rootDegree) *
    (t.degrees.tail.map fun k => w (k + 1)).prod

noncomputable def noncrossingTreeWeight (w : ℕ → ℝ≥0) {n : ℕ} (hn : 0 < n)
    (θ : NoncrossingTree n) : ℝ≥0 :=
  planeShapeWeight w (shape hn θ)

noncomputable def partitionFunction (w : ℕ → ℝ≥0) (n : ℕ) (hn : 0 < n) : ℝ≥0 :=
  ∑ θ : NoncrossingTree n, noncrossingTreeWeight w hn θ

noncomputable def simplyGeneratedNoncrossingTreePMF (w : ℕ → ℝ≥0) (n : ℕ) (hn : 0 < n)
    (h : 0 < partitionFunction w n hn) : PMF (NoncrossingTree n) :=
  BGW.Probability.weightedFinitePMFNNReal (noncrossingTreeWeight w hn) h

theorem partitionFunction_uniform_pos (n : ℕ) (hn : 0 < n) :
    0 < partitionFunction (fun _ => 1) n hn := by
  sorry

/-- The uniform law on the non-crossing trees of `P_n` (all weights `1`). -/
noncomputable def uniformNoncrossingTreePMF (n : ℕ) (hn : 0 < n) : PMF (NoncrossingTree n) :=
  simplyGeneratedNoncrossingTreePMF (fun _ => 1) n hn (partitionFunction_uniform_pos n hn)

end BGW.Combinatorics.NonCrossingTree

namespace BGW.Laminations

open BGW.Combinatorics.NonCrossingTree

/-- The time `j / n`, clamped to `[0,1]`. -/
def clockTime {n : ℕ} (j : Fin n) : unitInterval :=
  Set.projIcc 0 1 zero_le_one ((j : ℝ) / n)

def noncrossingTreeChordRelation {n : ℕ} (θ : NoncrossingTree n) :
    Set (unitInterval × unitInterval) :=
  {p | ∃ a b : Fin n, s(a, b) ∈ θ.edges ∧ p = (clockTime a, clockTime b)}

/-- The non-crossing tree `θ` drawn in the closed disk: the union of its edge chords, the label
`a` at `exp(-2iπ a/n)`. -/
def noncrossingTreeCompacts {n : ℕ} (θ : NoncrossingTree n) : compactsCStar :=
  codedCompactsOfRelation (noncrossingTreeChordRelation θ)

/-- The law of the uniform non-crossing tree of `P_n`, drawn in the closed disk. -/
noncomputable def uniformNoncrossingTreeCompactLaw (n : ℕ) (hn : 0 < n) :
    ProbabilityMeasure compactsCStar :=
  ⟨((uniformNoncrossingTreePMF n hn).map noncrossingTreeCompacts).toMeasure, inferInstance⟩

end BGW.Laminations

/-! ## Galton–Watson trees -/

namespace BGW.LocallyFinite

/-- Addresses of vertices: lists of positive child indices (the root is `[]`). -/
abbrev Address := List ℕ

/-- A field assigning a finite offspring count to each address. -/
abbrev Offspring := Address → ℕ

/-- Invalid children have zero offspring. -/
def Canonical (f : Offspring) : Prop :=
  ∀ (u : Address) (j : ℕ), ¬(1 ≤ j ∧ j ≤ f u) → f (u ++ [j]) = 0

/-- Locally finite plane trees (finite or infinite), as canonical offspring fields. -/
abbrev Tree := {f : Offspring // Canonical f}

/-- Keep the offspring count at an address only if every step of the address is a valid child
of the retained counts above it. -/
def pruneRaw (f : Offspring) : Address → ℕ
  | [] => f []
  | j :: u => if 1 ≤ j ∧ j ≤ f [] then pruneRaw (fun v => f (j :: v)) u else 0

theorem canonical_pruneRaw (f : Offspring) : Canonical (pruneRaw f) := by
  sorry

/-- The tree obtained from an offspring field by discarding the counts at absent addresses. -/
def prune (f : Offspring) : Tree := ⟨pruneRaw f, canonical_pruneRaw f⟩

/-- Independent offspring counts with law `μ`, one for each address. -/
noncomputable def offspringFieldLaw (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    Measure Offspring :=
  Measure.infinitePi (fun _ : Address => μ)

/-- The Bienaymé–Galton–Watson law with offspring law `μ`. -/
noncomputable def bienaymeLaw (μ : Measure ℕ) [IsProbabilityMeasure μ] : Measure Tree :=
  (offspringFieldLaw μ).map prune

end BGW.LocallyFinite

namespace BGW.PlaneTree

/-- Offspring count at a positive-index address; invalid addresses have count zero. -/
def offspringAt : PlaneTree → List ℕ → ℕ
  | t, [] => t.rootDegree
  | _, 0 :: _ => 0
  | t, (i + 1) :: u => ((t.children[i]?).map (fun s => offspringAt s u)).getD 0

theorem canonical_offspringAt (t : PlaneTree) : LocallyFinite.Canonical t.offspringAt := by
  sorry

/-- A finite plane tree as a locally finite tree. -/
def toLocallyFinite (t : PlaneTree) : LocallyFinite.Tree :=
  ⟨t.offspringAt, t.canonical_offspringAt⟩

/-- The number of vertices with `k` children. -/
def degreeCount (t : PlaneTree) (k : ℕ) : ℕ := t.degrees.count k

end BGW.PlaneTree

/-- The set of trees `t.toLocallyFinite` with `t` a finite plane tree satisfying `Q`. -/
def BGW.StableTrees.LeafConditioning.finiteTreeEvent (Q : BGW.PlaneTree → Prop) :
    Set BGW.LocallyFinite.Tree :=
  {T | ∃ t : BGW.PlaneTree, t.toLocallyFinite = T ∧ Q t}

/-- `{λ(τ) = n}`: the finite trees with `n` leaves. -/
def BGW.LocallyFinite.leafCountEvent (n : ℕ) : Set BGW.LocallyFinite.Tree :=
  BGW.StableTrees.LeafConditioning.finiteTreeEvent fun t => t.degreeCount 0 = n

namespace BGW.Combinatorics.Dissection

theorem geometricTailWeight._proof_1 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry

/-- The weights `μ^{(c)}_0 = (1-2c)/(1-c)`, `μ^{(c)}_1 = 0`, `μ^{(c)}_k = c^{k-1}` (`k ≥ 2`). -/
noncomputable def geometricTailWeight (c : ℝ) (k : ℕ) : ℝ≥0∞ :=
  if k = 0 then ENNReal.ofReal ((1 - twoReal[geometricTailWeight._proof_1] * c) / (1 - c))
    else if k = 1 then 0 else ENNReal.ofReal (c ^ (k - 1))

theorem geometricTailWeight_hasSum {c : ℝ} (hc : c ∈ Set.Ioo 0 (1 / 2 : ℝ)) :
    HasSum (geometricTailWeight c) 1 := by
  sorry

/-- The offspring law `μ^{(c)}`, `0 < c < 1/2`. (In the body, the numeral `2` of the hypothesis is
spelled with its auxiliary lemma; only a spelling.) -/
noncomputable def geometricTailOffspring : {c : ℝ} → c ∈ Set.Ioo 0 (1 / 2 : ℝ) → PMF ℕ :=
  fun {c} (hc : c ∈ Set.Ioo 0 (1 / twoReal[geometricTailWeight._proof_1])) =>
    ⟨geometricTailWeight c, geometricTailWeight_hasSum hc⟩

end BGW.Combinatorics.Dissection

namespace BGW.Laminations

open BGW.Combinatorics.Dissection

theorem geometricTailCriticalParam._proof_1 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry

/-- The critical parameter `c = 1 - 1/√2`. -/
noncomputable def geometricTailCriticalParam : ℝ :=
  1 - (Real.sqrt twoReal[geometricTailCriticalParam._proof_1])⁻¹

theorem geometricTailCriticalParam_mem : geometricTailCriticalParam ∈ Set.Ioo 0 (1 / 2 : ℝ) := by
  sorry

/-- The critical offspring law `μ = μ^{(1 - 1/√2)}`. -/
noncomputable def geometricTailCriticalOffspring : PMF ℕ :=
  geometricTailOffspring geometricTailCriticalParam_mem

end BGW.Laminations

/-! ## Definitions of the paper -/

namespace NoncrossingConfigurations

open BGW BGW.Laminations BGW.Combinatorics.Dissection BGW.Combinatorics.NonCrossingTree

/-- The critical offspring distribution `μ = μ^{(1 - 1/√2)}` of Section 1.2:
`μ_0 = 2 - √2`, `μ_1 = 0`, `μ_i = ((2 - √2)/2)^{i-1}` for `i ≥ 2`. -/
def mu : PMF ℕ := geometricTailCriticalOffspring

/-- The law of the Brownian triangulation `𝓑 = ⋃_{s ~ t} [e^{-2iπs}, e^{-2iπt}]`, with `s ~ t` iff
`e(s) = e(t) = min_{[s ∧ t, s ∨ t]} e`, for the normalized Brownian excursion `e` (formalized as
the closure of the union, with the point `1`; see `continuousCompacts`). -/
noncomputable def brownianTriangulationLaw' : ProbabilityMeasure compactsCStar :=
  BGW.ContinuumTrees.StandardBrownianExcursion.law.map continuousCompacts

/-- The underlying subset of the plane of a compact subset of the closed disk. -/
def toPlane (K : compactsCStar) : Set ℂ :=
  Subtype.val '' (K : Set ClosedDisk)

-- The auxiliary lemma of the numeral `2 : ℂ`, named as in the formalization. Only a spelling.
theorem polygonVertex._proof_1 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry

/-- The boundary point `e^{-2iπα}`. -/
def circlePoint (α : ℝ) : ℂ :=
  Complex.exp (-twoComplex[polygonVertex._proof_1] * Real.pi * Complex.I * (α : ℂ))

/-- `I^{α,β}` (before Proposition 2.3) for a configuration `K ⊆ ℂ`: the number of intersection
points of `K` with the chord `[e^{-2iπα}, e^{-2iπβ}]`, with the convention `0` if the chord is
contained in `K`. -/
def chordIntersections (K : Set ℂ) (α β : ℝ) : ℕ := by
  classical
  exact if segmentCStar (circlePoint α) (circlePoint β) ⊆ K then 0
    else (K ∩ segmentCStar (circlePoint α) (circlePoint β)).ncard

/-- The law of `I_n^{α,β}/√n` for the uniform dissection `𝒟_n` of `P_{n+1}`, drawn in the closed
disk. -/
def intersectionLaw (n : ℕ) (α β : ℝ) : ProbabilityMeasure ℝ :=
  ⟨((uniformDissectionPMF n).map fun D =>
      (chordIntersections (toPlane (polygonDissectionCompact D)) α β : ℝ) / Real.sqrt n).toMeasure,
    inferInstance⟩

theorem excursionValueLaw._proof_1 : (0 : ℝ) ≤ₗ 1 := by sorry

/-- The law of `a · e(t)` for the normalized Brownian excursion `e` (`t` is clamped to `[0,1]`). -/
def excursionValueLaw (a t : ℝ) : ProbabilityMeasure ℝ :=
  BGW.ContinuumTrees.StandardBrownianExcursion.law.map
    fun e => a * e (Set.projIcc 0 1 excursionValueLaw._proof_1 t)

/-- The shape labellings (paragraph after Definition 1.7): `ψ` maps the depth-first index `i` of
each vertex of the plane tree `τ` (its address `τ.vertices[i]`) to the boundary label of the
corresponding vertex of the non-crossing tree `θ` of `P_n` (label `a` = vertex `e^{-2iπ a/n}`):
`τ` has `n` vertices, `ψ` is a bijection, the root goes to the label `0`, the edges of `θ` are the
images of the parent–child pairs of `τ`, and the children of each vertex are ordered clockwise
starting from its parent edge (from the direction of `e^{-2iπ/n}` at the root). -/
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

/-- `𝐃^{(𝒜)}_n`: the dissections of `P_{n+1}` all of whose faces have degree in `A`. -/
def dissectionsWithFaceDegrees (A : Set ℕ) (n : ℕ) : Finset (PolygonDissection n) := by
  classical
  exact Finset.univ.filter fun D => ∀ F ∈ faces D, faceDegree F ∈ A

/-- `∑_{i ∈ 𝒜 - 1} i c^{i-1}`. -/
def degreeMeanSeries (A : Set ℕ) (c : ℝ) : ℝ := by
  classical
  exact ∑' i : ℕ, if i + 1 ∈ A then (i : ℝ) * c ^ (i - 1) else 0

/-- `c_𝒜`: the infimum of the roots in `(0,1)` of `∑_{i ∈ 𝒜 - 1} i c^{i-1} = 1`. -/
def cA (A : Set ℕ) : ℝ :=
  sInf {c : ℝ | c ∈ Set.Ioo 0 1 ∧ degreeMeanSeries A c = 1}

/-- `ν_𝒜`: `ν_𝒜(0) = 1 - ∑_{i ∈ 𝒜-1} c_𝒜^{i-1}`, `ν_𝒜(i) = c_𝒜^{i-1}` for `i ∈ 𝒜 - 1`, and `0`
otherwise. -/
def nuA (A : Set ℕ) (i : ℕ) : ℝ := by
  classical
  exact if i = 0 then 1 - ∑' j : ℕ, (if j + 1 ∈ A then cA A ^ (j - 1) else 0)
    else if i + 1 ∈ A then cA A ^ (i - 1) else 0

/-- `p_𝒜 = ν_𝒜(0)`. -/
def pA (A : Set ℕ) : ℝ := nuA A 0

/-- `σ_𝒜²`, the variance of `ν_𝒜`. -/
def sigmaSqA (A : Set ℕ) : ℝ :=
  (∑' i : ℕ, (i : ℝ) ^ 2 * nuA A i) - (∑' i : ℕ, (i : ℝ) * nuA A i) ^ 2

/-- `d = gcd {a - 2 : a ∈ 𝒜}`, written as the largest common divisor of the `a - 2`
(`𝒜 ⊆ {3, 4, …}` nonempty makes it well defined). -/
def spanA (A : Set ℕ) : ℕ :=
  sSup {d : ℕ | ∀ a ∈ A, d ∣ a - 2}

/-- `H`, the additive semigroup of finite sums of the `a - 2`, `a ∈ 𝒜` (the empty sum `0`
included). -/
def semigroupA (A : Set ℕ) : AddSubmonoid ℕ :=
  AddSubmonoid.closure ((fun a => a - 2) '' A)

open scoped Classical in
theorem uniformOnFinset._proof_1.{u_1} : ∀ {α : Type u_1} (s : Finset α), s.Nonempty →
    (∑ a ∈ s, (if a ∈ s then ((s.card : ℝ≥0∞))⁻¹ else 0)) = 1 := by
  sorry
open scoped Classical in
theorem uniformOnFinset._proof_2.{u_1} : ∀ {α : Type u_1} (s : Finset α), ∀ a ∉ s,
    (if a ∈ s then ((s.card : ℝ≥0∞))⁻¹ else 0) = 0 := by
  sorry

/-- The uniform probability distribution on a nonempty finite set `s`. -/
def uniformOnFinset {α : Type*} (s : Finset α) (h : s.Nonempty) : PMF α := by
  classical
  exact PMF.ofFinset (fun a => if a ∈ s then ((s.card : ℝ≥0∞))⁻¹ else 0) s
    (uniformOnFinset._proof_1 s h) (fun a ha => uniformOnFinset._proof_2 s a ha)

/-- The law of a uniform element of `𝐃^{(𝒜)}_n`, drawn in the closed disk (the uniform
dissection law when `𝐃^{(𝒜)}_n = ∅`). -/
def constrainedDissectionLaw (A : Set ℕ) (n : ℕ) : ProbabilityMeasure compactsCStar :=
  if h : (dissectionsWithFaceDegrees A n).Nonempty then
    ⟨((uniformOnFinset _ h).map polygonDissectionCompact).toMeasure, inferInstance⟩
  else uniformDissectionLaw n

/-- `δ^{(n)}`: the degree of the face adjacent to the root side. -/
def rootFaceDegree {n : ℕ} (D : PolygonDissection n) : ℕ :=
  faceDegree (rootFace D)

/-- `D^{(n)}`: the maximal degree of a face. -/
def maxFaceDegree {n : ℕ} (D : PolygonDissection n) : ℕ :=
  (faces D).sup faceDegree

/-- The number of diagonals of `D` adjacent to the vertex `v`. -/
def vertexDiagonalDegree {n : ℕ} (D : PolygonDissection n) (v : Fin (n + 1)) : ℕ := by
  classical
  exact (D.diagonals.filter fun e => v ∈ e).card

theorem rootVertexDegree._proof_1 {n : ℕ} :
    @NeZero ℕ (@Zero.ofOfNat0 ℕ (instOfNatNat (nat_lit 0))) (n + 1) := by sorry

/-- `∂^{(n)}`: the number of diagonals adjacent to the vertex `1` (label `0`). (The numeral `0` of
`Fin (n + 1)` is spelled with its auxiliary lemma; only a spelling.) -/
def rootVertexDegree {n : ℕ} (D : PolygonDissection n) : ℕ :=
  vertexDiagonalDegree D (@OfNat.ofNat (Fin (n + 1)) (nat_lit 0)
    (@Fin.instOfNat (n + 1) rootVertexDegree._proof_1 (nat_lit 0)))

/-- `Δ^{(n)}`: the maximal number of diagonals adjacent to a vertex of `P_{n+1}`. -/
def maxVertexDegree {n : ℕ} (D : PolygonDissection n) : ℕ :=
  Finset.univ.sup (vertexDiagonalDegree D)

/-! ## Statements -/

/-- **The shape `S(𝒞)`** (paragraph after Definition 1.7). `shape hn θ` is the unique plane tree
admitting a shape labelling of the non-crossing tree `θ` (this pins the definition hole
`shape`). -/
theorem definition_1_7_shape {n : ℕ} (hn : 0 < n) (θ : NoncrossingTree n) :
    (∃ ψ, IsShapeLabelling θ (shape hn θ) ψ) ∧
      ∀ τ ψ, IsShapeLabelling θ τ ψ → τ = shape hn θ := by
  sorry

/-- **Lemma 1.5.** For the critical `μ`-Galton–Watson tree, the probability to have `n` leaves
satisfies `P_μ(λ(τ) = n) ~ n^{-3/2} / (2 √(π √2))` as `n → ∞`. -/
theorem lemma_1_5 :
    (fun n : ℕ => (LocallyFinite.bienaymeLaw mu.toMeasure).real (LocallyFinite.leafCountEvent n))
      ~[atTop] fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ)) / (2 * Real.sqrt (Real.pi * Real.sqrt 2)) := by
  sorry

/-- **Corollary 1.6** (Flajolet–Noy). The number `#𝐃_{n-1}` of dissections of `P_n` satisfies
`#𝐃_{n-1} ~ (1/4) √((99√2 - 140)/π) n^{-3/2} (3 + 2√2)^n`. -/
theorem corollary_1_6 :
    (fun n : ℕ => (Fintype.card (PolygonDissection (n - 1)) : ℝ)) ~[atTop]
      fun n : ℕ => 1 / 4 * Real.sqrt ((99 * Real.sqrt 2 - 140) / Real.pi) *
        (n : ℝ) ^ (-(3 / 2 : ℝ)) * (3 + 2 * Real.sqrt 2) ^ n := by
  sorry

/-- **Theorem 2.1 (i).** The uniform dissection `𝒟_n` of `P_{n+1}` converges in distribution to the
Brownian triangulation `𝓑`, for the Hausdorff metric on compact subsets of the closed disk. -/
theorem theorem_2_1_i : Tendsto uniformDissectionLaw atTop (𝓝 brownianTriangulationLaw') := by
  sorry

/-- **Theorem 2.1 (ii).** The uniform non-crossing tree `𝒞_n` of `P_n` converges in distribution to
the Brownian triangulation `𝓑`, for the Hausdorff metric (indexed by `n + 1`, to avoid `n = 0`). -/
theorem theorem_2_1_ii :
    Tendsto (fun n : ℕ => uniformNoncrossingTreeCompactLaw (n + 1) n.succ_pos) atTop
      (𝓝 brownianTriangulationLaw') := by
  sorry

/-- **Proposition 2.3.** For `0 < α < β < 1`, `I_n^{α,β}/√n` converges in distribution to
`e(β - α)/√(3√2 - 4)`, where `e` is the normalized Brownian excursion. Here `I_n^{α,β}` is the
number of intersection points of `𝒟_n` with the chord `[e^{-2iπα}, e^{-2iπβ}]` (`0` if the chord is
contained in `𝒟_n`). -/
theorem proposition_2_3 {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β < 1) :
    Tendsto (fun n : ℕ => intersectionLaw n α β) atTop
      (𝓝 (excursionValueLaw (1 / Real.sqrt (3 * Real.sqrt 2 - 4)) (β - α))) := by
  sorry

/-- **Theorem 2.7 (i)** (corrected). Let `𝒜 ⊆ {3, 4, …}` be nonempty. There is a unique
`c_𝒜 ∈ (0,1)` with `∑_{i ∈ 𝒜-1} i c_𝒜^{i-1} = 1`; `ν_𝒜` is a probability distribution with finite
variance `σ_𝒜² > 0`; and, with `d = gcd {a - 2 : a ∈ 𝒜}` and `H` the semigroup generated by the
`a - 2`, along `n → ∞` with `n - 2 ∈ H` (equivalently `𝐃^{(𝒜)}_{n-1} ≠ ∅`),
`#𝐃^{(𝒜)}_{n-1} ~ d c_𝒜² p_𝒜^{3/2} n^{-3/2} (c_𝒜 p_𝒜)^{-n} / √(2π σ_𝒜²)`. -/
theorem theorem_2_7_i {A : Set ℕ} (hA : A.Nonempty) (hA3 : ∀ a ∈ A, 3 ≤ a) :
    (cA A ∈ Set.Ioo 0 1 ∧ degreeMeanSeries A (cA A) = 1 ∧
      ∀ c ∈ Set.Ioo (0 : ℝ) 1, degreeMeanSeries A c = 1 → c = cA A) ∧
    ((∀ i, 0 ≤ nuA A i) ∧ HasSum (nuA A) 1 ∧
      Summable (fun i : ℕ => (i : ℝ) ^ 2 * nuA A i) ∧ 0 < sigmaSqA A) ∧
    (fun n : ℕ => ((dissectionsWithFaceDegrees A (n - 1)).card : ℝ)) ~[atTop ⊓ 𝓟 {n | n - 2 ∈ semigroupA A}]
      fun n : ℕ => (spanA A : ℝ) * cA A ^ 2 * pA A ^ (3 / 2 : ℝ) /
        Real.sqrt (2 * Real.pi * sigmaSqA A) * (n : ℝ) ^ (-(3 / 2 : ℝ)) *
        (cA A * pA A)⁻¹ ^ n := by
  sorry

/-- **Theorem 2.7 (ii)** (corrected: along the sizes `n` with `𝐃^{(𝒜)}_n ≠ ∅`). Let `𝒜 ⊆ {3, 4, …}` be nonempty. A uniform element `𝒟^{(𝒜)}_n` of
`𝐃^{(𝒜)}_n` converges in distribution to the Brownian triangulation, for the Hausdorff metric,
as `n → ∞` along the `n` with `𝐃^{(𝒜)}_n ≠ ∅`. -/
theorem theorem_2_7_ii {A : Set ℕ} (hA : A.Nonempty) (hA3 : ∀ a ∈ A, 3 ≤ a) :
    Tendsto (fun n : ℕ => constrainedDissectionLaw A n)
      (atTop ⊓ 𝓟 {n | (dissectionsWithFaceDegrees A n).Nonempty})
      (𝓝 brownianTriangulationLaw') := by
  sorry

/-- **Proposition 3.4.** The degree `δ^{(n)}` of the face of `𝒟_n` adjacent to the root side
converges in distribution to `X`, `P(X = k) = (k-1) ((2 - √2)/2)^{k-2}` for `k ≥ 3`. -/
theorem proposition_3_4 :
    HasSum (fun k : ℕ => if 3 ≤ k then ((k : ℝ) - 1) * ((2 - Real.sqrt 2) / 2) ^ (k - 2) else 0)
        1 ∧
      ∀ k : ℕ, Tendsto (fun n : ℕ =>
        ((uniformDissectionPMF n).toOuterMeasure {D | rootFaceDegree D = k}).toReal) atTop
        (𝓝 (if 3 ≤ k then ((k : ℝ) - 1) * ((2 - Real.sqrt 2) / 2) ^ (k - 2) else 0)) := by
  sorry

/-- **Proposition 3.5** (corrected: the limit is `1`). With `β = 2 + √2`, for every `c > 0`,
`P(log_β n - c log_β log_β n ≤ D^{(n)} ≤ log_β n + c log_β log_β n) → 1`, where `D^{(n)}` is the
maximal face degree of `𝒟_n`. -/
theorem proposition_3_5 {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => ((uniformDissectionPMF n).toOuterMeasure
      {D | Real.logb (2 + Real.sqrt 2) n -
            c * Real.logb (2 + Real.sqrt 2) (Real.logb (2 + Real.sqrt 2) n) ≤ maxFaceDegree D ∧
          (maxFaceDegree D : ℝ) ≤ Real.logb (2 + Real.sqrt 2) n +
            c * Real.logb (2 + Real.sqrt 2) (Real.logb (2 + Real.sqrt 2) n)}).toReal)
      atTop (𝓝 1) := by
  sorry

/-- **Proposition 3.6** (the paper's geometric law made explicit). The number `∂^{(n)}` of diagonals of `𝒟_n` adjacent to the vertex `1`
converges in distribution to the sum of two independent geometric variables `G` with
`P(G = j) = μ_0 (1 - μ_0)^j`, `μ_0 = 2 - √2`: `P(∂^{(n)} = k) → (k+1) μ_0² (1 - μ_0)^k`. -/
theorem proposition_3_6 :
    HasSum (fun j : ℕ => (2 - Real.sqrt 2) * (Real.sqrt 2 - 1) ^ j) 1 ∧
      (∀ k : ℕ, ∑ j ∈ Finset.range (k + 1),
          (2 - Real.sqrt 2) * (Real.sqrt 2 - 1) ^ j * ((2 - Real.sqrt 2) * (Real.sqrt 2 - 1) ^ (k - j)) =
        ((k : ℝ) + 1) * (2 - Real.sqrt 2) ^ 2 * (Real.sqrt 2 - 1) ^ k) ∧
      ∀ k : ℕ, Tendsto (fun n : ℕ =>
        ((uniformDissectionPMF n).toOuterMeasure {D | rootVertexDegree D = k}).toReal) atTop
        (𝓝 (((k : ℝ) + 1) * (2 - Real.sqrt 2) ^ 2 * (Real.sqrt 2 - 1) ^ k)) := by
  sorry

/-- **Theorem 3.7.** With `b = √2 + 1`, for every `c > 0`,
`P(Δ^{(n)} ≥ log_b n + (1 + c) log_b log_b n) → 0`, where `Δ^{(n)}` is the maximal number of
diagonals of `𝒟_n` adjacent to a vertex of `P_{n+1}`. -/
theorem theorem_3_7 {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => ((uniformDissectionPMF n).toOuterMeasure
      {D | Real.logb (Real.sqrt 2 + 1) n +
          (1 + c) * Real.logb (Real.sqrt 2 + 1) (Real.logb (Real.sqrt 2 + 1) n) ≤
        maxVertexDegree D}).toReal) atTop (𝓝 0) := by
  sorry

end NoncrossingConfigurations

end
