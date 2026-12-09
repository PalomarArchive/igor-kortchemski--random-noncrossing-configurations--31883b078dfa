module

public import NoncrossingConfigurations.Defs
public import BGW.Laminations.TreeDissectionBridgeAux
public import BGW.Combinatorics.Dissection.DualTreeAux
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Strict.Extreme
public import Mathlib.Topology.Connected.Clopen

/-!
# Proof of Definition 1.1 (faces and degrees)

Helper declarations for the proof of Definition 1.1 (faces and degrees). The statement itself is
frozen in `NoncrossingConfigurations.Statements` (`NoncrossingConfigurations.definition_1_1_faces`),
whose proof refers to the declarations of this module.

A face orbit is described by its parent edge `{a, b}` (`a < b`, traversed as the dart `(b, a)`)
and its child edges (the library's interval description of faces). The geometric face attached to
a face orbit is the intersection of the open half-planes lying to the right of its darts (the
darts are drawn clockwise). Signs of the signed areas of triangles of polygon vertices are
computed explicitly, which yields the convexity, disjointness, frontier, coverage and incidence
properties.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set Asymptotics
open BGW BGW.Laminations BGW.Combinatorics.Dissection BGW.Combinatorics.NonCrossingTree
open BGW.StableTrees.LeafConditioning (toPlaneTree)
open scoped ENNReal NNReal

namespace NoncrossingConfigurations.Proofs.Numbered.Definition1_1Faces

noncomputable section

section Helpers

open BGW.Laminations.ConditionedDissection

/-- The segment drawn by a dart, in the clockwise realization used by the library. -/
private noncomputable def drawnSegment {n : ℕ} (d : Dart n) : Set ℂ :=
  segment ℝ (NoncrossingConfigurations.circlePoint ((d.1 : ℝ) / (n + 1)))
    (NoncrossingConfigurations.circlePoint ((d.2 : ℝ) / (n + 1)))

/-- Reversed polygon time: its clockwise boundary point is `polygonVertex m k`. -/
private noncomputable def reverseVertexTime {m k : ℕ} (hk : k < m) : unitInterval :=
  ⟨1 - (k : ℝ) / m, by
    have hm : (0 : ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt hk
    exact sub_nonneg.mpr ((div_le_one hm).mpr (by exact_mod_cast hk.le)), by
    have hnonneg : (0 : ℝ) ≤ (k : ℝ) / m := by positivity
    linarith⟩

private theorem image_chord (a b : unitInterval) :
    Subtype.val '' chord a b = segment ℝ (boundaryPoint a : ℂ) (boundaryPoint b : ℂ) := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hw
  · intro hz
    have hdisk : z ∈ ClosedDisk :=
      (convex_closedBall (0 : ℂ) 1).segment_subset (boundaryPoint a).2 (boundaryPoint b).2 hz
    exact ⟨⟨z, hdisk⟩, hz, rfl⟩

private theorem coe_boundaryPoint_reverseVertexTime {m k : ℕ} (hk : k < m) :
    (boundaryPoint (reverseVertexTime hk) : ℂ) = NoncrossingConfigurations.polygonVertex m k := by
  change Complex.exp _ = Complex.exp _
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨-1, ?_⟩
  simp only [reverseVertexTime]
  push_cast
  ring

private theorem coe_boundaryPoint_polygonVertexTime {n : ℕ} (i : Fin (n + 1)) :
    (boundaryPoint (polygonVertexTime i) : ℂ) =
      NoncrossingConfigurations.circlePoint ((i : ℝ) / (n + 1)) := by
  rfl

/-- Every polygon chord contained in a finite dissection is the segment of a valid dart. -/
private theorem exists_dart_segment_of_subset {n : ℕ} (_hn : 2 ≤ n)
    (D : PolygonDissection n) {k l : ℕ} (hk : k < n + 1) (hl : l < n + 1)
    (hne : NoncrossingConfigurations.polygonVertex (n + 1) k ≠
      NoncrossingConfigurations.polygonVertex (n + 1) l)
    (hsub : segment ℝ (NoncrossingConfigurations.polygonVertex (n + 1) k)
      (NoncrossingConfigurations.polygonVertex (n + 1) l) ⊆
        NoncrossingConfigurations.toPlane (polygonDissectionCompact D)) :
    ∃ d ∈ darts D, drawnSegment d =
      segment ℝ (NoncrossingConfigurations.polygonVertex (n + 1) k)
        (NoncrossingConfigurations.polygonVertex (n + 1) l) := by
  let a := reverseVertexTime hk
  let b := reverseVertexTime hl
  have hab : boundaryPoint a ≠ boundaryPoint b := by
    intro h
    apply hne
    have h' := congrArg Subtype.val h
    simpa only [a, b, coe_boundaryPoint_reverseVertexTime] using h'
  have hchord : chord a b ⊆
      (codedCompactsOfRelation (polygonDissectionRelation D) : Set ClosedDisk) := by
    intro z hz
    have hz' : (z : ℂ) ∈ segment ℝ
        (NoncrossingConfigurations.polygonVertex (n + 1) k)
        (NoncrossingConfigurations.polygonVertex (n + 1) l) := by
      change (z : ℂ) ∈ segment ℝ (boundaryPoint a : ℂ) (boundaryPoint b : ℂ) at hz
      simpa only [a, b, coe_boundaryPoint_reverseVertexTime] using hz
    obtain ⟨w, hw, hzw⟩ := hsub hz'
    have hzw' : z = w := Subtype.ext hzw.symm
    rwa [hzw']
  have hfinite : (polygonDissectionRelation D).Finite := by
    apply (Set.finite_range (fun p : Fin (n + 1) × Fin (n + 1) =>
      (polygonVertexTime p.1, polygonVertexTime p.2))).subset
    rintro p ⟨i, j, _, rfl⟩
    exact ⟨(i, j), rfl⟩
  obtain ⟨p, hp, hpchord⟩ :=
    exists_chord_eq_of_subset_codedCompactsOfRelation hfinite hab hchord
  obtain ⟨i, j, he, rfl⟩ := hp
  have hd : ∃ d ∈ darts D, s(d.1, d.2) = s(i, j) := by
    rcases he with hboundary | hdiagonal
    · obtain ⟨u, hu⟩ := hboundary
      exact ⟨(u, u + 1), mem_darts.mpr (Or.inr ⟨u, rfl⟩), hu.symm⟩
    · exact ⟨(i, j), mem_darts.mpr (Or.inl hdiagonal), rfl⟩
  obtain ⟨d, hd, hde⟩ := hd
  rw [Sym2.eq_iff] at hde
  rcases hde with ⟨hdi, hdj⟩ | ⟨hdi, hdj⟩
  · refine ⟨d, hd, ?_⟩
    have hval := congrArg (fun S : Set ClosedDisk => Subtype.val '' S) hpchord
    rw [image_chord, image_chord] at hval
    simpa only [drawnSegment, coe_boundaryPoint_polygonVertexTime,
      coe_boundaryPoint_reverseVertexTime, a, b, hdi, hdj] using hval.symm
  · refine ⟨d, hd, ?_⟩
    have hval := congrArg (fun S : Set ClosedDisk => Subtype.val '' S) hpchord
    rw [image_chord, image_chord] at hval
    rw [drawnSegment, segment_symm ℝ
      (NoncrossingConfigurations.circlePoint ((d.1 : ℝ) / (n + 1)))
      (NoncrossingConfigurations.circlePoint ((d.2 : ℝ) / (n + 1)))]
    simpa only [drawnSegment, coe_boundaryPoint_polygonVertexTime,
      coe_boundaryPoint_reverseVertexTime, a, b, hdi, hdj] using hval.symm

/-- Valid darts determine edges (copied from the library's private helper). -/
-- Copied from random-trees-lean, BGW/Combinatorics/Dissection/Basic.lean (private there).
private theorem isEdge_of_mem_darts {n : ℕ} {D : PolygonDissection n} {d : Dart n}
    (hd : d ∈ darts D) : IsEdge D s(d.1, d.2) := by
  rcases mem_darts.mp hd with h | ⟨i, hi⟩
  · exact Or.inr h
  · exact Or.inl ⟨i, congrArg (fun d : Dart n => s(d.1, d.2)) hi⟩

private theorem drawn_endpoints_ne {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    {d : Dart n} (hd : d ∈ darts D) :
    NoncrossingConfigurations.circlePoint ((d.1 : ℝ) / (n + 1)) ≠
      NoncrossingConfigurations.circlePoint ((d.2 : ℝ) / (n + 1)) := by
  intro h
  apply edge_ne hn (isEdge_of_mem_darts hd)
  have htime₁ : (polygonVertexTime d.1 : ℝ) < 1 := by
    change (d.1 : ℝ) / (n + 1) < 1
    rw [div_lt_one (by positivity)]
    exact_mod_cast d.1.is_lt
  have htime₂ : (polygonVertexTime d.2 : ℝ) < 1 := by
    change (d.2 : ℝ) / (n + 1) < 1
    rw [div_lt_one (by positivity)]
    exact_mod_cast d.2.is_lt
  have hbp : boundaryPoint (polygonVertexTime d.1) = boundaryPoint (polygonVertexTime d.2) :=
    Subtype.ext h
  have ht := boundaryPoint_injOn_lt_one htime₁ htime₂ hbp
  have hv : (d.1 : ℝ) / (n + 1) = (d.2 : ℝ) / (n + 1) := congrArg Subtype.val ht
  have hn0 : (n + 1 : ℝ) ≠ 0 := by positivity
  have hv' : (d.1 : ℝ) = (d.2 : ℝ) := (div_left_inj' hn0).mp hv
  exact Fin.ext (by exact_mod_cast hv')

/-- Every clockwise polygon vertex is also a `polygonVertex` (with reversed label). -/
private theorem exists_polygonVertex_eq_circlePoint {n : ℕ} (i : Fin (n + 1)) :
    ∃ k < n + 1, NoncrossingConfigurations.polygonVertex (n + 1) k =
      NoncrossingConfigurations.circlePoint ((i : ℝ) / (n + 1)) := by
  by_cases hi : i.val = 0
  · refine ⟨0, by omega, ?_⟩
    have hi' : (i : ℝ) = 0 := by exact_mod_cast hi
    simp [NoncrossingConfigurations.polygonVertex, NoncrossingConfigurations.circlePoint, hi']
  · let k := n + 1 - i.val
    have hile : i.val ≤ n + 1 := by omega
    have hk : k < n + 1 := by dsimp [k]; omega
    have ht : reverseVertexTime hk = polygonVertexTime i := by
      apply Subtype.ext
      simp only [reverseVertexTime, polygonVertexTime]
      dsimp [k]
      rw [Nat.cast_sub hile]
      have hn0 : (n + 1 : ℝ) ≠ 0 := by positivity
      field_simp
      push_cast
      ring
    refine ⟨k, hk, ?_⟩
    calc
      NoncrossingConfigurations.polygonVertex (n + 1) k =
          (boundaryPoint (reverseVertexTime hk) : ℂ) :=
        (coe_boundaryPoint_reverseVertexTime hk).symm
      _ = (boundaryPoint (polygonVertexTime i) : ℂ) := congrArg (fun t =>
        (boundaryPoint t : ℂ)) ht
      _ = NoncrossingConfigurations.circlePoint ((i : ℝ) / (n + 1)) :=
        coe_boundaryPoint_polygonVertexTime i

/-- If the polygon chords in `K ∩ closure f` are exactly the segments of `F`,
`polygonFaceDegree` is the number of darts in `F`. -/
private theorem polygonFaceDegree_eq_card_of_exact_segments {n : ℕ} (hn : 2 ≤ n)
    (D : PolygonDissection n) (F : Finset (Dart n)) (f : Set ℂ)
    (hF : F ⊆ darts D)
    (hforward : ∀ d ∈ F, drawnSegment d ⊆
      NoncrossingConfigurations.toPlane (polygonDissectionCompact D) ∩ closure f)
    (hbackward : ∀ d ∈ darts D, drawnSegment d ⊆ closure f →
      ∃ d' ∈ F, drawnSegment d' = drawnSegment d)
    (hinj : Set.InjOn drawnSegment (F : Set (Dart n))) :
    F.card = polygonFaceDegree (n + 1)
      (NoncrossingConfigurations.toPlane (polygonDissectionCompact D)) f := by
  classical
  let E : Set (Set ℂ) :=
    {e : Set ℂ | ∃ x ∈ NoncrossingConfigurations.polygonVertex (n + 1) '' Set.Iio (n + 1),
      ∃ y ∈ NoncrossingConfigurations.polygonVertex (n + 1) '' Set.Iio (n + 1),
        x ≠ y ∧ e = segment ℝ x y ∧
          e ⊆ NoncrossingConfigurations.toPlane (polygonDissectionCompact D) ∩ closure f}
  change F.card = E.ncard
  have hE : E = drawnSegment '' (F : Set (Dart n)) := by
    ext e
    constructor
    · rintro ⟨x, ⟨k, hk, rfl⟩, y, ⟨l, hl, rfl⟩, hne, rfl, hsub⟩
      obtain ⟨d, hd, hdrawn⟩ :=
        exists_dart_segment_of_subset hn D hk hl hne (fun z hz => (hsub hz).1)
      obtain ⟨d', hd'F, hd'eq⟩ := hbackward d hd (hdrawn ▸ (fun z hz => (hsub hz).2))
      exact ⟨d', hd'F, hd'eq.trans hdrawn⟩
    · rintro ⟨d, hdF, rfl⟩
      obtain ⟨k, hk, hkval⟩ := exists_polygonVertex_eq_circlePoint d.1
      obtain ⟨l, hl, hlval⟩ := exists_polygonVertex_eq_circlePoint d.2
      refine ⟨NoncrossingConfigurations.polygonVertex (n + 1) k, ⟨k, hk, rfl⟩,
        NoncrossingConfigurations.polygonVertex (n + 1) l, ⟨l, hl, rfl⟩, ?_, ?_, ?_⟩
      · rw [hkval, hlval]
        exact drawn_endpoints_ne hn (hF hdF)
      · simp only [drawnSegment, hkval, hlval]
      · simpa only [drawnSegment, hkval, hlval] using hforward d hdF
  rw [hE, hinj.ncard_image, Set.ncard_coe_finset]

/-- A convex cell whose frontier is disjoint from the ambient set is precisely the ambient
connected component of any of its points. -/
private theorem connectedComponentIn_eq_of_convex_of_disjoint_frontier
    {V U : Set ℂ} (hconv : Convex ℝ U) (hopen : IsOpen U)
    (hUV : U ⊆ V) (hfrontier : Disjoint (frontier U) V) {z : ℂ} (hz : z ∈ U) :
    connectedComponentIn V z = U := by
  have hclopen : IsClopen ((fun x : V => (x : ℂ)) ⁻¹' U) :=
    isClopen_preimage_val hopen hfrontier
  apply Set.Subset.antisymm
  · rw [connectedComponentIn_eq_image (hUV hz)]
    rintro _ ⟨⟨x, hxV⟩, hx, rfl⟩
    exact hclopen.connectedComponent_subset
      (show (⟨z, hUV hz⟩ : V) ∈ (fun x : V => (x : ℂ)) ⁻¹' U from hz) hx
  · exact hconv.isPreconnected.subset_connectedComponentIn hz hUV

@[simp] private theorem norm_circlePoint (a : ℝ) :
    ‖NoncrossingConfigurations.circlePoint a‖ = 1 := by
  simp [NoncrossingConfigurations.circlePoint, Complex.norm_exp]

private theorem circlePoint_mem_extremePoints_closedBall (a : ℝ) :
    NoncrossingConfigurations.circlePoint a ∈
      (Metric.closedBall (0 : ℂ) 1).extremePoints ℝ := by
  apply StrictConvexSpace.sphere_subset_extremePoints_closedBall (0 : ℂ) one_ne_zero
  simp

private theorem eq_or_eq_of_circlePoint_mem_segment {a : ℝ} {x y : ℂ}
    (hx : x ∈ Metric.closedBall (0 : ℂ) 1) (hy : y ∈ Metric.closedBall (0 : ℂ) 1)
    (ha : NoncrossingConfigurations.circlePoint a ∈ segment ℝ x y) :
    x = NoncrossingConfigurations.circlePoint a ∨ y = NoncrossingConfigurations.circlePoint a := by
  exact (mem_extremePoints_iff_forall_segment.mp
    (circlePoint_mem_extremePoints_closedBall a)).2 x hx y hy ha

private theorem circlePoint_mem_closedBall (a : ℝ) :
    NoncrossingConfigurations.circlePoint a ∈ Metric.closedBall (0 : ℂ) 1 := by
  simp [norm_circlePoint]

private theorem circlePoint_inj_fin {n : ℕ} {i j : Fin (n + 1)}
    (h : NoncrossingConfigurations.circlePoint ((i : ℝ) / (n + 1)) =
      NoncrossingConfigurations.circlePoint ((j : ℝ) / (n + 1))) : i = j := by
  have hti : (polygonVertexTime i : ℝ) < 1 := by
    change (i : ℝ) / (n + 1) < 1
    rw [div_lt_one (by positivity)]
    exact_mod_cast i.is_lt
  have htj : (polygonVertexTime j : ℝ) < 1 := by
    change (j : ℝ) / (n + 1) < 1
    rw [div_lt_one (by positivity)]
    exact_mod_cast j.is_lt
  have ht := boundaryPoint_injOn_lt_one hti htj (Subtype.ext h)
  have hv : (i : ℝ) / (n + 1) = (j : ℝ) / (n + 1) := congrArg Subtype.val ht
  have hn0 : (n + 1 : ℝ) ≠ 0 := by positivity
  have hv' : (i : ℝ) = (j : ℝ) := (div_left_inj' hn0).mp hv
  exact Fin.ext (by exact_mod_cast hv')

/-- If drawn segments agree, their unordered endpoint pairs agree. -/
private theorem underlying_edge_eq_of_drawnSegment_eq {n : ℕ} (hn : 2 ≤ n)
    {D : PolygonDissection n} {d e : Dart n}
    (hd : d ∈ darts D) (_he : e ∈ darts D) (h : drawnSegment d = drawnSegment e) :
    s(d.1, d.2) = s(e.1, e.2) := by
  have h1 : NoncrossingConfigurations.circlePoint ((d.1 : ℝ) / (n + 1)) ∈
      segment ℝ (NoncrossingConfigurations.circlePoint ((e.1 : ℝ) / (n + 1)))
        (NoncrossingConfigurations.circlePoint ((e.2 : ℝ) / (n + 1))) := by
    change NoncrossingConfigurations.circlePoint ((d.1 : ℝ) / (n + 1)) ∈ drawnSegment e
    rw [← h]
    exact left_mem_segment ℝ _ _
  have h2 : NoncrossingConfigurations.circlePoint ((d.2 : ℝ) / (n + 1)) ∈
      segment ℝ (NoncrossingConfigurations.circlePoint ((e.1 : ℝ) / (n + 1)))
        (NoncrossingConfigurations.circlePoint ((e.2 : ℝ) / (n + 1))) := by
    change NoncrossingConfigurations.circlePoint ((d.2 : ℝ) / (n + 1)) ∈ drawnSegment e
    rw [← h]
    exact right_mem_segment ℝ _ _
  have hne : NoncrossingConfigurations.circlePoint ((d.1 : ℝ) / (n + 1)) ≠
      NoncrossingConfigurations.circlePoint ((d.2 : ℝ) / (n + 1)) := drawn_endpoints_ne hn hd
  have h1' := eq_or_eq_of_circlePoint_mem_segment
    (circlePoint_mem_closedBall _) (circlePoint_mem_closedBall _) h1
  have h2' := eq_or_eq_of_circlePoint_mem_segment
    (circlePoint_mem_closedBall _) (circlePoint_mem_closedBall _) h2
  rw [Sym2.eq_iff]
  rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2'
  · exact False.elim (hne (h1'.symm.trans h2'))
  · left
    exact ⟨circlePoint_inj_fin h1'.symm, circlePoint_inj_fin h2'.symm⟩
  · right
    exact ⟨circlePoint_inj_fin h1'.symm, circlePoint_inj_fin h2'.symm⟩
  · exact False.elim (hne ((h2'.symm.trans h1').symm))

/-- Every valid dart draws a chord in the compact dissection. -/
private theorem drawnSegment_subset_toPlane {n : ℕ} {D : PolygonDissection n}
    {d : Dart n} (hd : d ∈ darts D) :
    drawnSegment d ⊆ NoncrossingConfigurations.toPlane (polygonDissectionCompact D) := by
  intro z hz
  let a := polygonVertexTime d.1
  let b := polygonVertexTime d.2
  have hz0 : z ∈ segment ℝ (boundaryPoint a : ℂ) (boundaryPoint b : ℂ) := by
    dsimp [a, b]
    rw [coe_boundaryPoint_polygonVertexTime, coe_boundaryPoint_polygonVertexTime]
    exact hz
  have hzdisk : z ∈ Metric.closedBall (0 : ℂ) 1 :=
    (convex_closedBall (0 : ℂ) 1).segment_subset (boundaryPoint a).2 (boundaryPoint b).2 hz0
  have hz' : (⟨z, hzdisk⟩ : ClosedDisk) ∈ chord a b := hz0
  apply (show z ∈ Subtype.val '' (polygonDissectionCompact D : Set ClosedDisk) from ?_)
  refine ⟨⟨z, hzdisk⟩, ?_, rfl⟩
  apply subset_closure
  apply Or.inr
  apply Set.mem_iUnion.mpr
  refine ⟨(a, b), ?_⟩
  apply Set.mem_iUnion.mpr
  exact ⟨⟨d.1, d.2, isEdge_of_mem_darts hd, rfl⟩, hz'⟩

/-- Conversely, the compact dissection is the union of the drawn segments of the valid darts. -/
private theorem exists_dart_of_mem_toPlane {n : ℕ} (D : PolygonDissection n) {z : ℂ}
    (hz : z ∈ NoncrossingConfigurations.toPlane (polygonDissectionCompact D)) :
    ∃ d ∈ darts D, z ∈ drawnSegment d := by
  obtain ⟨w, hw, rfl⟩ := hz
  have hfinite : (polygonDissectionRelation D).Finite := by
    apply (Set.finite_range (fun p : Fin (n + 1) × Fin (n + 1) =>
      (polygonVertexTime p.1, polygonVertexTime p.2))).subset
    rintro p ⟨i, j, _, rfl⟩
    exact ⟨(i, j), rfl⟩
  have hclosed := (isCompact_codedSet_of_isClosed hfinite.isClosed).isClosed
  change w ∈ closure (codedSet (polygonDissectionRelation D)) at hw
  rw [hclosed.closure_eq] at hw
  rcases hw with hw | hw
  · refine ⟨(0, 1), mem_darts.mpr (Or.inr ⟨0, by simp⟩), ?_⟩
    change (w : ℂ) ∈ segment ℝ (boundaryPoint 0 : ℂ) (boundaryPoint 0 : ℂ) at hw
    rw [segment_same, Set.mem_singleton_iff] at hw
    have h0 : polygonVertexTime (0 : Fin (n + 1)) = 0 := Subtype.ext (by simp [polygonVertexTime])
    change (w : ℂ) ∈ segment ℝ (boundaryPoint (polygonVertexTime (0 : Fin (n + 1))) : ℂ)
      (boundaryPoint (polygonVertexTime (1 : Fin (n + 1))) : ℂ)
    rw [h0, hw]
    exact left_mem_segment ℝ _ _
  · simp only [Set.mem_iUnion] at hw
    obtain ⟨p, ⟨i, j, he, rfl⟩, hw⟩ := hw
    change (w : ℂ) ∈ segment ℝ (NoncrossingConfigurations.circlePoint ((i : ℝ) / (n + 1)))
      (NoncrossingConfigurations.circlePoint ((j : ℝ) / (n + 1))) at hw
    rcases he with ⟨k, hk⟩ | hdiag
    · rw [boundarySide, Sym2.eq_iff] at hk
      rcases hk with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · exact ⟨(i, j), mem_darts.mpr (Or.inr ⟨k, Prod.ext hi hj⟩), hw⟩
      · refine ⟨(j, i), mem_darts.mpr (Or.inr ⟨k, Prod.ext hj hi⟩), ?_⟩
        change (w : ℂ) ∈ segment ℝ (NoncrossingConfigurations.circlePoint ((j : ℝ) / (n + 1)))
          (NoncrossingConfigurations.circlePoint ((i : ℝ) / (n + 1)))
        rw [segment_symm]
        exact hw
    · exact ⟨(i, j), mem_darts.mpr (Or.inl hdiag), hw⟩

/-- The drawn source vertices of a face orbit. -/
private noncomputable def faceVertices {n : ℕ} (F : Finset (Dart n)) : Set ℂ :=
  (fun d : Dart n => NoncrossingConfigurations.circlePoint ((d.1 : ℝ) / (n + 1))) ''
    (F : Set (Dart n))

private theorem finite_faceVertices {n : ℕ} (F : Finset (Dart n)) :
    (faceVertices F).Finite := F.finite_toSet.image _

private theorem faceVertices_subset_polygonVertices {n : ℕ} (F : Finset (Dart n)) :
    faceVertices F ⊆ NoncrossingConfigurations.polygonVertex (n + 1) '' Set.Iio (n + 1) := by
  rintro _ ⟨d, hd, rfl⟩
  obtain ⟨k, hk, hkd⟩ := exists_polygonVertex_eq_circlePoint d.1
  exact ⟨k, hk, hkd⟩

private theorem convexHull_faceVertices_subset_closedBall {n : ℕ} (F : Finset (Dart n)) :
    convexHull ℝ (faceVertices F) ⊆ Metric.closedBall (0 : ℂ) 1 := by
  apply convexHull_min _ (convex_closedBall (0 : ℂ) 1)
  rintro _ ⟨d, hd, rfl⟩
  exact circlePoint_mem_closedBall _

/-! ### Signed areas -/

/-- The cross product of two plane vectors. -/
private def wedge (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

/-- Twice the signed area of the triangle `(A, B, z)`: positive when `z` lies to the right of the
directed line `A → B`. -/
private def orient (A B z : ℂ) : ℝ := wedge (z - A) (B - A)

private theorem orient_left (A B : ℂ) : orient A B A = 0 := by
  simp [orient, wedge]

private theorem orient_right (A B : ℂ) : orient A B B = 0 := by
  simp only [orient, wedge]
  ring

private theorem orient_swap (A B z : ℂ) : orient B A z = -orient A B z := by
  simp only [orient, wedge, Complex.sub_re, Complex.sub_im]
  ring

private theorem orient_combo (A B x y : ℂ) {a b : ℝ} (hab : a + b = 1) :
    orient A B (a • x + b • y) = a * orient A B x + b * orient A B y := by
  have hb : b = 1 - a := by linarith
  subst hb
  simp only [orient, wedge, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

private theorem orient_centroid (A B x y w : ℂ) :
    orient A B ((1 / 3 : ℝ) • (x + y + w)) =
      (orient A B x + orient A B y + orient A B w) / 3 := by
  simp only [orient, wedge, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

private theorem continuous_orient (A B : ℂ) : Continuous (orient A B) := by
  unfold orient wedge
  exact ((Complex.continuous_re.comp (continuous_id.sub continuous_const)).mul
    continuous_const).sub
    ((Complex.continuous_im.comp (continuous_id.sub continuous_const)).mul continuous_const)

private theorem orient_nonneg_of_mem_segment {A B x y z : ℂ} (hx : 0 ≤ orient A B x)
    (hy : 0 ≤ orient A B y) (hz : z ∈ segment ℝ x y) : 0 ≤ orient A B z := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  rw [orient_combo A B x y hab]
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

private theorem orient_nonpos_of_mem_segment {A B x y z : ℂ} (hx : orient A B x ≤ 0)
    (hy : orient A B y ≤ 0) (hz : z ∈ segment ℝ x y) : orient A B z ≤ 0 := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  rw [orient_combo A B x y hab]
  have h1 := mul_nonneg ha (neg_nonneg.mpr hx)
  have h2 := mul_nonneg hb (neg_nonneg.mpr hy)
  linarith

private theorem orient_pos_of_mem_openSegment {A B x y z : ℂ} (hx : 0 < orient A B x)
    (hy : 0 ≤ orient A B y) (hz : z ∈ openSegment ℝ x y) : 0 < orient A B z := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  rw [orient_combo A B x y hab]
  exact add_pos_of_pos_of_nonneg (mul_pos ha hx) (mul_nonneg hb.le hy)

private theorem orient_bary (A B C z : ℂ) :
    orient B C z • A + orient C A z • B + orient A B z • C =
      (orient B C z + orient C A z + orient A B z) • z := by
  apply Complex.ext <;>
  simp only [orient, wedge, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
    Complex.sub_re, Complex.sub_im, smul_eq_mul] <;> ring

/-- A point on the nonnegative side of the three sides of a triangle lies in the triangle. -/
private theorem mem_convexHull_of_orient {A B C z : ℂ} (h1 : 0 ≤ orient B C z)
    (h2 : 0 ≤ orient C A z) (h3 : 0 ≤ orient A B z)
    (hS : 0 < orient B C z + orient C A z + orient A B z) :
    z ∈ convexHull ℝ ({A, B, C} : Set ℂ) := by
  obtain ⟨S, hSdef⟩ : ∃ S, S = orient B C z + orient C A z + orient A B z := ⟨_, rfl⟩
  rw [← hSdef] at hS
  have hS0 : S ≠ 0 := hS.ne'
  have hz : (orient B C z / S) • A + (orient C A z / S) • B + (orient A B z / S) • C = z := by
    have h := orient_bary A B C z
    rw [← hSdef] at h
    calc (orient B C z / S) • A + (orient C A z / S) • B + (orient A B z / S) • C
        = S⁻¹ • (orient B C z • A + orient C A z • B + orient A B z • C) := by
          simp only [div_eq_inv_mul, mul_smul, smul_add]
      _ = z := by rw [h, smul_smul, inv_mul_cancel₀ hS0, one_smul]
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      0 ≤ (![orient B C z / S, orient C A z / S, orient A B z / S] : Fin 3 → ℝ) i := by
    intro i _
    fin_cases i
    · exact div_nonneg h1 hS.le
    · exact div_nonneg h2 hS.le
    · exact div_nonneg h3 hS.le
  have hsum : ∑ i ∈ (Finset.univ : Finset (Fin 3)),
      (![orient B C z / S, orient C A z / S, orient A B z / S] : Fin 3 → ℝ) i = 1 := by
    rw [Fin.sum_univ_three]
    change orient B C z / S + orient C A z / S + orient A B z / S = 1
    rw [← add_div, ← add_div, ← hSdef, div_self hS0]
  have hmem : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      (![A, B, C] : Fin 3 → ℂ) i ∈ convexHull ℝ ({A, B, C} : Set ℂ) := by
    intro i _
    apply subset_convexHull
    fin_cases i
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have key := (convex_convexHull ℝ ({A, B, C} : Set ℂ)).sum_mem hw hsum hmem
  rw [Fin.sum_univ_three] at key
  change (orient B C z / S) • A + (orient C A z / S) • B + (orient A B z / S) • C ∈ _ at key
  rwa [hz] at key

private theorem sum_sq_sub_pos {A B : ℂ} (hAB : A ≠ B) :
    0 < (B.re - A.re) ^ 2 + (B.im - A.im) ^ 2 := by
  by_contra hle
  push Not at hle
  have h1 : (B.re - A.re) ^ 2 = 0 :=
    le_antisymm (by nlinarith [sq_nonneg (B.im - A.im)]) (sq_nonneg _)
  have h2 : (B.im - A.im) ^ 2 = 0 :=
    le_antisymm (by nlinarith [sq_nonneg (B.re - A.re)]) (sq_nonneg _)
  apply hAB
  apply Complex.ext
  · linarith [pow_eq_zero_iff (two_ne_zero) |>.mp h1]
  · linarith [pow_eq_zero_iff (two_ne_zero) |>.mp h2]

private theorem re_sq_add_im_sq_of_norm {A : ℂ} (hA : ‖A‖ = 1) : A.re ^ 2 + A.im ^ 2 = 1 := by
  have h := Complex.sq_norm A
  rw [hA, Complex.normSq_apply] at h
  nlinarith

/-- A point of the closed unit disk on the line through two distinct points of the unit circle
lies on the chord joining them. -/
private theorem mem_segment_of_orient_eq_zero {A B z : ℂ} (hA : ‖A‖ = 1) (hB : ‖B‖ = 1)
    (hAB : A ≠ B) (hz : ‖z‖ ≤ 1) (h0 : orient A B z = 0) : z ∈ segment ℝ A B := by
  have hA2 := re_sq_add_im_sq_of_norm hA
  have hB2 := re_sq_add_im_sq_of_norm hB
  have hz2 : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have h := Complex.sq_norm z
    rw [Complex.normSq_apply] at h
    have : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
    nlinarith
  obtain ⟨wx, hwx⟩ : ∃ r : ℝ, r = B.re - A.re := ⟨_, rfl⟩
  obtain ⟨wy, hwy⟩ : ∃ r : ℝ, r = B.im - A.im := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ r : ℝ, r = wx ^ 2 + wy ^ 2 := ⟨_, rfl⟩
  have hNpos : 0 < N := by rw [hN, hwx, hwy]; exact sum_sq_sub_pos hAB
  have h0' : (z.re - A.re) * wy - (z.im - A.im) * wx = 0 := by
    rw [hwx, hwy]
    simpa only [orient, wedge, Complex.sub_re, Complex.sub_im] using h0
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ((z.re - A.re) * wx + (z.im - A.im) * wy) / N := ⟨_, rfl⟩
  have key1 : (z.re - A.re) * N = ((z.re - A.re) * wx + (z.im - A.im) * wy) * wx := by
    rw [hN]
    linear_combination wy * h0'
  have key2 : (z.im - A.im) * N = ((z.re - A.re) * wx + (z.im - A.im) * wy) * wy := by
    rw [hN]
    linear_combination (-wx) * h0'
  have hre : z.re = A.re + t * wx := by
    have : t * wx = z.re - A.re := by
      rw [ht, div_mul_eq_mul_div, ← key1, mul_div_assoc, div_self hNpos.ne', mul_one]
    linarith
  have him : z.im = A.im + t * wy := by
    have : t * wy = z.im - A.im := by
      rw [ht, div_mul_eq_mul_div, ← key2, mul_div_assoc, div_self hNpos.ne', mul_one]
    linarith
  have hdot : A.re * wx + A.im * wy = -N / 2 := by
    rw [hN, hwx, hwy]
    linear_combination (1 / 2 : ℝ) * hB2 - (1 / 2 : ℝ) * hA2
  have hexp : z.re ^ 2 + z.im ^ 2 = 1 + t * (t - 1) * N := by
    rw [hre, him]
    linear_combination hA2 + 2 * t * hdot - t ^ 2 * hN
  have htt : t * (t - 1) ≤ 0 := by
    by_contra h
    push Not at h
    nlinarith [mul_pos h hNpos]
  have ht0 : 0 ≤ t := by nlinarith
  have ht1 : t ≤ 1 := by nlinarith
  refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
  apply Complex.ext
  · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
    rw [hre, hwx]
    ring
  · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
    rw [him, hwy]
    ring

/-- On an open set lying in a closed half-plane, the signed area is positive. -/
private theorem orient_pos_of_isOpen {U : Set ℂ} {A B z : ℂ} (hU : IsOpen U) (hAB : A ≠ B)
    (hsub : ∀ w ∈ U, 0 ≤ orient A B w) (hz : z ∈ U) : 0 < orient A B z := by
  rcases (hsub z hz).lt_or_eq with h | h
  · exact h
  exfalso
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z hz
  have hw : B - A ≠ 0 := sub_ne_zero.mpr hAB.symm
  have hwn : 0 < ‖B - A‖ := norm_pos_iff.mpr hw
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ε / (2 * ‖B - A‖) := ⟨_, rfl⟩
  have htpos : 0 < t := by rw [ht]; positivity
  have htw : t * ‖B - A‖ = ε / 2 := by
    rw [ht]
    field_simp
  have hp : z + (t : ℂ) * (Complex.I * (B - A)) ∈ U := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_I,
      one_mul, Complex.norm_of_nonneg htpos.le, htw]
    linarith
  have h2 := hsub _ hp
  have hcalc : orient A B (z + (t : ℂ) * (Complex.I * (B - A))) =
      orient A B z - t * ((B.re - A.re) ^ 2 + (B.im - A.im) ^ 2) := by
    simp only [orient, wedge, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    ring
  have hpos := sum_sq_sub_pos hAB
  rw [hcalc, ← h] at h2
  nlinarith [mul_pos htpos hpos]

/-! ### Signs of signed areas of polygon vertices -/

/-- The clockwise drawn vertex of label `i`. -/
private noncomputable def vtx {n : ℕ} (i : Fin (n + 1)) : ℂ :=
  NoncrossingConfigurations.circlePoint ((i : ℝ) / (n + 1))

private theorem circlePoint_eq_exp (α : ℝ) : NoncrossingConfigurations.circlePoint α =
    Complex.exp (((-(2 * Real.pi * α) : ℝ) : ℂ) * Complex.I) := by
  unfold NoncrossingConfigurations.circlePoint
  congr 1
  push_cast
  ring

private theorem circlePoint_re (α : ℝ) :
    (NoncrossingConfigurations.circlePoint α).re = Real.cos (2 * Real.pi * α) := by
  rw [circlePoint_eq_exp, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

private theorem circlePoint_im (α : ℝ) :
    (NoncrossingConfigurations.circlePoint α).im = -Real.sin (2 * Real.pi * α) := by
  rw [circlePoint_eq_exp, Complex.exp_ofReal_mul_I_im, Real.sin_neg]

private theorem sin_two_mul_sum (p q : ℝ) :
    Real.sin (2 * p) + Real.sin (2 * q) + Real.sin (2 * (-(p + q))) =
      -4 * Real.sin p * Real.sin q * Real.sin (-(p + q)) := by
  rw [Real.sin_two_mul, Real.sin_two_mul, Real.sin_two_mul, Real.sin_neg, Real.cos_neg,
    Real.sin_add, Real.cos_add]
  linear_combination (-2 * Real.sin p * Real.cos p) * Real.sin_sq_add_cos_sq q +
    (-2 * Real.sin q * Real.cos q) * Real.sin_sq_add_cos_sq p

private theorem orient_circlePoint (x y z : ℝ) :
    orient (NoncrossingConfigurations.circlePoint x) (NoncrossingConfigurations.circlePoint y)
        (NoncrossingConfigurations.circlePoint z) =
      -4 * Real.sin (Real.pi * (z - y)) * Real.sin (Real.pi * (x - z)) *
        Real.sin (Real.pi * (y - x)) := by
  have h1 : orient (NoncrossingConfigurations.circlePoint x)
      (NoncrossingConfigurations.circlePoint y) (NoncrossingConfigurations.circlePoint z) =
      Real.sin (2 * (Real.pi * (z - y))) + Real.sin (2 * (Real.pi * (x - z))) +
        Real.sin (2 * (-(Real.pi * (z - y) + Real.pi * (x - z)))) := by
    have e1 : 2 * (Real.pi * (z - y)) = 2 * Real.pi * z - 2 * Real.pi * y := by ring
    have e2 : 2 * (Real.pi * (x - z)) = 2 * Real.pi * x - 2 * Real.pi * z := by ring
    have e3 : 2 * (-(Real.pi * (z - y) + Real.pi * (x - z))) =
        2 * Real.pi * y - 2 * Real.pi * x := by ring
    rw [e1, e2, e3, Real.sin_sub, Real.sin_sub, Real.sin_sub]
    simp only [orient, wedge, Complex.sub_re, Complex.sub_im, circlePoint_re, circlePoint_im]
    ring
  rw [h1, sin_two_mul_sum]
  rw [show -(Real.pi * (z - y) + Real.pi * (x - z)) = Real.pi * (y - x) by ring]

private theorem orient_vtx {n : ℕ} (u v w : Fin (n + 1)) :
    orient (vtx u) (vtx v) (vtx w) =
      -4 * Real.sin (Real.pi * ((w : ℝ) / (n + 1) - (v : ℝ) / (n + 1))) *
        Real.sin (Real.pi * ((u : ℝ) / (n + 1) - (w : ℝ) / (n + 1))) *
        Real.sin (Real.pi * ((v : ℝ) / (n + 1) - (u : ℝ) / (n + 1))) :=
  orient_circlePoint _ _ _

private theorem sin_label_pos {n : ℕ} {i j : Fin (n + 1)} (h : i < j) :
    0 < Real.sin (Real.pi * ((j : ℝ) / (n + 1) - (i : ℝ) / (n + 1))) := by
  have hN : (0 : ℝ) < n + 1 := by positivity
  have hij : (i : ℝ) < j := by exact_mod_cast h
  have hj : (j : ℝ) < n + 1 := by exact_mod_cast j.is_lt
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hpos : 0 < (j : ℝ) / (n + 1) - (i : ℝ) / (n + 1) := by
    rw [← sub_div]
    exact div_pos (by linarith) hN
  have hlt : (j : ℝ) / (n + 1) - (i : ℝ) / (n + 1) < 1 := by
    rw [← sub_div, div_lt_one hN]
    linarith
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact mul_pos Real.pi_pos hpos
  · nlinarith [Real.pi_pos]

private theorem sin_label_neg {n : ℕ} {i j : Fin (n + 1)} (h : i < j) :
    Real.sin (Real.pi * ((i : ℝ) / (n + 1) - (j : ℝ) / (n + 1))) < 0 := by
  have := sin_label_pos h
  rw [show Real.pi * ((i : ℝ) / (n + 1) - (j : ℝ) / (n + 1)) =
    -(Real.pi * ((j : ℝ) / (n + 1) - (i : ℝ) / (n + 1))) by ring, Real.sin_neg]
  linarith

/-- A vertex strictly inside the label interval `(u, v)` lies to the left of `u → v`. -/
private theorem orient_vtx_neg {n : ℕ} {u v w : Fin (n + 1)} (huw : u < w) (hwv : w < v) :
    orient (vtx u) (vtx v) (vtx w) < 0 := by
  rw [orient_vtx]
  have h1 := sin_label_neg hwv
  have h2 := sin_label_neg huw
  have h3 := sin_label_pos (huw.trans hwv)
  have h := mul_pos (mul_pos_of_neg_of_neg h1 h2) h3
  linarith

/-- A vertex with a label below `u < v` lies to the right of `u → v`. -/
private theorem orient_vtx_pos_left {n : ℕ} {u v w : Fin (n + 1)} (huv : u < v) (hwu : w < u) :
    0 < orient (vtx u) (vtx v) (vtx w) := by
  rw [orient_vtx]
  have h1 := sin_label_neg (hwu.trans huv)
  have h2 := sin_label_pos hwu
  have h3 := sin_label_pos huv
  have h := mul_pos (mul_pos h2 h3) (neg_pos.mpr h1)
  linarith

/-- A vertex with a label above `u < v` lies to the right of `u → v`. -/
private theorem orient_vtx_pos_right {n : ℕ} {u v w : Fin (n + 1)} (huv : u < v)
    (hvw : v < w) : 0 < orient (vtx u) (vtx v) (vtx w) := by
  rw [orient_vtx]
  have h1 := sin_label_pos hvw
  have h2 := sin_label_neg (huv.trans hvw)
  have h3 := sin_label_pos huv
  have h := mul_pos (mul_pos h1 h3) (neg_pos.mpr h2)
  linarith

private theorem orient_vtx_nonpos {n : ℕ} {u v w : Fin (n + 1)} (huv : u < v) (h1 : u ≤ w)
    (h2 : w ≤ v) : orient (vtx u) (vtx v) (vtx w) ≤ 0 := by
  rcases h1.lt_or_eq with h1 | rfl
  · rcases h2.lt_or_eq with h2 | rfl
    · exact (orient_vtx_neg h1 h2).le
    · exact (orient_right _ _).le
  · exact (orient_left _ _).le

private theorem orient_vtx_nonneg {n : ℕ} {u v w : Fin (n + 1)} (huv : u < v)
    (h : ¬ (u < w ∧ w < v)) : 0 ≤ orient (vtx u) (vtx v) (vtx w) := by
  rcases lt_trichotomy w u with hwu | rfl | hwu
  · exact (orient_vtx_pos_left huv hwu).le
  · exact (orient_left _ _).ge
  · rcases lt_trichotomy w v with hwv | rfl | hwv
    · exact absurd ⟨hwu, hwv⟩ h
    · exact (orient_right _ _).ge
    · exact (orient_vtx_pos_right huv hwv).le

private theorem norm_vtx {n : ℕ} (i : Fin (n + 1)) : ‖vtx i‖ = 1 := norm_circlePoint _

private theorem vtx_injective {n : ℕ} : Function.Injective (vtx : Fin (n + 1) → ℂ) :=
  fun _ _ h => circlePoint_inj_fin h

/-! ### The interior of the polygon -/

private theorem exists_vtx_eq_polygonVertex {n k : ℕ} (hk : k < n + 1) :
    ∃ j : Fin (n + 1), vtx j = NoncrossingConfigurations.polygonVertex (n + 1) k := by
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨0, ?_⟩
    simp [vtx, NoncrossingConfigurations.polygonVertex, NoncrossingConfigurations.circlePoint]
  · refine ⟨⟨n + 1 - k, by omega⟩, ?_⟩
    rw [← coe_boundaryPoint_reverseVertexTime hk]
    change NoncrossingConfigurations.circlePoint _ = NoncrossingConfigurations.circlePoint _
    congr 1
    simp only [reverseVertexTime]
    rw [Nat.cast_sub hk.le]
    have hn0 : (n + 1 : ℝ) ≠ 0 := by positivity
    field_simp
    push_cast
    ring

private theorem norm_le_one_of_mem_polygon {n : ℕ} {z : ℂ}
    (hz : z ∈ interior (convexHull ℝ
      (NoncrossingConfigurations.polygonVertex (n + 1) '' Set.Iio (n + 1)))) :
    ‖z‖ ≤ 1 := by
  have h := interior_subset hz
  have hsub : convexHull ℝ (NoncrossingConfigurations.polygonVertex (n + 1) '' Set.Iio (n + 1)) ⊆
      Metric.closedBall (0 : ℂ) 1 := by
    apply convexHull_min _ (convex_closedBall (0 : ℂ) 1)
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨j, hj⟩ := exists_vtx_eq_polygonVertex (Set.mem_Iio.mp hk)
    rw [← hj, Metric.mem_closedBall, dist_zero_right, norm_vtx]
  simpa using hsub h

private theorem convex_orient_nonneg (A B : ℂ) : Convex ℝ {z : ℂ | 0 ≤ orient A B z} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [orient_combo A B x y hab]
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

/-- The polygon side `i → i + 1` leaves every polygon vertex on its right (or on it). -/
private theorem orient_side_vtx_nonneg {n : ℕ} (hn : 2 ≤ n) (i j : Fin (n + 1)) :
    0 ≤ orient (vtx i) (vtx (i + 1)) (vtx j) := by
  by_cases hi : i = Fin.last n
  · subst hi
    rw [Fin.last_add_one, orient_swap]
    have h0 : (0 : Fin (n + 1)) < Fin.last n := by
      rw [Fin.lt_def, Fin.val_zero, Fin.val_last]
      omega
    exact neg_nonneg.mpr (orient_vtx_nonpos h0 (Fin.zero_le _) (Fin.le_last _))
  · have hval : (i + 1).val = i.val + 1 := Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.mpr hi)
    have hlt : i < i + 1 := by rw [Fin.lt_def, hval]; omega
    apply orient_vtx_nonneg hlt
    rintro ⟨h1, h2⟩
    rw [Fin.lt_def] at h1 h2
    omega

/-- A point of the open polygon lies strictly to the right of every polygon side. -/
private theorem orient_side_pos_of_mem_polygon {n : ℕ} (hn : 2 ≤ n) (i : Fin (n + 1)) {z : ℂ}
    (hz : z ∈ interior (convexHull ℝ
      (NoncrossingConfigurations.polygonVertex (n + 1) '' Set.Iio (n + 1)))) :
    0 < orient (vtx i) (vtx (i + 1)) z := by
  have hne : vtx i ≠ vtx (i + 1) := by
    intro h
    exact edge_ne hn (D := PolygonDissection.empty n) (Or.inl ⟨i, rfl⟩) (vtx_injective h)
  apply orient_pos_of_isOpen isOpen_interior hne _ hz
  intro w hw
  have hw' := interior_subset hw
  refine (convexHull_min ?_ (convex_orient_nonneg (vtx i) (vtx (i + 1)))) hw'
  rintro _ ⟨k, hk, rfl⟩
  obtain ⟨j, hj⟩ := exists_vtx_eq_polygonVertex (Set.mem_Iio.mp hk)
  rw [← hj]
  exact orient_side_vtx_nonneg hn i j

/-! ### Face orbits: parent edge and child edges -/

-- Copied from random-trees-lean, BGW/Laminations/TreeDissectionBridgeAux.lean (private there).
private theorem bdry_of_consecutive {n : ℕ} {i j : Fin (n + 1)}
    (h : j.val = i.val + 1) : IsBoundary s(i, j) := by
  refine ⟨i, ?_⟩
  have hi : i < Fin.last n := by
    have hj := j.is_lt
    change i.val < n
    omega
  have he : j = i + 1 := Fin.ext (h.trans (Fin.val_add_one_of_lt hi).symm)
  rw [boundarySide, he]

-- Copied from random-trees-lean, BGW/Laminations/TreeDissectionBridgeAux.lean (private there).
private theorem bdry_of_ends {n : ℕ} : IsBoundary s((0 : Fin (n + 1)), Fin.last n) :=
  ⟨Fin.last n, by rw [boundarySide, Fin.last_add_one]; exact Sym2.eq_swap⟩

-- Copied from random-trees-lean, BGW/Laminations/TreeDissectionBridgeAux.lean (private there).
private theorem bdry_classify {n : ℕ} {i j : Fin (n + 1)} (hij : i < j)
    (h : IsBoundary s(i, j)) : j.val = i.val + 1 ∨ i.val = 0 ∧ j.val = n := by
  obtain ⟨k, hk⟩ := h
  rw [boundarySide, Sym2.eq_iff] at hk
  by_cases hlast : k = Fin.last n
  · have hzero : k + 1 = 0 := hlast ▸ Fin.last_add_one n
    rcases hk with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · rw [hj, hzero] at hij
      exact (Nat.not_lt_zero _ hij).elim
    · exact Or.inr ⟨by rw [hi, hzero]; rfl, by rw [hj, hlast]; rfl⟩
  · have hval := Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.mpr hlast)
    rcases hk with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · exact Or.inl (by rw [hi, hj, hval])
    · rw [hi, hj] at hij
      change (k + 1).val < k.val at hij
      rw [hval] at hij
      omega

/-- `(x, y)` is a child edge of the parent edge `(a, b)`: a maximal edge strictly below it. -/
-- Copied from random-trees-lean, BGW/Laminations/TreeDissectionBridgeAux.lean (private there).
private def IsFaceChild {n : ℕ} (D : PolygonDissection n)
    (a b x y : Fin (n + 1)) : Prop :=
  a ≤ x ∧ x < y ∧ y ≤ b ∧ IsEdge D s(x, y) ∧ (x, y) ≠ (a, b) ∧
    ∀ u v, a ≤ u → u ≤ x → y ≤ v → v ≤ b → (u, v) ≠ (a, b) →
      IsEdge D s(u, v) →
      (u, v) = (x, y)

-- Copied from random-trees-lean, BGW/Laminations/TreeDissectionBridgeAux.lean (private there).
private theorem no_cross_of_ordered {n : ℕ} {D : PolygonDissection n}
    {x y z w : Fin (n + 1)} (hxy : x < y) (hyz : y < z) (hzw : z < w)
    (he : IsEdge D s(x, z)) (hf : IsEdge D s(y, w)) : False :=
  polygonIntervals_nonCrossing x.val y.val z.val w.val hxy hyz hzw
    ⟨x, z, hxy.trans hyz, he, rfl⟩ ⟨y, w, hyz.trans hzw, hf, rfl⟩

-- Copied from random-trees-lean, BGW/Laminations/TreeDissectionBridgeAux.lean (private there).
private theorem fin_val_sub_eq {n : ℕ} (u v : Fin (n + 1)) :
    (u - v).val = if v ≤ u then u.val - v.val else n + 1 + u.val - v.val := by
  split_ifs with h
  · exact Fin.sub_val_of_le h
  · rw [Fin.val_sub, Nat.mod_eq_of_lt] <;> omega

-- Copied from random-trees-lean, BGW/Laminations/TreeDissectionBridgeAux.lean (private there).
private theorem nextDart_parent_eq {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    {a b c : Fin (n + 1)} (hd : (b, a) ∈ darts D) (hc : IsFaceChild D a b a c) :
    nextDart D (b, a) = (a, c) := by
  obtain ⟨_, hac, hcb, hca, hne, hmax⟩ := hc
  have hcb' : c < b := lt_of_le_of_ne hcb (fun h => hne (Prod.ext rfl h))
  let w := nextVertex D a b
  have hw : w ≠ b := nextVertex_ne hn D hd
  have hwe : IsEdge D s(a, w) := isEdge_nextVertex hn D hd
  have hno : ¬(c < w ∧ w < b) := by
    intro ⟨hcw, hwb⟩
    have he := hmax a w le_rfl le_rfl hcw.le hwb.le (fun h => hw (congrArg Prod.snd h)) hwe
    exact hcw.ne (congrArg Prod.snd he).symm
  have hle : (b - c).val ≤ (b - w).val := by
    rw [fin_val_sub_eq, fin_val_sub_eq, ite_eq_left hcb]
    split_ifs with h <;> omega
  exact Prod.ext rfl (eq_nextVertex_of_le D hcb'.ne hca hle).symm

-- Copied from random-trees-lean, BGW/Laminations/TreeDissectionBridgeAux.lean (private there).
private theorem nextDart_last_eq {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    {a b x : Fin (n + 1)} (hd : (x, b) ∈ darts D) (ha : IsEdge D s(a, b))
    (hc : IsFaceChild D a b x b) :
    nextDart D (x, b) = (b, a) := by
  obtain ⟨hax, _, _, _, hne, hmax⟩ := hc
  have hax' : a < x := lt_of_le_of_ne hax (fun h => hne (Prod.ext h.symm rfl))
  let w := nextVertex D b x
  have hw : w ≠ x := nextVertex_ne hn D hd
  have he : s(w, b) = s(b, w) := Sym2.eq_swap
  have hwe : IsEdge D s(w, b) := he ▸ isEdge_nextVertex hn D hd
  have hno : ¬(a < w ∧ w < x) := by
    intro ⟨haw, hwx⟩
    have he := hmax w b haw.le hwx.le le_rfl le_rfl
      (fun h => haw.ne (congrArg Prod.fst h).symm) hwe
    exact hwx.ne (congrArg Prod.fst he)
  have hle : (x - a).val ≤ (x - w).val := by
    rw [fin_val_sub_eq, fin_val_sub_eq, ite_eq_left hax]
    split_ifs with h <;> omega
  exact Prod.ext rfl (eq_nextVertex_of_le D hax'.ne (Sym2.eq_swap ▸ ha) hle).symm

-- Copied from random-trees-lean, BGW/Laminations/TreeDissectionBridgeAux.lean (private there).
private theorem nextDart_between_eq {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    {a b x y z : Fin (n + 1)} (hd : (x, y) ∈ darts D) (ha : IsEdge D s(a, b))
    (hp : IsFaceChild D a b x y) (hq : IsFaceChild D a b y z) :
    nextDart D (x, y) = (y, z) := by
  obtain ⟨hax, hxy, hyb, _, _, hmax⟩ := hp
  obtain ⟨_, hyz, hzb, hez, _, hzmax⟩ := hq
  let w := nextVertex D y x
  have hw : w ≠ x := nextVertex_ne hn D hd
  have hwe : IsEdge D s(y, w) := isEdge_nextVertex hn D hd
  have hay : a < y := hax.trans_lt hxy
  have hyb' : y < b := hyz.trans_le hzb
  have hxw : x < w := by
    by_contra! h
    have hwx : w < x := lt_of_le_of_ne h hw
    have he : IsEdge D s(w, y) := Sym2.eq_swap ▸ hwe
    by_cases hwa : w < a
    · exact no_cross_of_ordered hwa hay hyb' he ha
    · have eq := hmax w y (le_of_not_gt hwa) hwx.le le_rfl hyb
        (fun h => hyb'.ne (congrArg Prod.snd h)) he
      exact hwx.ne (congrArg Prod.fst eq)
  have hwz : w ≤ z := by
    by_contra! hzw
    by_cases hwb : b < w
    · exact no_cross_of_ordered hay hyb' hwb ha hwe
    · have eq := hzmax y w hay.le le_rfl hzw.le (le_of_not_gt hwb)
        (fun h => hay.ne (congrArg Prod.fst h).symm) hwe
      exact hzw.ne (congrArg Prod.snd eq).symm
  have hxz := hxy.trans hyz
  have hle : (x - z).val ≤ (x - w).val := by
    rw [fin_val_sub_eq, fin_val_sub_eq, ite_eq_right (not_le_of_gt hxz),
      ite_eq_right (not_le_of_gt hxw)]
    omega
  exact Prod.ext rfl (eq_nextVertex_of_le D hxz.ne' hez hle).symm

-- Copied from random-trees-lean, BGW/Laminations/TreeDissectionBridgeAux.lean (private there).
private theorem val_add_one_of_lt_fin {n : ℕ} {x b : Fin (n + 1)} (h : x < b) :
    (x + 1).val = x.val + 1 := by
  exact Fin.val_add_one_of_lt (h.trans_le (Fin.le_last _))

-- Copied from random-trees-lean, BGW/Laminations/TreeDissectionBridgeAux.lean (private there).
private theorem exists_first_child {n : ℕ} (D : PolygonDissection n)
    {a b : Fin (n + 1)} (hab : a.val + 1 < b.val) :
    ∃ c, IsFaceChild D a b a c := by
  classical
  have hlt : a < b := by change a.val < b.val; omega
  have hval := val_add_one_of_lt_fin hlt
  let choices := (Finset.univ : Finset (Fin (n + 1))).filter
    fun w => a < w ∧ w < b ∧ IsEdge D s(a, w)
  have hne : choices.Nonempty := by
    refine ⟨a + 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have h₁ : a < a + 1 := by change a.val < (a + 1).val; rw [hval]; omega
    have h₂ : a + 1 < b := by change (a + 1).val < b.val; rwa [hval]
    exact ⟨h₁, h₂, Or.inl ⟨a, rfl⟩⟩
  let c := choices.max' hne
  obtain ⟨hac, hcb, hce⟩ := (Finset.mem_filter.mp (Finset.max'_mem choices hne)).2
  refine ⟨c, le_rfl, hac, hcb.le, hce, fun h => hcb.ne (congrArg Prod.snd h), ?_⟩
  intro u v hau hua hcv hvb hneq hv
  have huu : u = a := le_antisymm hua hau
  subst u
  have hvb' : v < b := lt_of_le_of_ne hvb (fun h => hneq (Prod.ext rfl h))
  have hmem : v ∈ choices :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac.trans_le hcv, hvb', hv⟩
  exact Prod.ext rfl (le_antisymm (choices.le_max' _ hmem) hcv)

-- Copied from random-trees-lean, BGW/Laminations/TreeDissectionBridgeAux.lean (private there).
private theorem exists_next_child {n : ℕ} {D : PolygonDissection n}
    {a b x y : Fin (n + 1)} (hp : IsFaceChild D a b x y) (hyb : y < b) :
    ∃ z, IsFaceChild D a b y z := by
  classical
  obtain ⟨hax, hxy, _, hxe, _, hxm⟩ := hp
  have hay := hax.trans_lt hxy
  have hval := val_add_one_of_lt_fin hyb
  let choices := (Finset.univ : Finset (Fin (n + 1))).filter
    fun w => y < w ∧ w ≤ b ∧ IsEdge D s(y, w)
  have hne : choices.Nonempty := by
    refine ⟨y + 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have h₁ : y < y + 1 := by change y.val < (y + 1).val; rw [hval]; omega
    have h₂ : y + 1 ≤ b := by
      change (y + 1).val ≤ b.val
      rw [hval]
      exact hyb
    exact ⟨h₁, h₂, Or.inl ⟨y, rfl⟩⟩
  let z := choices.max' hne
  obtain ⟨hyz, hzb, hze⟩ := (Finset.mem_filter.mp (Finset.max'_mem choices hne)).2
  refine ⟨z, hay.le, hyz, hzb, hze, fun h => hay.ne (congrArg Prod.fst h).symm, ?_⟩
  intro u v hau huy hzv hvb hneq hv
  have huv := hyz.trans_le hzv
  have hu : u = y := by
    by_contra hne
    have huy' := lt_of_le_of_ne huy hne
    by_cases hxu : x < u
    · exact no_cross_of_ordered hxu huy' huv hxe hv
    · have heq := hxm u v hau (le_of_not_gt hxu) huv.le hvb hneq hv
      exact huv.ne (congrArg Prod.snd heq).symm
  subst u
  have hmem : v ∈ choices := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hvb, hv⟩
  exact Prod.ext rfl (le_antisymm (choices.le_max' _ hmem) hzv)

-- Copied from random-trees-lean, BGW/Laminations/TreeDissectionBridgeAux.lean (private there).
private theorem child_reaches_parent {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    {a b x y : Fin (n + 1)} (he : IsEdge D s(a, b))
    (hd : (x, y) ∈ darts D) (hc : IsFaceChild D a b x y) :
    ∃ k, (nextDart D)^[k] (x, y) = (b, a) := by
  generalize hm : b.val - y.val = m
  induction m using Nat.strong_induction_on generalizing x y with
  | h m ih =>
    have hyb := hc.2.2.1
    rcases eq_or_lt_of_le hyb with rfl | hlt
    · exact ⟨1, nextDart_last_eq hn hd he hc⟩
    · obtain ⟨z, hz⟩ := exists_next_child hc hlt
      have hstep := nextDart_between_eq hn hd he hc hz
      have hd' := hstep ▸ isDart_nextDart hd
      have hyz := hz.2.1
      have hdec : b.val - z.val < m := by omega
      obtain ⟨k, hk⟩ := ih _ hdec hd' hz rfl
      exact ⟨k + 1, by rw [Function.iterate_succ_apply, hstep, hk]⟩

-- Copied from random-trees-lean, BGW/Laminations/TreeDissectionBridgeAux.lean (private there).
private theorem mem_faceOf_parent_iff {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    {a b : Fin (n + 1)} (ha : a.val + 1 < b.val) (he : IsEdge D s(a, b))
    (hd : (b, a) ∈ darts D) {d : Dart n} :
    d ∈ faceOf D (b, a) ↔ d = (b, a) ∨ (d ∈ darts D ∧ IsFaceChild D a b d.1 d.2) := by
  constructor
  · intro hf
    obtain ⟨k, rfl⟩ := (mem_faceOf_iff_unbounded hd).mp hf
    clear hf
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | ⟨hvalid, hchild⟩
      · rw [h]
        obtain ⟨c, hc⟩ := exists_first_child D ha
        have hh := nextDart_parent_eq hn hd hc
        exact Or.inr ⟨isDart_nextDart hd, by rw [hh]; exact hc⟩
      · generalize hd' : (nextDart D)^[k] (b, a) = d' at hvalid hchild ⊢
        obtain ⟨x, y⟩ := d'
        rcases eq_or_lt_of_le hchild.2.2.1 with h | h
        · change y = b at h
          subst y
          exact Or.inl (nextDart_last_eq hn hvalid he hchild)
        · obtain ⟨z, hz⟩ := exists_next_child hchild h
          exact Or.inr ⟨isDart_nextDart hvalid,
            by rw [nextDart_between_eq hn hvalid he hchild hz]; exact hz⟩
  · rintro (rfl | ⟨hv, hc⟩)
    · exact (mem_faceOf_iff_unbounded hd).mpr ⟨0, rfl⟩
    · obtain ⟨k, hk⟩ := child_reaches_parent hn he hv hc
      exact (Internal.mem_faceOf_comm hd hv).mp ((mem_faceOf_iff_unbounded hv).mpr ⟨k, hk⟩)

-- Copied from random-trees-lean, BGW/Laminations/TreeDissectionBridgeAux.lean (private there).
private theorem parent_mem_darts {n : ℕ} {D : PolygonDissection n} {a b : Fin (n + 1)}
    (hab : a.val + 1 < b.val) (he : IsEdge D s(a, b)) : (b, a) ∈ darts D := by
  rw [mem_darts]
  rcases he with he | he
  · have hlt : a < b := by change a.val < b.val; omega
    rcases bdry_classify hlt he with h | ⟨ha, hb⟩
    · omega
    · have h0 : a = 0 := Fin.ext ha
      have hn : b = Fin.last n := Fin.ext hb
      exact Or.inr ⟨b, Prod.ext rfl (by rw [hn, h0, Fin.last_add_one])⟩
  · exact Or.inl (Sym2.eq_swap ▸ he)

-- Copied from random-trees-lean, BGW/Laminations/TreeDissectionBridgeAux.lean (private there).
private theorem gap_of_parent_mem_darts {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    {a b : Fin (n + 1)} (h : a < b) (hd : (b, a) ∈ darts D) :
    a.val + 1 < b.val ∧ IsEdge D s(a, b) := by
  rcases mem_darts.mp hd with he | ⟨i, hi⟩
  · have hdiag : s(a, b) ∈ D.diagonals := Sym2.eq_swap ▸ he
    have hgap : a.val + 1 < b.val := by
      by_contra! hgap
      have hle : a.val < b.val := h
      have heq : b.val = a.val + 1 := by omega
      exact (D.isDiagonal _ hdiag).2 (bdry_of_consecutive heq)
    exact ⟨hgap, Or.inr hdiag⟩
  · have hb : b = i := congrArg Prod.fst hi
    have ha : a = i + 1 := congrArg Prod.snd hi
    have hil : i = Fin.last n := by
      by_contra hne
      have hval := Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.mpr hne)
      rw [ha, hb] at h
      change (i + 1).val < i.val at h
      rw [hval] at h
      omega
    rw [ha, hb, hil, Fin.last_add_one]
    exact ⟨hn, Or.inl bdry_of_ends⟩

-- Copied from random-trees-lean, BGW/Laminations/TreeDissectionBridgeAux.lean (private there).
private theorem forward_ne_outer {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    {a b : Fin (n + 1)} (hd : (a, b) ∈ darts D) : (a, b) ≠ (0, Fin.last n) := by
  rintro h
  rw [h] at hd
  rcases mem_darts.mp hd with h | ⟨i, hi⟩
  · exact (D.isDiagonal _ h).2 bdry_of_ends
  · have hi' : i = 0 := (congrArg Prod.fst hi).symm
    have he := congrArg Prod.snd hi
    rw [hi', zero_add] at he
    have hv := congrArg Fin.val he
    rw [Fin.val_last, Fin.val_one', Nat.mod_eq_of_lt (by omega)] at hv
    omega

-- Copied from random-trees-lean, BGW/Laminations/TreeDissectionBridgeAux.lean (private there).
private theorem exists_parent_edge {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    {x y : Fin (n + 1)} (hxy : x < y) (hd : (x, y) ∈ darts D) :
    ∃ a b : Fin (n + 1), a.val + 1 < b.val ∧ IsEdge D s(a, b) ∧ IsFaceChild D a b x y := by
  classical
  let P (k : ℕ) := ∃ a b : Fin (n + 1), a ≤ x ∧ y ≤ b ∧ (x, y) ≠ (a, b) ∧
    IsEdge D s(a, b) ∧ b.val - a.val = k
  have hP : ∃ k, P k := ⟨n, 0, Fin.last n, Nat.zero_le _, Fin.le_last _,
    forward_ne_outer hn hd, Or.inl bdry_of_ends, rfl⟩
  obtain ⟨a, b, hax, hyb, hne, he, hk⟩ := Nat.find_spec hP
  have hlt : a.val + 1 < b.val := by
    have h₁ : a.val ≤ x.val := hax
    have h₂ : y.val ≤ b.val := hyb
    have h₃ : x.val < y.val := hxy
    by_contra! h
    exact hne (Prod.ext (Fin.ext (by change x.val = a.val; omega))
      (Fin.ext (by change y.val = b.val; omega)))
  refine ⟨a, b, hlt, he, hax, hxy, hyb, isEdge_of_mem_darts hd, hne, ?_⟩
  intro u v hau hux hyv hvb hparent huv
  by_contra! hneq
  have hh : P (v.val - u.val) := ⟨u, v, hux, hyv, hneq.symm, huv, rfl⟩
  have hlow := Nat.find_min' hP hh
  have hi : a.val ≤ u.val := hau
  have hj : v.val ≤ b.val := hvb
  have hx : u.val ≤ x.val := hux
  have hy : y.val ≤ v.val := hyv
  have hxy' : x.val < y.val := hxy
  exact hparent (Prod.ext (Fin.ext (by change u.val = a.val; omega))
    (Fin.ext (by change v.val = b.val; omega)))

-- Copied from random-trees-lean, BGW/Laminations/TreeDissectionBridgeAux.lean (private there).
private theorem exists_parent_of_mem_faces {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    {F : Finset (Dart n)} (hF : F ∈ faces D) :
    ∃ a b : Fin (n + 1), a.val + 1 < b.val ∧ IsEdge D s(a, b) ∧
      F = faceOf D (b, a) := by
  obtain ⟨⟨x, y⟩, hd, rfl⟩ := mem_faces.mp hF
  rcases lt_or_gt_of_ne (edge_ne hn (isEdge_of_mem_darts hd)) with hxy | hyx
  · obtain ⟨a, b, hab, he, hc⟩ := exists_parent_edge hn hxy hd
    obtain ⟨k, hk⟩ := child_reaches_parent hn he hd hc
    have hmem : (b, a) ∈ faceOf D (x, y) := (mem_faceOf_iff_unbounded hd).mpr ⟨k, hk⟩
    exact ⟨a, b, hab, he, (Internal.faceOf_eq_of_mem hd hmem).symm⟩
  · obtain ⟨hgap, he⟩ := gap_of_parent_mem_darts hn hyx hd
    exact ⟨y, x, hgap, he, rfl⟩

-- Copied from random-trees-lean, BGW/Laminations/TreeDissectionBridgeAux.lean (private there).
private theorem child_mem_darts {n : ℕ} {D : PolygonDissection n}
    {a b x y : Fin (n + 1)} (hc : IsFaceChild D a b x y) : (x, y) ∈ darts D := by
  obtain ⟨hax, hxy, hyb, he, hne, _⟩ := hc
  rw [mem_darts]
  rcases he with he | he
  · rcases bdry_classify hxy he with h | ⟨hx, hy⟩
    · exact Or.inr ⟨x, Prod.ext rfl (Fin.ext (h.trans (val_add_one_of_lt_fin hxy).symm))⟩
    · have h₁ : a.val ≤ x.val := hax
      have h₂ : y.val ≤ b.val := hyb
      have h₃ := b.is_le
      exact (hne (Prod.ext (Fin.ext (by change x.val = a.val; omega))
        (Fin.ext (by change y.val = b.val; omega)))).elim
  · exact Or.inl he

/-- Every edge strictly below the parent edge `(a, b)` lies below one of its child edges. -/
private theorem exists_child_cover {n : ℕ} {D : PolygonDissection n} {a b x y : Fin (n + 1)}
    (hax : a ≤ x) (hxy : x < y) (hyb : y ≤ b) (hne : (x, y) ≠ (a, b))
    (he : IsEdge D s(x, y)) :
    ∃ c c', IsFaceChild D a b c c' ∧ c ≤ x ∧ y ≤ c' := by
  classical
  let S := (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter fun p =>
    a ≤ p.1 ∧ p.1 ≤ x ∧ y ≤ p.2 ∧ p.2 ≤ b ∧ p ≠ (a, b) ∧ IsEdge D s(p.1, p.2)
  have hS : S.Nonempty :=
    ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hax, le_rfl, le_rfl, hyb, hne, he⟩⟩
  obtain ⟨p, hpS, hmax⟩ := S.exists_max_image (fun p => p.2.val - p.1.val) hS
  obtain ⟨-, hap, hpx, hyp, hpb, hpne, hpe⟩ := Finset.mem_filter.mp hpS
  refine ⟨p.1, p.2, ⟨hap, lt_of_le_of_lt hpx (lt_of_lt_of_le hxy hyp), hpb, hpe, hpne, ?_⟩,
    hpx, hyp⟩
  intro u v hau hup hpv hvb huv hev
  have hmem : (u, v) ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hau, hup.trans hpx, hyp.trans hpv, hvb, huv, hev⟩
  have hle : v.val - u.val ≤ p.2.val - p.1.val := hmax _ hmem
  have h1 : u.val ≤ p.1.val := hup
  have h2 : p.2.val ≤ v.val := hpv
  have h3 : p.1.val < p.2.val := lt_of_le_of_lt hpx (lt_of_lt_of_le hxy hyp)
  have hu : u = p.1 := Fin.ext (by omega)
  have hv : v = p.2 := Fin.ext (by omega)
  exact Prod.ext hu hv

private theorem parent_mem_face {n : ℕ} {D : PolygonDissection n} {a b : Fin (n + 1)}
    (hab : a.val + 1 < b.val) (he : IsEdge D s(a, b)) : (b, a) ∈ faceOf D (b, a) :=
  (mem_faceOf_iff_unbounded (parent_mem_darts hab he)).mpr ⟨0, rfl⟩

private theorem child_mem_face {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    {a b : Fin (n + 1)} (hab : a.val + 1 < b.val) (he : IsEdge D s(a, b))
    {x y : Fin (n + 1)} (hc : IsFaceChild D a b x y) : (x, y) ∈ faceOf D (b, a) :=
  (mem_faceOf_parent_iff hn hab he (parent_mem_darts hab he)).mpr
    (Or.inr ⟨child_mem_darts hc, hc⟩)

private theorem face_cases {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    {a b : Fin (n + 1)} (hab : a.val + 1 < b.val) (he : IsEdge D s(a, b))
    {d : Dart n} (hd : d ∈ faceOf D (b, a)) :
    d = (b, a) ∨ (d ∈ darts D ∧ IsFaceChild D a b d.1 d.2) :=
  (mem_faceOf_parent_iff hn hab he (parent_mem_darts hab he)).mp hd

private theorem nextDart_mem_faceOf' {n : ℕ} {D : PolygonDissection n} {d e : Dart n}
    (hd : d ∈ darts D) (he : e ∈ faceOf D d) : nextDart D e ∈ faceOf D d := by
  obtain ⟨k, rfl⟩ := (mem_faceOf_iff_unbounded hd).mp he
  exact (mem_faceOf_iff_unbounded hd).mpr ⟨k + 1, by rw [Function.iterate_succ_apply']⟩

/-! ### The geometric cell of a face orbit -/

/-- The geometric cell of a face orbit: the points strictly to the right of all its darts. -/
private def cell {n : ℕ} (F : Finset (Dart n)) : Set ℂ :=
  {z | ∀ d ∈ F, 0 < orient (vtx d.1) (vtx d.2) z}

private theorem isOpen_cell {n : ℕ} (F : Finset (Dart n)) : IsOpen (cell F) := by
  have h : cell F = ⋂ d ∈ F, {z | 0 < orient (vtx d.1) (vtx d.2) z} := by
    ext z
    simp [cell]
  rw [h]
  exact isOpen_biInter_finset fun d _ => isOpen_lt continuous_const (continuous_orient _ _)

private theorem convex_cell {n : ℕ} (F : Finset (Dart n)) : Convex ℝ (cell F) := by
  intro x hx y hy a b ha hb hab
  simp only [cell, Set.mem_ofPred_eq] at hx hy ⊢
  intro d hd
  rw [orient_combo _ _ x y hab]
  rcases ha.lt_or_eq with ha' | ha'
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx d hd)) (mul_nonneg hb (hy d hd).le)
  · rw [← ha', zero_mul, zero_add]
    have hb1 : b = 1 := by linarith
    rw [hb1, one_mul]
    exact hy d hd

private theorem orient_nonneg_of_mem_closure_cell {n : ℕ} {F : Finset (Dart n)} {z : ℂ}
    (hz : z ∈ closure (cell F)) {d : Dart n} (hd : d ∈ F) :
    0 ≤ orient (vtx d.1) (vtx d.2) z := by
  have hsub : closure (cell F) ⊆ {w | 0 ≤ orient (vtx d.1) (vtx d.2) w} :=
    closure_minimal (fun w hw => (hw d hd).le)
      (isClosed_le continuous_const (continuous_orient _ _))
  exact hsub hz

/-- Every source vertex of a face orbit is on the closed right side of each of its darts. -/
private theorem orient_source_nonneg {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    {a b : Fin (n + 1)} (hab : a.val + 1 < b.val) (he : IsEdge D s(a, b))
    {d e : Dart n} (hd : d ∈ faceOf D (b, a)) (he' : e ∈ faceOf D (b, a)) :
    0 ≤ orient (vtx d.1) (vtx d.2) (vtx e.1) := by
  have hlt : a < b := by change a.val < b.val; omega
  rcases face_cases hn hab he hd with rfl | ⟨_, hdc⟩ <;>
    rcases face_cases hn hab he he' with rfl | ⟨_, hec⟩
  · exact (orient_left _ _).ge
  · change 0 ≤ orient (vtx b) (vtx a) (vtx e.1)
    rw [orient_swap]
    exact neg_nonneg.mpr (orient_vtx_nonpos hlt hec.1 (hec.2.1.le.trans hec.2.2.1))
  · change 0 ≤ orient (vtx d.1) (vtx d.2) (vtx b)
    exact orient_vtx_nonneg hdc.2.1 (fun h => absurd hdc.2.2.1 (not_le.mpr h.2))
  · apply orient_vtx_nonneg hdc.2.1
    rintro ⟨h1, h2⟩
    rcases lt_or_ge d.2 e.2 with h3 | h3
    · exact no_cross_of_ordered h1 h2 h3 hdc.2.2.2.1 hec.2.2.2.1
    · have h4 := hec.2.2.2.2.2 d.1 d.2 hdc.1 h1.le h3 hdc.2.2.1 hdc.2.2.2.2.1 hdc.2.2.2.1
      exact h1.ne (congrArg Prod.fst h4)

private theorem cell_nonempty {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    {a b : Fin (n + 1)} (hab : a.val + 1 < b.val) (he : IsEdge D s(a, b)) :
    (cell (faceOf D (b, a))).Nonempty := by
  obtain ⟨c, hc⟩ := exists_first_child D hab
  have hac : a < c := hc.2.1
  have hcb : c < b := lt_of_le_of_ne hc.2.2.1 (fun h => hc.2.2.2.2.1 (Prod.ext rfl h))
  have hbaF := parent_mem_face hab he
  have hacF := child_mem_face hn hab he hc
  have hnF := nextDart_mem_faceOf' (parent_mem_darts hab he) hacF
  refine ⟨(1 / 3 : ℝ) • (vtx a + vtx c + vtx b), ?_⟩
  intro d hd
  rw [orient_centroid]
  rcases face_cases hn hab he hd with rfl | ⟨_, hdc⟩
  · have h1 : 0 < orient (vtx b) (vtx a) (vtx c) := by
      rw [orient_swap]
      exact neg_pos.mpr (orient_vtx_neg hac hcb)
    change 0 < (orient (vtx b) (vtx a) (vtx a) + orient (vtx b) (vtx a) (vtx c) +
      orient (vtx b) (vtx a) (vtx b)) / 3
    rw [orient_right, orient_left]
    linarith
  · have h1 := orient_source_nonneg hn hab he hd hacF
    have h2 := orient_source_nonneg hn hab he hd hnF
    have h3 := orient_source_nonneg hn hab he hd hbaF
    change 0 ≤ orient (vtx d.1) (vtx d.2) (vtx a) at h1
    change 0 ≤ orient (vtx d.1) (vtx d.2) (vtx c) at h2
    change 0 ≤ orient (vtx d.1) (vtx d.2) (vtx b) at h3
    by_cases hxa : d.1 = a
    · have hyb : d.2 ≠ b := fun h => hdc.2.2.2.2.1 (Prod.ext hxa h)
      have hyb' : d.2 < b := lt_of_le_of_ne hdc.2.2.1 hyb
      have h4 := orient_vtx_pos_right hdc.2.1 hyb'
      linarith
    · have hax : a < d.1 := lt_of_le_of_ne hdc.1 (Ne.symm hxa)
      have h4 := orient_vtx_pos_left hdc.2.1 hax
      linarith

/-- Fan argument: the cell lies in the convex hull of the source vertices. -/
private theorem cell_subset_convexHull {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    {a b : Fin (n + 1)} (hab : a.val + 1 < b.val) (he : IsEdge D s(a, b)) :
    cell (faceOf D (b, a)) ⊆ convexHull ℝ (faceVertices (faceOf D (b, a))) := by
  classical
  intro z hz
  have hbaD := parent_mem_darts hab he
  obtain ⟨c, hc⟩ := exists_first_child D hab
  have hacF := child_mem_face hn hab he hc
  let T := (faceOf D (b, a)).filter (fun e => 0 < orient (vtx a) (vtx e.2) z)
  have hT : T.Nonempty := ⟨(a, c), Finset.mem_filter.mpr ⟨hacF, hz (a, c) hacF⟩⟩
  obtain ⟨e, heT, hmax⟩ := T.exists_max_image (fun e => e.2) hT
  obtain ⟨heF, hepos⟩ := Finset.mem_filter.mp heT
  have hwb : e.2 ≠ b := by
    intro h
    have h1 : 0 < orient (vtx b) (vtx a) z := hz (b, a) (parent_mem_face hab he)
    rw [h] at hepos
    rw [orient_swap] at h1
    linarith
  have he'F := nextDart_mem_faceOf' hbaD heF
  rcases (mem_faceOf_parent_iff hn hab he hbaD).mp he'F with h | ⟨_, hchild⟩
  · exact absurd (congrArg Prod.fst h) hwb
  have hlt : e.2 < (nextDart D e).2 := hchild.2.1
  have hnot : ¬ 0 < orient (vtx a) (vtx (nextDart D e).2) z := by
    intro hpos
    have h := hmax (nextDart D e) (Finset.mem_filter.mpr ⟨he'F, hpos⟩)
    exact absurd h (not_le.mpr hlt)
  have h1 : 0 < orient (vtx e.2) (vtx (nextDart D e).2) z := hz (nextDart D e) he'F
  have h2 : 0 ≤ orient (vtx (nextDart D e).2) (vtx a) z := by
    rw [orient_swap]
    linarith [not_lt.mp hnot]
  have hmem := mem_convexHull_of_orient h1.le h2 hepos.le (by linarith)
  refine convexHull_mono ?_ hmem
  intro x hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(a, c), hacF, rfl⟩
  · exact ⟨nextDart D e, he'F, rfl⟩
  · exact ⟨nextDart D (nextDart D e), nextDart_mem_faceOf' hbaD he'F, rfl⟩

private theorem closure_cell_subset_closedBall {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    {a b : Fin (n + 1)} (hab : a.val + 1 < b.val) (he : IsEdge D s(a, b)) :
    closure (cell (faceOf D (b, a))) ⊆ Metric.closedBall (0 : ℂ) 1 :=
  (closure_minimal (cell_subset_convexHull hn hab he)
    ((finite_faceVertices _).isClosed_convexHull ℝ)).trans
    (convexHull_faceVertices_subset_closedBall _)

private theorem cell_subset_polygon {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    {a b : Fin (n + 1)} (hab : a.val + 1 < b.val) (he : IsEdge D s(a, b)) :
    cell (faceOf D (b, a)) ⊆ interior (convexHull ℝ
      (NoncrossingConfigurations.polygonVertex (n + 1) '' Set.Iio (n + 1))) :=
  interior_maximal ((cell_subset_convexHull hn hab he).trans
    (convexHull_mono (faceVertices_subset_polygonVertices _))) (isOpen_cell _)

private theorem vtx_source_mem_closure_cell {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    {a b : Fin (n + 1)} (hab : a.val + 1 < b.val) (he : IsEdge D s(a, b))
    {e : Dart n} (he' : e ∈ faceOf D (b, a)) :
    vtx e.1 ∈ closure (cell (faceOf D (b, a))) := by
  obtain ⟨z0, hz0⟩ := cell_nonempty hn hab he
  have hseg : openSegment ℝ z0 (vtx e.1) ⊆ cell (faceOf D (b, a)) := by
    intro z hz d hd
    exact orient_pos_of_mem_openSegment (hz0 d hd) (orient_source_nonneg hn hab he hd he') hz
  exact closure_mono hseg (segment_subset_closure_openSegment (right_mem_segment ℝ z0 (vtx e.1)))

private theorem drawnSegment_subset_closure_cell {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    {a b : Fin (n + 1)} (hab : a.val + 1 < b.val) (he : IsEdge D s(a, b))
    {d : Dart n} (hd : d ∈ faceOf D (b, a)) :
    drawnSegment d ⊆ closure (cell (faceOf D (b, a))) :=
  (convex_cell _).closure.segment_subset (vtx_source_mem_closure_cell hn hab he hd)
    (vtx_source_mem_closure_cell hn hab he (nextDart_mem_faceOf' (parent_mem_darts hab he) hd))

/-- No edge of the dissection meets the cell of a face orbit. -/
private theorem not_mem_segment_of_mem_cell {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    {a b : Fin (n + 1)} (hab : a.val + 1 < b.val) (he : IsEdge D s(a, b)) {z : ℂ}
    (hz : z ∈ cell (faceOf D (b, a))) {p q : Fin (n + 1)} (hpq : p < q)
    (hpqe : IsEdge D s(p, q)) (hzs : z ∈ segment ℝ (vtx p) (vtx q)) : False := by
  have hlt : a < b := by change a.val < b.val; omega
  have hzba : 0 < orient (vtx b) (vtx a) z := hz (b, a) (parent_mem_face hab he)
  by_cases hin : a ≤ p ∧ q ≤ b
  · by_cases heq : (p, q) = (a, b)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
      have h := orient_nonpos_of_mem_segment (orient_right (vtx q) (vtx p)).le
        (orient_left (vtx q) (vtx p)).le hzs
      linarith
    · obtain ⟨c, c', hcc, hcp, hqc⟩ := exists_child_cover hin.1 hpq hin.2 heq hpqe
      have hccF := child_mem_face hn hab he hcc
      have h1 := orient_vtx_nonpos hcc.2.1 hcp (hpq.le.trans hqc)
      have h2 := orient_vtx_nonpos hcc.2.1 (hcp.trans hpq.le) hqc
      have h3 := orient_nonpos_of_mem_segment h1 h2 hzs
      have h4 : 0 < orient (vtx c) (vtx c') z := hz (c, c') hccF
      linarith
  · have hp : ¬ (a < p ∧ p < b) := by
      rintro ⟨h1, h2⟩
      have hqb : b < q := by
        by_contra hqb
        exact hin ⟨h1.le, not_lt.mp hqb⟩
      exact no_cross_of_ordered h1 h2 hqb he hpqe
    have hq : ¬ (a < q ∧ q < b) := by
      rintro ⟨h1, h2⟩
      have hpa : p < a := by
        by_contra hpa
        exact hin ⟨not_lt.mp hpa, h2.le⟩
      exact no_cross_of_ordered hpa h1 h2 hpqe he
    have h1 := orient_vtx_nonneg hlt hp
    have h2 := orient_vtx_nonneg hlt hq
    have h3 := orient_nonneg_of_mem_segment h1 h2 hzs
    rw [orient_swap] at hzba
    linarith

private theorem cell_disjoint_toPlane {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    {a b : Fin (n + 1)} (hab : a.val + 1 < b.val) (he : IsEdge D s(a, b)) :
    Disjoint (cell (faceOf D (b, a)))
      (NoncrossingConfigurations.toPlane (polygonDissectionCompact D)) := by
  rw [Set.disjoint_left]
  intro z hz hzK
  obtain ⟨d, hd, hzd⟩ := exists_dart_of_mem_toPlane D hzK
  have hde := isEdge_of_mem_darts hd
  rcases lt_or_gt_of_ne (edge_ne hn hde) with h | h
  · exact not_mem_segment_of_mem_cell hn hab he hz h hde hzd
  · rw [Sym2.eq_swap] at hde
    have hzd' : z ∈ segment ℝ (vtx d.2) (vtx d.1) := by
      rw [segment_symm]
      exact hzd
    exact not_mem_segment_of_mem_cell hn hab he hz h hde hzd'

private theorem frontier_cell_subset {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    {a b : Fin (n + 1)} (hab : a.val + 1 < b.val) (he : IsEdge D s(a, b)) :
    frontier (cell (faceOf D (b, a))) ⊆
      NoncrossingConfigurations.toPlane (polygonDissectionCompact D) := by
  intro z hz
  rw [(isOpen_cell _).frontier_eq] at hz
  obtain ⟨hzc, hzn⟩ := hz
  simp only [cell, Set.mem_ofPred_eq, not_forall, not_lt] at hzn
  obtain ⟨d, hdF, hle⟩ := hzn
  have h0 : orient (vtx d.1) (vtx d.2) z = 0 :=
    le_antisymm hle (orient_nonneg_of_mem_closure_cell hzc hdF)
  have hball : ‖z‖ ≤ 1 := by
    have h := closure_cell_subset_closedBall hn hab he hzc
    simpa using h
  have hdD := mem_darts_of_mem_faceOf (parent_mem_darts hab he) hdF
  exact drawnSegment_subset_toPlane hdD (mem_segment_of_orient_eq_zero (norm_vtx _) (norm_vtx _)
    (drawn_endpoints_ne hn hdD) hball h0)

/-- A valid dart whose segment lies in the closure of a cell is drawn like a dart of the orbit. -/
private theorem exists_mem_face_of_segment_subset {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    {a b : Fin (n + 1)} (hab : a.val + 1 < b.val) (he : IsEdge D s(a, b))
    {e : Dart n} (heD : e ∈ darts D)
    (hsub : drawnSegment e ⊆ closure (cell (faceOf D (b, a)))) :
    ∃ d ∈ faceOf D (b, a), drawnSegment d = drawnSegment e := by
  have hlt : a < b := by change a.val < b.val; omega
  have key : ∀ p q : Fin (n + 1), p < q → IsEdge D s(p, q) →
      vtx p ∈ closure (cell (faceOf D (b, a))) → vtx q ∈ closure (cell (faceOf D (b, a))) →
      ∃ d ∈ faceOf D (b, a), drawnSegment d = segment ℝ (vtx p) (vtx q) := by
    intro p q hpq hpqe hp hq
    have hbaF := parent_mem_face hab he
    have hp1 : 0 ≤ orient (vtx b) (vtx a) (vtx p) :=
      orient_nonneg_of_mem_closure_cell (d := (b, a)) hp hbaF
    have hq1 : 0 ≤ orient (vtx b) (vtx a) (vtx q) :=
      orient_nonneg_of_mem_closure_cell (d := (b, a)) hq hbaF
    have hap : a ≤ p := by
      by_contra h
      push Not at h
      have h' := orient_vtx_pos_left hlt h
      rw [orient_swap] at hp1
      linarith
    have hqb : q ≤ b := by
      by_contra h
      push Not at h
      have h' := orient_vtx_pos_right hlt h
      rw [orient_swap] at hq1
      linarith
    by_cases heq : (p, q) = (a, b)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
      exact ⟨(q, p), hbaF, segment_symm ℝ _ _⟩
    · obtain ⟨c, c', hcc, hcp, hqc⟩ := exists_child_cover hap hpq hqb heq hpqe
      have hccF := child_mem_face hn hab he hcc
      have hp2 : 0 ≤ orient (vtx c) (vtx c') (vtx p) :=
        orient_nonneg_of_mem_closure_cell (d := (c, c')) hp hccF
      have hq2 : 0 ≤ orient (vtx c) (vtx c') (vtx q) :=
        orient_nonneg_of_mem_closure_cell (d := (c, c')) hq hccF
      have hpc : p = c := by
        by_contra h
        have h' := orient_vtx_neg (lt_of_le_of_ne hcp (Ne.symm h)) (hpq.trans_le hqc)
        linarith
      have hqc' : q = c' := by
        by_contra h
        have h' := orient_vtx_neg (hcp.trans_lt hpq) (lt_of_le_of_ne hqc h)
        linarith
      subst hpc
      subst hqc'
      exact ⟨(p, q), hccF, rfl⟩
  have hee := isEdge_of_mem_darts heD
  have h1 : vtx e.1 ∈ closure (cell (faceOf D (b, a))) := hsub (left_mem_segment ℝ _ _)
  have h2 : vtx e.2 ∈ closure (cell (faceOf D (b, a))) := hsub (right_mem_segment ℝ _ _)
  rcases lt_or_gt_of_ne (edge_ne hn hee) with h | h
  · exact key e.1 e.2 h hee h1 h2
  · obtain ⟨d, hd, hdeq⟩ := key e.2 e.1 h (by rw [Sym2.eq_swap]; exact hee) h2 h1
    exact ⟨d, hd, hdeq.trans (segment_symm ℝ _ _)⟩

private theorem drawnSegment_injOn_face {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    {a b : Fin (n + 1)} (hab : a.val + 1 < b.val) (he : IsEdge D s(a, b)) :
    Set.InjOn drawnSegment (faceOf D (b, a) : Set (Dart n)) := by
  intro d hd e he' hde
  have hdD := mem_darts_of_mem_faceOf (parent_mem_darts hab he) hd
  have heD := mem_darts_of_mem_faceOf (parent_mem_darts hab he) he'
  have hs := underlying_edge_eq_of_drawnSegment_eq hn hdD heD hde
  rw [Sym2.eq_iff] at hs
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext h1 h2
  · exfalso
    obtain ⟨z, hz⟩ := cell_nonempty hn hab he
    have hd' : 0 < orient (vtx d.1) (vtx d.2) z := hz d hd
    have he'' : 0 < orient (vtx e.1) (vtx e.2) z := hz e he'
    rw [← h1, ← h2, orient_swap] at he''
    linarith

/-- Every point of the open polygon off the dissection lies in the cell of some face orbit. -/
private theorem exists_face_of_mem {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n) {z : ℂ}
    (hz : z ∈ interior (convexHull ℝ
      (NoncrossingConfigurations.polygonVertex (n + 1) '' Set.Iio (n + 1))) \
        NoncrossingConfigurations.toPlane (polygonDissectionCompact D)) :
    ∃ F ∈ faces D, z ∈ cell F := by
  classical
  obtain ⟨hzP, hzK⟩ := hz
  have hside := fun i => orient_side_pos_of_mem_polygon hn i hzP
  have hball := norm_le_one_of_mem_polygon hzP
  let S := (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter fun p =>
    p.1 < p.2 ∧ IsEdge D s(p.1, p.2) ∧ 0 < orient (vtx p.2) (vtx p.1) z
  have hS : S.Nonempty := by
    refine ⟨(0, Fin.last n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Or.inl bdry_of_ends,
      ?_⟩⟩
    · change (0 : Fin (n + 1)) < Fin.last n
      rw [Fin.lt_def, Fin.val_zero, Fin.val_last]
      omega
    · have h := hside (Fin.last n)
      rw [Fin.last_add_one] at h
      exact h
  obtain ⟨p, hpS, hmin⟩ := S.exists_min_image (fun p => p.2.val - p.1.val) hS
  obtain ⟨-, hpq, hpe, hpos⟩ := Finset.mem_filter.mp hpS
  have hgap : p.1.val + 1 < p.2.val := by
    by_contra h
    have hq : p.2.val = p.1.val + 1 := by
      have : p.1.val < p.2.val := hpq
      omega
    have hlast : p.1 < Fin.last n := lt_of_lt_of_le hpq (Fin.le_last _)
    have hq' : p.2 = p.1 + 1 := Fin.ext (hq.trans (Fin.val_add_one_of_lt hlast).symm)
    have h1 := hside p.1
    rw [← hq'] at h1
    rw [orient_swap] at hpos
    linarith
  refine ⟨faceOf D (p.2, p.1), mem_faces.mpr ⟨_, parent_mem_darts hgap hpe, rfl⟩, ?_⟩
  intro d hd
  rcases (mem_faceOf_parent_iff hn hgap hpe (parent_mem_darts hgap hpe)).mp hd with
    rfl | ⟨hdD, hdc⟩
  · exact hpos
  · rcases lt_trichotomy 0 (orient (vtx d.1) (vtx d.2) z) with h | h | h
    · exact h
    · exfalso
      apply hzK
      apply drawnSegment_subset_toPlane hdD
      exact mem_segment_of_orient_eq_zero (norm_vtx _) (norm_vtx _)
        (vtx_injective.ne (ne_of_lt hdc.2.1)) hball h.symm
    · exfalso
      have hmem : (d.1, d.2) ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hdc.2.1, hdc.2.2.2.1, by rw [orient_swap]; linarith⟩
      have hle := hmin _ hmem
      dsimp only at hle
      have h1 : p.1.val ≤ d.1.val := hdc.1
      have h2 : d.2.val ≤ p.2.val := hdc.2.2.1
      have h3 : d.1.val < d.2.val := hdc.2.1
      have h5 : ¬ (d.1.val = p.1.val ∧ d.2.val = p.2.val) := fun h =>
        hdc.2.2.2.2.1 (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
      omega

private theorem face_eq_of_cell_eq {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    {F G : Finset (Dart n)} (hF : F ∈ faces D) (hG : G ∈ faces D) (h : cell F = cell G) :
    F = G := by
  obtain ⟨a, b, hab, he, rfl⟩ := exists_parent_of_mem_faces hn hF
  obtain ⟨a', b', hab', he', rfl⟩ := exists_parent_of_mem_faces hn hG
  have hsub : drawnSegment (b, a) ⊆ closure (cell (faceOf D (b', a'))) := by
    rw [← h]
    exact drawnSegment_subset_closure_cell hn hab he (parent_mem_face hab he)
  obtain ⟨d, hd, hdeq⟩ :=
    exists_mem_face_of_segment_subset hn hab' he' (parent_mem_darts hab he) hsub
  have hdD := mem_darts_of_mem_faceOf (parent_mem_darts hab' he') hd
  have hs := underlying_edge_eq_of_drawnSegment_eq hn hdD (parent_mem_darts hab he) hdeq
  rw [Sym2.eq_iff] at hs
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hd' : (b, a) ∈ faceOf D (b', a') := by
      rwa [show d = (b, a) from Prod.ext h1 h2] at hd
    exact Internal.faceOf_eq_of_mem (parent_mem_darts hab' he') hd'
  · exfalso
    obtain ⟨z, hz⟩ := cell_nonempty hn hab he
    have hz' : z ∈ cell (faceOf D (b', a')) := h ▸ hz
    have h3 : 0 < orient (vtx b) (vtx a) z := hz (b, a) (parent_mem_face hab he)
    have h4 : 0 < orient (vtx d.1) (vtx d.2) z := hz' d hd
    rw [h1, h2, orient_swap] at h4
    linarith

end Helpers

/-- **Definition 1.1** (faces and degrees). -/
theorem main {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n) :
    ∃ φ : Finset (Dart n) → Set ℂ,
      Set.BijOn φ (faces D : Set (Finset (Dart n)))
          (polygonFaces (n + 1) (toPlane (polygonDissectionCompact D))) ∧
        ∀ F ∈ faces D,
          (∀ d ∈ F, segment ℝ (circlePoint ((d.1 : ℝ) / (n + 1)))
              (circlePoint ((d.2 : ℝ) / (n + 1))) ⊆ closure (φ F)) ∧
          faceDegree F = polygonFaceDegree (n + 1) (toPlane (polygonDissectionCompact D)) (φ F) := by
  have hcomp : ∀ F ∈ faces D, ∀ z ∈ cell F,
      connectedComponentIn (interior (convexHull ℝ
        (NoncrossingConfigurations.polygonVertex (n + 1) '' Set.Iio (n + 1))) \
        NoncrossingConfigurations.toPlane (polygonDissectionCompact D)) z = cell F := by
    intro F hF z hz
    obtain ⟨a, b, hab, he, rfl⟩ := exists_parent_of_mem_faces hn hF
    apply connectedComponentIn_eq_of_convex_of_disjoint_frontier (convex_cell _) (isOpen_cell _)
    · intro x hx
      exact ⟨cell_subset_polygon hn hab he hx,
        Set.disjoint_left.mp (cell_disjoint_toPlane hn hab he) hx⟩
    · exact Set.disjoint_left.mpr fun x hxf hxV => hxV.2 (frontier_cell_subset hn hab he hxf)
    · exact hz
  refine ⟨cell, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro F hF
    have hF' := hF
    obtain ⟨a, b, hab, he, rfl⟩ := exists_parent_of_mem_faces hn hF
    obtain ⟨z, hz⟩ := cell_nonempty hn hab he
    exact ⟨z, ⟨cell_subset_polygon hn hab he hz,
      Set.disjoint_left.mp (cell_disjoint_toPlane hn hab he) hz⟩, (hcomp _ hF' z hz).symm⟩
  · intro F hF G hG h
    exact face_eq_of_cell_eq hn hF hG h
  · rintro f ⟨z, hz, rfl⟩
    obtain ⟨F, hF, hzF⟩ := exists_face_of_mem hn D hz
    exact ⟨F, hF, (hcomp F hF z hzF).symm⟩
  · intro F hF
    obtain ⟨a, b, hab, he, rfl⟩ := exists_parent_of_mem_faces hn hF
    refine ⟨fun d hd => drawnSegment_subset_closure_cell hn hab he hd, ?_⟩
    rw [faceDegree]
    apply polygonFaceDegree_eq_card_of_exact_segments hn D _ _
    · exact fun d hd => mem_darts_of_mem_faceOf (parent_mem_darts hab he) hd
    · intro d hd x hx
      exact ⟨drawnSegment_subset_toPlane (mem_darts_of_mem_faceOf (parent_mem_darts hab he) hd) hx,
        drawnSegment_subset_closure_cell hn hab he hd hx⟩
    · exact fun e heD hsub => exists_mem_face_of_segment_subset hn hab he heD hsub
    · exact drawnSegment_injOn_face hn hab he

end

end NoncrossingConfigurations.Proofs.Numbered.Definition1_1Faces
