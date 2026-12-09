module

public import NoncrossingConfigurations.Defs
public import BGW.ContinuumTrees.CodingReroot
public import BGW.ContinuumTrees.StandardBrownianExcursion
public import BGW.Probability.WeakConvergence
public import Mathlib.Analysis.Complex.Isometry
public import BGW.Laminations.ChordCrossing

/-!
# Proof of Proposition 2.3

Helper declarations for the proof of Proposition 2.3. The statement itself is frozen in
`NoncrossingConfigurations.Statements` (`NoncrossingConfigurations.proposition_2_3`), whose proof refers to
the declarations of this module.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set Asymptotics
open BGW BGW.Laminations BGW.Combinatorics.Dissection BGW.Combinatorics.NonCrossingTree
open BGW.StableTrees.LeafConditioning (toPlaneTree)
open scoped ENNReal NNReal

namespace NoncrossingConfigurations.Proofs.Numbered.Proposition2_3

local instance {n : ℕ} : MeasurableSpace (PolygonDissection n) := ⊤

/-- The standard excursion law is not concentrated on one path. -/
private theorem standardExcursion_ne_dirac (f : C(unitInterval, ℝ)) :
    (BGW.ContinuumTrees.StandardBrownianExcursion.law : Measure C(unitInterval, ℝ)) ≠
      Measure.dirac f := by
  intro h
  let half : unitInterval := ⟨1 / 2, by norm_num⟩
  let t : Fin 1 → unitInterval := fun _ => half
  have ht : StrictMono t := by
    intro i j hij
    have hi0 : i = 0 := Fin.eq_zero i
    have hj0 : j = 0 := Fin.eq_zero j
    subst i
    subst j
    exact (lt_irrefl _ hij).elim
  have hi : ∀ i, 0 < t i ∧ t i < 1 := by
    intro i
    change 0 < (t i : ℝ) ∧ (t i : ℝ) < 1
    norm_num [t, half]
  let F : C(unitInterval, ℝ) → (Fin (0 + 1) → ℝ) := fun e i => e (t i)
  have hF : Measurable F := Measurable.of_eval fun i => ContinuousMap.measurable_eval (t i)
  have hden := BGW.ContinuumTrees.StandardBrownianExcursion.Identification.map_eval_law_eq_withDensity t ht hi
  have hmap : Measure.map F
      (BGW.ContinuumTrees.StandardBrownianExcursion.law : Measure C(unitInterval, ℝ)) =
      Measure.dirac (F f) := by
    rw [h, Measure.map_dirac' hF]
  have hone : ((volume : Measure (Fin (0 + 1) → ℝ)).withDensity
      (BGW.ContinuumTrees.StandardBrownianExcursion.Identification.radialGridDensity t))
        {F f} = 1 := by
    rw [← hden, hmap]
    simp
  have hzero : ((volume : Measure (Fin (0 + 1) → ℝ)).withDensity
      (BGW.ContinuumTrees.StandardBrownianExcursion.Identification.radialGridDensity t))
        {F f} = 0 := by
    apply withDensity_absolutelyContinuous
    exact measure_singleton _
  rw [hzero] at hone
  exact zero_ne_one hone


private theorem isDiagonal_zero_two {n : ℕ} (hn : 3 ≤ n) :
    IsDiagonal (n := n) s(0, 2) := by
  constructor
  · rw [Sym2.mk_isDiag_iff]
    intro h
    have hv := congrArg Fin.val h
    change 0 = 2 % (n + 1) at hv
    rw [Nat.mod_eq_of_lt (by omega : 2 < n + 1)] at hv
    omega
  · rintro ⟨i, hi⟩
    simp only [boundarySide, Sym2.eq_iff] at hi
    rcases hi with ⟨h0, h2⟩ | ⟨h0, h2⟩
    · have h01 : (0 : Fin (n + 1)) = i := h0
      subst i
      have hv := congrArg Fin.val h2
      change 2 % (n + 1) = (0 + 1 % (n + 1)) % (n + 1) at hv
      rw [Nat.mod_eq_of_lt (by omega : 2 < n + 1),
        Nat.mod_eq_of_lt (by omega : 1 < n + 1), zero_add,
        Nat.mod_eq_of_lt (by omega : 1 < n + 1)] at hv
      omega
    · have h2i : (2 : Fin (n + 1)) = i := h2
      subst i
      have hv := congrArg Fin.val h0
      change 0 = (2 % (n + 1) + 1 % (n + 1)) % (n + 1) at hv
      rw [Nat.mod_eq_of_lt (by omega : 2 < n + 1),
        Nat.mod_eq_of_lt (by omega : 1 < n + 1),
        Nat.mod_eq_of_lt (by omega : 3 < n + 1)] at hv
      omega

private theorem singleton_zero_two_ne_empty {n : ℕ} (hn : 3 ≤ n) :
    PolygonDissection.singleton s(0, 2) (isDiagonal_zero_two hn) ≠
      PolygonDissection.empty n := by
  intro h
  have hm : s(0, 2) ∈ (PolygonDissection.empty n).diagonals := by
    rw [← h]
    exact mem_diagonals_singleton.mpr rfl
  simp at hm

/-- Uniform dissections of polygons with at least four sides have nondegenerate laws. -/
private theorem uniformDissectionLaw_ne_dirac {n : ℕ} (hn : 3 ≤ n)
    (K : NonemptyCompacts ClosedDisk) :
    (uniformDissectionLaw n : Measure (NonemptyCompacts ClosedDisk)) ≠ Measure.dirac K := by
  intro h
  let D : PolygonDissection n := PolygonDissection.singleton s(0, 2) (isDiagonal_zero_two hn)
  let E : PolygonDissection n := PolygonDissection.empty n
  have hpos (F : PolygonDissection n) :
      0 < (uniformDissectionLaw n : Measure (NonemptyCompacts ClosedDisk))
        {polygonDissectionCompact F} := by
    rw [uniformDissectionLaw_apply_polygonDissectionCompact (by omega)]
    exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  have hpoint (F : PolygonDissection n) : polygonDissectionCompact F = K := by
    by_contra hne
    have hz : (uniformDissectionLaw n : Measure (NonemptyCompacts ClosedDisk))
        {polygonDissectionCompact F} = 0 := by
      rw [h]
      simp [Ne.symm hne]
    exact (ne_of_gt (hpos F)) hz
  have hcomp : polygonDissectionCompact D = polygonDissectionCompact E :=
    (hpoint D).trans (hpoint E).symm
  exact singleton_zero_two_ne_empty hn (polygonDissectionCompact_injective (by omega) hcomp)


/-- Copied from random-trees-lean, BGW/Combinatorics/Dissection/RerootingAuxRotation.lean
(private there), specialized to the raw polygon dissections used here. -/
private def rotationIndex {n : ℕ} (k : Fin (n + 1)) : Fin (n + 1) ≃ Fin (n + 1) where
  toFun j := j - k
  invFun j := j + k
  left_inv j := sub_add_cancel j k
  right_inv j := add_sub_cancel_right j k

private theorem rotation_offset {n : ℕ} (k u v : Fin (n + 1)) :
    (u - k) - (v - k) = u - v := by abel

private theorem rotation_boundarySide {n : ℕ} (k i : Fin (n + 1)) :
    Sym2.map (rotationIndex k) (boundarySide i) = boundarySide (i - k) := by
  change s(i - k, (i + 1) - k) = s(i - k, (i - k) + 1)
  congr 1
  abel

private theorem isBoundary_rotation {n : ℕ} (k : Fin (n + 1)) (a : Sym2 (Fin (n + 1))) :
    IsBoundary (Sym2.map (rotationIndex k) a) ↔ IsBoundary a := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i + k, (Sym2.map.injective (rotationIndex k).injective) ?_⟩
    rw [hi, rotation_boundarySide, add_sub_cancel_right]
  · rintro ⟨i, rfl⟩
    exact ⟨i - k, rotation_boundarySide k i⟩

private theorem cyclicBetween_rotation {n : ℕ} (k a b c : Fin (n + 1)) :
    CyclicBetween (a - k) (b - k) (c - k) ↔ CyclicBetween a b c := by
  simp only [CyclicBetween, rotation_offset]

private theorem cross_rotation {n : ℕ} (k : Fin (n + 1))
    (e f : Sym2 (Fin (n + 1))) :
    Cross (Sym2.map (rotationIndex k) e) (Sym2.map (rotationIndex k) f) ↔ Cross e f := by
  constructor
  · rintro ⟨a, b, c, d, he, hf, hab, hcd⟩
    have hmap := Sym2.map.injective (rotationIndex k).injective
    refine ⟨a + k, b + k, c + k, d + k, hmap ?_, hmap ?_, ?_, ?_⟩
    · change Sym2.map (rotationIndex k) e = s(a + k - k, c + k - k)
      simpa only [add_sub_cancel_right] using he
    · change Sym2.map (rotationIndex k) f = s(b + k - k, d + k - k)
      simpa only [add_sub_cancel_right] using hf
    · apply (cyclicBetween_rotation k _ _ _).1
      simpa only [add_sub_cancel_right] using hab
    · apply (cyclicBetween_rotation k _ _ _).1
      simpa only [add_sub_cancel_right] using hcd
  · rintro ⟨a, b, c, d, rfl, rfl, hab, hcd⟩
    exact ⟨a - k, b - k, c - k, d - k, rfl, rfl, (cyclicBetween_rotation k _ _ _).2 hab,
      (cyclicBetween_rotation k _ _ _).2 hcd⟩

/-- Rotate all labels by `-k`, modulo the number of polygon sides. -/
private def rotateDissection {n : ℕ} (D : PolygonDissection n) (k : Fin (n + 1)) :
    PolygonDissection n where
  diagonals := D.diagonals.image (Sym2.map (rotationIndex k))
  isDiagonal := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
    have hd := D.isDiagonal a ha
    exact ⟨fun h => hd.1 ((Sym2.isDiag_map (rotationIndex k).injective).1 h),
      fun h => hd.2 ((isBoundary_rotation k a).1 h)⟩
  noncrossing := by
    intro e he f hf
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hf
    exact fun h => D.noncrossing a ha b hb ((cross_rotation k a b).1 h)

private theorem rotateDissection_diagonals {n : ℕ} (D : PolygonDissection n)
    (k : Fin (n + 1)) :
    (rotateDissection D k).diagonals = D.diagonals.image (Sym2.map (rotationIndex k)) := rfl

private theorem rotateDissection_add {n : ℕ} (D : PolygonDissection n)
    (k l : Fin (n + 1)) :
    rotateDissection (rotateDissection D k) l = rotateDissection D (k + l) := by
  apply PolygonDissection.ext
  rw [rotateDissection_diagonals, rotateDissection_diagonals, rotateDissection_diagonals,
    Finset.image_image]
  congr 1
  funext e
  induction e using Sym2.ind with
  | h a b => simp [rotationIndex, sub_sub]

private theorem rotateDissection_zero {n : ℕ} (D : PolygonDissection n) :
    rotateDissection D 0 = D := by
  apply PolygonDissection.ext
  simp [rotateDissection_diagonals, rotationIndex]

/-- Rotation is a permutation of polygon dissections. -/
private def dissectionRotation {n : ℕ} (k : Fin (n + 1)) :
    PolygonDissection n ≃ PolygonDissection n where
  toFun D := rotateDissection D k
  invFun D := rotateDissection D (-k)
  left_inv D := by
    change rotateDissection (rotateDissection D k) (-k) = D
    rw [rotateDissection_add]
    simp [rotateDissection_zero]
  right_inv D := by
    change rotateDissection (rotateDissection D (-k)) k = D
    rw [rotateDissection_add]
    simp [rotateDissection_zero]

private theorem pmf_map_equiv_apply {α β : Type*} (p : PMF α) (e : α ≃ β) (x : β) :
    (p.map e) x = p (e.symm x) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (e.symm x)]
  · rw [e.apply_symm_apply, ite_eq_left rfl]
  · intro a ha
    have hne : x ≠ e a := fun h => ha (e.symm_apply_eq.mpr h).symm
    rw [ite_eq_right hne]

/-- Uniform dissections are invariant under cyclic relabelling. -/
private theorem map_uniformDissectionPMF_rotation {n : ℕ} (k : Fin (n + 1)) :
    (uniformDissectionPMF n).map (dissectionRotation k) = uniformDissectionPMF n := by
  ext D
  rw [pmf_map_equiv_apply, uniformDissectionPMF_apply, uniformDissectionPMF_apply]


/-- Copied from random-trees-lean and the companion dissection realization: a finite chord relation
is already closed, so the outer closure in `codedCompactsOfRelation` is redundant. -/
private theorem coe_polygonDissectionCompact' {n : ℕ} (D : PolygonDissection n) :
    (polygonDissectionCompact D : Set ClosedDisk) = codedSet (polygonDissectionRelation D) := by
  change closure (codedSet (polygonDissectionRelation D)) = codedSet _
  apply IsClosed.closure_eq
  apply IsCompact.isClosed
  apply IsCompact.union (isCompact_chord 0 0)
  have hfin : (polygonDissectionRelation D).Finite := by
    apply Set.Finite.subset (Set.finite_range
      (fun p : Fin (n + 1) × Fin (n + 1) => (polygonVertexTime p.1, polygonVertexTime p.2)))
    rintro p ⟨i, j, _, rfl⟩
    exact ⟨(i, j), rfl⟩
  exact hfin.isCompact_biUnion fun p _ => isCompact_chord p.1 p.2

private theorem boundaryPoint_eq_circlePoint' (s : unitInterval) :
    (boundaryPoint s : ℂ) = circlePoint s := by rfl

private theorem image_chord' (s t : unitInterval) :
    Subtype.val '' chord s t = segment ℝ (boundaryPoint s : ℂ) (boundaryPoint t : ℂ) := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hw
  · intro hz
    have hmem : z ∈ Metric.closedBall (0 : ℂ) 1 :=
      (convex_closedBall (0 : ℂ) 1).segment_subset (boundaryPoint s).2 (boundaryPoint t).2 hz
    exact ⟨⟨z, hmem⟩, hz, rfl⟩

private theorem toPlane_polygonDissectionCompact' {n : ℕ} (D : PolygonDissection n) :
    toPlane (polygonDissectionCompact D) =
      segment ℝ (circlePoint 0) (circlePoint 0) ∪
        ⋃ p ∈ polygonDissectionRelation D,
          segment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ) := by
  rw [toPlane, coe_polygonDissectionCompact', codedSet, Set.image_union]
  simp_rw [Set.image_iUnion, image_chord']
  simp [boundaryPoint, circlePoint]

/-- The drawn dissection is the union of its boundary and diagonal segments. -/
private theorem toPlane_eq_edgeSegments {n : ℕ} (D : PolygonDissection n) :
    toPlane (polygonDissectionCompact D) =
      ⋃ (i : Fin (n + 1)) (j : Fin (n + 1)) (_ : IsEdge D s(i, j)),
        segment ℝ (circlePoint ((i : ℝ) / (n + 1))) (circlePoint ((j : ℝ) / (n + 1))) := by
  rw [toPlane_polygonDissectionCompact']
  have hzero : segment ℝ (circlePoint 0) (circlePoint 0) ⊆
      ⋃ p ∈ polygonDissectionRelation D,
        segment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ) := by
    intro z hz
    simp only [Set.mem_iUnion]
    let p : unitInterval × unitInterval :=
      (polygonVertexTime (n := n) (0 : Fin (n + 1)),
        polygonVertexTime (n := n) (1 : Fin (n + 1)))
    have hz0 : z = (boundaryPoint (polygonVertexTime (n := n) (0 : Fin (n + 1))) : ℂ) := by
      simpa [polygonVertexTime, boundaryPoint, circlePoint] using hz
    refine ⟨p, ⟨0, 1, Or.inl ⟨0, by simp [boundarySide]⟩, rfl⟩, ?_⟩
    rw [hz0]
    exact left_mem_segment ℝ _ _
  rw [union_eq_right.mpr hzero]
  ext z
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨p, ⟨i, j, he, rfl⟩, hz⟩
    exact ⟨i, j, he, hz⟩
  · rintro ⟨i, j, he, hz⟩
    exact ⟨(polygonVertexTime i, polygonVertexTime j), ⟨i, j, he, rfl⟩, hz⟩

private noncomputable def spatialRotation (δ : ℝ) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  rotation (Circle.exp (2 * Real.pi * δ))

private theorem spatialRotation_apply (δ : ℝ) (z : ℂ) :
    spatialRotation δ z = Complex.exp ((2 * Real.pi * δ : ℝ) * Complex.I) * z := by
  simp [spatialRotation, rotation_apply]

private theorem spatialRotation_circlePoint {n : ℕ} (i k : Fin (n + 1)) :
    spatialRotation ((k : ℝ) / (n + 1)) (circlePoint ((i : ℝ) / (n + 1))) =
      circlePoint (((i - k : Fin (n + 1)) : ℝ) / (n + 1)) := by
  rw [spatialRotation_apply, circlePoint, circlePoint, ← Complex.exp_add]
  by_cases hki : k ≤ i
  · rw [Fin.sub_val_of_le hki]
    congr 1
    push_cast
    rw [Nat.cast_sub hki]
    field_simp
    ring
  · have hv : (((i - k : Fin (n + 1)) : ℕ) : ℝ) =
        (i : ℝ) - (k : ℝ) + (n + 1 : ℕ) := by
      have h := Fin.intCast_val_sub_eq_sub_add_ite i k
      simp only [hki, ite_false] at h
      exact_mod_cast h
    rw [hv]
    have hexp : (-2 * Real.pi * Complex.I * Complex.ofReal
          (((i : ℝ) - (k : ℝ) + (n + 1 : ℕ)) / (n + 1))) =
        (2 * Real.pi * ((k : ℝ) / (n + 1)) : ℝ) * Complex.I +
          -2 * Real.pi * Complex.I * ((i : ℝ) / (n + 1)) - 2 * Real.pi * Complex.I := by
      push_cast
      field_simp
      ring
    rw [hexp, Complex.exp_periodic.sub_eq]
    congr 2
    push_cast
    ring


private theorem isEdge_rotateDissection {n : ℕ} (D : PolygonDissection n)
    (k : Fin (n + 1)) (e : Sym2 (Fin (n + 1))) :
    IsEdge (rotateDissection D k) (Sym2.map (rotationIndex k) e) ↔ IsEdge D e := by
  apply or_congr (isBoundary_rotation k e)
  constructor
  · intro h
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp h
    exact (Sym2.map.injective (rotationIndex k).injective he) ▸ ha
  · exact Finset.mem_image_of_mem _

private theorem spatialRotation_apply_circlePoint (δ α : ℝ) :
    spatialRotation δ (circlePoint α) = circlePoint (α - δ) := by
  rw [spatialRotation_apply, circlePoint, circlePoint, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem spatialRotation_segment (δ α β : ℝ) :
    spatialRotation δ '' segment ℝ (circlePoint α) (circlePoint β) =
      segment ℝ (circlePoint (α - δ)) (circlePoint (β - δ)) := by
  have h := image_segment ℝ (spatialRotation δ).toLinearMap.toAffineMap (circlePoint α) (circlePoint β)
  change spatialRotation δ '' segment ℝ (circlePoint α) (circlePoint β) =
    segment ℝ (spatialRotation δ (circlePoint α)) (spatialRotation δ (circlePoint β)) at h
  rw [spatialRotation_apply_circlePoint, spatialRotation_apply_circlePoint] at h
  exact h

private theorem image_toPlane_rotation {n : ℕ} (D : PolygonDissection n) (k : Fin (n + 1)) :
    spatialRotation ((k : ℝ) / (n + 1)) '' toPlane (polygonDissectionCompact D) =
      toPlane (polygonDissectionCompact (rotateDissection D k)) := by
  rw [toPlane_eq_edgeSegments, toPlane_eq_edgeSegments]
  ext z
  simp only [Set.mem_image, Set.mem_iUnion]
  constructor
  · rintro ⟨w, ⟨i, j, he, hw⟩, rfl⟩
    have hseg : spatialRotation ((k : ℝ) / (n + 1)) w ∈
        segment ℝ (circlePoint (((i - k : Fin (n + 1)) : ℝ) / (n + 1)))
          (circlePoint (((j - k : Fin (n + 1)) : ℝ) / (n + 1))) := by
      have hi : circlePoint ((i : ℝ) / (n + 1) - (k : ℝ) / (n + 1)) =
          circlePoint (((i - k : Fin (n + 1)) : ℝ) / (n + 1)) := by
        rw [← spatialRotation_apply_circlePoint]
        exact spatialRotation_circlePoint i k
      have hj : circlePoint ((j : ℝ) / (n + 1) - (k : ℝ) / (n + 1)) =
          circlePoint (((j - k : Fin (n + 1)) : ℝ) / (n + 1)) := by
        rw [← spatialRotation_apply_circlePoint]
        exact spatialRotation_circlePoint j k
      have hmem : spatialRotation ((k : ℝ) / (n + 1)) w ∈
          spatialRotation ((k : ℝ) / (n + 1)) ''
            segment ℝ (circlePoint ((i : ℝ) / (n + 1)))
              (circlePoint ((j : ℝ) / (n + 1))) := ⟨w, hw, rfl⟩
      rw [spatialRotation_segment, hi, hj] at hmem
      exact hmem
    refine ⟨i - k, j - k, ?_, hseg⟩
    exact (isEdge_rotateDissection D k s(i, j)).mpr he
  · rintro ⟨i, j, he, hz⟩
    have he0 : IsEdge D s(i + k, j + k) := by
      apply (isEdge_rotateDissection D k s(i + k, j + k)).mp
      change IsEdge (rotateDissection D k) s((i + k) - k, (j + k) - k)
      simpa only [add_sub_cancel_right] using he
    have hi : circlePoint ((((i + k : Fin (n + 1)) : ℝ) / (n + 1)) -
        (k : ℝ) / (n + 1)) = circlePoint ((i : ℝ) / (n + 1)) := by
      rw [← spatialRotation_apply_circlePoint]
      simpa only [add_sub_cancel_right] using spatialRotation_circlePoint (n := n) (i + k) k
    have hj : circlePoint ((((j + k : Fin (n + 1)) : ℝ) / (n + 1)) -
        (k : ℝ) / (n + 1)) = circlePoint ((j : ℝ) / (n + 1)) := by
      rw [← spatialRotation_apply_circlePoint]
      simpa only [add_sub_cancel_right] using spatialRotation_circlePoint (n := n) (j + k) k
    have hzimg : z ∈ spatialRotation ((k : ℝ) / (n + 1)) ''
        segment ℝ (circlePoint (((i + k : Fin (n + 1)) : ℝ) / (n + 1)))
          (circlePoint (((j + k : Fin (n + 1)) : ℝ) / (n + 1))) := by
      rw [spatialRotation_segment, hi, hj]
      exact hz
    obtain ⟨w, hw, rfl⟩ := hzimg
    exact ⟨w, ⟨i + k, j + k, he0, hw⟩, rfl⟩

/-- Rotation transports the drawn chord intersection points exactly. -/
private theorem chordIntersections_rotateDissection {n : ℕ} (D : PolygonDissection n)
    (k : Fin (n + 1)) (α β : ℝ) :
    chordIntersections (toPlane (polygonDissectionCompact (rotateDissection D k)))
      (α - (k : ℝ) / (n + 1)) (β - (k : ℝ) / (n + 1)) =
        chordIntersections (toPlane (polygonDissectionCompact D)) α β := by
  classical
  let R := spatialRotation ((k : ℝ) / (n + 1))
  let S := segment ℝ (circlePoint α) (circlePoint β)
  let S' := segment ℝ (circlePoint (α - (k : ℝ) / (n + 1)))
    (circlePoint (β - (k : ℝ) / (n + 1)))
  have hRinj : Function.Injective R := R.injective
  have hseg : R '' S = S' := spatialRotation_segment _ _ _
  have him : R '' toPlane (polygonDissectionCompact D) =
      toPlane (polygonDissectionCompact (rotateDissection D k)) := image_toPlane_rotation D k
  have hsub : S' ⊆ toPlane (polygonDissectionCompact (rotateDissection D k)) ↔
      S ⊆ toPlane (polygonDissectionCompact D) := by
    rw [← hseg, ← him, Set.image_subset_image_iff hRinj]
  change (if S' ⊆ toPlane (polygonDissectionCompact (rotateDissection D k)) then 0
      else (toPlane (polygonDissectionCompact (rotateDissection D k)) ∩ S').ncard) =
    if S ⊆ toPlane (polygonDissectionCompact D) then 0
      else (toPlane (polygonDissectionCompact D) ∩ S).ncard
  by_cases h : S ⊆ toPlane (polygonDissectionCompact D)
  · have hr := hsub.mpr h
    simp only [h, hr, ite_true]
  · have hr : ¬ S' ⊆ toPlane (polygonDissectionCompact (rotateDissection D k)) :=
      fun h' => h (hsub.mp h')
    simp only [h, hr, ite_false]
    rw [← him, ← hseg, ← Set.image_inter hRinj, Set.ncard_image_of_injective _ hRinj]

/-- The law of chord intersections is invariant under the corresponding cyclic time shift. -/
private theorem intersectionLaw_rotate {n : ℕ} (k : Fin (n + 1)) (α β : ℝ) :
    intersectionLaw n α β = intersectionLaw n
      (α - (k : ℝ) / (n + 1)) (β - (k : ℝ) / (n + 1)) := by
  apply ProbabilityMeasure.toMeasure_injective
  change ((uniformDissectionPMF n).map fun D =>
      (chordIntersections (toPlane (polygonDissectionCompact D)) α β : ℝ) / Real.sqrt n).toMeasure =
    ((uniformDissectionPMF n).map fun D =>
      (chordIntersections (toPlane (polygonDissectionCompact D))
        (α - (k : ℝ) / (n + 1)) (β - (k : ℝ) / (n + 1)) : ℝ) / Real.sqrt n).toMeasure
  symm
  calc
    ((uniformDissectionPMF n).map fun D =>
        (chordIntersections (toPlane (polygonDissectionCompact D))
          (α - (k : ℝ) / (n + 1)) (β - (k : ℝ) / (n + 1)) : ℝ) / Real.sqrt n).toMeasure =
      (((uniformDissectionPMF n).map (dissectionRotation k)).map fun D =>
        (chordIntersections (toPlane (polygonDissectionCompact D))
          (α - (k : ℝ) / (n + 1)) (β - (k : ℝ) / (n + 1)) : ℝ) / Real.sqrt n).toMeasure := by
            rw [map_uniformDissectionPMF_rotation]
    _ = ((uniformDissectionPMF n).map fun D =>
        (chordIntersections (toPlane (polygonDissectionCompact (rotateDissection D k)))
          (α - (k : ℝ) / (n + 1)) (β - (k : ℝ) / (n + 1)) : ℝ) / Real.sqrt n).toMeasure := by
            rw [PMF.map_comp]
            rfl
    _ = ((uniformDissectionPMF n).map fun D =>
        (chordIntersections (toPlane (polygonDissectionCompact D)) α β : ℝ) / Real.sqrt n).toMeasure := by
            congr 2
            funext D
            rw [chordIntersections_rotateDissection]


/-- Every real-valued functional is almost-everywhere measurable for a PMF measure, since the
measure is concentrated on its countable support. -/
private theorem aemeasurable_pmf_toMeasure {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    (p : PMF S) (F : S → ℝ) : AEMeasurable F p.toMeasure := by
  classical
  let : Countable p.support := p.support_countable.to_subtype
  rw [← p.restrict_toMeasure_support]
  exact aemeasurable_restrict_of_measurable_subtype p.support_countable.measurableSet
    (measurable_of_countable _)

/-- Copied from random-trees-lean, BGW/Laminations/TreeDissectionBridgeAux.lean (private
there). -/
private theorem unit_on_line' {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖c‖ = 1) (h : c ∈ line[ℝ, a, b]) : c = a ∨ c = b := by
  obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
  have hc' : c = a + u • (b - a) := by
    rw [← hu, AffineMap.lineMap_apply]
    exact add_comm _ _
  by_cases hab : a = b
  · exact Or.inl (by simpa [hab] using hc')
  have ha' : Complex.normSq a = 1 := by simp [Complex.normSq_eq_norm_sq, ha]
  have hb' : Complex.normSq b = 1 := by simp [Complex.normSq_eq_norm_sq, hb]
  have hc'' : Complex.normSq c = 1 := by simp [Complex.normSq_eq_norm_sq, hc]
  rw [hc'] at hc''
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] at ha' hb' hc''
  have hprod : u * (u - 1) * ((b.re - a.re) ^ 2 + (b.im - a.im) ^ 2) = 0 := by
    linear_combination hc'' - u * hb' + (u - 1) * ha'
  have hden : (b.re - a.re) ^ 2 + (b.im - a.im) ^ 2 ≠ 0 := by
    intro hzero
    have hre : (b.re - a.re) ^ 2 = 0 := by nlinarith [sq_nonneg (b.im - a.im)]
    have him : (b.im - a.im) ^ 2 = 0 := by nlinarith [sq_nonneg (b.re - a.re)]
    apply hab
    apply Complex.ext <;> nlinarith
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hden) with h0 | h1
  · exact Or.inl (by simpa [h0] using hc')
  · exact Or.inr (by simpa [sub_eq_zero.mp h1] using hc')

private theorem segment_mem_line' {a b z : ℂ} (hz : z ∈ segment ℝ a b) :
    z ∈ line[ℝ, a, b] := by
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨r, _, rfl⟩ := hz
  exact AffineMap.lineMap_mem_affineSpan_pair r a b

/-- Copied from random-trees-lean, BGW/Laminations/TreeDissectionBridgeAux.lean (private
there). -/
private theorem chord_eq_of_two_mem' {a b c d : unitInterval} {x y : ClosedDisk}
    (hxa : x ∈ chord a b) (hya : y ∈ chord a b)
    (hxc : x ∈ chord c d) (hyc : y ∈ chord c d) (hxy : x ≠ y) :
    chord a b = chord c d := by
  have hne : (x : ℂ) ≠ (y : ℂ) := fun h => hxy (Subtype.ext h)
  have hline : line[ℝ, (boundaryPoint a : ℂ), (boundaryPoint b : ℂ)] =
      line[ℝ, (boundaryPoint c : ℂ), (boundaryPoint d : ℂ)] :=
    (affineSpan_pair_eq_of_mem_of_mem_of_ne (segment_mem_line' hxa)
      (segment_mem_line' hya) hne).symm.trans
      (affineSpan_pair_eq_of_mem_of_mem_of_ne (segment_mem_line' hxc)
        (segment_mem_line' hyc) hne)
  have hon (v : unitInterval)
      (hv : (boundaryPoint v : ℂ) ∈
        line[ℝ, (boundaryPoint c : ℂ), (boundaryPoint d : ℂ)]) :
      (boundaryPoint v : ℂ) = boundaryPoint a ∨
        (boundaryPoint v : ℂ) = boundaryPoint b := by
    rw [← hline] at hv
    exact unit_on_line' (BrownianAux.norm_boundaryPoint a)
      (BrownianAux.norm_boundaryPoint b) (BrownianAux.norm_boundaryPoint v) hv
  have hcd : (boundaryPoint c : ℂ) ≠ (boundaryPoint d : ℂ) := by
    intro h
    have hx : (x : ℂ) = boundaryPoint c := by simpa [chord, ← h] using hxc
    have hy : (y : ℂ) = boundaryPoint c := by simpa [chord, ← h] using hyc
    exact hne (hx.trans hy.symm)
  rcases hon c (left_mem_affineSpan_pair _ _ _) with hc | hc <;>
    rcases hon d (right_mem_affineSpan_pair _ _ _) with hd | hd
  · exact (hcd (hc.trans hd.symm)).elim
  · simp only [chord, hc, hd]
  · simp only [chord, hc, hd, segment_symm ℝ (boundaryPoint b : ℂ)]
  · exact (hcd (hc.trans hd.symm)).elim

/-- A uniform point-count bound for a finite polygonal chord coding. -/
private theorem chordIntersections_polygon_le {n : ℕ} (D : PolygonDissection n)
    (s t : unitInterval) :
    chordIntersections (toPlane (polygonDissectionCompact D)) s t ≤
      (insert ((0, 0) : unitInterval × unitInterval) (polygonDissectionRelation D)).ncard := by
  classical
  let R := polygonDissectionRelation D
  let S := insert ((0, 0) : unitInterval × unitInterval) R
  have hRfin : R.Finite := by
    apply Set.Finite.subset (Set.finite_range
      (fun p : Fin (n + 1) × Fin (n + 1) => (polygonVertexTime p.1, polygonVertexTime p.2)))
    rintro p ⟨i, j, _, rfl⟩
    exact ⟨(i, j), rfl⟩
  have hSfin : S.Finite := hRfin.insert _
  let : Finite S := hSfin.to_subtype
  have hpK (p : S) : chord p.1.1 p.1.2 ⊆ (polygonDissectionCompact D : Set ClosedDisk) := by
    rw [coe_polygonDissectionCompact', codedSet]
    rcases Set.mem_insert_iff.mp p.2 with hp | hp
    · rw [hp]
      exact Set.subset_union_left
    · apply Set.Subset.trans ?_ Set.subset_union_right
      exact Set.subset_iUnion_of_subset p.1 (Set.subset_iUnion_of_subset hp subset_rfl)
  by_cases hsub : segment ℝ (boundaryPoint s : ℂ) (boundaryPoint t : ℂ) ⊆
      toPlane (polygonDissectionCompact D)
  · change (if segment ℝ (circlePoint s) (circlePoint t) ⊆
      toPlane (polygonDissectionCompact D) then 0 else _) ≤ _
    have hsub' : segment ℝ (circlePoint s) (circlePoint t) ⊆
        toPlane (polygonDissectionCompact D) := hsub
    rw [ite_eq_left hsub']
    exact Nat.zero_le _
  · have hsub' : ¬ segment ℝ (circlePoint s) (circlePoint t) ⊆
        toPlane (polygonDissectionCompact D) := hsub
    have hpair (p : S) : (chord p.1.1 p.1.2 ∩ chord s t).Subsingleton := by
      intro x hx y hy
      by_contra hxy
      have heq := chord_eq_of_two_mem' hx.2 hy.2 hx.1 hy.1 hxy
      apply hsub'
      have hsubc : chord s t ⊆ (polygonDissectionCompact D : Set ClosedDisk) := heq ▸ hpK p
      have himg : Subtype.val '' chord s t ⊆ Subtype.val ''
          (polygonDissectionCompact D : Set ClosedDisk) := Set.image_mono hsubc
      exact (by simpa only [toPlane, image_chord', boundaryPoint_eq_circlePoint'] using himg)
    have hfin (p : S) : (chord p.1.1 p.1.2 ∩ chord s t).Finite := (hpair p).finite
    let f : S → ClosedDisk := fun p =>
      if h : (chord p.1.1 p.1.2 ∩ chord s t).Nonempty then h.choose else 0
    have hunion : ((polygonDissectionCompact D : Set ClosedDisk) ∩ chord s t) ⊆
        ⋃ p : S, (chord p.1.1 p.1.2 ∩ chord s t) := by
      intro z hz
      rw [coe_polygonDissectionCompact'] at hz
      rcases hz.1 with hzK | hzK
      · exact Set.mem_iUnion.mpr ⟨⟨(0, 0), Set.mem_insert _ _⟩, hzK, hz.2⟩
      · simp only [Set.mem_iUnion] at hzK
        obtain ⟨p, hp, hzK⟩ := hzK
        exact Set.mem_iUnion.mpr ⟨⟨p, Set.mem_insert_of_mem _ hp⟩, hzK, hz.2⟩
    have hrange : (⋃ p : S, (chord p.1.1 p.1.2 ∩ chord s t)) ⊆ Set.range f := by
      intro z hz
      simp only [Set.mem_iUnion] at hz
      obtain ⟨p, hpz⟩ := hz
      have hp : (chord p.1.1 p.1.2 ∩ chord s t).Nonempty := ⟨z, hpz⟩
      refine ⟨p, ?_⟩
      symm
      apply hpair p hpz
      simp only [f, dite_eq_left hp]
      exact hp.choose_spec
    have hbound : (((polygonDissectionCompact D : Set ClosedDisk) ∩ chord s t)).ncard ≤ S.ncard := by
      calc
        (((polygonDissectionCompact D : Set ClosedDisk) ∩ chord s t)).ncard ≤
            (⋃ p : S, (chord p.1.1 p.1.2 ∩ chord s t)).ncard :=
          Set.ncard_le_ncard hunion (Set.finite_iUnion hfin)
        _ ≤ (Set.range f).ncard := Set.ncard_le_ncard hrange (Set.finite_range f)
        _ ≤ S.ncard := by
          rw [← Set.image_univ]
          exact (Set.ncard_image_le Set.finite_univ).trans_eq (Set.ncard_univ S)
    change (if segment ℝ (circlePoint s) (circlePoint t) ⊆
      toPlane (polygonDissectionCompact D) then 0 else _) ≤ _
    rw [ite_eq_right hsub']
    have himage : toPlane (polygonDissectionCompact D) ∩
        segment ℝ (circlePoint s) (circlePoint t) =
          Subtype.val '' ((polygonDissectionCompact D : Set ClosedDisk) ∩ chord s t) := by
      have hQ : segment ℝ (circlePoint s) (circlePoint t) = Subtype.val '' chord s t := by
        simpa only [boundaryPoint_eq_circlePoint'] using (image_chord' s t).symm
      rw [toPlane, hQ, ← Set.image_inter Subtype.val_injective]
    rw [himage, Set.ncard_image_of_injective _ Subtype.val_injective]
    exact hbound


private theorem aemeasurable_of_map_eq_standardExcursion
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {e : Ω → C(unitInterval, ℝ)}
    (h : Measure.map e P =
      (BGW.ContinuumTrees.StandardBrownianExcursion.law : Measure C(unitInterval, ℝ))) :
    AEMeasurable e P := by
  by_contra he
  rw [Measure.map_of_not_aemeasurable_of_ne_zero he (IsProbabilityMeasure.ne_zero P)] at h
  exact standardExcursion_ne_dirac _ h.symm

private theorem aemeasurable_of_map_eq_uniformDissectionLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {K : Ω → NonemptyCompacts ClosedDisk} {n : ℕ} (hn : 3 ≤ n)
    (h : Measure.map K P = (uniformDissectionLaw n : Measure (NonemptyCompacts ClosedDisk))) :
    AEMeasurable K P := by
  by_contra hK
  rw [Measure.map_of_not_aemeasurable_of_ne_zero hK (IsProbabilityMeasure.ne_zero P)] at h
  exact uniformDissectionLaw_ne_dirac hn _ h.symm

private theorem excursionDistance_eq_codingDist' (f : C(unitInterval, ℝ))
    (s t : unitInterval) :
    excursionDistance f s t = BGW.ContinuumTrees.Coding.codingDist f s t := rfl

private theorem codingDist_zero_left (f : C(unitInterval, ℝ)) (t : unitInterval)
    (hf0 : f 0 = 0) (hfnonneg : ∀ s, 0 ≤ f s) :
    BGW.ContinuumTrees.Coding.codingDist f 0 t = f t := by
  have hmin : BGW.ContinuumTrees.Coding.intervalMin f 0 t = 0 := by
    apply le_antisymm
    · simpa only [hf0] using BGW.ContinuumTrees.Coding.intervalMin_le_left f 0 t
    · apply BGW.ContinuumTrees.Coding.le_intervalMin
      intro r _
      exact hfnonneg r
  rw [BGW.ContinuumTrees.Coding.codingDist, hmin, hf0]
  ring


/-- The lattice point immediately below a parameter `0 < α < 1` on the `(n+1)`-gon. -/
private noncomputable def shiftIndex {α : ℝ} (hα0 : 0 < α) (hα : α < 1) (n : ℕ) : Fin (n + 1) :=
  ⟨Nat.floor (((n : ℝ) + 1) * α), by
    apply (Nat.floor_lt (n := n + 1)
      (mul_nonneg (by positivity : 0 ≤ ((n : ℝ) + 1)) hα0.le)).2
    have hn : 0 < ((n : ℝ) + 1) := by positivity
    push_cast
    nlinarith⟩

private theorem shiftIndex_div_le {α : ℝ} (hα0 : 0 < α) (hα : α < 1) (n : ℕ) :
    ((shiftIndex hα0 hα n : ℝ) / (n + 1)) ≤ α := by
  have hn : 0 < ((n : ℝ) + 1) := by positivity
  have hfl : ((shiftIndex hα0 hα n : ℝ)) ≤ α * (n + 1) := by
    simpa only [shiftIndex, mul_comm, Nat.cast_add, Nat.cast_one] using
      (Nat.floor_le (mul_nonneg (Nat.cast_nonneg (n + 1)) hα0.le))
  calc
    (shiftIndex hα0 hα n : ℝ) / (n + 1) ≤ (α * (n + 1)) / (n + 1) :=
      (div_le_div_iff_of_pos_right hn).2 hfl
    _ = α := by field_simp

private theorem sub_one_div_lt_shiftIndex_div {α : ℝ} (hα0 : 0 < α) (hα : α < 1) (n : ℕ) :
    α - 1 / (n + 1) < ((shiftIndex hα0 hα n : ℝ) / (n + 1)) := by
  have hn : 0 < ((n : ℝ) + 1) := by positivity
  have hfloor := Nat.lt_floor_add_one ((((n : ℝ) + 1) * α))
  have hfl : α * (n + 1) - 1 < (shiftIndex hα0 hα n : ℝ) := by
    change α * ((n : ℝ) + 1) - 1 <
      (Nat.floor ((((n : ℝ) + 1) * α) : ℝ))
    have hcomm : (((n : ℝ) + 1) * α) = α * ((n : ℝ) + 1) := mul_comm _ _
    rw [← hcomm]
    linarith
  have hq : (α * (n + 1) - 1) / (n + 1) < (shiftIndex hα0 hα n : ℝ) / (n + 1) :=
    (div_lt_div_iff_of_pos_right hn).2 hfl
  convert hq using 1
  field_simp

private theorem shiftResidual_nonneg {α : ℝ} (hα0 : 0 < α) (hα : α < 1) (n : ℕ) :
    0 ≤ α - (shiftIndex hα0 hα n : ℝ) / (n + 1) :=
  sub_nonneg.mpr (shiftIndex_div_le hα0 hα n)

private theorem shiftResidual_lt_one_div {α : ℝ} (hα0 : 0 < α) (hα : α < 1) (n : ℕ) :
    α - (shiftIndex hα0 hα n : ℝ) / (n + 1) < 1 / (n + 1) := by
  have h := sub_one_div_lt_shiftIndex_div hα0 hα n
  linarith

private theorem tendsto_shiftResidual {α : ℝ} (hα0 : 0 < α) (hα : α < 1) :
    Tendsto (fun n : ℕ => α - (shiftIndex hα0 hα n : ℝ) / (n + 1)) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun n => shiftResidual_nonneg hα0 hα n) ?_
    tendsto_one_div_add_atTop_nhds_zero_nat
  exact Eventually.of_forall fun n => (shiftResidual_lt_one_div hα0 hα n).le


private theorem abs_excursionDistance_le_four_norm (e : C(unitInterval, ℝ))
    (s t : unitInterval) : |excursionDistance e s t| ≤ 4 * ‖e‖ := by
  rw [excursionDistance_eq_codingDist']
  have h := BGW.ContinuumTrees.Coding.abs_codingDist_sub_le_norm e 0 s t
  have hzero : BGW.ContinuumTrees.Coding.codingDist (0 : C(unitInterval, ℝ)) s t = 0 := by
    simp [BGW.ContinuumTrees.Coding.codingDist, BGW.ContinuumTrees.Coding.intervalMin]
  rw [hzero, sub_zero, sub_zero] at h
  exact h

private theorem polygon_error_bddAbove (A : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (D : PolygonDissection n) (e : C(unitInterval, ℝ)) :
    BddAbove (Set.range fun p : unitInterval × unitInterval =>
      |(chordIntersections (toPlane (polygonDissectionCompact D)) p.1 p.2 : ℝ) /
          Real.sqrt n - A * excursionDistance e p.1 p.2|) := by
  have hpos : 0 < Real.sqrt n := Real.sqrt_pos.2 (by norm_cast)
  have hone : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by norm_cast)
  refine ⟨((insert ((0, 0) : unitInterval × unitInterval)
      (polygonDissectionRelation D)).ncard : ℝ) + 4 * |A| * ‖e‖, ?_⟩
  rintro _ ⟨p, rfl⟩
  have hc := chordIntersections_polygon_le D p.1 p.2
  have hnonneg : 0 ≤ (chordIntersections (toPlane (polygonDissectionCompact D)) p.1 p.2 : ℝ) /
      Real.sqrt n := div_nonneg (Nat.cast_nonneg _) hpos.le
  have hdiv : (chordIntersections (toPlane (polygonDissectionCompact D)) p.1 p.2 : ℝ) /
      Real.sqrt n ≤ ((insert ((0, 0) : unitInterval × unitInterval)
      (polygonDissectionRelation D)).ncard : ℝ) := by
    apply (div_le_iff₀ hpos).2
    have hc' : (chordIntersections (toPlane (polygonDissectionCompact D)) p.1 p.2 : ℝ) ≤
        ((insert ((0, 0) : unitInterval × unitInterval)
          (polygonDissectionRelation D)).ncard : ℝ) := by norm_cast
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  have hd := abs_excursionDistance_le_four_norm e p.1 p.2
  calc
    |(chordIntersections (toPlane (polygonDissectionCompact D)) p.1 p.2 : ℝ) /
          Real.sqrt n - A * excursionDistance e p.1 p.2| ≤
        |(chordIntersections (toPlane (polygonDissectionCompact D)) p.1 p.2 : ℝ) /
          Real.sqrt n| + |A * excursionDistance e p.1 p.2| := abs_sub _ _
    _ ≤ ((insert ((0, 0) : unitInterval × unitInterval)
          (polygonDissectionRelation D)).ncard : ℝ) + |A| * (4 * ‖e‖) := by
      apply add_le_add
      · simpa only [abs_of_nonneg hnonneg] using hdiv
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hd (abs_nonneg A)
    _ = ((insert ((0, 0) : unitInterval × unitInterval)
          (polygonDissectionRelation D)).ncard : ℝ) + 4 * |A| * ‖e‖ := by ring

private theorem ae_exists_polygonDissection
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (K : Ω → NonemptyCompacts ClosedDisk) (n : ℕ) (hKm : AEMeasurable K P)
    (hKlaw : Measure.map K P = (uniformDissectionLaw n : Measure (NonemptyCompacts ClosedDisk))) :
    ∀ᵐ ω ∂P, ∃ D : PolygonDissection n, K ω = polygonDissectionCompact D := by
  let q := (uniformDissectionPMF n).map polygonDissectionCompact
  have hq : ∀ᵐ L ∂q.toMeasure, L ∈ q.support := by
    have hm : ∀ᵐ L ∂q.toMeasure.restrict q.support, L ∈ q.support :=
      ae_restrict_mem q.support_countable.measurableSet
    rwa [q.restrict_toMeasure_support] at hm
  have hq' : ∀ᵐ L ∂q.toMeasure, ∃ D : PolygonDissection n, L = polygonDissectionCompact D := by
    filter_upwards [hq] with L hL
    rw [PMF.support_map] at hL
    obtain ⟨D, _, hD⟩ := hL
    exact ⟨D, hD.symm⟩
  apply ae_of_ae_map (p := fun L => ∃ D : PolygonDissection n, L = polygonDissectionCompact D) hKm
  rw [hKlaw]
  exact hq'


/-- Conditional proof of Proposition 2.3 using the Skorokhod form of Remark 2.4. -/
theorem main_of {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β < 1)
    (h24 :
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (K : ℕ → Ω → NonemptyCompacts ClosedDisk) (e : Ω → C(unitInterval, ℝ)),
        (∀ n, P.map (K n) = (uniformDissectionLaw n : Measure (NonemptyCompacts ClosedDisk))) ∧
          P.map e = (BGW.ContinuumTrees.StandardBrownianExcursion.law :
            Measure C(unitInterval, ℝ)) ∧
          ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => ⨆ p : unitInterval × unitInterval,
            |(chordIntersections (toPlane (K n ω)) p.1 p.2 : ℝ) / Real.sqrt n -
              1 / Real.sqrt (3 * Real.sqrt 2 - 4) * excursionDistance (e ω) p.1 p.2|)
            atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => intersectionLaw n α β) atTop
      (𝓝 (excursionValueLaw (1 / Real.sqrt (3 * Real.sqrt 2 - 4)) (β - α))) := by
  obtain ⟨Ω, mΩ, P, iP, K, e, hKlaw, heLaw, hconv⟩ := h24
  let A : ℝ := 1 / Real.sqrt (3 * Real.sqrt 2 - 4)
  let γ : ℝ := β - α
  have hα1 : α < 1 := hαβ.trans hβ
  have hγ0 : 0 ≤ γ := sub_nonneg.mpr hαβ.le
  have hγ1 : γ ≤ 1 := by dsimp [γ]; linarith
  let c : unitInterval := ⟨γ, hγ0, hγ1⟩
  let a : ℕ → unitInterval := fun n =>
    ⟨α - (shiftIndex hα hα1 n : ℝ) / (n + 1), shiftResidual_nonneg hα hα1 n,
      by
        have hk : 0 ≤ (shiftIndex hα hα1 n : ℝ) / (n + 1) :=
          div_nonneg (Nat.cast_nonneg _) (by positivity)
        linarith⟩
  let b : ℕ → unitInterval := fun n =>
    ⟨β - (shiftIndex hα hα1 n : ℝ) / (n + 1),
      by
        have hk := shiftIndex_div_le hα hα1 n
        linarith,
      by
        have hk : 0 ≤ (shiftIndex hα hα1 n : ℝ) / (n + 1) :=
          div_nonneg (Nat.cast_nonneg _) (by positivity)
        linarith⟩
  have haR : Tendsto (fun n => (a n : ℝ)) atTop (𝓝 0) := by
    simpa only [a] using tendsto_shiftResidual hα hα1
  have hbR : Tendsto (fun n => (b n : ℝ)) atTop (𝓝 γ) := by
    have heq : (fun n => (b n : ℝ)) = (fun n => γ + (a n : ℝ)) := by
      funext n
      dsimp [a, b, γ]
      ring
    rw [heq]
    simpa using tendsto_const_nhds.add haR
  have ha : Tendsto a atTop (𝓝 0) := tendsto_subtype_rng.mpr haR
  have hb : Tendsto b atTop (𝓝 c) := by
    apply tendsto_subtype_rng.mpr
    exact hbR
  have hemeasurable : AEMeasurable e P := aemeasurable_of_map_eq_standardExcursion heLaw
  let e' : Ω → C(unitInterval, ℝ) := hemeasurable.mk e
  have he'm : Measurable e' := hemeasurable.measurable_mk
  have he'law : Measure.map e' P =
      (BGW.ContinuumTrees.StandardBrownianExcursion.law : Measure C(unitInterval, ℝ)) := by
    calc
      Measure.map e' P = Measure.map e P := Measure.map_congr hemeasurable.ae_eq_mk.symm
      _ = _ := heLaw
  have he'good : ∀ᵐ ω ∂P, e' ω 0 = 0 ∧ e' ω 1 = 0 ∧ ∀ t, 0 ≤ e' ω t := by
    apply ae_of_ae_map (p := fun f : C(unitInterval, ℝ) =>
      f 0 = 0 ∧ f 1 = 0 ∧ ∀ t, 0 ≤ f t) he'm.aemeasurable
    rw [he'law]
    exact BGW.ContinuumTrees.StandardBrownianExcursion.ae_endpoints_nonneg
  have hconv' : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => ⨆ p : unitInterval × unitInterval,
      |(chordIntersections (toPlane (K n ω)) p.1 p.2 : ℝ) / Real.sqrt n -
        A * excursionDistance (e' ω) p.1 p.2|) atTop (𝓝 0) := by
    filter_upwards [hconv, hemeasurable.ae_eq_mk] with ω hω heq
    simpa only [A, e', ← heq] using hω
  have hKm (n : ℕ) (hn : 3 ≤ n) := aemeasurable_of_map_eq_uniformDissectionLaw hn (hKlaw n)
  let F : ℕ → NonemptyCompacts ClosedDisk → ℝ := fun n L =>
    (chordIntersections (toPlane L) (a n) (b n) : ℝ) / Real.sqrt n
  have hFm (n : ℕ) (hn : 3 ≤ n) : AEMeasurable (F n) (Measure.map (K n) P) := by
    rw [hKlaw n]
    exact aemeasurable_pmf_toMeasure _ _
  let Y : ℕ → Ω → ℝ := fun n ω =>
    if 3 ≤ n then F n (K n ω) else 0
  have hYm (n : ℕ) : AEMeasurable (Y n) P := by
    by_cases hn : 3 ≤ n
    · simpa only [Y, hn, ite_true, Function.comp_def] using (hFm n hn).comp_aemeasurable (hKm n hn)
    · simp only [Y, hn, ite_false]
      exact aemeasurable_const
  let G : ℕ → Ω → ℝ := fun n => (hYm n).mk (Y n)
  have hGm (n : ℕ) : Measurable (G n) := (hYm n).measurable_mk
  have hGY : ∀ᵐ ω ∂P, ∀ n, G n ω = Y n ω := by
    rw [ae_all_iff]
    intro n
    exact (hYm n).ae_eq_mk.symm
  have hpoly : ∀ᵐ ω ∂P, ∀ n, 3 ≤ n →
      ∃ D : PolygonDissection n, K n ω = polygonDissectionCompact D := by
    rw [ae_all_iff]
    intro n
    by_cases hn : 3 ≤ n
    · filter_upwards [ae_exists_polygonDissection (K n) n (hKm n hn) (hKlaw n)] with ω hω
      exact fun _ => hω
    · exact Eventually.of_forall fun _ h => (hn h).elim
  have hpointwise : ∀ᵐ ω ∂P, Tendsto (fun n => F n (K n ω)) atTop
      (𝓝 (A * e' ω c)) := by
    filter_upwards [hconv', hpoly, he'good] with ω hω hpolyω heω
    have hdist : Tendsto (fun n => A * excursionDistance (e' ω) (a n) (b n)) atTop
        (𝓝 (A * e' ω c)) := by
      have hp : Tendsto (fun n => (a n, b n)) atTop (𝓝 ((0, c))) := ha.prodMk_nhds hb
      have hd := (BGW.ContinuumTrees.Coding.continuous_codingDist (e' ω)).continuousAt.tendsto.comp hp
      rw [codingDist_zero_left (e' ω) c heω.1 heω.2.2] at hd
      have hAd : Tendsto (fun n => A *
          BGW.ContinuumTrees.Coding.codingDist (e' ω) (a n) (b n)) atTop
          (𝓝 (A * e' ω c)) := tendsto_const_nhds.mul hd
      simpa only [excursionDistance_eq_codingDist'] using hAd
    have herr : Tendsto (fun n => |F n (K n ω) -
        A * excursionDistance (e' ω) (a n) (b n)|) atTop (𝓝 0) := by
      apply squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) ?_ hω
      filter_upwards [eventually_atTop.2 ⟨3, fun n hn => hn⟩] with n hn
      obtain ⟨D, hD⟩ := hpolyω n hn
      change |(chordIntersections (toPlane (K n ω)) (a n) (b n) : ℝ) / Real.sqrt n - _| ≤ _
      rw [hD]
      exact le_ciSup (polygon_error_bddAbove A (by omega) D (e' ω)) (a n, b n)
    have hsigned : Tendsto (fun n => F n (K n ω) -
        A * excursionDistance (e' ω) (a n) (b n)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      simpa only [sub_zero, Function.comp_def] using herr
    have hsum := hsigned.add hdist
    simpa only [sub_add_cancel, zero_add] using hsum
  have hGpointwise : ∀ᵐ ω ∂P, Tendsto (fun n => G n ω) atTop (𝓝 (A * e' ω c)) := by
    filter_upwards [hpointwise, hGY] with ω hω hωGY
    apply hω.congr'
    filter_upwards [eventually_atTop.2 ⟨3, fun n hn => hn⟩] with n hn
    rw [hωGY n]
    simp only [Y, hn, ite_true]
  let ℙ : ProbabilityMeasure Ω := ⟨P, inferInstance⟩
  have hweak := BGW.StableTrees.tendsto_probabilityMeasure_map_of_ae_tendsto ℙ
    (g := G) (f := fun ω => A * e' ω c) hGm
    (measurable_const.mul ((ContinuousMap.measurable_eval c).comp he'm)) (by
      exact hGpointwise)
  have hcproj : c = Set.projIcc 0 1 zero_le_one γ := by
    apply Subtype.ext
    change γ = (Set.projIcc 0 1 zero_le_one γ : ℝ)
    rw [Set.projIcc_of_mem]
    exact ⟨hγ0, hγ1⟩
  have hlimit : ℙ.map (fun ω => A * e' ω c) = excursionValueLaw A γ := by
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map ((fun f : C(unitInterval, ℝ) => A * f c) ∘ e') P =
      Measure.map (fun f : C(unitInterval, ℝ) => A * f (Set.projIcc 0 1 zero_le_one γ))
        (BGW.ContinuumTrees.StandardBrownianExcursion.law : Measure C(unitInterval, ℝ))
    rw [← hcproj, ← he'law]
    exact AEMeasurable.map_map_of_aemeasurable
      (g := fun f : C(unitInterval, ℝ) => A * f c) (f := e')
      (measurable_const.mul (ContinuousMap.measurable_eval c)).aemeasurable he'm.aemeasurable |>.symm
  have hlaws (n : ℕ) (hn : 3 ≤ n) : intersectionLaw n α β = ℙ.map (G n) := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((uniformDissectionPMF n).map fun D =>
      (chordIntersections (toPlane (polygonDissectionCompact D)) α β : ℝ) / Real.sqrt n).toMeasure =
        Measure.map (G n) P
    have hrot := intersectionLaw_rotate (n := n) (shiftIndex hα hα1 n) α β
    have hrot' : intersectionLaw n α β = intersectionLaw n (a n) (b n) := by
      simpa only [a, b] using hrot
    calc
      ((uniformDissectionPMF n).map fun D =>
          (chordIntersections (toPlane (polygonDissectionCompact D)) α β : ℝ) /
            Real.sqrt n).toMeasure =
          ((uniformDissectionPMF n).map fun D => F n (polygonDissectionCompact D)).toMeasure := by
            exact congrArg ProbabilityMeasure.toMeasure hrot'
      _ = Measure.map (G n) P := by
        symm
        calc
          Measure.map (G n) P = Measure.map (Y n) P :=
            Measure.map_congr (hYm n).ae_eq_mk.symm
          _ = Measure.map (fun ω => F n (K n ω)) P := by
            apply Measure.map_congr
            exact Eventually.of_forall fun ω => by simp only [Y, hn, ite_true]
          _ = Measure.map (F n) (Measure.map (K n) P) :=
            (AEMeasurable.map_map_of_aemeasurable (hFm n hn) (hKm n hn)).symm
          _ = ((uniformDissectionPMF n).map fun D => F n (polygonDissectionCompact D)).toMeasure := by
            have hFq : AEMeasurable (F n)
                (Measure.map polygonDissectionCompact (uniformDissectionPMF n).toMeasure) := by
              rw [PMF.toMeasure_map _ _
                (measurable_of_countable (polygonDissectionCompact (n := n)))]
              exact aemeasurable_pmf_toMeasure _ _
            have hlawmap : (uniformDissectionLaw n : Measure (NonemptyCompacts ClosedDisk)) =
                Measure.map polygonDissectionCompact (uniformDissectionPMF n).toMeasure := by
              rw [uniformDissectionLaw]
              exact (PMF.toMeasure_map _ _ (measurable_of_countable
                (polygonDissectionCompact (n := n)))).symm
            rw [hKlaw n, hlawmap]
            rw [AEMeasurable.map_map_of_aemeasurable hFq
              (measurable_of_countable (polygonDissectionCompact (n := n))).aemeasurable]
            exact PMF.toMeasure_map _ _ (measurable_of_countable
              fun D : PolygonDissection n => F n (polygonDissectionCompact D))
  have hresult := hweak.congr' (eventually_atTop.2 ⟨3, fun n hn => (hlaws n hn).symm⟩)
  change Tendsto (fun n => intersectionLaw n α β) atTop
    (𝓝 (ℙ.map (fun ω => A * e' ω c))) at hresult
  rw [hlimit] at hresult
  simpa only [A, γ] using hresult

end NoncrossingConfigurations.Proofs.Numbered.Proposition2_3
