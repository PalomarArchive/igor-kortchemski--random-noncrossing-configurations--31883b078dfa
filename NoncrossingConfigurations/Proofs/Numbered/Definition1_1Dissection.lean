module

public import NoncrossingConfigurations.Defs
public import BGW.Laminations.ChordCrossing
public import BGW.Laminations.TreeDissectionBridgeAux
public import Mathlib.Analysis.Complex.Basic

/-!
# Proof of Definition 1.1 (dissections)

Helper declarations for the proof of Definition 1.1 (dissections). The statement itself is frozen in
`NoncrossingConfigurations.Statements` (`NoncrossingConfigurations.definition_1_1_dissection`), whose proof refers to
the declarations of this module. Empty until the proof.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set Asymptotics
open BGW BGW.Laminations BGW.Combinatorics.Dissection BGW.Combinatorics.NonCrossingTree
open BGW.StableTrees.LeafConditioning (toPlaneTree)
open scoped ENNReal NNReal

namespace NoncrossingConfigurations.Proofs.Numbered.Definition1_1Dissection

noncomputable section

private theorem coe_polygonDissectionCompact {n : ℕ} (D : PolygonDissection n) :
    (polygonDissectionCompact D : Set ClosedDisk) =
      codedSet (polygonDissectionRelation D) := by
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

private theorem image_chord (s t : unitInterval) :
    Subtype.val '' chord s t = segment ℝ (boundaryPoint s : ℂ) (boundaryPoint t : ℂ) := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hw
  · intro hz
    have hmem : z ∈ Metric.closedBall (0 : ℂ) 1 :=
      (convex_closedBall (0 : ℂ) 1).segment_subset (boundaryPoint s).2 (boundaryPoint t).2 hz
    exact ⟨⟨z, hmem⟩, hz, rfl⟩

private theorem boundary_clockTime {n : ℕ} (a : Fin n) :
    (boundaryPoint (clockTime a) : ℂ) = circlePoint ((a : ℝ) / n) := by
  simp only [boundaryPoint, circlePoint, coe_clockTime]

private theorem boundary_polygonVertexTime {n : ℕ} (i : Fin (n + 1)) :
    (boundaryPoint (polygonVertexTime i) : ℂ) = circlePoint ((i : ℝ) / (n + 1)) := by
  rfl

private theorem circlePoint_eq_conj_polygonVertex (m k : ℕ) :
    circlePoint ((k : ℝ) / m) = (starRingEnd ℂ) (polygonVertex m k) := by
  rw [circlePoint, polygonVertex, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, map_natCast, Complex.conj_I]
  simp only [Complex.conj_ofReal]
  push_cast
  ring

private theorem conj_segment (a b : ℂ) :
    (starRingEnd ℂ) '' segment ℝ a b =
      segment ℝ ((starRingEnd ℂ) a) ((starRingEnd ℂ) b) := by
  simpa using image_segment ℝ (Complex.conjAe.toLinearMap.toAffineMap) a b

private theorem conj_image_image (K : Set ℂ) :
    (starRingEnd ℂ) '' ((starRingEnd ℂ) '' K) = K := by
  ext z
  constructor
  · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
    simpa using hx
  · intro hz
    exact ⟨(starRingEnd ℂ) z, ⟨z, hz, rfl⟩, by simp⟩

private theorem toPlane_polygonDissectionCompact {n : ℕ} (D : PolygonDissection n) :
    toPlane (polygonDissectionCompact D) =
      segment ℝ (circlePoint 0) (circlePoint 0) ∪
        ⋃ p ∈ polygonDissectionRelation D,
          segment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ) := by
  rw [toPlane, coe_polygonDissectionCompact, codedSet, Set.image_union]
  simp_rw [Set.image_iUnion, image_chord]
  simp [boundaryPoint, circlePoint]

private theorem toPlane_noncrossingTreeCompacts {n : ℕ} (θ : NoncrossingTree n) :
    toPlane (noncrossingTreeCompacts θ) =
      segment ℝ (circlePoint 0) (circlePoint 0) ∪
        ⋃ p ∈ noncrossingTreeChordRelation θ,
          segment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ) := by
  rw [toPlane, coe_noncrossingTreeCompacts, codedSet, Set.image_union]
  simp_rw [Set.image_iUnion, image_chord]
  simp [boundaryPoint, circlePoint]

theorem toPlane_polygonDissectionCompact_eq_union {n : ℕ} (hn : 2 ≤ n)
    (D : PolygonDissection n) :
    toPlane (polygonDissectionCompact D) =
      ⋃ (i : Fin (n + 1)) (j : Fin (n + 1)) (_ : IsEdge D s(i, j)),
        segment ℝ (circlePoint ((i : ℝ) / (n + 1))) (circlePoint ((j : ℝ) / (n + 1))) := by
  rw [toPlane_polygonDissectionCompact]
  have hrel :
      (⋃ p ∈ polygonDissectionRelation D,
        segment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ)) =
      ⋃ (i : Fin (n + 1)) (j : Fin (n + 1)) (_ : IsEdge D s(i, j)),
        segment ℝ (circlePoint ((i : ℝ) / (n + 1))) (circlePoint ((j : ℝ) / (n + 1))) := by
    ext z
    simp only [Set.mem_iUnion, polygonDissectionRelation, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨p, ⟨i, j, hij, rfl⟩, hz⟩
      exact ⟨i, j, hij, by simpa only [boundary_polygonVertexTime] using hz⟩
    · rintro ⟨i, j, hij, hz⟩
      exact ⟨(polygonVertexTime i, polygonVertexTime j), ⟨i, j, hij, rfl⟩,
        by simpa only [boundary_polygonVertexTime] using hz⟩
  rw [hrel]
  apply Set.union_eq_right.mpr
  let i₀ : Fin (n + 1) := ⟨0, by omega⟩
  let i₁ : Fin (n + 1) := ⟨1, by omega⟩
  have hi : IsEdge D s(i₀, i₁) := by
    apply Or.inl
    refine ⟨i₀, ?_⟩
    simp [boundarySide, i₀, i₁, Fin.ext_iff, Nat.mod_eq_of_lt (show 1 < n + 1 by omega)]
  intro z hz
  have hz0 : z = circlePoint 0 := by simpa using hz
  subst z
  refine Set.mem_iUnion.mpr ⟨i₀, Set.mem_iUnion.mpr ⟨i₁, Set.mem_iUnion.mpr ⟨hi, ?_⟩⟩⟩
  simpa [i₀] using left_mem_segment ℝ
    (circlePoint ((i₀ : ℝ) / (n + 1))) (circlePoint ((i₁ : ℝ) / (n + 1)))

theorem toPlane_noncrossingTreeCompacts_eq_union {n : ℕ} (hn : 3 ≤ n)
    (θ : NoncrossingTree n) :
    toPlane (noncrossingTreeCompacts θ) =
      ⋃ (a : Fin n) (b : Fin n) (_ : s(a, b) ∈ θ.edges),
        segment ℝ (circlePoint ((a : ℝ) / n)) (circlePoint ((b : ℝ) / n)) := by
  rw [toPlane_noncrossingTreeCompacts]
  have hrel :
      (⋃ p ∈ noncrossingTreeChordRelation θ,
        segment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ)) =
      ⋃ (a : Fin n) (b : Fin n) (_ : s(a, b) ∈ θ.edges),
        segment ℝ (circlePoint ((a : ℝ) / n)) (circlePoint ((b : ℝ) / n)) := by
    ext z
    simp only [Set.mem_iUnion, noncrossingTreeChordRelation, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨p, ⟨a, b, hab, rfl⟩, hz⟩
      exact ⟨a, b, hab, by simpa only [boundary_clockTime] using hz⟩
    · rintro ⟨a, b, hab, hz⟩
      exact ⟨(clockTime a, clockTime b), ⟨a, b, hab, rfl⟩,
        by simpa only [boundary_clockTime] using hz⟩
  rw [hrel]
  apply Set.union_eq_right.mpr
  let a : Fin n := ⟨0, by omega⟩
  let a₁ : Fin n := ⟨1, by omega⟩
  let : Nontrivial (Fin n) := ⟨⟨a, a₁, by simp [a, a₁, Fin.ext_iff]⟩⟩
  obtain ⟨b, hab⟩ := θ.isTree.connected.preconnected.exists_adj_of_nontrivial a
  have he : s(a, b) ∈ θ.edges := by
    change (chordGraph θ.edges).Adj a b at hab
    rw [chordGraph, SimpleGraph.fromEdgeSet_adj] at hab
    exact hab.1
  intro z hz
  have hz0 : z = circlePoint 0 := by simpa using hz
  subst z
  refine Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨he, ?_⟩⟩⟩
  simpa [a] using left_mem_segment ℝ
    (circlePoint ((a : ℝ) / n)) (circlePoint ((b : ℝ) / n))

private theorem clockTime_lt_one {n : ℕ} (a : Fin n) : (clockTime a : ℝ) < 1 := by
  rw [coe_clockTime, div_lt_one (by exact_mod_cast Nat.zero_lt_of_lt a.isLt)]
  exact_mod_cast a.isLt

private theorem clockTime_injective {n : ℕ} : Function.Injective (clockTime (n := n)) := by
  intro a b h
  apply Fin.ext
  have h' := congrArg (fun t : unitInterval => (t : ℝ)) h
  rw [coe_clockTime, coe_clockTime] at h'
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt a.isLt
  have := (div_left_inj' hn.ne').mp h'
  exact_mod_cast this

theorem noncrossingTreeCompacts_injective {n : ℕ} :
    Function.Injective (noncrossingTreeCompacts (n := n)) := by
  intro θ φ hθφ
  apply NoncrossingTree.ext
  ext e
  constructor <;> intro he
  · induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := fun h => θ.noLoops _ he (Sym2.mk_isDiag_iff.mpr h)
      have ht : boundaryPoint (clockTime a) ≠ boundaryPoint (clockTime b) :=
        fun h => hab (clockTime_injective (ConditionedDissection.boundaryPoint_injOn_lt_one
          (clockTime_lt_one a) (clockTime_lt_one b) h))
      have hsub : chord (clockTime a) (clockTime b) ⊆
          (noncrossingTreeCompacts φ : Set ClosedDisk) := by
        rw [← hθφ, coe_noncrossingTreeCompacts]
        intro z hz
        exact Or.inr (Set.mem_iUnion.mpr ⟨(clockTime a, clockTime b),
          Set.mem_iUnion.mpr ⟨⟨a, b, he, rfl⟩, hz⟩⟩)
      have hfin : (noncrossingTreeChordRelation φ).Finite := by
        apply Set.Finite.subset (Set.finite_range
          (fun p : Fin n × Fin n => (clockTime p.1, clockTime p.2)))
        rintro p ⟨c, d, _, rfl⟩
        exact ⟨(c, d), rfl⟩
      obtain ⟨p, ⟨c, d, hcd, rfl⟩, hp⟩ :=
        ConditionedDissection.exists_chord_eq_of_subset_codedCompactsOfRelation hfin ht hsub
      have hend := ConditionedDissection.endpoints_of_chord_eq
        (clockTime_lt_one a) (clockTime_lt_one b) (clockTime_lt_one c) (clockTime_lt_one d)
        (clockTime_injective.ne hab) hp
      rcases hend with h | h
      · have hac := clockTime_injective h.1
        have hbd := clockTime_injective h.2
        rw [hac, hbd]
        exact hcd
      · have had := clockTime_injective h.1
        have hbc := clockTime_injective h.2
        rw [had, hbc, Sym2.eq_swap]
        exact hcd
  · induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := fun h => φ.noLoops _ he (Sym2.mk_isDiag_iff.mpr h)
      have ht : boundaryPoint (clockTime a) ≠ boundaryPoint (clockTime b) :=
        fun h => hab (clockTime_injective (ConditionedDissection.boundaryPoint_injOn_lt_one
          (clockTime_lt_one a) (clockTime_lt_one b) h))
      have hsub : chord (clockTime a) (clockTime b) ⊆
          (noncrossingTreeCompacts θ : Set ClosedDisk) := by
        rw [hθφ, coe_noncrossingTreeCompacts]
        intro z hz
        exact Or.inr (Set.mem_iUnion.mpr ⟨(clockTime a, clockTime b),
          Set.mem_iUnion.mpr ⟨⟨a, b, he, rfl⟩, hz⟩⟩)
      have hfin : (noncrossingTreeChordRelation θ).Finite := by
        apply Set.Finite.subset (Set.finite_range
          (fun p : Fin n × Fin n => (clockTime p.1, clockTime p.2)))
        rintro p ⟨c, d, _, rfl⟩
        exact ⟨(c, d), rfl⟩
      obtain ⟨p, ⟨c, d, hcd, rfl⟩, hp⟩ :=
        ConditionedDissection.exists_chord_eq_of_subset_codedCompactsOfRelation hfin ht hsub
      have hend := ConditionedDissection.endpoints_of_chord_eq
        (clockTime_lt_one a) (clockTime_lt_one b) (clockTime_lt_one c) (clockTime_lt_one d)
        (clockTime_injective.ne hab) hp
      rcases hend with h | h
      · have hac := clockTime_injective h.1
        have hbd := clockTime_injective h.2
        rw [hac, hbd]
        exact hcd
      · have had := clockTime_injective h.1
        have hbc := clockTime_injective h.2
        rw [had, hbc, Sym2.eq_swap]
        exact hcd

theorem toPlane_injective : Function.Injective (toPlane) := by
  intro K L h
  apply NonemptyCompacts.ext
  exact (Set.image_injective).2 Subtype.val_injective h

private theorem nonCrossingPair_of_segment_inter_subset {a b c d : unitInterval}
    (hab : boundaryPoint a ≠ boundaryPoint b) (hcd : boundaryPoint c ≠ boundaryPoint d)
    (h : segment ℝ (boundaryPoint a : ℂ) (boundaryPoint b : ℂ) ∩
        segment ℝ (boundaryPoint c : ℂ) (boundaryPoint d : ℂ) ⊆
      ({(boundaryPoint a : ℂ), (boundaryPoint b : ℂ)} : Set ℂ) ∩
        {(boundaryPoint c : ℂ), (boundaryPoint d : ℂ)}) :
    NonCrossingPair (a, b) (c, d) := by
  by_cases heq : chord a b = chord c d
  · exact Or.inl heq
  · apply Or.inr
    rw [Set.disjoint_left]
    intro w hw₁ hw₂
    have hz : (w : ℂ) ∈ segment ℝ (boundaryPoint a : ℂ) (boundaryPoint b : ℂ) ∩
        segment ℝ (boundaryPoint c : ℂ) (boundaryPoint d : ℂ) :=
      ⟨openSegment_subset_segment ℝ _ _ hw₁, openSegment_subset_segment ℝ _ _ hw₂⟩
    have he := h hz
    have ha : w ≠ boundaryPoint a := by
      intro hwa
      subst w
      have hmem : (boundaryPoint a : ℂ) ∈
          openSegment ℝ (boundaryPoint a : ℂ) (boundaryPoint b : ℂ) := hw₁
      have hp : (boundaryPoint a : ℂ) = boundaryPoint b := left_mem_openSegment_iff.mp hmem
      exact hab (Subtype.ext hp)
    have hb : w ≠ boundaryPoint b := by
      intro hwb
      subst w
      have hmem : (boundaryPoint b : ℂ) ∈
          openSegment ℝ (boundaryPoint a : ℂ) (boundaryPoint b : ℂ) := hw₁
      have hp : (boundaryPoint a : ℂ) = boundaryPoint b := right_mem_openSegment_iff.mp hmem
      exact hab (Subtype.ext hp)
    have hc : w ≠ boundaryPoint c := by
      intro hwc
      subst w
      have hmem : (boundaryPoint c : ℂ) ∈
          openSegment ℝ (boundaryPoint c : ℂ) (boundaryPoint d : ℂ) := hw₂
      have hp : (boundaryPoint c : ℂ) = boundaryPoint d := left_mem_openSegment_iff.mp hmem
      exact hcd (Subtype.ext hp)
    have hd : w ≠ boundaryPoint d := by
      intro hwd
      subst w
      have hmem : (boundaryPoint d : ℂ) ∈
          openSegment ℝ (boundaryPoint c : ℂ) (boundaryPoint d : ℂ) := hw₂
      have hp : (boundaryPoint c : ℂ) = boundaryPoint d := right_mem_openSegment_iff.mp hmem
      exact hcd (Subtype.ext hp)
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he.1 with hpa | hpb
    · exact ha (Subtype.ext hpa)
    · exact hb (Subtype.ext hpb)

private theorem clockTime_lt_iff {n : ℕ} {a b : Fin n} : clockTime a < clockTime b ↔ a < b := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt a.isLt
  constructor
  · intro h
    have h' : (clockTime a : ℝ) < (clockTime b : ℝ) := h
    rw [coe_clockTime, coe_clockTime, div_lt_div_iff_of_pos_right hn] at h'
    exact_mod_cast h'
  · intro h
    have h' : (a : ℝ) / n < (b : ℝ) / n :=
      (div_lt_div_iff_of_pos_right hn).2 (by exact_mod_cast h)
    change (clockTime a : ℝ) < (clockTime b : ℝ)
    rwa [coe_clockTime, coe_clockTime]

private theorem nonCrossingPair_of_not_cross {N : ℕ} {a b c d : Fin (N + 1)}
    (hab : a ≠ b) (hcd : c ≠ d) (hnc : ¬Cross s(a, b) s(c, d)) :
    NonCrossingPair (clockTime a, clockTime b) (clockTime c, clockTime d) := by
  have hspan (x y : Fin (N + 1)) (hxy : x < y) :
      (clockTime y : ℝ) - clockTime x < 1 := by
    rw [coe_clockTime, coe_clockTime, div_sub_div_same,
      div_lt_one (by exact_mod_cast N.succ_pos)]
    have hx : (x : ℝ) ≤ (y : ℝ) := by exact_mod_cast hxy.le
    have hy : (y : ℝ) < (N + 1 : ℕ) := by exact_mod_cast y.isLt
    linarith
  have hordered {a b c d : Fin (N + 1)} (hab : a < b) (hcd : c < d)
      (hnc : ¬Cross s(a, b) s(c, d)) :
      NonCrossingPair (clockTime a, clockTime b) (clockTime c, clockTime d) := by
    by_contra hn
    have hne : chord (clockTime a) (clockTime b) ≠ chord (clockTime c) (clockTime d) :=
      fun h => hn (Or.inl h)
    have hd : ¬Disjoint (openChord (clockTime a) (clockTime b))
        (openChord (clockTime c) (clockTime d)) := fun h => hn (Or.inr h)
    obtain ⟨z, hzab, hzcd⟩ := Set.not_disjoint_iff.mp hd
    rcases BrownianAux.chord_eq_or_alternating_of_mem_openChord (clockTime_lt_iff.mpr hab)
        (hspan a b hab) (clockTime_lt_iff.mpr hcd) (hspan c d hcd) hzab hzcd with heq | h | h
    · exact hne heq
    · apply hnc
      apply cross_iff_strictlyAlternating.mpr
      exact ⟨a, c, b, d, ⟨clockTime_lt_iff.mp h.1, clockTime_lt_iff.mp h.2.1,
        clockTime_lt_iff.mp h.2.2⟩,
        Or.inl ⟨rfl, rfl⟩⟩
    · apply hnc
      apply cross_iff_strictlyAlternating.mpr
      exact ⟨c, a, d, b, ⟨clockTime_lt_iff.mp h.1, clockTime_lt_iff.mp h.2.1,
        clockTime_lt_iff.mp h.2.2⟩,
        Or.inr ⟨rfl, rfl⟩⟩
  rcases lt_or_gt_of_ne hab with hab' | hba
  · rcases lt_or_gt_of_ne hcd with hcd' | hdc
    · exact hordered hab' hcd' hnc
    · exact BrownianAux.nonCrossingPair_swap_right
        (hordered hab' hdc (by simpa only [Sym2.eq_swap] using hnc))
  · rcases lt_or_gt_of_ne hcd with hcd' | hdc
    · exact BrownianAux.nonCrossingPair_swap_left
        (hordered hba hcd' (by simpa only [Sym2.eq_swap] using hnc))
    · exact BrownianAux.nonCrossingPair_swap_left (BrownianAux.nonCrossingPair_swap_right
        (hordered hba hdc (by simpa only [Sym2.eq_swap] using hnc)))

theorem not_nonCrossingPair_of_cross {N : ℕ} {a b c d : Fin (N + 1)}
    (h : Cross s(a, b) s(c, d)) :
    ¬NonCrossingPair (clockTime a, clockTime b) (clockTime c, clockTime d) := by
  have hnp (x y z w : Fin (N + 1)) (hxy : x < y) (hyz : y < z) (hzw : z < w) :
      ¬NonCrossingPair (clockTime x, clockTime z) (clockTime y, clockTime w) := by
    apply BrownianAux.not_nonCrossingPair_of_alternating (clockTime_lt_iff.mpr hxy)
      (clockTime_lt_iff.mpr hyz) (clockTime_lt_iff.mpr hzw)
    rw [coe_clockTime, coe_clockTime, div_sub_div_same,
      div_lt_one (by exact_mod_cast N.succ_pos)]
    have hx : (x : ℝ) ≤ (w : ℝ) := by exact_mod_cast (hxy.trans (hyz.trans hzw)).le
    have hw' : (w : ℝ) < (N + 1 : ℕ) := by exact_mod_cast w.isLt
    linarith
  obtain ⟨x, y, z, w, ⟨hxy, hyz, hzw⟩, he | he⟩ := cross_iff_strictlyAlternating.mp h
  · clear h
    intro hp
    obtain ⟨he₁, he₂⟩ := he
    obtain ⟨hax, hbz⟩ | ⟨haz, hbx⟩ := Sym2.eq_iff.mp he₁ <;>
      obtain ⟨hcy, hdw⟩ | ⟨hcw, hdy⟩ := Sym2.eq_iff.mp he₂
    · exact hnp x y z w hxy hyz hzw (by simpa only [← hax, ← hbz, ← hcy, ← hdw] using hp)
    · exact hnp x y z w hxy hyz hzw (by simpa only [← hax, ← hbz, ← hcw, ← hdy] using
        BrownianAux.nonCrossingPair_swap_right hp)
    · exact hnp x y z w hxy hyz hzw (by simpa only [← haz, ← hbx, ← hcy, ← hdw] using
        BrownianAux.nonCrossingPair_swap_left hp)
    · exact hnp x y z w hxy hyz hzw (by simpa only [← haz, ← hbx, ← hcw, ← hdy] using
        BrownianAux.nonCrossingPair_swap_left (BrownianAux.nonCrossingPair_swap_right hp))
  · clear h
    intro hp
    have hnp' : ¬NonCrossingPair (clockTime y, clockTime w) (clockTime x, clockTime z) :=
      fun hp => hnp x y z w hxy hyz hzw (BrownianAux.nonCrossingPair_comm hp)
    obtain ⟨he₁, he₂⟩ := he
    obtain ⟨hay, hbw⟩ | ⟨haw, hby⟩ := Sym2.eq_iff.mp he₁ <;>
      obtain ⟨hcx, hdz⟩ | ⟨hcz, hdx⟩ := Sym2.eq_iff.mp he₂
    · exact hnp' (by simpa only [← hay, ← hbw, ← hcx, ← hdz] using hp)
    · exact hnp' (by simpa only [← hay, ← hbw, ← hcz, ← hdx] using
        BrownianAux.nonCrossingPair_swap_right hp)
    · exact hnp' (by simpa only [← haw, ← hby, ← hcx, ← hdz] using
        BrownianAux.nonCrossingPair_swap_left hp)
    · exact hnp' (by simpa only [← haw, ← hby, ← hcz, ← hdx] using
        BrownianAux.nonCrossingPair_swap_right (BrownianAux.nonCrossingPair_swap_left hp))

theorem nonCrossingPair_clock_of_segment_inter_subset {N : ℕ} {a b c d : Fin (N + 1)}
    (hab : a ≠ b) (hcd : c ≠ d)
    (h : segment ℝ (circlePoint ((a : ℝ) / (N + 1))) (circlePoint ((b : ℝ) / (N + 1))) ∩
        segment ℝ (circlePoint ((c : ℝ) / (N + 1))) (circlePoint ((d : ℝ) / (N + 1))) ⊆
      ({circlePoint ((a : ℝ) / (N + 1)), circlePoint ((b : ℝ) / (N + 1))} : Set ℂ) ∩
        {circlePoint ((c : ℝ) / (N + 1)), circlePoint ((d : ℝ) / (N + 1))}) :
    NonCrossingPair (clockTime a, clockTime b) (clockTime c, clockTime d) := by
  have habp : boundaryPoint (clockTime a) ≠ boundaryPoint (clockTime b) := by
    intro hp
    exact hab (clockTime_injective (ConditionedDissection.boundaryPoint_injOn_lt_one
      (clockTime_lt_one a) (clockTime_lt_one b) hp))
  have hcdp : boundaryPoint (clockTime c) ≠ boundaryPoint (clockTime d) := by
    intro hp
    exact hcd (clockTime_injective (ConditionedDissection.boundaryPoint_injOn_lt_one
      (clockTime_lt_one c) (clockTime_lt_one d) hp))
  apply nonCrossingPair_of_segment_inter_subset habp hcdp
  simpa only [boundary_clockTime, Nat.cast_add, Nat.cast_one] using h

private theorem segment_inter_subset_conj {m : ℕ} (a b c d : ℕ)
    (h : segment ℝ (polygonVertex m a) (polygonVertex m b) ∩
        segment ℝ (polygonVertex m c) (polygonVertex m d) ⊆
      ({polygonVertex m a, polygonVertex m b} : Set ℂ) ∩
        {polygonVertex m c, polygonVertex m d}) :
    segment ℝ (circlePoint ((a : ℝ) / m)) (circlePoint ((b : ℝ) / m)) ∩
        segment ℝ (circlePoint ((c : ℝ) / m)) (circlePoint ((d : ℝ) / m)) ⊆
      ({circlePoint ((a : ℝ) / m), circlePoint ((b : ℝ) / m)} : Set ℂ) ∩
        {circlePoint ((c : ℝ) / m), circlePoint ((d : ℝ) / m)} := by
  intro z hz
  have hz' : (starRingEnd ℂ) z ∈
      (starRingEnd ℂ) ''
        (segment ℝ (circlePoint ((a : ℝ) / m)) (circlePoint ((b : ℝ) / m)) ∩
          segment ℝ (circlePoint ((c : ℝ) / m)) (circlePoint ((d : ℝ) / m))) :=
    ⟨z, hz, rfl⟩
  rw [Set.image_inter (starRingEnd ℂ).injective, conj_segment, conj_segment] at hz'
  have hc (k : ℕ) : (starRingEnd ℂ) (circlePoint ((k : ℝ) / m)) = polygonVertex m k := by
    rw [circlePoint_eq_conj_polygonVertex]
    simp
  rw [hc a, hc b, hc c, hc d] at hz'
  have he := h hz'
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at he ⊢
  have heq (k : ℕ) : ((starRingEnd ℂ) z = polygonVertex m k ↔
      z = circlePoint ((k : ℝ) / m)) := by
    rw [circlePoint_eq_conj_polygonVertex]
    constructor
    · intro hk
      have := congrArg (starRingEnd ℂ) hk
      simpa using this
    · intro hk
      rw [hk]
      simp
  simpa only [heq] using he

private theorem not_cross_boundary_left {N : ℕ} (i : Fin (N + 1)) (e : Sym2 (Fin (N + 1))) :
    ¬Cross (boundarySide i) e := by
  have hi₁ : (i + 1 : Fin (N + 1)).val =
      if i.val = N then 0 else i.val + 1 := by
    by_cases hi : i.val = N
    · simp [Fin.val_add, hi]
    · have hi' : i.val + 1 < N + 1 := by
        have := i.isLt
        omega
      simp [Fin.val_add, hi, Nat.mod_eq_of_lt hi']
  rw [cross_iff_strictlyAlternating]
  rintro ⟨a, b, c, d, ⟨hab, hbc, hcd⟩, he | he⟩
  · rw [boundarySide, Sym2.eq_iff] at he
    rcases he.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> split_ifs at hi₁ <;> omega
  · rw [boundarySide, Sym2.eq_iff] at he
    rcases he.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; split_ifs at hi₁ <;> omega

noncomputable def orderedFinPair {n : ℕ} (e : Sym2 (Fin n)) : Fin n × Fin n :=
  if e.out.1 ≤ e.out.2 then e.out else e.out.swap

theorem orderedFinPair_le {n : ℕ} (e : Sym2 (Fin n)) :
    (orderedFinPair e).1 ≤ (orderedFinPair e).2 := by
  unfold orderedFinPair
  split_ifs with h
  · exact h
  · exact le_of_not_ge h

theorem mk_orderedFinPair {n : ℕ} (e : Sym2 (Fin n)) :
    s((orderedFinPair e).1, (orderedFinPair e).2) = e := by
  unfold orderedFinPair
  split_ifs <;> simp [Sym2.mk_fst_out_snd_out, Sym2.eq_swap]

noncomputable def orderedNatPair {n : ℕ} (e : Sym2 (Fin n)) : ℕ × ℕ :=
  ((orderedFinPair e).1.val, (orderedFinPair e).2.val)

private theorem orderedNatPair_le {n : ℕ} (e : Sym2 (Fin n)) :
    (orderedNatPair e).1 ≤ (orderedNatPair e).2 := orderedFinPair_le e

theorem mk_orderedNatPair {n : ℕ} (e : Sym2 (Fin n)) :
    s((⟨(orderedNatPair e).1, (orderedFinPair e).1.isLt⟩ : Fin n),
      (⟨(orderedNatPair e).2, (orderedFinPair e).2.isLt⟩ : Fin n)) = e := by
  exact mk_orderedFinPair e

private theorem isDiagonalPair_orderedNatPair {N : ℕ} {e : Sym2 (Fin (N + 1))}
    (hd : IsDiagonal e) : IsDiagonalPair (N + 1) (orderedNatPair e) := by
  let a := (orderedFinPair e).1
  let b := (orderedFinPair e).2
  have hab : a < b := by
    apply lt_of_le_of_ne (orderedFinPair_le e)
    intro heq
    apply hd.1
    rw [← mk_orderedFinPair e, Sym2.mk_isDiag_iff]
    exact heq
  refine ⟨?_, b.isLt, ?_⟩
  · apply lt_of_le_of_ne (Nat.succ_le_iff.mpr hab)
    intro heq
    apply hd.2
    refine ⟨a, ?_⟩
    rw [boundarySide, ← mk_orderedFinPair e, Sym2.eq_iff]
    left
    refine ⟨rfl, ?_⟩
    change b = a + 1
    apply Fin.ext
    rw [Fin.val_add]
    norm_num [Nat.mod_eq_of_lt (show a.val + 1 < N + 1 by omega)]
    omega
  · rintro ⟨ha0, hbN⟩
    change a.val = 0 at ha0
    change b.val + 1 = N + 1 at hbN
    apply hd.2
    refine ⟨b, ?_⟩
    rw [boundarySide, ← mk_orderedFinPair e, Sym2.eq_iff]
    right
    refine ⟨?_, rfl⟩
    change a = b + 1
    apply Fin.ext
    have hb : b.val = N := by omega
    simp [Fin.val_add, ha0, hb]

theorem segment_inter_subset_clock_of_not_cross {N : ℕ} {a b c d : Fin (N + 1)}
    (hab : a ≠ b) (hcd : c ≠ d) (hne : s(a, b) ≠ s(c, d))
    (hnc : ¬Cross s(a, b) s(c, d)) :
    segment ℝ (circlePoint ((a : ℝ) / (N + 1))) (circlePoint ((b : ℝ) / (N + 1))) ∩
        segment ℝ (circlePoint ((c : ℝ) / (N + 1))) (circlePoint ((d : ℝ) / (N + 1))) ⊆
      ({circlePoint ((a : ℝ) / (N + 1)), circlePoint ((b : ℝ) / (N + 1))} : Set ℂ) ∩
        {circlePoint ((c : ℝ) / (N + 1)), circlePoint ((d : ℝ) / (N + 1))} := by
  have hp := nonCrossingPair_of_not_cross hab hcd hnc
  rcases hp with heq | hdisj
  · exfalso
    apply hne
    have hend := ConditionedDissection.endpoints_of_chord_eq (clockTime_lt_one a)
      (clockTime_lt_one b) (clockTime_lt_one c) (clockTime_lt_one d)
      (clockTime_injective.ne hab) heq
    rcases hend with h | h
    · rw [Sym2.eq_iff]
      exact Or.inl ⟨clockTime_injective h.1, clockTime_injective h.2⟩
    · rw [Sym2.eq_iff]
      exact Or.inr ⟨clockTime_injective h.1, clockTime_injective h.2⟩
  · intro z hz
    have hz' : z ∈ segment ℝ (boundaryPoint (clockTime a) : ℂ) (boundaryPoint (clockTime b) : ℂ) ∩
        segment ℝ (boundaryPoint (clockTime c) : ℂ) (boundaryPoint (clockTime d) : ℂ) := by
      simpa only [boundary_clockTime, Nat.cast_add, Nat.cast_one] using hz
    suffices z ∈ ({(boundaryPoint (clockTime a) : ℂ), (boundaryPoint (clockTime b) : ℂ)} : Set ℂ) ∩
        ({(boundaryPoint (clockTime c) : ℂ), (boundaryPoint (clockTime d) : ℂ)} : Set ℂ) by
      simpa only [boundary_clockTime, Nat.cast_add, Nat.cast_one] using this
    by_cases hpa : z ∈ ({(boundaryPoint (clockTime a) : ℂ),
        (boundaryPoint (clockTime b) : ℂ)} : Set ℂ)
    · refine ⟨hpa, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hpa ⊢
      rcases hpa with rfl | rfl
      · exact BrownianAux.endpoint_mem_segment_of_norm_one
          (BrownianAux.norm_boundaryPoint (clockTime c))
          (BrownianAux.norm_boundaryPoint (clockTime d))
          (BrownianAux.norm_boundaryPoint (clockTime a)) hz'.2
      · exact BrownianAux.endpoint_mem_segment_of_norm_one
          (BrownianAux.norm_boundaryPoint (clockTime c))
          (BrownianAux.norm_boundaryPoint (clockTime d))
          (BrownianAux.norm_boundaryPoint (clockTime b)) hz'.2
    · by_cases hqc : z ∈ ({(boundaryPoint (clockTime c) : ℂ),
          (boundaryPoint (clockTime d) : ℂ)} : Set ℂ)
      · refine ⟨?_, hqc⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hqc ⊢
        rcases hqc with rfl | rfl
        · exact BrownianAux.endpoint_mem_segment_of_norm_one
            (BrownianAux.norm_boundaryPoint (clockTime a))
            (BrownianAux.norm_boundaryPoint (clockTime b))
            (BrownianAux.norm_boundaryPoint (clockTime c)) hz'.1
        · exact BrownianAux.endpoint_mem_segment_of_norm_one
            (BrownianAux.norm_boundaryPoint (clockTime a))
            (BrownianAux.norm_boundaryPoint (clockTime b))
            (BrownianAux.norm_boundaryPoint (clockTime d)) hz'.1
      · exfalso
        have hn₁ : (boundaryPoint (clockTime a) : ℂ) ≠ z ∧
            (boundaryPoint (clockTime b) : ℂ) ≠ z := by
          simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or, Ne, eq_comm] using hpa
        have hn₂ : (boundaryPoint (clockTime c) : ℂ) ≠ z ∧
            (boundaryPoint (clockTime d) : ℂ) ≠ z := by
          simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or, Ne, eq_comm] using hqc
        let w : ClosedDisk := ⟨z,
          (convex_closedBall (0 : ℂ) 1).segment_subset (boundaryPoint (clockTime a)).2
            (boundaryPoint (clockTime b)).2 hz'.1⟩
        have hw₁ : w ∈ openChord (clockTime a) (clockTime b) := by
          change z ∈ openSegment ℝ (boundaryPoint (clockTime a) : ℂ)
            (boundaryPoint (clockTime b) : ℂ)
          exact mem_openSegment_of_ne_left_right hn₁.1 hn₁.2 hz'.1
        have hw₂ : w ∈ openChord (clockTime c) (clockTime d) := by
          change z ∈ openSegment ℝ (boundaryPoint (clockTime c) : ℂ)
            (boundaryPoint (clockTime d) : ℂ)
          exact mem_openSegment_of_ne_left_right hn₂.1 hn₂.2 hz'.2
        exact Set.disjoint_left.mp hdisj hw₁ hw₂

private theorem segment_inter_subset_of_conj {m : ℕ} (a b c d : ℕ)
    (h : segment ℝ (circlePoint ((a : ℝ) / m)) (circlePoint ((b : ℝ) / m)) ∩
        segment ℝ (circlePoint ((c : ℝ) / m)) (circlePoint ((d : ℝ) / m)) ⊆
      ({circlePoint ((a : ℝ) / m), circlePoint ((b : ℝ) / m)} : Set ℂ) ∩
        {circlePoint ((c : ℝ) / m), circlePoint ((d : ℝ) / m)}) :
    segment ℝ (polygonVertex m a) (polygonVertex m b) ∩
        segment ℝ (polygonVertex m c) (polygonVertex m d) ⊆
      ({polygonVertex m a, polygonVertex m b} : Set ℂ) ∩
        {polygonVertex m c, polygonVertex m d} := by
  intro z hz
  have hz' : (starRingEnd ℂ) z ∈
      (starRingEnd ℂ) ''
        (segment ℝ (polygonVertex m a) (polygonVertex m b) ∩
          segment ℝ (polygonVertex m c) (polygonVertex m d)) := ⟨z, hz, rfl⟩
  rw [Set.image_inter (starRingEnd ℂ).injective, conj_segment, conj_segment] at hz'
  simp only [← circlePoint_eq_conj_polygonVertex] at hz'
  have he := h hz'
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at he ⊢
  have heq (k : ℕ) : ((starRingEnd ℂ) z = circlePoint ((k : ℝ) / m) ↔
      z = polygonVertex m k) := by
    rw [circlePoint_eq_conj_polygonVertex]
    constructor
    · intro hk
      have := congrArg (starRingEnd ℂ) hk
      simpa using this
    · intro hk
      rw [hk]
  simpa only [heq] using he

def reflectVertex (m k : ℕ) : ℕ := (m - k) % m

def reflectPair (m : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 = 0 then (0, reflectVertex m p.2)
  else (reflectVertex m p.2, reflectVertex m p.1)

def reflectPairs (m : ℕ) (S : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  S.image (reflectPair m)

theorem reflectVertex_of_pos {m k : ℕ} (hk : 0 < k) (hkm : k < m) :
    reflectVertex m k = m - k := by
  exact Nat.mod_eq_of_lt (Nat.sub_lt (by omega) hk)

theorem reflectVertex_zero {m : ℕ} (_hm : 0 < m) : reflectVertex m 0 = 0 := by
  simp [reflectVertex]

theorem reflectVertex_involutive {m k : ℕ} (hkm : k < m) :
    reflectVertex m (reflectVertex m k) = k := by
  by_cases hk : k = 0
  · rw [hk, reflectVertex_zero (show 0 < m by omega), reflectVertex_zero (show 0 < m by omega)]
  · rw [reflectVertex_of_pos (by omega) hkm, reflectVertex_of_pos (by omega) (by omega)]
    omega

private theorem isDiagonalPair_reflectPair {m : ℕ} (hm : 0 < m) {p : ℕ × ℕ}
    (hp : IsDiagonalPair m p) : IsDiagonalPair m (reflectPair m p) := by
  rcases hp with ⟨hab, hbm, hclose⟩
  have ha0 : 0 < p.2 := by omega
  by_cases ha : p.1 = 0
  · rw [reflectPair, ite_eq_left ha]
    have hr : reflectVertex m p.2 = m - p.2 := reflectVertex_of_pos ha0 hbm
    simp only [hr]
    exact ⟨by omega, by omega, by rintro ⟨_, h⟩; omega⟩
  · rw [reflectPair, ite_eq_right ha]
    have hr₁ : reflectVertex m p.1 = m - p.1 := reflectVertex_of_pos (by omega) (by omega)
    have hr₂ : reflectVertex m p.2 = m - p.2 := reflectVertex_of_pos ha0 hbm
    simp only [hr₁, hr₂]
    exact ⟨by omega, by omega, by rintro ⟨h, -⟩; omega⟩

theorem reflectPair_involutive {m : ℕ} {p : ℕ × ℕ}
    (hp : IsDiagonalPair m p) : reflectPair m (reflectPair m p) = p := by
  rcases p with ⟨a, b⟩
  rcases hp with ⟨hab, hbm, hclose⟩
  dsimp at hab hbm hclose ⊢
  have ham : a < m := by omega
  by_cases ha : a = 0
  · subst a
    have hb : reflectVertex m b ≠ 0 := by
      rw [reflectVertex_of_pos (by omega) hbm]
      omega
    simp [reflectPair, reflectVertex_involutive hbm]
  · have hb : reflectVertex m b ≠ 0 := by
      rw [reflectVertex_of_pos (by omega) hbm]
      omega
    simp [reflectPair, ha, hb, reflectVertex_involutive hbm, reflectVertex_involutive ham]

theorem polygonVertex_reflect {m k : ℕ} (hkm : k < m) :
    polygonVertex m (reflectVertex m k) = circlePoint ((k : ℝ) / m) := by
  by_cases hk : k = 0
  · subst k
    simp [reflectVertex_zero (by omega), polygonVertex, circlePoint]
  · rw [reflectVertex_of_pos (by omega) hkm, polygonVertex, circlePoint]
    have hm : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    calc
      Complex.exp (2 * Real.pi * Complex.I * ((m - k : ℕ) : ℂ) / (m : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I + -2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ)) := by
        congr 1
        rw [Nat.cast_sub hkm.le]
        field_simp
        ring
      _ = Complex.exp (2 * Real.pi * Complex.I) *
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ)) :=
        Complex.exp_add _ _
      _ = _ := by
        rw [Complex.exp_two_pi_mul_I, one_mul]
        congr 1
        push_cast
        ring

private theorem segment_reflectPair {m : ℕ} {p : ℕ × ℕ}
    (hp : IsDiagonalPair m p) :
    segment ℝ (polygonVertex m (reflectPair m p).1) (polygonVertex m (reflectPair m p).2) =
      segment ℝ (circlePoint ((p.1 : ℝ) / m)) (circlePoint ((p.2 : ℝ) / m)) := by
  by_cases ha : p.1 = 0
  · rw [reflectPair, ite_eq_left ha, polygonVertex_reflect hp.2.1]
    have hz : polygonVertex m 0 = circlePoint ((p.1 : ℝ) / m) := by simp [ha, polygonVertex, circlePoint]
    rw [hz]
  · rw [reflectPair, ite_eq_right ha, polygonVertex_reflect hp.2.1,
      polygonVertex_reflect (show p.1 < m by have := hp.1; have := hp.2.1; omega), segment_symm]

private theorem pair_reflectPair {m : ℕ} {p : ℕ × ℕ} (hp : IsDiagonalPair m p) :
    ({polygonVertex m (reflectPair m p).1, polygonVertex m (reflectPair m p).2} : Set ℂ) =
      {circlePoint ((p.1 : ℝ) / m), circlePoint ((p.2 : ℝ) / m)} := by
  by_cases ha : p.1 = 0
  · rw [reflectPair, ite_eq_left ha, polygonVertex_reflect hp.2.1]
    congr 1
    simp [ha, polygonVertex, circlePoint]
  · have hp₁ : p.1 + 1 < p.2 := hp.1
    have hp₂ : p.2 < m := hp.2.1
    rw [reflectPair, ite_eq_right ha, polygonVertex_reflect hp₂,
      polygonVertex_reflect (show p.1 < m by omega), Set.pair_comm]

theorem circlePoint_reflect {m k : ℕ} (hkm : k < m) :
    circlePoint ((reflectVertex m k : ℝ) / m) = polygonVertex m k := by
  have hr : reflectVertex m k < m := Nat.mod_lt _ (by omega)
  have h := polygonVertex_reflect hr
  rw [reflectVertex_involutive hkm] at h
  exact h.symm

theorem reflectVertex_eq_neg {N : ℕ} (i : Fin (N + 1)) :
    reflectVertex (N + 1) i.val = (-i).val := by
  by_cases hi : i = 0
  · subst i
    simp [reflectVertex_zero]
  · rw [Fin.val_neg']
    simp [reflectVertex]

private theorem polygonVertex_eq_circlePoint_neg {N : ℕ} (i : Fin (N + 1)) :
    polygonVertex (N + 1) i.val = circlePoint (((-i : Fin (N + 1)) : ℝ) / (N + 1)) := by
  rw [← reflectVertex_eq_neg i]
  simpa only [Nat.cast_add, Nat.cast_one] using (circlePoint_reflect i.isLt).symm

private theorem segment_boundary_reflect {N : ℕ} (i : Fin (N + 1)) :
    segment ℝ (polygonVertex (N + 1) i.val) (polygonVertex (N + 1) (i.val + 1)) =
      segment ℝ (circlePoint ((((-(i + 1 : Fin (N + 1))) : Fin (N + 1)) : ℝ) / (N + 1)))
        (circlePoint (((-i : Fin (N + 1)) : ℝ) / (N + 1))) := by
  rw [polygonVertex_eq_circlePoint_neg i]
  by_cases hi : i.val + 1 = N + 1
  · have hpi : polygonVertex (N + 1) (i.val + 1) = circlePoint 0 := by
      rw [hi]
      have hm : ((N + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
      simp only [polygonVertex, circlePoint, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      rw [show 2 * Real.pi * Complex.I * ((N + 1 : ℕ) : ℂ) / ((N + 1 : ℕ) : ℂ) =
        2 * Real.pi * Complex.I by field_simp, Complex.exp_two_pi_mul_I]
    have hfi : (i + 1 : Fin (N + 1)) = 0 := by
      apply Fin.ext
      simp [Fin.val_add, hi]
    rw [hpi, hfi]
    simp
    exact segment_symm ℝ _ _
  · have hfi : (i + 1 : Fin (N + 1)).val = i.val + 1 := by
      rw [Fin.val_add]
      have hlt : i.val + 1 < N + 1 := by have := i.isLt; omega
      simpa using Nat.mod_eq_of_lt hlt
    rw [← hfi, polygonVertex_eq_circlePoint_neg (i + 1 : Fin (N + 1))]
    exact segment_symm ℝ _ _

private theorem isBoundary_neg_side {N : ℕ} (i : Fin (N + 1)) :
    IsBoundary s(-(i + 1 : Fin (N + 1)), -i) := by
  refine ⟨-(i + 1 : Fin (N + 1)), ?_⟩
  rw [boundarySide, Sym2.eq_iff]
  exact Or.inl ⟨rfl, by abel⟩

private theorem boundary_union_eq_polygonSides {N : ℕ} :
    (⋃ (i : Fin (N + 1)) (j : Fin (N + 1)) (_ : IsBoundary s(i, j)),
      segment ℝ (circlePoint ((i : ℝ) / (N + 1))) (circlePoint ((j : ℝ) / (N + 1)))) =
      polygonSides (N + 1) := by
  ext z
  constructor
  · simp only [Set.mem_iUnion]
    rintro ⟨i, j, hb, hz⟩
    obtain ⟨k, hb⟩ := hb
    let q : Fin (N + 1) := -(k + 1)
    have hq₁ : -(q + 1) = k := by dsimp [q]; abel
    have hq₂ : -q = k + 1 := by dsimp [q]; simp
    have hs := segment_boundary_reflect q
    rw [hq₁, hq₂] at hs
    have hb' : segment ℝ (circlePoint ((i : ℝ) / (N + 1)))
        (circlePoint ((j : ℝ) / (N + 1))) =
        segment ℝ (circlePoint ((k : ℝ) / (N + 1))) (circlePoint (((k + 1 : Fin (N + 1)) : ℝ) /
          (N + 1))) := by
      rw [boundarySide, Sym2.eq_iff] at hb
      rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact segment_symm ℝ _ _
    rw [polygonSides]
    refine Set.mem_iUnion.mpr ⟨q.val, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr q.isLt, ?_⟩⟩
    rw [hs, ← hb']
    exact hz
  · simp only [polygonSides, Set.mem_iUnion]
    rintro ⟨k, hk, hz⟩
    rw [Finset.mem_range] at hk
    let i : Fin (N + 1) := ⟨k, hk⟩
    refine ⟨-(i + 1), -i, isBoundary_neg_side i, ?_⟩
    rw [← segment_boundary_reflect i]
    exact hz

private abbrev DiagonalPair (m : ℕ) := {p : ℕ × ℕ // IsDiagonalPair m p}

private noncomputable def diagonalChord {N : ℕ} (p : DiagonalPair (N + 1)) : Sym2 (Fin (N + 1)) :=
  s((⟨p.1.1, Nat.lt_trans (Nat.lt_succ_self _) (lt_trans p.2.1 p.2.2.1)⟩ : Fin (N + 1)),
    (⟨p.1.2, p.2.2.1⟩ : Fin (N + 1)))

private theorem diagonalChord_injective {N : ℕ} : Function.Injective (diagonalChord (N := N)) := by
  intro p q h
  apply Subtype.ext
  rw [diagonalChord, diagonalChord, Sym2.eq_iff] at h
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Prod.ext (congrArg Fin.val h₁) (congrArg Fin.val h₂)
  · have hp : p.1.1 + 1 < p.1.2 := p.2.1
    have hq : q.1.1 + 1 < q.1.2 := q.2.1
    have hv₁ := congrArg Fin.val h₁
    have hv₂ := congrArg Fin.val h₂
    dsimp at hv₁ hv₂
    omega

private theorem isDiagonal_diagonalChord {N : ℕ} (p : DiagonalPair (N + 1)) :
    IsDiagonal (diagonalChord p) := by
  constructor
  · rw [diagonalChord, Sym2.mk_isDiag_iff]
    intro h
    have hv := congrArg Fin.val h
    have hp : p.1.1 + 1 < p.1.2 := p.2.1
    dsimp at hv
    omega
  · rintro ⟨i, hi⟩
    rw [diagonalChord, boundarySide, Sym2.eq_iff] at hi
    have hi₁ : (i + 1 : Fin (N + 1)).val = if i.val = N then 0 else i.val + 1 := by
      by_cases hiN : i.val = N
      · simp [Fin.val_add, hiN]
      · have hlt : i.val + 1 < N + 1 := by have := i.isLt; omega
        simp [Fin.val_add, hiN, Nat.mod_eq_of_lt hlt]
    have hp₁ : p.1.1 + 1 < p.1.2 := p.2.1
    have hp₂ : p.1.2 < N + 1 := p.2.2.1
    have hp₃ : ¬(p.1.1 = 0 ∧ p.1.2 + 1 = N + 1) := p.2.2.2
    rcases hi with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      have hv₁ := congrArg Fin.val h₁ <;> have hv₂ := congrArg Fin.val h₂ <;>
      dsimp [diagonalChord] at hv₁ hv₂ <;> split_ifs at hi₁ <;> omega

private theorem orderedNatPair_diagonalChord {N : ℕ} (p : DiagonalPair (N + 1)) :
    orderedNatPair (diagonalChord p) = p.1 := by
  let q : DiagonalPair (N + 1) :=
    ⟨orderedNatPair (diagonalChord p),
      isDiagonalPair_orderedNatPair (isDiagonal_diagonalChord p)⟩
  have h : diagonalChord q = diagonalChord p := by
    exact mk_orderedNatPair (diagonalChord p)
  have hpq := diagonalChord_injective h
  exact congrArg Subtype.val hpq

private theorem segment_circle_reflectPair {m : ℕ} {p : ℕ × ℕ}
    (hp : IsDiagonalPair m p) :
    segment ℝ (circlePoint (((reflectPair m p).1 : ℝ) / m))
        (circlePoint (((reflectPair m p).2 : ℝ) / m)) =
      segment ℝ (polygonVertex m p.1) (polygonVertex m p.2) := by
  by_cases ha : p.1 = 0
  · rw [reflectPair, ite_eq_left ha]
    norm_num only [Nat.cast_zero]
    have hz : circlePoint ((0 : ℝ) / m) = polygonVertex m p.1 := by simp [ha, polygonVertex, circlePoint]
    rw [hz, circlePoint_reflect hp.2.1]
  · rw [reflectPair, ite_eq_right ha, circlePoint_reflect hp.2.1,
      circlePoint_reflect (show p.1 < m by have := hp.1; have := hp.2.1; omega), segment_symm]

private theorem pair_circle_reflectPair {m : ℕ} {p : ℕ × ℕ} (hp : IsDiagonalPair m p) :
    ({circlePoint (((reflectPair m p).1 : ℝ) / m),
      circlePoint (((reflectPair m p).2 : ℝ) / m)} : Set ℂ) =
      {polygonVertex m p.1, polygonVertex m p.2} := by
  by_cases ha : p.1 = 0
  · rw [reflectPair, ite_eq_left ha, circlePoint_reflect hp.2.1]
    congr 1
    simp [ha, polygonVertex, circlePoint]
  · rw [reflectPair, ite_eq_right ha, circlePoint_reflect hp.2.1,
      circlePoint_reflect (show p.1 < m by have := hp.1; have := hp.2.1; omega), Set.pair_comm]

private theorem isPolygonDissection_toPlane {n : ℕ} (hn : 2 ≤ n)
    (D : PolygonDissection n) : IsPolygonDissection (n + 1) (toPlane (polygonDissectionCompact D)) := by
  classical
  let S : Finset (ℕ × ℕ) := D.diagonals.image orderedNatPair
  let T : Finset (ℕ × ℕ) := reflectPairs (n + 1) S
  have hT : ∀ p ∈ T, IsDiagonalPair (n + 1) p := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
    exact isDiagonalPair_reflectPair (by omega) (isDiagonalPair_orderedNatPair (D.isDiagonal e he))
  refine ⟨T, hT, ?_, ?_⟩
  · intro q hq q' hq' hne
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hq'
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hp'
    let a := (orderedFinPair e).1
    let b := (orderedFinPair e).2
    let c := (orderedFinPair e').1
    let d := (orderedFinPair e').2
    have hnee : e ≠ e' := by rintro rfl; exact hne rfl
    have hab : a ≠ b := by
      intro h
      apply (D.isDiagonal e he).1
      rw [← mk_orderedFinPair e, Sym2.mk_isDiag_iff]
      exact h
    have hcd : c ≠ d := by
      intro h
      apply (D.isDiagonal e' he').1
      rw [← mk_orderedFinPair e', Sym2.mk_isDiag_iff]
      exact h
    have hsym : s(a, b) ≠ s(c, d) := by
      rw [mk_orderedFinPair e, mk_orderedFinPair e']
      exact hnee
    have hcw := segment_inter_subset_clock_of_not_cross hab hcd hsym
      (by rw [mk_orderedFinPair e, mk_orderedFinPair e']; exact D.noncrossing e he e' he')
    rw [segment_reflectPair (isDiagonalPair_orderedNatPair (D.isDiagonal e he)),
      segment_reflectPair (isDiagonalPair_orderedNatPair (D.isDiagonal e' he')),
      pair_reflectPair (isDiagonalPair_orderedNatPair (D.isDiagonal e he)),
      pair_reflectPair (isDiagonalPair_orderedNatPair (D.isDiagonal e' he'))]
    simpa only [a, b, c, d, orderedNatPair, Nat.cast_add, Nat.cast_one] using hcw
  · rw [toPlane_polygonDissectionCompact_eq_union hn]
    ext z
    constructor
    · simp only [Set.mem_iUnion]
      rintro ⟨i, j, hij, hz⟩
      rcases hij with hb | hd
      · apply Or.inl
        rw [← boundary_union_eq_polygonSides]
        exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hb, hz⟩⟩⟩
      · apply Or.inr
        let a := (orderedFinPair s(i, j)).1
        let b := (orderedFinPair s(i, j)).2
        have hp := isDiagonalPair_orderedNatPair (D.isDiagonal s(i, j) hd)
        have hs := segment_reflectPair hp
        have hsymm := mk_orderedFinPair s(i, j)
        have heq : segment ℝ (circlePoint ((i : ℝ) / (n + 1)))
            (circlePoint ((j : ℝ) / (n + 1))) =
            segment ℝ (circlePoint ((a : ℝ) / (n + 1))) (circlePoint ((b : ℝ) / (n + 1))) := by
          rw [Sym2.eq_iff] at hsymm
          rcases hsymm with ⟨hai, hbj⟩ | ⟨hai, hbj⟩
          · change a = i at hai
            change b = j at hbj
            rw [hai, hbj]
          · change a = j at hai
            change b = i at hbj
            rw [hai, hbj]
            exact segment_symm ℝ _ _
        refine Set.mem_iUnion.mpr ⟨reflectPair (n + 1) (orderedNatPair s(i, j)),
          Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
        · exact Finset.mem_image.mpr ⟨orderedNatPair s(i, j), Finset.mem_image.mpr ⟨s(i, j), hd, rfl⟩, rfl⟩
        · rw [hs]
          rw [heq] at hz
          simpa only [a, b, orderedNatPair, Nat.cast_add, Nat.cast_one] using hz
    · intro hz
      rcases hz with hz | hz
      · have hz' : z ∈ ⋃ (i : Fin (n + 1)) (j : Fin (n + 1)) (_ : IsBoundary s(i, j)),
            segment ℝ (circlePoint ((i : ℝ) / (n + 1))) (circlePoint ((j : ℝ) / (n + 1))) := by
          rw [boundary_union_eq_polygonSides]
          exact hz
        simp only [Set.mem_iUnion] at hz' ⊢
        obtain ⟨i, j, hb, hz⟩ := hz'
        exact ⟨i, j, Or.inl hb, hz⟩
      · simp only [Set.mem_iUnion] at hz ⊢
        obtain ⟨q, hq, hz⟩ := hz
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
        let a := (orderedFinPair e).1
        let b := (orderedFinPair e).2
        have hmk := mk_orderedFinPair e
        refine ⟨a, b, Or.inr ?_, ?_⟩
        · rw [hmk]
          exact he
        · rw [segment_reflectPair (isDiagonalPair_orderedNatPair (D.isDiagonal e he))] at hz
          simpa only [a, b, orderedNatPair, Nat.cast_add, Nat.cast_one] using hz

private theorem toPlane_polygonDissectionCompact_original {n : ℕ} (hn : 2 ≤ n)
    (D : PolygonDissection n) :
    toPlane (polygonDissectionCompact D) = polygonSides (n + 1) ∪
      ⋃ p ∈ reflectPairs (n + 1) (D.diagonals.image orderedNatPair),
        segment ℝ (polygonVertex (n + 1) p.1) (polygonVertex (n + 1) p.2) := by
  classical
  rw [toPlane_polygonDissectionCompact_eq_union hn]
  ext z
  constructor
  · simp only [Set.mem_iUnion]
    rintro ⟨i, j, hij, hz⟩
    rcases hij with hb | hd
    · apply Or.inl
      rw [← boundary_union_eq_polygonSides]
      exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hb, hz⟩⟩⟩
    · apply Or.inr
      let a := (orderedFinPair s(i, j)).1
      let b := (orderedFinPair s(i, j)).2
      have hp := isDiagonalPair_orderedNatPair (D.isDiagonal s(i, j) hd)
      have hs := segment_reflectPair hp
      have hsymm := mk_orderedFinPair s(i, j)
      have heq : segment ℝ (circlePoint ((i : ℝ) / (n + 1)))
          (circlePoint ((j : ℝ) / (n + 1))) =
          segment ℝ (circlePoint ((a : ℝ) / (n + 1))) (circlePoint ((b : ℝ) / (n + 1))) := by
        rw [Sym2.eq_iff] at hsymm
        rcases hsymm with ⟨hai, hbj⟩ | ⟨hai, hbj⟩
        · change a = i at hai
          change b = j at hbj
          rw [hai, hbj]
        · change a = j at hai
          change b = i at hbj
          rw [hai, hbj]
          exact segment_symm ℝ _ _
      refine Set.mem_iUnion.mpr ⟨reflectPair (n + 1) (orderedNatPair s(i, j)),
        Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_image.mpr ⟨orderedNatPair s(i, j), Finset.mem_image.mpr ⟨s(i, j), hd, rfl⟩, rfl⟩
      · rw [hs]
        rw [heq] at hz
        simpa only [a, b, orderedNatPair, Nat.cast_add, Nat.cast_one] using hz
  · intro hz
    rcases hz with hz | hz
    · have hz' : z ∈ ⋃ (i : Fin (n + 1)) (j : Fin (n + 1)) (_ : IsBoundary s(i, j)),
          segment ℝ (circlePoint ((i : ℝ) / (n + 1))) (circlePoint ((j : ℝ) / (n + 1))) := by
        rw [boundary_union_eq_polygonSides]
        exact hz
      simp only [Set.mem_iUnion] at hz' ⊢
      obtain ⟨i, j, hb, hz⟩ := hz'
      exact ⟨i, j, Or.inl hb, hz⟩
    · simp only [Set.mem_iUnion] at hz ⊢
      obtain ⟨q, hq, hz⟩ := hz
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
      let a := (orderedFinPair e).1
      let b := (orderedFinPair e).2
      have hmk := mk_orderedFinPair e
      refine ⟨a, b, Or.inr ?_, ?_⟩
      · rw [hmk]
        exact he
      · rw [segment_reflectPair (isDiagonalPair_orderedNatPair (D.isDiagonal e he))] at hz
        simpa only [a, b, orderedNatPair, Nat.cast_add, Nat.cast_one] using hz

private theorem exists_dissection_toPlane_eq {n : ℕ} (hn : 2 ≤ n) {K : Set ℂ}
    (hK : IsPolygonDissection (n + 1) K) :
    ∃ D : PolygonDissection n, toPlane (polygonDissectionCompact D) = K := by
  classical
  obtain ⟨S, hS, hnc, hKeq⟩ := hK
  let T : Finset (ℕ × ℕ) := reflectPairs (n + 1) S
  have hT : ∀ q ∈ T, IsDiagonalPair (n + 1) q := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact isDiagonalPair_reflectPair (by omega) (hS p hp)
  let D : PolygonDissection n :=
    { diagonals := T.attach.image fun q => diagonalChord ⟨q.1, hT q.1 q.2⟩
      isDiagonal := by
        intro e he
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
        exact isDiagonal_diagonalChord _
      noncrossing := by
        intro e he f hf hcf
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hf
        by_cases hqp : q = p
        · subst p
          exact cross_irrefl _ hcf
        have hab : (⟨q.1.1, Nat.lt_trans (Nat.lt_succ_self _)
            (lt_trans (hT q.1 q.2).1 (hT q.1 q.2).2.1)⟩ : Fin (n + 1)) ≠
            ⟨q.1.2, (hT q.1 q.2).2.1⟩ := by
          intro h
          apply (isDiagonal_diagonalChord ⟨q.1, hT q.1 q.2⟩).1
          rw [diagonalChord, Sym2.mk_isDiag_iff]
          exact h
        have hcd : (⟨p.1.1, Nat.lt_trans (Nat.lt_succ_self _)
            (lt_trans (hT p.1 p.2).1 (hT p.1 p.2).2.1)⟩ : Fin (n + 1)) ≠
            ⟨p.1.2, (hT p.1 p.2).2.1⟩ := by
          intro h
          apply (isDiagonal_diagonalChord ⟨p.1, hT p.1 p.2⟩).1
          rw [diagonalChord, Sym2.mk_isDiag_iff]
          exact h
        apply not_nonCrossingPair_of_cross hcf
        apply nonCrossingPair_clock_of_segment_inter_subset hab hcd
        obtain ⟨q', hq', hqq'⟩ := Finset.mem_image.mp q.2
        obtain ⟨p', hp', hpp'⟩ := Finset.mem_image.mp p.2
        have hne : q' ≠ p' := by
          intro h
          apply hqp
          apply Subtype.ext
          rw [← hqq', ← hpp', h]
        have hg := hnc q' hq' p' hp' hne
        simp only [← hqq', ← hpp']
        have hden : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by norm_num
        rw [← hden]
        rw [segment_circle_reflectPair (hS q' hq'), segment_circle_reflectPair (hS p' hp'),
          pair_circle_reflectPair (hS q' hq'), pair_circle_reflectPair (hS p' hp')]
        simpa only [Nat.cast_add, Nat.cast_one] using hg }
  have hdiagset : reflectPairs (n + 1) (D.diagonals.image orderedNatPair) = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
      rw [orderedNatPair_diagonalChord]
      obtain ⟨r, hr, htr⟩ := Finset.mem_image.mp t.2
      rw [← htr, reflectPair_involutive (hS r hr)]
      exact hr
    · intro hx
      apply Finset.mem_image.mpr
      let q : DiagonalPair (n + 1) := ⟨reflectPair (n + 1) x,
        isDiagonalPair_reflectPair (by omega) (hS x hx)⟩
      refine ⟨reflectPair (n + 1) x, ?_, reflectPair_involutive (hS x hx)⟩
      apply Finset.mem_image.mpr
      refine ⟨diagonalChord q, ?_, orderedNatPair_diagonalChord q⟩
      apply Finset.mem_image.mpr
      exact ⟨⟨reflectPair (n + 1) x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩,
        Finset.mem_attach _ _, rfl⟩
  refine ⟨D, ?_⟩
  rw [toPlane_polygonDissectionCompact_original hn, hdiagset, hKeq]

theorem main {n : ℕ} (hn : 2 ≤ n) :
    (∀ D : PolygonDissection n, toPlane (polygonDissectionCompact D) =
      ⋃ (i : Fin (n + 1)) (j : Fin (n + 1)) (_ : IsEdge D s(i, j)),
        segment ℝ (circlePoint ((i : ℝ) / (n + 1))) (circlePoint ((j : ℝ) / (n + 1)))) ∧
    Function.Injective (fun D : PolygonDissection n => toPlane (polygonDissectionCompact D)) ∧
      Set.range (fun D : PolygonDissection n => toPlane (polygonDissectionCompact D)) =
        {K | IsPolygonDissection (n + 1) K} := by
  refine ⟨toPlane_polygonDissectionCompact_eq_union hn, ?_, ?_⟩
  · intro D E h
    exact polygonDissectionCompact_injective hn (toPlane_injective h)
  · ext K
    constructor
    · rintro ⟨D, rfl⟩
      exact isPolygonDissection_toPlane hn D
    · intro hK
      obtain ⟨D, hD⟩ := exists_dissection_toPlane_eq hn hK
      exact ⟨D, hD⟩

end

end NoncrossingConfigurations.Proofs.Numbered.Definition1_1Dissection

