module

public import NoncrossingConfigurations.Defs
public import BGW.ContinuumTrees.CodingStability
public import BGW.ContinuumTrees.CodingScaling
public import BGW.StableTrees.LeafConditioning.LeafLimitsGeneral.ContourHeightLattice
public import BGW.StableTrees.BrownianPair
public import BGW.Probability.SkorokhodLift
public import Mathlib.Probability.Kernel.Representation
public import Mathlib.Tactic.Linarith
public import BGW.Laminations.ChordCrossing
public import BGW.Laminations.TreeDissectionBridgeAux
public import BGW.Laminations.TreeDissection
public import BGW.Laminations.ConditionedLeafClock
public import BGW.Laminations.ConditionedDissection
public import BGW.ContinuumTrees.ContourCoding
public import BGW.Tree.Height
public import BGW.StableTrees.ExactContourPaths
public import BGW.StableTrees.LeafConditioning.LeafLimits.TreeSizeRatioPeriodic
public import BGW.StableTrees.Attraction.GeneratingFunctionSource
public import BGW.StableTrees.Attraction.Defs
public import BGW.StableTrees.Scalar.FiniteVariance
public import BGW.StableTrees.LeafConditioning.Vervaat.Discrete
public import BGW.Probability.WeakConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Proof of Remark 2.4

Helper declarations for the proof of Remark 2.4. The statement itself is frozen in
`NoncrossingConfigurations.Statements` (`NoncrossingConfigurations.remark_2_4`), whose proof refers to
the declarations of this module.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set Asymptotics
open BGW BGW.Laminations BGW.Combinatorics.Dissection BGW.Combinatorics.NonCrossingTree
open BGW.StableTrees.LeafConditioning (toPlaneTree)
open BGW.StableTrees BGW.StableTrees.Attraction BGW.StableTrees.LeafConditioning
open BGW.ContinuumTrees
open scoped ENNReal NNReal

namespace NoncrossingConfigurations.Proofs.Numbered.Remark2_4

local instance : MeasurableSpace PlaneTree := ⊤

/-! ### Chords of the circle -/

section Geometry

open BGW.Laminations.BrownianAux

-- Copied from random-trees-lean, BGW/Laminations/ChordCrossing.lean (private there).
private def r24det2 (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

-- Copied from random-trees-lean, BGW/Laminations/ChordCrossing.lean (private there).
private theorem r24parallel_of_det2_eq_zero {u v : ℂ} (hu : u ≠ 0)
    (h : r24det2 u v = 0) : ∃ a : ℝ, v = a • u := by
  by_cases hur : u.re = 0
  · have hui : u.im ≠ 0 := by
      intro hi
      apply hu
      apply Complex.ext <;> simp [hur, hi]
    refine ⟨v.im / u.im, ?_⟩
    apply Complex.ext
    · dsimp [r24det2] at h
      simp only [hur, zero_mul, zero_sub] at h
      have hv : u.im * v.re = 0 := by linarith
      simpa [hur] using (mul_eq_zero.mp hv).resolve_left hui
    · simp only [Complex.smul_im, smul_eq_mul]
      field_simp [hui]
  · refine ⟨v.re / u.re, ?_⟩
    apply Complex.ext
    · simp only [Complex.smul_re, smul_eq_mul]
      field_simp [hur]
    · simp only [Complex.smul_im, smul_eq_mul]
      dsimp [r24det2] at h
      field_simp [hur]
      nlinarith

-- Copied from random-trees-lean, BGW/Laminations/ChordCrossing.lean (private there).
private theorem r24endpoint_on_line_of_norm_one {a b c : ℂ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) {u : ℝ}
    (hline : c = a + u • (b - a)) : c = a ∨ c = b := by
  by_cases hab0 : a = b
  · subst b
    simp at hline
    exact Or.inl hline
  have ha' : Complex.normSq a = 1 := by
    rw [Complex.normSq_eq_norm_sq, ha]
    norm_num
  have hb' : Complex.normSq b = 1 := by
    rw [Complex.normSq_eq_norm_sq, hb]
    norm_num
  have hc' : Complex.normSq c = 1 := by
    rw [Complex.normSq_eq_norm_sq, hc]
    norm_num
  rw [hline] at hc'
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] at ha' hb' hc'
  have hproduct : (u * (u - 1)) *
      ((b.re - a.re) ^ 2 + (b.im - a.im) ^ 2) = 0 := by
    linear_combination hc' - u * hb' + (u - 1) * ha'
  have hu : (b.re - a.re) ^ 2 + (b.im - a.im) ^ 2 ≠ 0 := by
    by_contra hzero
    have hbr : b.re - a.re = 0 := by nlinarith [sq_nonneg (b.re - a.re)]
    have hbi : b.im - a.im = 0 := by nlinarith [sq_nonneg (b.im - a.im)]
    apply hab0
    apply Complex.ext <;> linarith
  have hu0 : u * (u - 1) = 0 := (mul_eq_zero.mp hproduct).resolve_right hu
  rcases mul_eq_zero.mp hu0 with hu0 | hu0
  · left
    rw [hu0] at hline
    simpa using hline
  · right
    have hu1 : u = 1 := by linarith
    rw [hu1] at hline
    simpa using hline

-- Copied from random-trees-lean, BGW/Laminations/ChordCrossing.lean (private there).
private theorem r24combo_eq_add_smul (x y : ℂ) (r : ℝ) :
    (1 - r) • x + r • y = x + r • (y - x) := by module

-- Copied from random-trees-lean, BGW/Laminations/ChordCrossing.lean (private there).
private theorem r24chord_eq_of_intersection_det_zero
    (p q : unitInterval × unitInterval) {s t : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (ht : 0 < t) (ht1 : t < 1)
    (hinter : (1 - s) • (boundaryPoint p.1 : ℂ) + s • (boundaryPoint p.2 : ℂ) =
      (1 - t) • (boundaryPoint q.1 : ℂ) + t • (boundaryPoint q.2 : ℂ))
    (hD : r24det2 (boundaryPoint p.2 - boundaryPoint p.1)
      (boundaryPoint q.2 - boundaryPoint q.1) = 0) :
    chord p.1 p.2 = chord q.1 q.2 := by
  by_cases hab : (boundaryPoint p.1 : ℂ) = boundaryPoint p.2
  · have hcd : (boundaryPoint q.1 : ℂ) = boundaryPoint q.2 := by
      by_contra hne
      have hlt := norm_combo_lt_of_ne
        (le_of_eq (norm_boundaryPoint q.1)) (le_of_eq (norm_boundaryPoint q.2))
        hne (sub_pos.mpr ht1) ht (sub_add_cancel _ _)
      rw [← hinter] at hlt
      have hz : (1 - s) • (boundaryPoint p.1 : ℂ) + s • boundaryPoint p.2 =
          boundaryPoint p.1 := by rw [← hab]; module
      rw [hz, norm_boundaryPoint] at hlt
      exact lt_irrefl 1 hlt
    have hqp : boundaryPoint q.1 = boundaryPoint p.1 := by
      apply Subtype.ext
      calc
        (boundaryPoint q.1 : ℂ) = (1 - t) • (boundaryPoint q.1 : ℂ) +
            t • boundaryPoint q.2 := by rw [← hcd]; module
        _ = (1 - s) • (boundaryPoint p.1 : ℂ) + s • boundaryPoint p.2 := hinter.symm
        _ = boundaryPoint p.1 := by rw [← hab]; module
    have hqp2 : boundaryPoint q.2 = boundaryPoint p.2 := by
      apply Subtype.ext
      rw [← hcd, hqp, hab]
    ext z
    simp [chord, hab, hqp, hqp2]
  by_cases hcd : (boundaryPoint q.1 : ℂ) = boundaryPoint q.2
  · exfalso
    have hlt := norm_combo_lt_of_ne
      (le_of_eq (norm_boundaryPoint p.1)) (le_of_eq (norm_boundaryPoint p.2))
      hab (sub_pos.mpr hs1) hs (sub_add_cancel _ _)
    rw [hinter] at hlt
    have hz : (1 - t) • (boundaryPoint q.1 : ℂ) + t • boundaryPoint q.2 =
        boundaryPoint q.1 := by rw [← hcd]; module
    rw [hz, norm_boundaryPoint] at hlt
    exact lt_irrefl 1 hlt
  have hu : (boundaryPoint p.2 : ℂ) - boundaryPoint p.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  obtain ⟨a, ha⟩ := r24parallel_of_det2_eq_zero hu hD
  let u : ℝ := s - t * a
  have hqc : (boundaryPoint q.1 : ℂ) = boundaryPoint p.1 +
      u • ((boundaryPoint p.2 : ℂ) - boundaryPoint p.1) := by
    calc
      (boundaryPoint q.1 : ℂ) =
          ((1 - t) • (boundaryPoint q.1 : ℂ) + t • boundaryPoint q.2) -
            t • ((boundaryPoint q.2 : ℂ) - boundaryPoint q.1) := by
              rw [r24combo_eq_add_smul]
              abel
      _ = ((1 - s) • (boundaryPoint p.1 : ℂ) + s • boundaryPoint p.2) -
            t • ((boundaryPoint q.2 : ℂ) - boundaryPoint q.1) := by rw [hinter]
      _ = boundaryPoint p.1 + s • ((boundaryPoint p.2 : ℂ) - boundaryPoint p.1) -
            t • (a • ((boundaryPoint p.2 : ℂ) - boundaryPoint p.1)) := by
              rw [ha, r24combo_eq_add_smul]
      _ = boundaryPoint p.1 + u • ((boundaryPoint p.2 : ℂ) - boundaryPoint p.1) := by
        dsimp [u]
        push_cast
        ring
  have hqd : (boundaryPoint q.2 : ℂ) = boundaryPoint p.1 +
      (u + a) • ((boundaryPoint p.2 : ℂ) - boundaryPoint p.1) := by
    calc
      (boundaryPoint q.2 : ℂ) = boundaryPoint q.1 +
          ((boundaryPoint q.2 : ℂ) - boundaryPoint q.1) := by abel
      _ = boundaryPoint p.1 + u • ((boundaryPoint p.2 : ℂ) - boundaryPoint p.1) +
          ((boundaryPoint q.2 : ℂ) - boundaryPoint q.1) := by rw [hqc]
      _ = boundaryPoint p.1 + u • ((boundaryPoint p.2 : ℂ) - boundaryPoint p.1) +
          a • ((boundaryPoint p.2 : ℂ) - boundaryPoint p.1) := by rw [ha]
      _ = boundaryPoint p.1 + (u + a) •
          ((boundaryPoint p.2 : ℂ) - boundaryPoint p.1) := by rw [add_smul]; abel
  rcases r24endpoint_on_line_of_norm_one (norm_boundaryPoint p.1) (norm_boundaryPoint p.2)
    (norm_boundaryPoint q.1) hqc with hc | hc
  · rcases r24endpoint_on_line_of_norm_one (norm_boundaryPoint p.1) (norm_boundaryPoint p.2)
      (norm_boundaryPoint q.2) hqd with hd | hd
    · exfalso
      apply hab
      have hz : s • ((boundaryPoint p.2 : ℂ) - boundaryPoint p.1) = 0 := by
        calc
          s • ((boundaryPoint p.2 : ℂ) - boundaryPoint p.1) =
              ((1 - s) • (boundaryPoint p.1 : ℂ) + s • boundaryPoint p.2) -
                boundaryPoint p.1 := by rw [r24combo_eq_add_smul]; abel
          _ = 0 := by rw [hinter, hc, hd]; module
      have hs0 : s ≠ 0 := ne_of_gt hs
      have hba : (boundaryPoint p.2 : ℂ) = boundaryPoint p.1 := by
        simpa [hs0, sub_eq_zero] using hz
      exact hba.symm
    · ext z
      change (z : ℂ) ∈ segment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ) ↔
        (z : ℂ) ∈ segment ℝ (boundaryPoint q.1 : ℂ) (boundaryPoint q.2 : ℂ)
      rw [hc, hd]
  · rcases r24endpoint_on_line_of_norm_one (norm_boundaryPoint p.1) (norm_boundaryPoint p.2)
      (norm_boundaryPoint q.2) hqd with hd | hd
    · ext z
      change (z : ℂ) ∈ segment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ) ↔
        (z : ℂ) ∈ segment ℝ (boundaryPoint q.1 : ℂ) (boundaryPoint q.2 : ℂ)
      rw [hc, hd, segment_symm]
    · exfalso
      apply hab
      have hz : (1 - s) • ((boundaryPoint p.2 : ℂ) - boundaryPoint p.1) = 0 := by
        calc
          (1 - s) • ((boundaryPoint p.2 : ℂ) - boundaryPoint p.1) =
              boundaryPoint p.2 -
                ((1 - s) • (boundaryPoint p.1 : ℂ) + s • boundaryPoint p.2) := by
                  rw [r24combo_eq_add_smul, sub_smul, one_smul]
                  abel
          _ = 0 := by rw [hinter, hc, hd]; module
      have hs0 : 1 - s ≠ 0 := sub_ne_zero.mpr (ne_of_gt hs1)
      rcases smul_eq_zero.mp hz with hs0' | hba
      · exact (hs0 hs0').elim
      · exact (sub_eq_zero.mp hba).symm

/-- Two chords whose open chords share two distinct points coincide. -/
private theorem chord_eq_of_two_common {a b c d : unitInterval} {z z' : ℂ}
    (hz₁ : z ∈ openSegment ℝ (boundaryPoint a : ℂ) (boundaryPoint b : ℂ))
    (hz₂ : z ∈ openSegment ℝ (boundaryPoint c : ℂ) (boundaryPoint d : ℂ))
    (hz₁' : z' ∈ openSegment ℝ (boundaryPoint a : ℂ) (boundaryPoint b : ℂ))
    (hz₂' : z' ∈ openSegment ℝ (boundaryPoint c : ℂ) (boundaryPoint d : ℂ))
    (hne : z ≠ z') : chord a b = chord c d := by
  rw [openSegment_eq_image] at hz₁ hz₂ hz₁' hz₂'
  obtain ⟨s, ⟨hs, hs1⟩, hzs⟩ := hz₁
  obtain ⟨t, ⟨ht, ht1⟩, hzt⟩ := hz₂
  obtain ⟨s', -, hzs'⟩ := hz₁'
  obtain ⟨t', -, hzt'⟩ := hz₂'
  apply r24chord_eq_of_intersection_det_zero (a, b) (c, d) hs hs1 ht ht1 (hzs.trans hzt.symm)
  set A := (boundaryPoint a : ℂ)
  set B := (boundaryPoint b : ℂ)
  set C := (boundaryPoint c : ℂ)
  set D := (boundaryPoint d : ℂ)
  have h1 : (s - s') • (B - A) = z - z' := by rw [← hzs, ← hzs']; module
  have h2 : (t - t') • (D - C) = z - z' := by rw [← hzt, ← hzt']; module
  have hzz : z - z' ≠ 0 := sub_ne_zero.mpr hne
  have htt : t - t' ≠ 0 := by
    intro h
    rw [h, zero_smul] at h2
    exact hzz h2.symm
  have hsmul (u v : ℂ) (r : ℝ) : r24det2 u (r • v) = r * r24det2 u v := by
    simp only [r24det2, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  have hself (u : ℂ) : r24det2 u u = 0 := by
    simp only [r24det2]
    ring
  have hkey : (t - t') * r24det2 (B - A) (D - C) = 0 := by
    rw [← hsmul, h2, ← h1, hsmul, hself, mul_zero]
  exact (mul_eq_zero.mp hkey).resolve_left htt

/-- Distinct boundary times at distance less than one give distinct boundary points. -/
private theorem boundaryPoint_ne_of_lt {a b : unitInterval} (hab : a < b)
    (hba : (b : ℝ) - a < 1) : (boundaryPoint a : ℂ) ≠ boundaryPoint b := by
  intro h
  have h' : boundaryPoint a = boundaryPoint b := Subtype.ext h
  have hab' : (a : ℝ) < b := hab
  have ha1 : (a : ℝ) < 1 := lt_of_lt_of_le hab' b.2.2
  by_cases hb1 : (b : ℝ) < 1
  · exact (ne_of_lt hab) (ConditionedDissection.boundaryPoint_injOn_lt_one ha1 hb1 h')
  · have hb : b = 1 := Subtype.ext (le_antisymm b.2.2 (not_lt.mp hb1))
    rw [hb, ← boundaryPoint_zero_eq_one] at h'
    have ha0 := ConditionedDissection.boundaryPoint_injOn_lt_one ha1 (by simp) h'
    have : (a : ℝ) = 0 := congrArg Subtype.val ha0
    rw [hb] at hba
    simp only [Set.Icc.coe_one] at hba
    linarith

/-- A point of an open nondegenerate chord lies in the open disk. -/
private theorem norm_lt_one_of_mem_openSegment {a b : unitInterval} {z : ℂ}
    (hab : (boundaryPoint a : ℂ) ≠ boundaryPoint b)
    (hz : z ∈ openSegment ℝ (boundaryPoint a : ℂ) (boundaryPoint b : ℂ)) : ‖z‖ < 1 := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hz
  exact norm_combo_lt_of_ne (le_of_eq (norm_boundaryPoint a))
    (le_of_eq (norm_boundaryPoint b)) hab hu hv huv

/-- A point of a chord inside the open disk lies on the open chord. -/
private theorem mem_openSegment_of_norm_lt_one {a b : unitInterval} {z : ℂ}
    (hz : z ∈ segment ℝ (boundaryPoint a : ℂ) (boundaryPoint b : ℂ)) (hn : ‖z‖ < 1) :
    z ∈ openSegment ℝ (boundaryPoint a : ℂ) (boundaryPoint b : ℂ) := by
  apply mem_openSegment_of_ne_left_right _ _ hz
  · intro h
    rw [← h, norm_boundaryPoint] at hn
    exact lt_irrefl _ hn
  · intro h
    rw [← h, norm_boundaryPoint] at hn
    exact lt_irrefl _ hn

private theorem mem_closedBall_of_mem_segment {a b : unitInterval} {z : ℂ}
    (hz : z ∈ segment ℝ (boundaryPoint a : ℂ) (boundaryPoint b : ℂ)) :
    z ∈ Metric.closedBall (0 : ℂ) 1 :=
  (convex_closedBall (0 : ℂ) 1).segment_subset (boundaryPoint a).2 (boundaryPoint b).2 hz

private theorem not_disjoint_of_common {a b c d : unitInterval} {z : ℂ}
    (h₁ : z ∈ openSegment ℝ (boundaryPoint a : ℂ) (boundaryPoint b : ℂ))
    (h₂ : z ∈ openSegment ℝ (boundaryPoint c : ℂ) (boundaryPoint d : ℂ)) :
    ¬ Disjoint (openChord a b) (openChord c d) := by
  rw [Set.not_disjoint_iff]
  exact ⟨⟨z, mem_closedBall_of_mem_segment (openSegment_subset_segment ℝ _ _ h₁)⟩, h₁, h₂⟩

private theorem exists_common_of_not_disjoint {a b c d : unitInterval}
    (h : ¬ Disjoint (openChord a b) (openChord c d)) :
    ∃ z : ℂ, z ∈ openSegment ℝ (boundaryPoint a : ℂ) (boundaryPoint b : ℂ) ∧
      z ∈ openSegment ℝ (boundaryPoint c : ℂ) (boundaryPoint d : ℂ) := by
  rw [Set.not_disjoint_iff] at h
  obtain ⟨w, hw₁, hw₂⟩ := h
  exact ⟨w, hw₁, hw₂⟩

private theorem segment_subset_of_chord_eq {a b c d : unitInterval}
    (h : chord a b = chord c d) :
    segment ℝ (boundaryPoint a : ℂ) (boundaryPoint b : ℂ) ⊆
      segment ℝ (boundaryPoint c : ℂ) (boundaryPoint d : ℂ) := by
  intro z hz
  have hz' : (⟨z, mem_closedBall_of_mem_segment hz⟩ : ClosedDisk) ∈ chord a b := hz
  rw [h] at hz'
  exact hz'

/-- The counting core of the chord intersections: for a noncrossing finite family `F` of chords
covering `K` (up to the point `1`), the number of intersection points of a nondegenerate chord
`[x, y]` with `K` is at least the number of chords crossing it strictly and at most that number of
weakly alternating chords plus two. -/
private theorem chordIntersections_bounds (F : Finset (unitInterval × unitInterval))
    (hF : ∀ p ∈ F, p.1 < p.2 ∧ (p.2 : ℝ) < 1)
    (hNC : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → Disjoint (openChord p.1 p.2) (openChord q.1 q.2))
    (K : Set ℂ)
    (hK1 : ∀ p ∈ F, segment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ) ⊆ K)
    (hK2 : K ⊆ {1} ∪ ⋃ p ∈ F, segment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ))
    {x y : unitInterval} (hxy : x < y) (hyx : (y : ℝ) - x < 1) :
    (F.filter fun p => (p.1 < x ∧ x < p.2 ∧ p.2 < y ∧ (y : ℝ) - p.1 < 1) ∨
        (x < p.1 ∧ p.1 < y ∧ y < p.2)).card ≤ chordIntersections K x y ∧
      chordIntersections K x y ≤
        (F.filter fun p => (p.1 < x ∧ x < p.2 ∧ p.2 < y) ∨
          (x < p.1 ∧ p.1 < y ∧ y < p.2)).card + 2 := by
  classical
  set S := segment ℝ (boundaryPoint x : ℂ) (boundaryPoint y : ℂ) with hSdef
  set O := openSegment ℝ (boundaryPoint x : ℂ) (boundaryPoint y : ℂ) with hOdef
  set Alt := F.filter fun p => (p.1 < x ∧ x < p.2 ∧ p.2 < y) ∨
    (x < p.1 ∧ p.1 < y ∧ y < p.2) with hAltdef
  set Alt' := F.filter fun p => (p.1 < x ∧ x < p.2 ∧ p.2 < y ∧ (y : ℝ) - p.1 < 1) ∨
    (x < p.1 ∧ p.1 < y ∧ y < p.2) with hAlt'def
  have hxyne : (boundaryPoint x : ℂ) ≠ boundaryPoint y := boundaryPoint_ne_of_lt hxy hyx
  have hpne (p : unitInterval × unitInterval) (hp : p ∈ F) :
      (boundaryPoint p.1 : ℂ) ≠ boundaryPoint p.2 :=
    boundaryPoint_ne_of_lt (hF p hp).1 (by
      have := (hF p hp).2
      have := p.1.2.1
      linarith)
  have hp21 (p : unitInterval × unitInterval) (hp : p ∈ F) : (p.2 : ℝ) - p.1 < 1 := by
    have := (hF p hp).2
    have := p.1.2.1
    linarith
  have hOnorm (z : ℂ) (hz : z ∈ O) : ‖z‖ < 1 := norm_lt_one_of_mem_openSegment hxyne hz
  -- every strictly alternating chord crosses `[x, y]` in the open disk
  have hcross (p : unitInterval × unitInterval) (hp : p ∈ Alt') :
      (openSegment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ) ∩ O).Nonempty ∧
        chord p.1 p.2 ≠ chord x y := by
    obtain ⟨hpF, hp⟩ := Finset.mem_filter.mp hp
    rcases hp with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
    · have hn := not_nonCrossingPair_of_alternating h1 h2 h3 h4
      unfold NonCrossingPair at hn
      push Not at hn
      obtain ⟨z, hz₁, hz₂⟩ := exists_common_of_not_disjoint hn.2
      exact ⟨⟨z, hz₁, hz₂⟩, hn.1⟩
    · have hn := not_nonCrossingPair_of_alternating h1 h2 h3 (by
        have := (hF p hpF).2
        have := x.2.1
        linarith)
      unfold NonCrossingPair at hn
      push Not at hn
      obtain ⟨z, hz₁, hz₂⟩ := exists_common_of_not_disjoint hn.2
      exact ⟨⟨z, hz₂, hz₁⟩, fun h => hn.1 h.symm⟩
  -- the case where the chord lies in `K`
  have hsub_case (hSK : S ⊆ K) : Alt' = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨⟨z, hzp, hzO⟩, hpch⟩ := hcross p hp
    have hpF : p ∈ F := (Finset.mem_filter.mp hp).1
    have hOinf : O.Infinite := by
      rw [hOdef, openSegment_eq_image_lineMap]
      exact (Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1)).image
        (AffineMap.lineMap_injective ℝ hxyne).injOn
    have hcover : O ⊆ ⋃ q ∈ F, (O ∩ segment ℝ (boundaryPoint q.1 : ℂ)
        (boundaryPoint q.2 : ℂ)) := by
      intro w hw
      rcases hK2 (hSK (openSegment_subset_segment ℝ _ _ hw)) with h1 | h2
      · have h1' : w = 1 := h1
        have := hOnorm w hw
        rw [h1', norm_one] at this
        exact (lt_irrefl _ this).elim
      · simp only [Set.mem_iUnion] at h2 ⊢
        obtain ⟨q, hq, hwq⟩ := h2
        exact ⟨q, hq, hw, hwq⟩
    have hex : ∃ q ∈ F, (O ∩ segment ℝ (boundaryPoint q.1 : ℂ)
        (boundaryPoint q.2 : ℂ)).Infinite := by
      by_contra hno
      push Not at hno
      exact hOinf ((F.finite_toSet.biUnion fun q hq => hno q hq).subset hcover)
    obtain ⟨q, hqF, hqinf⟩ := hex
    obtain ⟨w, hw, w', hw', hww'⟩ := hqinf.nontrivial
    have hwq := mem_openSegment_of_norm_lt_one hw.2 (hOnorm w hw.1)
    have hw'q := mem_openSegment_of_norm_lt_one hw'.2 (hOnorm w' hw'.1)
    have hqch : chord q.1 q.2 = chord x y :=
      chord_eq_of_two_common hwq hw.1 hw'q hw'.1 hww'
    have hzq : z ∈ openSegment ℝ (boundaryPoint q.1 : ℂ) (boundaryPoint q.2 : ℂ) :=
      mem_openSegment_of_norm_lt_one
        (segment_subset_of_chord_eq hqch.symm (openSegment_subset_segment ℝ _ _ hzO))
        (hOnorm z hzO)
    have hpq : p = q := by
      by_contra hpq
      exact not_disjoint_of_common hzp hzq (hNC p hpF q hqF hpq)
    rw [hpq] at hpch
    exact hpch hqch
  -- the points of `K` on the chord, away from its endpoints, are crossing points
  have hmain (hSK : ¬ S ⊆ K) :
      ∀ z ∈ K ∩ S, z ∉ ({(boundaryPoint x : ℂ), (boundaryPoint y : ℂ)} : Set ℂ) →
        ∃ p ∈ Alt, z ∈ openSegment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ) ∩ O ∧
          (openSegment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ) ∩ O).Subsingleton := by
    intro z hz hzend
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hzend
    have hzO : z ∈ O := mem_openSegment_of_ne_left_right (Ne.symm hzend.1)
      (Ne.symm hzend.2) hz.2
    have hzn := hOnorm z hzO
    rcases hK2 hz.1 with h1 | h2
    · have h1' : z = 1 := h1
      rw [h1', norm_one] at hzn
      exact (lt_irrefl _ hzn).elim
    simp only [Set.mem_iUnion] at h2
    obtain ⟨q, hqF, hzq⟩ := h2
    have hzq' := mem_openSegment_of_norm_lt_one hzq hzn
    have hsing : (openSegment ℝ (boundaryPoint q.1 : ℂ) (boundaryPoint q.2 : ℂ) ∩
        O).Subsingleton := by
      intro w hw w' hw'
      by_contra hww'
      have hch := chord_eq_of_two_common hw.1 hw.2 hw'.1 hw'.2 hww'
      exact hSK ((segment_subset_of_chord_eq hch.symm).trans (hK1 q hqF))
    refine ⟨q, ?_, ⟨hzq', hzO⟩, hsing⟩
    have hzD : (⟨z, mem_closedBall_of_mem_segment hzq⟩ : ClosedDisk) ∈ openChord q.1 q.2 :=
      hzq'
    have hzD' : (⟨z, mem_closedBall_of_mem_segment hzq⟩ : ClosedDisk) ∈ openChord x y := hzO
    rcases chord_eq_or_alternating_of_mem_openChord (hF q hqF).1 (hp21 q hqF) hxy hyx hzD
      hzD' with hch | halt | halt
    · exact (hSK ((segment_subset_of_chord_eq hch.symm).trans (hK1 q hqF))).elim
    · exact Finset.mem_filter.mpr ⟨hqF, Or.inl halt⟩
    · exact Finset.mem_filter.mpr ⟨hqF, Or.inr ⟨halt.1, halt.2.1, halt.2.2⟩⟩
  unfold chordIntersections
  change (Alt'.card ≤ if S ⊆ K then 0 else (K ∩ S).ncard) ∧
    (if S ⊆ K then 0 else (K ∩ S).ncard) ≤ Alt.card + 2
  split_ifs with hSK
  · rw [hsub_case hSK]
    simp
  · let g : unitInterval × unitInterval → ℂ := fun p =>
      Classical.epsilon fun z =>
        z ∈ openSegment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ) ∩ O
    have hg (p : unitInterval × unitInterval)
        (h : (openSegment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ) ∩ O).Nonempty) :
        g p ∈ openSegment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ) ∩ O :=
      Classical.epsilon_spec (p := fun z =>
        z ∈ openSegment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ) ∩ O) h
    have hcov : K ∩ S ⊆ ({(boundaryPoint x : ℂ), (boundaryPoint y : ℂ)} : Set ℂ) ∪
        g '' (Alt : Set (unitInterval × unitInterval)) := by
      intro z hz
      by_cases hzend : z ∈ ({(boundaryPoint x : ℂ), (boundaryPoint y : ℂ)} : Set ℂ)
      · exact Or.inl hzend
      · obtain ⟨p, hpA, hzp, hsing⟩ := hmain hSK z hz hzend
        exact Or.inr ⟨p, hpA, hsing (hg p ⟨z, hzp⟩) hzp⟩
    have hfin : (({(boundaryPoint x : ℂ), (boundaryPoint y : ℂ)} : Set ℂ) ∪
        g '' (Alt : Set (unitInterval × unitInterval))).Finite :=
      (Set.toFinite _).union ((Alt.finite_toSet).image g)
    constructor
    · have hinj : Set.InjOn g (Alt' : Set (unitInterval × unitInterval)) := by
        intro p hp q hq hpq
        have hpF : p ∈ F := (Finset.mem_filter.mp hp).1
        have hqF : q ∈ F := (Finset.mem_filter.mp hq).1
        have h1 := hg p (hcross p hp).1
        have h2 := hg q (hcross q hq).1
        by_contra hne
        rw [hpq] at h1
        exact not_disjoint_of_common h1.1 h2.1 (hNC p hpF q hqF hne)
      have himg : g '' (Alt' : Set (unitInterval × unitInterval)) ⊆ K ∩ S := by
        rintro _ ⟨p, hp, rfl⟩
        have hpF : p ∈ F := (Finset.mem_filter.mp hp).1
        have h1 := hg p (hcross p hp).1
        exact ⟨hK1 p hpF (openSegment_subset_segment ℝ _ _ h1.1),
          openSegment_subset_segment ℝ _ _ h1.2⟩
      calc
        Alt'.card = (g '' (Alt' : Set (unitInterval × unitInterval))).ncard := by
          rw [hinj.ncard_image, Set.ncard_coe_finset]
        _ ≤ (K ∩ S).ncard := Set.ncard_le_ncard himg (hfin.subset hcov)
    · calc
        (K ∩ S).ncard ≤ (({(boundaryPoint x : ℂ), (boundaryPoint y : ℂ)} : Set ℂ) ∪
            g '' (Alt : Set (unitInterval × unitInterval))).ncard :=
          Set.ncard_le_ncard hcov hfin
        _ ≤ ({(boundaryPoint x : ℂ), (boundaryPoint y : ℂ)} : Set ℂ).ncard +
            (g '' (Alt : Set (unitInterval × unitInterval))).ncard := Set.ncard_union_le _ _
        _ ≤ 2 + Alt.card := by
          gcongr
          · exact (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
          · exact (Set.ncard_image_le (Alt.finite_toSet)).trans_eq (Set.ncard_coe_finset _)
        _ = Alt.card + 2 := by ring

end Geometry

/-! ### Subtrees, leaf intervals and graph distances -/

section TreeCombinatorics

open PlaneTree

/-- The size of the fringe subtree at depth-first index `l` (zero outside the tree). -/
private noncomputable def fsize (t : PlaneTree) (l : ℕ) : ℕ :=
  (((t.vertices[l]?).bind t.fringe?).map PlaneTree.size).getD 0

private theorem exists_vertex (t : PlaneTree) {l : ℕ} (hl : l < t.size) :
    ∃ u s, t.vertices[l]? = some u ∧ t.fringe? u = some s ∧ fsize t l = s.size := by
  have hl' : l < t.vertices.length := by rwa [PlaneTree.length_vertices]
  obtain ⟨s, hs⟩ := (PlaneTree.mem_vertices_iff t _).mp (List.getElem_mem hl')
  refine ⟨t.vertices[l], s, List.getElem?_eq_getElem hl', hs, ?_⟩
  simp [fsize, List.getElem?_eq_getElem hl', hs]

private theorem isLevelSuccessor_fsize (t : PlaneTree) {l : ℕ} (hl : l < t.size) :
    IsLevelSuccessor t.increments l (l + fsize t l) ∧ l < l + fsize t l ∧
      l + fsize t l ≤ t.size := by
  obtain ⟨u, s, hi, hs, hf⟩ := exists_vertex t hl
  rw [hf]
  refine ⟨⟨Nat.le_add_right _ _, PlaneTree.lukasiewicz_fringe_end hi hs, ?_⟩,
    by have := PlaneTree.size_pos s; omega, PlaneTree.fringe_end_le_size hi hs⟩
  intro j hij hjm heq
  have hge := PlaneTree.lukasiewicz_ge_at_fringe hi hs hij hjm
  change (t.increments.take j).sum = (t.increments.take l).sum - 1 at heq
  change (t.increments.take l).sum ≤ (t.increments.take j).sum at hge
  omega

private theorem eq_fsize_of_isLevelSuccessor (t : PlaneTree) {l m : ℕ} (hl : l < t.size)
    (h : IsLevelSuccessor t.increments l m) : m = l + fsize t l := by
  obtain ⟨u, s, hi, hs, hf⟩ := exists_vertex t hl
  rw [hf]
  apply le_antisymm
  · by_contra! hm
    exact h.2.2 (l + s.size) (by omega) hm (PlaneTree.lukasiewicz_fringe_end hi hs)
  · by_contra! hm
    have hge := PlaneTree.lukasiewicz_ge_at_fringe hi hs h.1 hm
    have hend := h.2.1
    change (t.increments.take l).sum ≤ (t.increments.take m).sum at hge
    omega

/-- The subtree block of `l` contains the depth-first index `j` exactly when the vertex at `l` is
an ancestor of the vertex at `j`. -/
private theorem mem_block_iff (t : PlaneTree) {l j : ℕ} {w : List ℕ} (hl : l < t.size)
    (hj : t.vertices[j]? = some w) :
    ∃ u, t.vertices[l]? = some u ∧ (u <+: w ↔ l ≤ j ∧ j < l + fsize t l) := by
  obtain ⟨u, s, hi, hs, hf⟩ := exists_vertex t hl
  exact ⟨u, hi, by rw [hf]; exact PlaneTree.isPrefix_iff_dfs_in_fringe hi hj hs⟩

/-- The number of ancestors of a vertex, itself included, is its depth plus one. -/
private theorem card_block (t : PlaneTree) {j : ℕ} {w : List ℕ}
    (hj : t.vertices[j]? = some w) :
    ((Finset.range t.size).filter fun l => l ≤ j ∧ j < l + fsize t l).card = w.length + 1 := by
  have hwv : t.IsVertex w := (PlaneTree.mem_vertices_iff t w).mp (List.mem_of_getElem? hj)
  have hnd := PlaneTree.nodup_vertices t
  have hlen := PlaneTree.length_vertices t
  rw [← Finset.card_range (w.length + 1)]
  apply Finset.card_bij' (fun l _ => ((t.vertices[l]?).getD []).length)
    (fun i _ => t.vertices.idxOf (w.take i))
  · intro l hl
    obtain ⟨hl, hblock⟩ := Finset.mem_filter.mp hl
    obtain ⟨u, hu, hiff⟩ := mem_block_iff t (Finset.mem_range.mp hl) hj
    rw [hu, Option.getD_some]
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hiff.mpr hblock).length_le)
  · intro i hi
    have hi' : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpre : w.take i <+: w := List.take_prefix i w
    obtain ⟨rest, hrest⟩ := hpre
    have hv : t.IsVertex (w.take i) := PlaneTree.IsVertex.prefix (v := rest) (by rw [hrest]; exact hwv)
    have hmem : w.take i ∈ t.vertices := (PlaneTree.mem_vertices_iff t _).mpr hv
    have hidx : t.vertices.idxOf (w.take i) < t.size := by
      rw [← hlen]; exact List.idxOf_lt_length_iff.mpr hmem
    apply Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hidx, ?_⟩
    obtain ⟨u, hu, hiff⟩ := mem_block_iff t hidx hj
    rw [List.getElem?_idxOf hmem] at hu
    cases hu
    exact hiff.mp ⟨rest, hrest⟩
  · intro l hl
    obtain ⟨hl, hblock⟩ := Finset.mem_filter.mp hl
    obtain ⟨u, hu, hiff⟩ := mem_block_iff t (Finset.mem_range.mp hl) hj
    rw [hu, Option.getD_some]
    have hp := hiff.mpr hblock
    rw [List.prefix_iff_eq_take.mp hp |>.symm]
    have hl' : l < t.vertices.length := by rw [hlen]; exact Finset.mem_range.mp hl
    have hget : t.vertices[l] = u := Option.some.inj ((List.getElem?_eq_getElem hl').symm.trans hu)
    rw [← hget]
    exact hnd.idxOf_getElem l hl'
  · intro i hi
    have hi' : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    obtain ⟨rest, hrest⟩ := List.take_prefix i w
    have hv : t.IsVertex (w.take i) := PlaneTree.IsVertex.prefix (v := rest) (by rw [hrest]; exact hwv)
    have hmem : w.take i ∈ t.vertices := (PlaneTree.mem_vertices_iff t _).mpr hv
    rw [List.getElem?_idxOf hmem, Option.getD_some, List.length_take, min_eq_left hi']

/-- The number of common ancestors of two vertices is the depth of their lowest common ancestor
plus one. -/
private theorem card_block_both (t : PlaneTree) {j j' : ℕ} {w w' : List ℕ}
    (hj : t.vertices[j]? = some w) (hj' : t.vertices[j']? = some w') :
    ((Finset.range t.size).filter fun l => (l ≤ j ∧ j < l + fsize t l) ∧
      (l ≤ j' ∧ j' < l + fsize t l)).card = (lca w w').length + 1 := by
  have hwv : t.IsVertex w := (PlaneTree.mem_vertices_iff t w).mp (List.mem_of_getElem? hj)
  have hwv' : t.IsVertex w' := (PlaneTree.mem_vertices_iff t w').mp (List.mem_of_getElem? hj')
  have hcv := PlaneTree.isVertex_lca hwv hwv'
  have hmem : lca w w' ∈ t.vertices := (PlaneTree.mem_vertices_iff t _).mpr hcv
  have hc : t.vertices[t.vertices.idxOf (lca w w')]? = some (lca w w') :=
    List.getElem?_idxOf hmem
  rw [← card_block t hc]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro l hl
  obtain ⟨u, hu, hiff⟩ := mem_block_iff t (Finset.mem_range.mp hl) hj
  obtain ⟨u', hu', hiff'⟩ := mem_block_iff t (Finset.mem_range.mp hl) hj'
  obtain ⟨u'', hu'', hiff''⟩ := mem_block_iff t (Finset.mem_range.mp hl) hc
  rw [hu] at hu'
  rw [hu] at hu''
  cases hu'
  cases hu''
  rw [← hiff, ← hiff', ← hiff'', prefix_lca_iff]

/-- Counting a symmetric difference. -/
private theorem card_filter_xor {α : Type*} (s : Finset α) (P Q : α → Prop) [DecidablePred P]
    [DecidablePred Q] :
    (s.filter fun a => ¬ (P a ↔ Q a)).card + 2 * (s.filter fun a => P a ∧ Q a).card =
      (s.filter P).card + (s.filter Q).card := by
  simp only [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hP : P a <;> by_cases hQ : Q a <;> simp [hP, hQ]

/-- The graph distance as the number of vertices ancestor of exactly one of two vertices. -/
private theorem card_block_xor (t : PlaneTree) {j j' : ℕ} {w w' : List ℕ}
    (hj : t.vertices[j]? = some w) (hj' : t.vertices[j']? = some w') :
    ((Finset.range t.size).filter fun l => ¬ ((l ≤ j ∧ j < l + fsize t l) ↔
      (l ≤ j' ∧ j' < l + fsize t l))).card = graphDist w w' := by
  have h := card_filter_xor (Finset.range t.size) (fun l => l ≤ j ∧ j < l + fsize t l)
    (fun l => l ≤ j' ∧ j' < l + fsize t l)
  rw [card_block t hj, card_block t hj', card_block_both t hj hj'] at h
  have h2 := graphDist_add_two_lca w w'
  omega

/-- A filter bounded by three others. -/
private theorem card_filter_le_three {α : Type*} (s : Finset α) (A B C D : α → Prop)
    [DecidablePred A] [DecidablePred B] [DecidablePred C] [DecidablePred D]
    (h : ∀ a ∈ s, A a → B a ∨ C a ∨ D a) :
    (s.filter A).card ≤ (s.filter B).card + (s.filter C).card + (s.filter D).card := by
  classical
  calc
    (s.filter A).card ≤ (s.filter B ∪ s.filter C ∪ s.filter D).card := by
      apply Finset.card_le_card
      intro a ha
      obtain ⟨has, hA⟩ := Finset.mem_filter.mp ha
      rcases h a has hA with hB | hC | hD
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨has, hB⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨has, hC⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨has, hD⟩)
    _ ≤ (s.filter B ∪ s.filter C).card + (s.filter D).card := Finset.card_union_le _ _
    _ ≤ (s.filter B).card + (s.filter C).card + (s.filter D).card := by
      gcongr
      exact Finset.card_union_le _ _

/-- One step of the leaf counter and of the walk. -/
private theorem leafCount_succ (x : List ℤ) {i : ℕ} (hi : i < x.length) :
    excursionLeafCount x (i + 1) = excursionLeafCount x i + (if x[i] = -1 then 1 else 0) ∧
      (x.take (i + 1)).sum = (x.take i).sum + x[i] := by
  refine ⟨?_, by rw [List.take_succ_eq_append_getElem hi, List.sum_append, List.sum_singleton]⟩
  rw [excursionLeafCount, excursionLeafCount, List.take_succ_eq_append_getElem hi,
    List.count_append, List.count_singleton]
  by_cases h : x[i] = -1 <;> simp [h, beq_iff_eq]

/-- A leaf counter that does not move between two indices forces positive steps there, in a tree
without unary vertices. -/
private theorem walk_increase_of_leafCount_eq (t : PlaneTree) (hnu : 0 ∉ t.increments)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ t.size)
    (heq : excursionLeafCount t.increments a = excursionLeafCount t.increments b) :
    (t.increments.take a).sum + ((b - a : ℕ) : ℤ) ≤ (t.increments.take b).sum := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hblt : b < t.increments.length := by rw [PlaneTree.length_increments]; omega
    obtain ⟨hc, hs⟩ := leafCount_succ t.increments hblt
    have hmono := excursionLeafCount_mono t.increments (show a ≤ b from hab)
    have hmono' := excursionLeafCount_mono t.increments (show b ≤ b + 1 by omega)
    have hbeq : excursionLeafCount t.increments a = excursionLeafCount t.increments b := by
      omega
    have hne : t.increments[b] ≠ -1 := by
      intro h
      have h1 : (if t.increments[b] = -1 then 1 else 0) = 1 := by simp [h]
      rw [h1] at hc
      omega
    have hz : t.increments[b] ≠ 0 := fun h => hnu (h ▸ List.getElem_mem hblt)
    have hge := t.neg_one_le_increment (List.getElem_mem hblt)
    have ih' := ih (by omega) hbeq
    rw [hs]
    push_cast [Nat.sub_add_comm hab]
    have : (1 : ℤ) ≤ t.increments[b] := by omega
    linarith

/-- In a tree without unary vertices, distinct vertices have distinct leaf intervals. -/
private theorem leafInterval_injective (t : PlaneTree) (hnu : 0 ∉ t.increments) {l l' : ℕ}
    (hl : l < t.size) (hl' : l' < t.size)
    (h1 : excursionLeafCount t.increments l = excursionLeafCount t.increments l')
    (h2 : excursionLeafCount t.increments (l + fsize t l) =
      excursionLeafCount t.increments (l' + fsize t l')) : l = l' := by
  have key : ∀ {l l' : ℕ}, l < t.size → l' < t.size → l < l' →
      excursionLeafCount t.increments l = excursionLeafCount t.increments l' →
      excursionLeafCount t.increments (l + fsize t l) =
        excursionLeafCount t.increments (l' + fsize t l') → False := by
    intro l l' hl hl' hll' h1 h2
    obtain ⟨hs, hlm, hm⟩ := isLevelSuccessor_fsize t hl
    obtain ⟨hs', hlm', hm'⟩ := isLevelSuccessor_fsize t hl'
    set m := l + fsize t l
    set m' := l' + fsize t l'
    have hx : ∀ y ∈ t.increments, -1 ≤ y := fun _ hy => t.neg_one_le_increment hy
    have hlt := excursionLeafCount_lt_of_isLevelSuccessor hx hs
    have hlt' := excursionLeafCount_lt_of_isLevelSuccessor hx hs'
    have hl'm : l' < m := by
      by_contra hle
      have := excursionLeafCount_mono t.increments (show m ≤ l' by omega)
      omega
    have hW := walk_increase_of_leafCount_eq t hnu hll'.le (by omega) h1
    have hWm := hs.2.1
    have hWm' := hs'.2.1
    have hm'm : m' < m := by
      by_contra hle
      push Not at hle
      rcases hle.lt_or_eq with hlt2 | heq2
      · obtain ⟨u, s, hi, hsf, hf⟩ := exists_vertex t hl'
        have hge := PlaneTree.lukasiewicz_ge_at_fringe hi hsf (show l' ≤ m by omega)
          (show m < l' + s.size by rw [← hf]; exact hlt2)
        change (t.increments.take l').sum ≤ (t.increments.take m).sum at hge
        omega
      · rw [← heq2] at hWm'
        omega
    have hW2 := walk_increase_of_leafCount_eq t hnu hm'm.le hm h2.symm
    omega
  rcases lt_trichotomy l l' with h | h | h
  · exact (key hl hl' h h1 h2).elim
  · exact h
  · exact (key hl' hl h h1.symm h2.symm).elim

/-- Every leaf number is the leaf count at some depth-first index where the counter jumps. -/
private theorem exists_leaf_index (x : List ℤ) {k : ℕ} (hk : k < x.count (-1)) :
    ∃ j < x.length, excursionLeafCount x j = k ∧ excursionLeafCount x (j + 1) = k + 1 := by
  classical
  have hex : ∃ j, k + 1 ≤ excursionLeafCount x (j + 1) := by
    refine ⟨x.length, ?_⟩
    rw [excursionLeafCount, List.take_of_length_le (by omega)]
    omega
  let j := Nat.find hex
  have hj : k + 1 ≤ excursionLeafCount x (j + 1) := Nat.find_spec hex
  have hjmin : ∀ i < j, ¬ k + 1 ≤ excursionLeafCount x (i + 1) := fun i hi => Nat.find_min hex hi
  have hle : excursionLeafCount x j ≤ k := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [h0]; simp [excursionLeafCount]
    · have := hjmin (j - 1) (by omega)
      rw [show j - 1 + 1 = j by omega] at this
      omega
  have hjlen : j < x.length := by
    by_contra hge
    push Not at hge
    have h1 : excursionLeafCount x j = x.count (-1) := by
      rw [excursionLeafCount, List.take_of_length_le hge]
    omega
  obtain ⟨hc, -⟩ := leafCount_succ x hjlen
  refine ⟨j, hjlen, ?_, ?_⟩ <;> split_ifs at hc <;> omega

/-- The vertices whose leaf interval contains a given leaf number are the ancestors of the
vertex at a jump index of that leaf number. -/
private theorem leafInterval_iff_block (x : List ℤ) {k j l m : ℕ}
    (hj : excursionLeafCount x j = k) (hj1 : excursionLeafCount x (j + 1) = k + 1) :
    (excursionLeafCount x l ≤ k ∧ k < excursionLeafCount x m) ↔ (l ≤ j ∧ j < m) := by
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · by_contra hlt
      have := excursionLeafCount_mono x (show j + 1 ≤ l by omega)
      omega
    · by_contra hle
      have := excursionLeafCount_mono x (show m ≤ j by omega)
      omega
  · rintro ⟨h1, h2⟩
    have := excursionLeafCount_mono x h1
    have := excursionLeafCount_mono x (show j + 1 ≤ m by omega)
    omega

private theorem count_neg_one_increments (t : PlaneTree) :
    t.increments.count (-1) = t.degreeCount 0 := by
  change wordDegreeCount t.increments 0 = t.degreeCount 0
  exact PlaneTree.wordDegreeCount_increments t 0

private theorem leafCount_le_total (x : List ℤ) (i : ℕ) :
    excursionLeafCount x i ≤ x.count (-1) :=
  (List.take_sublist i x).count_le (-1)

/-- The chord intersections of a tree dissection, compared with the leaf intervals of its
vertices. -/
private theorem chordIntersections_tree_bounds (t : PlaneTree) (hnu : 0 ∉ t.increments)
    {x y : unitInterval} (hxy : x < y) (hyx : (y : ℝ) - x < 1) :
    ((Finset.range t.size).filter fun l =>
        (excursionLeafTime t.increments l < x ∧ x < excursionLeafTime t.increments (l + fsize t l) ∧
          excursionLeafTime t.increments (l + fsize t l) < y ∧
          (y : ℝ) - excursionLeafTime t.increments l < 1) ∨
        (x < excursionLeafTime t.increments l ∧ excursionLeafTime t.increments l < y ∧
          y < excursionLeafTime t.increments (l + fsize t l))).card ≤
        chordIntersections (toPlane (treeDissection t)) x y ∧
      chordIntersections (toPlane (treeDissection t)) x y ≤
        ((Finset.range t.size).filter fun l =>
          (excursionLeafTime t.increments l < x ∧
            x < excursionLeafTime t.increments (l + fsize t l) ∧
            excursionLeafTime t.increments (l + fsize t l) < y) ∨
          (x < excursionLeafTime t.increments l ∧ excursionLeafTime t.increments l < y ∧
            y < excursionLeafTime t.increments (l + fsize t l))).card + 2 := by
  classical
  set lt : ℕ → unitInterval := excursionLeafTime t.increments with hltdef
  let φ : ℕ → unitInterval × unitInterval := fun l => (lt l, lt (l + fsize t l))
  let F : Finset (unitInterval × unitInterval) := (Finset.range t.size).image φ
  have hx1 : ∀ y ∈ t.increments, -1 ≤ y := fun _ hy => t.neg_one_le_increment hy
  have hlt1 (i : ℕ) : (lt i : ℝ) < 1 := by
    rw [hltdef, coe_excursionLeafTime, div_lt_one (by positivity)]
    have := leafCount_le_total t.increments i
    have : (excursionLeafCount t.increments i : ℝ) ≤ t.increments.count (-1) := by
      exact_mod_cast this
    linarith
  have hord (l : ℕ) (hl : l < t.size) : lt l < lt (l + fsize t l) := by
    obtain ⟨hs, -, -⟩ := isLevelSuccessor_fsize t hl
    have h := excursionLeafCount_lt_of_isLevelSuccessor hx1 hs
    change (lt l : ℝ) < lt (l + fsize t l)
    rw [hltdef, coe_excursionLeafTime, coe_excursionLeafTime]
    apply div_lt_div_of_pos_right _ (by positivity)
    exact_mod_cast h
  have hwalk (l : ℕ) (hl : l < t.size) : φ l ∈ walkChordRelation t.increments := by
    obtain ⟨hs, hlm, hm⟩ := isLevelSuccessor_fsize t hl
    exact ⟨l, l + fsize t l, hlm, by rw [PlaneTree.length_increments]; exact hm, hs,
      Or.inl rfl⟩
  have hinj : Set.InjOn φ (Finset.range t.size : Set ℕ) := by
    intro l hl l' hl' h
    have hl := Finset.mem_coe.mp hl
    have hl' := Finset.mem_coe.mp hl'
    have h1 : lt l = lt l' := congrArg Prod.fst h
    have h2 : lt (l + fsize t l) = lt (l' + fsize t l') := congrArg Prod.snd h
    have hc := count_neg_one_increments t
    have e1 : excursionLeafCount t.increments l = excursionLeafCount t.increments l' := by
      have := congrArg Subtype.val h1
      simp only [hltdef, coe_excursionLeafTime] at this
      have := (div_left_inj' (by positivity : ((t.increments.count (-1) : ℕ) : ℝ) + 1 ≠ 0)).mp
        this
      exact_mod_cast this
    have e2 : excursionLeafCount t.increments (l + fsize t l) =
        excursionLeafCount t.increments (l' + fsize t l') := by
      have := congrArg Subtype.val h2
      simp only [hltdef, coe_excursionLeafTime] at this
      have := (div_left_inj' (by positivity : ((t.increments.count (-1) : ℕ) : ℝ) + 1 ≠ 0)).mp
        this
      exact_mod_cast this
    exact leafInterval_injective t hnu (Finset.mem_range.mp hl) (Finset.mem_range.mp hl') e1 e2
  have hF : ∀ p ∈ F, p.1 < p.2 ∧ (p.2 : ℝ) < 1 := by
    intro p hp
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨hord l (Finset.mem_range.mp hl), hlt1 _⟩
  have hNC : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → Disjoint (openChord p.1 p.2) (openChord q.1 q.2) := by
    intro p hp q hq hpq
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨l', hl', rfl⟩ := Finset.mem_image.mp hq
    rcases nonCrossingFamily_walkChordRelation_increments t _
      (hwalk l (Finset.mem_range.mp hl)) _ (hwalk l' (Finset.mem_range.mp hl')) with h | h
    · exfalso
      apply hpq
      rcases ConditionedDissection.endpoints_of_chord_eq (hlt1 _) (hlt1 _) (hlt1 _) (hlt1 _)
        (ne_of_lt (hord l (Finset.mem_range.mp hl))) h with h' | h'
      · exact Prod.ext h'.1 h'.2
      · have a1 := hord l (Finset.mem_range.mp hl)
        have a2 := hord l' (Finset.mem_range.mp hl')
        change lt l = lt (l' + fsize t l') ∧ lt (l + fsize t l) = lt l' at h'
        have b1 : lt l < lt l' := by rw [← h'.2]; exact a1
        have b2 : lt l' < lt l := by rw [h'.1]; exact a2
        exact (lt_asymm b1 b2).elim
    · exact h
  have hcoe : (toPlane (treeDissection t) : Set ℂ) =
      Subtype.val '' codedSet (walkChordRelation t.increments) := by
    rw [toPlane, ← walkCompacts_eq_treeDissection, coe_walkCompacts]
  have hK1 : ∀ p ∈ F, segment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ) ⊆
      toPlane (treeDissection t) := by
    intro p hp z hz
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hp
    rw [hcoe]
    refine ⟨⟨z, mem_closedBall_of_mem_segment hz⟩, Or.inr ?_, rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨φ l, hwalk l (Finset.mem_range.mp hl), hz⟩
  have hK2 : toPlane (treeDissection t) ⊆
      {1} ∪ ⋃ p ∈ F, segment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ) := by
    rw [hcoe]
    rintro _ ⟨w, hw, rfl⟩
    rcases hw with hw | hw
    · left
      have hw' : (w : ℂ) ∈ segment ℝ (boundaryPoint 0 : ℂ) (boundaryPoint 0 : ℂ) := hw
      rw [segment_same] at hw'
      rw [Set.mem_singleton_iff.mp hw']
      simp [boundaryPoint]
    · right
      obtain ⟨p, hp, hwp⟩ := Set.mem_iUnion₂.mp hw
      obtain ⟨l, m, hlm, hm, hs, hpeq⟩ := hp
      have hl : l < t.size := by rw [← PlaneTree.length_increments]; omega
      have hmeq := eq_fsize_of_isLevelSuccessor t hl hs
      have hmemF : φ l ∈ F := Finset.mem_image.mpr ⟨l, Finset.mem_range.mpr hl, rfl⟩
      refine Set.mem_iUnion₂.mpr ⟨φ l, hmemF, ?_⟩
      have hwp' : (w : ℂ) ∈ segment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ) := hwp
      rcases hpeq with rfl | rfl
      · simpa only [φ, hmeq] using hwp'
      · rw [segment_symm] at hwp'
        simpa only [φ, hmeq] using hwp'
  obtain ⟨hlow, hupp⟩ := chordIntersections_bounds F hF hNC _ hK1 hK2 hxy hyx
  rw [Finset.filter_image, Finset.card_image_of_injOn
    (hinj.mono (by intro l hl; exact Finset.mem_coe.mpr (Finset.mem_filter.mp hl).1))] at hlow hupp
  exact ⟨hlow, hupp⟩

private theorem chordIntersections_le_one {K : Set ℂ} {a b : ℝ}
    (h : circlePoint a = circlePoint b) : chordIntersections K a b ≤ 1 := by
  unfold chordIntersections
  split_ifs
  · exact zero_le_one
  · rw [h, segment_same]
    exact (Set.ncard_le_ncard Set.inter_subset_right (Set.finite_singleton _)).trans
      (Set.ncard_singleton _).le

private theorem chordIntersections_comm (K : Set ℂ) (a b : ℝ) :
    chordIntersections K a b = chordIntersections K b a := by
  unfold chordIntersections
  rw [segment_symm]

private theorem graphDist_le_add (u v : List ℕ) : graphDist u v ≤ u.length + v.length := by
  have := graphDist_add_two_lca u v
  omega

/-- **The chord count against the graph distance of leaves.** For a tree without unary vertices,
the number of intersection points of the chord `[x, y]` with the tree dissection is, up to `10 M + 2`,
the graph distance between the leaves numbered `kx x` and `kx y`, where `M` bounds the depths of the
first and last leaves and the distances between consecutive leaves. -/
private theorem chordIntersections_graphDist (t : PlaneTree) (hnu : 0 ∉ t.increments)
    (hL : 1 ≤ t.degreeCount 0) (J : ℕ → ℕ)
    (hJ : ∀ k < t.degreeCount 0, J k < t.size ∧ excursionLeafCount t.increments (J k) = k ∧
      excursionLeafCount t.increments (J k + 1) = k + 1)
    (M : ℕ)
    (hM : ∀ k, 1 ≤ k → k < t.degreeCount 0 →
      graphDist (t.vertices.getD (J (k - 1)) []) (t.vertices.getD (J k) []) + 1 ≤ M)
    (hM0 : (t.vertices.getD (J 0) []).length + 1 ≤ M)
    (hML : (t.vertices.getD (J (t.degreeCount 0 - 1)) []).length + 1 ≤ M)
    (x y : unitInterval) :
    chordIntersections (toPlane (treeDissection t)) x y ≤
        graphDist
          (t.vertices.getD (J (min ⌊((t.degreeCount 0 : ℝ) + 1) * x⌋₊ (t.degreeCount 0 - 1))) [])
          (t.vertices.getD (J (min ⌊((t.degreeCount 0 : ℝ) + 1) * y⌋₊ (t.degreeCount 0 - 1))) [])
          + 12 * M + 2 ∧
      graphDist
          (t.vertices.getD (J (min ⌊((t.degreeCount 0 : ℝ) + 1) * x⌋₊ (t.degreeCount 0 - 1))) [])
          (t.vertices.getD (J (min ⌊((t.degreeCount 0 : ℝ) + 1) * y⌋₊ (t.degreeCount 0 - 1))) []) ≤
        chordIntersections (toPlane (treeDissection t)) x y + 12 * M + 2 := by
  classical
  set L := t.degreeCount 0 with hLdef
  set N : ℝ := (L : ℝ) + 1 with hNdef
  have hNpos : 0 < N := by positivity
  let a : ℕ → ℕ := fun l => excursionLeafCount t.increments l
  let b : ℕ → ℕ := fun l => excursionLeafCount t.increments (l + fsize t l)
  let W : ℕ → List ℕ := fun k => t.vertices.getD (J k) []
  let kx : ℝ → ℕ := fun X => min ⌊X⌋₊ (L - 1)
  let R := Finset.range t.size
  have hx1 : ∀ y ∈ t.increments, -1 ≤ y := fun _ hy => t.neg_one_le_increment hy
  have hcount := count_neg_one_increments t
  have hab (l : ℕ) (hl : l ∈ R) : a l < b l ∧ b l ≤ L := by
    obtain ⟨hs, -, -⟩ := isLevelSuccessor_fsize t (Finset.mem_range.mp hl)
    exact ⟨excursionLeafCount_lt_of_isLevelSuccessor hx1 hs,
      (leafCount_le_total _ _).trans_eq hcount⟩
  have hW (k : ℕ) (hk : k < L) : t.vertices[J k]? = some (W k) := by
    have hJk : J k < t.vertices.length := by rw [PlaneTree.length_vertices]; exact (hJ k hk).1
    simp only [W, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hJk, Option.getD_some]
  have hAn (k : ℕ) (hk : k < L) (l : ℕ) :
      (a l ≤ k ∧ k < b l) ↔ (l ≤ J k ∧ J k < l + fsize t l) :=
    leafInterval_iff_block t.increments (hJ k hk).2.1 (hJ k hk).2.2
  have hcardA (k : ℕ) (hk : k < L) : (R.filter fun l => a l ≤ k ∧ k < b l).card = (W k).length + 1 := by
    rw [← card_block t (hW k hk)]
    exact congrArg Finset.card (Finset.filter_congr fun l _ => hAn k hk l)
  have hcardX (k k' : ℕ) (hk : k < L) (hk' : k' < L) :
      (R.filter fun l => ¬ ((a l ≤ k ∧ k < b l) ↔ (a l ≤ k' ∧ k' < b l))).card =
        graphDist (W k) (W k') := by
    rw [← card_block_xor t (hW k hk) (hW k' hk')]
    exact congrArg Finset.card (Finset.filter_congr fun l _ => by rw [hAn k hk l, hAn k' hk' l])
  have hmono {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q] (h : ∀ l ∈ R, P l → Q l) :
      (R.filter P).card ≤ (R.filter Q).card := by
    apply Finset.card_le_card
    intro l hl
    obtain ⟨hlR, hP⟩ := Finset.mem_filter.mp hl
    exact Finset.mem_filter.mpr ⟨hlR, h l hlR hP⟩
  have hB1 (j : ℕ) : (R.filter fun l => a l = j).card ≤ M := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · refine (hmono (Q := fun l => a l ≤ 0 ∧ 0 < b l) fun l hl h => ⟨h.le, by
        have := (hab l hl).1; omega⟩).trans ?_
      rw [hcardA 0 (by omega)]
      exact hM0
    · by_cases hjL : j < L
      · refine (hmono (Q := fun l => ¬ ((a l ≤ j - 1 ∧ j - 1 < b l) ↔ (a l ≤ j ∧ j < b l)))
          fun l hl h => by have := (hab l hl).1; omega).trans ?_
        rw [hcardX (j - 1) j (by omega) hjL]
        exact Nat.le_of_succ_le (hM j hj hjL)
      · refine (hmono (Q := fun _ => False) fun l hl h => by
          have := hab l hl; omega).trans ?_
        simp
  have hB2 (j : ℕ) : (R.filter fun l => b l = j).card ≤ M := by
    by_cases hjL : j < L
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · refine (hmono (Q := fun _ => False) fun l hl h => by
          have := hab l hl; omega).trans ?_
        simp
      · refine (hmono (Q := fun l => ¬ ((a l ≤ j - 1 ∧ j - 1 < b l) ↔ (a l ≤ j ∧ j < b l)))
          fun l hl h => by have := (hab l hl).1; omega).trans ?_
        rw [hcardX (j - 1) j (by omega) hjL]
        exact Nat.le_of_succ_le (hM j hj hjL)
    · by_cases hjL' : j = L
      · subst hjL'
        refine (hmono (Q := fun l => a l ≤ L - 1 ∧ L - 1 < b l) fun l hl h => by
          have := (hab l hl).1; omega).trans ?_
        rw [hcardA (L - 1) (by omega)]
        exact hML
      · refine (hmono (Q := fun _ => False) fun l hl h => by
          have := hab l hl; omega).trans ?_
        simp
  -- comparison of the real position `X` with the leaf number `kx X`
  have hB3 (X : ℝ) (hX0 : 0 ≤ X) :
      (R.filter fun l => ¬ (((a l : ℝ) < X ∧ X < b l) ↔ (a l ≤ kx X ∧ kx X < b l))).card ≤
        3 * M := by
    have h := card_filter_le_three R
      (fun l => ¬ (((a l : ℝ) < X ∧ X < b l) ↔ (a l ≤ kx X ∧ kx X < b l)))
      (fun l => a l = kx X) (fun l => b l = L) (fun l => b l = L) (by
        intro l hl hne
        have hl' := hab l hl
        by_cases hin : (a l : ℝ) < X ∧ X < b l
        · exfalso
          have h1 : a l ≤ ⌊X⌋₊ := Nat.le_floor hin.1.le
          have h2 : ⌊X⌋₊ < b l := (Nat.floor_lt hX0).mpr hin.2
          have h3 : kx X = ⌊X⌋₊ := min_eq_left (by omega)
          exact hne (iff_of_true hin ⟨by omega, by omega⟩)
        · have hAk : a l ≤ kx X ∧ kx X < b l := by
            by_contra hA
            exact hne (iff_of_false hin hA)
          rw [not_and_or, not_lt, not_lt] at hin
          rcases hin with hXa | hbX
          · left
            have h1 : (⌊X⌋₊ : ℝ) ≤ a l := (Nat.floor_le hX0).trans hXa
            have h2 : ⌊X⌋₊ ≤ a l := by exact_mod_cast h1
            have h3 : kx X ≤ ⌊X⌋₊ := min_le_left _ _
            omega
          · right; left
            have h1 : b l ≤ ⌊X⌋₊ := Nat.le_floor hbX
            have h3 : kx X = min ⌊X⌋₊ (L - 1) := rfl
            omega)
    have := hB1 (kx X)
    have := hB2 L
    omega
  have hB4 (X : ℝ) (hX0 : 0 ≤ X) :
      (R.filter fun l => (a l : ℝ) = X ∨ (b l : ℝ) = X ∨ (a l = 0 ∧ X = N)).card ≤ 3 * M := by
    have h := card_filter_le_three R
      (fun l => (a l : ℝ) = X ∨ (b l : ℝ) = X ∨ (a l = 0 ∧ X = N))
      (fun l => a l = ⌊X⌋₊) (fun l => b l = ⌊X⌋₊) (fun l => a l = 0) (by
        intro l _ h
        rcases h with h | h | h
        · left; rw [← h, Nat.floor_natCast]
        · right; left; rw [← h, Nat.floor_natCast]
        · right; right; exact h.1)
    have := hB1 ⌊X⌋₊
    have := hB2 ⌊X⌋₊
    have := hB1 0
    omega
  -- the main case
  have hcoe (l : ℕ) : ((excursionLeafTime t.increments l : unitInterval) : ℝ) =
      (excursionLeafCount t.increments l : ℝ) / N := by
    rw [coe_excursionLeafTime, hcount]
  have hlt_iff (l : ℕ) (z : unitInterval) :
      excursionLeafTime t.increments l < z ↔ (excursionLeafCount t.increments l : ℝ) < N * z := by
    change ((excursionLeafTime t.increments l : unitInterval) : ℝ) < z ↔ _
    rw [hcoe, div_lt_iff₀ hNpos, mul_comm]
  have hgt_iff (l : ℕ) (z : unitInterval) :
      z < excursionLeafTime t.increments l ↔ N * z < (excursionLeafCount t.increments l : ℝ) := by
    change (z : ℝ) < ((excursionLeafTime t.increments l : unitInterval) : ℝ) ↔ _
    rw [hcoe, lt_div_iff₀ hNpos, mul_comm]
  have key : ∀ x y : unitInterval, x ≤ y →
      chordIntersections (toPlane (treeDissection t)) x y ≤
          graphDist (W (kx (N * x))) (W (kx (N * y))) + 12 * M + 2 ∧
        graphDist (W (kx (N * x))) (W (kx (N * y))) ≤
          chordIntersections (toPlane (treeDissection t)) x y + 12 * M + 2 := by
    intro x y hxy
    have hX0 : 0 ≤ N * x := mul_nonneg hNpos.le x.2.1
    have hY0 : 0 ≤ N * y := mul_nonneg hNpos.le y.2.1
    have hkL (z : ℝ) : kx z < L := by
      have : kx z ≤ L - 1 := min_le_right _ _
      omega
    rcases hxy.lt_or_eq with hxy | hxy
    · by_cases hyx : (y : ℝ) - x < 1
      · obtain ⟨hlow, hupp⟩ := chordIntersections_tree_bounds t hnu hxy hyx
        set X := N * x
        set Y := N * y
        have hXY : X < Y := mul_lt_mul_of_pos_left hxy hNpos
        have hYN : Y ≤ N := by
          have := y.2.2
          calc Y = N * y := rfl
            _ ≤ N * 1 := mul_le_mul_of_nonneg_left this hNpos.le
            _ = N := mul_one N
        have hyl (l : ℕ) : ((y : ℝ) - excursionLeafTime t.increments l < 1) ↔
            Y - a l < N := by
          rw [hcoe]
          constructor
          · intro h
            have h' : (y : ℝ) - a l / N < 1 := h
            have : N * ((y : ℝ) - a l / N) < N * 1 := mul_lt_mul_of_pos_left h' hNpos
            rw [mul_sub, mul_div_cancel₀ _ hNpos.ne'] at this
            linarith
          · intro h
            have : N * ((y : ℝ) - a l / N) < N * 1 := by
              rw [mul_sub, mul_div_cancel₀ _ hNpos.ne']
              linarith
            exact lt_of_mul_lt_mul_left this hNpos.le
        have hupp' := hupp.trans (Nat.add_le_add_right (hmono
          (Q := fun l => ((a l : ℝ) < X ∧ X < b l ∧ (b l : ℝ) < Y) ∨
            (X < a l ∧ (a l : ℝ) < Y ∧ Y < b l)) (fun l _ h => by
              simp only [hlt_iff, hgt_iff] at h
              exact h)) 2)
        have hlow' := (hmono
          (P := fun l => ((a l : ℝ) < X ∧ X < b l ∧ (b l : ℝ) < Y ∧ Y - a l < N) ∨
            (X < a l ∧ (a l : ℝ) < Y ∧ Y < b l)) (fun l _ h => by
              simp only [hlt_iff, hgt_iff, hyl]
              exact h)).trans hlow
        clear hlow hupp
        -- weakly alternating chords are separating
        have h1 : (R.filter fun l => ((a l : ℝ) < X ∧ X < b l ∧ (b l : ℝ) < Y) ∨
            (X < a l ∧ (a l : ℝ) < Y ∧ Y < b l)).card ≤
            (R.filter fun l => ¬ (((a l : ℝ) < X ∧ X < b l) ↔ ((a l : ℝ) < Y ∧ Y < b l))).card :=
          hmono fun l _ h => by
            rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
            · intro hiff
              have := (hiff.mp ⟨h1, h2⟩).2
              linarith
            · intro hiff
              have := (hiff.mpr ⟨h2, h3⟩).1
              linarith
        have h2 := card_filter_le_three R
          (fun l => ¬ (((a l : ℝ) < X ∧ X < b l) ↔ ((a l : ℝ) < Y ∧ Y < b l)))
          (fun l => ((a l : ℝ) < X ∧ X < b l ∧ (b l : ℝ) < Y ∧ Y - a l < N) ∨
            (X < a l ∧ (a l : ℝ) < Y ∧ Y < b l))
          (fun l => (a l : ℝ) = X ∨ (b l : ℝ) = X ∨ (a l = 0 ∧ X = N))
          (fun l => (a l : ℝ) = Y ∨ (b l : ℝ) = Y ∨ (a l = 0 ∧ Y = N)) (by
            intro l _ h
            have ha0 : (0 : ℝ) ≤ a l := Nat.cast_nonneg _
            by_cases hX : (a l : ℝ) < X ∧ X < b l
            · have hY : ¬ ((a l : ℝ) < Y ∧ Y < b l) := fun hY => h (iff_of_true hX hY)
              rcases lt_trichotomy (b l : ℝ) Y with hbY | hbY | hbY
              · by_cases hN : Y - a l < N
                · exact Or.inl (Or.inl ⟨hX.1, hX.2, hbY, hN⟩)
                · right; right; right; right
                  constructor
                  · have : (a l : ℝ) ≤ 0 := by linarith
                    exact_mod_cast le_antisymm (by exact_mod_cast this) (Nat.zero_le _)
                  · linarith
              · exact Or.inr (Or.inr (Or.inr (Or.inl hbY)))
              · exact (hY ⟨by linarith [hX.1], hbY⟩).elim
            · have hY : (a l : ℝ) < Y ∧ Y < b l := by
                by_contra hY
                exact h (iff_of_false hX hY)
              rcases lt_trichotomy X (a l : ℝ) with hXa | hXa | hXa
              · exact Or.inl (Or.inr ⟨hXa, hY.1, hY.2⟩)
              · exact Or.inr (Or.inl (Or.inl hXa.symm))
              · exact (hX ⟨hXa, by linarith [hY.2]⟩).elim)
        have h3 := card_filter_le_three R
          (fun l => ¬ (((a l : ℝ) < X ∧ X < b l) ↔ ((a l : ℝ) < Y ∧ Y < b l)))
          (fun l => ¬ ((a l ≤ kx X ∧ kx X < b l) ↔ (a l ≤ kx Y ∧ kx Y < b l)))
          (fun l => ¬ (((a l : ℝ) < X ∧ X < b l) ↔ (a l ≤ kx X ∧ kx X < b l)))
          (fun l => ¬ (((a l : ℝ) < Y ∧ Y < b l) ↔ (a l ≤ kx Y ∧ kx Y < b l))) (by
            intro l _ h
            by_contra hc
            simp only [not_or, not_not] at hc
            exact h (by rw [hc.2.1, hc.2.2]; exact hc.1))
        have h4 := card_filter_le_three R
          (fun l => ¬ ((a l ≤ kx X ∧ kx X < b l) ↔ (a l ≤ kx Y ∧ kx Y < b l)))
          (fun l => ¬ (((a l : ℝ) < X ∧ X < b l) ↔ ((a l : ℝ) < Y ∧ Y < b l)))
          (fun l => ¬ (((a l : ℝ) < X ∧ X < b l) ↔ (a l ≤ kx X ∧ kx X < b l)))
          (fun l => ¬ (((a l : ℝ) < Y ∧ Y < b l) ↔ (a l ≤ kx Y ∧ kx Y < b l))) (by
            intro l _ h
            by_contra hc
            simp only [not_or, not_not] at hc
            exact h (by rw [← hc.2.1, ← hc.2.2]; exact hc.1))
        rw [hcardX _ _ (hkL X) (hkL Y)] at h3 h4
        have h5 := hB3 X hX0
        have h6 := hB3 Y hY0
        have h7 := hB4 X hX0
        have h8 := hB4 Y hY0
        constructor <;> omega
      · -- the chord from `0` to `1`
        have hx0 : (x : ℝ) = 0 := by
          have := x.2.1; have := y.2.2; linarith
        have hy1 : (y : ℝ) = 1 := by
          have := x.2.1; have := y.2.2; linarith
        have hc := chordIntersections_le_one (K := toPlane (treeDissection t))
          (a := x) (b := y) (by
            rw [hx0, hy1]
            simp [circlePoint, Complex.exp_neg, Complex.exp_two_pi_mul_I])
        have hk0 : kx (N * x) = 0 := by simp [kx, hx0]
        have hk1 : kx (N * y) = L - 1 := by
          simp only [kx, hy1, mul_one]
          apply min_eq_right
          have : ⌊N⌋₊ = L + 1 := by
            rw [hNdef, Nat.floor_add_one (Nat.cast_nonneg _), Nat.floor_natCast]
          omega
        have hgd := graphDist_le_add (W 0) (W (L - 1))
        have hM0' : (W 0).length + 1 ≤ M := hM0
        have hML' : (W (L - 1)).length + 1 ≤ M := hML
        rw [hk0, hk1]
        constructor <;> omega
    · subst hxy
      have hc := chordIntersections_le_one (K := toPlane (treeDissection t))
        (a := x) (b := x) rfl
      simp only [graphDist_self]
      constructor <;> omega
  rcases le_total x y with hxy | hxy
  · exact key x y hxy
  · obtain ⟨h1, h2⟩ := key y x hxy
    rw [chordIntersections_comm, graphDist_comm]
    exact ⟨h1, h2⟩

end TreeCombinatorics

/-! ### Contour estimates -/

section ContourEstimates

open PlaneTree

private theorem codingDist_le_of_modulus (g : C(unitInterval, ℝ)) {δ η : ℝ}
    (hmod : ∀ u v : unitInterval, |(u : ℝ) - v| ≤ δ → |g u - g v| ≤ η)
    {a b : unitInterval} (hab : |(a : ℝ) - b| ≤ δ) : Coding.codingDist g a b ≤ 2 * η := by
  obtain ⟨r, hr, hmin⟩ := Coding.exists_intervalMin g a b
  have hr' : |(a : ℝ) - r| ≤ δ ∧ |(b : ℝ) - r| ≤ δ := by
    rcases Set.mem_uIcc.mp hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1' : (a : ℝ) ≤ r := h1
      have h2' : (r : ℝ) ≤ b := h2
      constructor <;> rw [abs_le] at hab ⊢ <;> constructor <;> linarith [hab.1, hab.2]
    · have h1' : (b : ℝ) ≤ r := h1
      have h2' : (r : ℝ) ≤ a := h2
      constructor <;> rw [abs_le] at hab ⊢ <;> constructor <;> linarith [hab.1, hab.2]
  have h1 := (abs_le.mp (hmod a r hr'.1)).2
  have h2 := (abs_le.mp (hmod b r hr'.2)).2
  rw [Coding.codingDist, hmin]
  linarith

private theorem abs_codingDist_sub_le (g : C(unitInterval, ℝ)) (a b a' b' : unitInterval) :
    |Coding.codingDist g a b - Coding.codingDist g a' b'| ≤
      Coding.codingDist g a a' + Coding.codingDist g b b' := by
  have t1 := Coding.codingDist_triangle g a a' b
  have t2 := Coding.codingDist_triangle g a' b' b
  have t3 := Coding.codingDist_triangle g a' a b'
  have t4 := Coding.codingDist_triangle g a b b'
  have c1 := Coding.codingDist_comm g a a'
  have c2 := Coding.codingDist_comm g b b'
  have c3 := Coding.codingDist_comm g a' b
  have c4 := Coding.codingDist_comm g b' b
  rw [abs_le]
  constructor <;> linarith

/-- **The deterministic estimate.** For a tree without unary vertices whose scaled contour has
modulus of continuity `η` at scale `δ`, and whose leaf clock is `δ/4`-accurate, the chord counts
of its dissection are uniformly within `28 η / s + 26` of the contour distance divided by `s`. -/
private theorem chordIntersections_contour_bound (t : PlaneTree) (hnu : 0 ∉ t.increments)
    (hL : 1 ≤ t.degreeCount 0) (hζ : 2 ≤ t.size) {s δ η : ℝ} (hs : 0 < s)
    (hmod : ∀ u v : unitInterval, |(u : ℝ) - v| ≤ δ →
      |(s • t.contourFunction) u - (s • t.contourFunction) v| ≤ η)
    (hρ : leafClockError t.increments + 1 / ((t.size : ℝ) - 1) +
      ‖t.contourFunction‖ / (2 * (t.size : ℝ) - 2) ≤ δ / 4)
    (hN : 2 / ((t.degreeCount 0 : ℝ) + 1) ≤ δ / 4) (x y : unitInterval) :
    |(chordIntersections (toPlane (treeDissection t)) x y : ℝ) -
        1 / s * Coding.codingDist (s • t.contourFunction) x y| ≤ 28 * η / s + 26 := by
  classical
  set L := t.degreeCount 0 with hLdef
  set f := t.contourFunction with hfdef
  set ζ := t.size with hζdef
  have hcount := count_neg_one_increments t
  have hδ : 0 ≤ δ := by
    have : (0 : ℝ) ≤ 2 / ((L : ℝ) + 1) := by positivity
    linarith
  have hη : 0 ≤ η := (abs_nonneg _).trans (hmod x x (by simpa using hδ))
  have hfmod : ∀ u v : unitInterval, |(u : ℝ) - v| ≤ δ → |f u - f v| ≤ η / s := by
    intro u v huv
    have h := hmod u v huv
    simp only [ContinuousMap.smul_apply, smul_eq_mul, ← mul_sub, abs_mul,
      abs_of_pos hs] at h
    rw [le_div_iff₀ hs]
    linarith
  have hdist (u v : unitInterval) :
      Coding.codingDist (s • f) u v = s * Coding.codingDist f u v :=
    Coding.codingDist_smul f s hs.le u v
  -- leaf indices
  have hex : ∀ k, ∃ j, k < L → (j < ζ ∧ excursionLeafCount t.increments j = k ∧
      excursionLeafCount t.increments (j + 1) = k + 1) := by
    intro k
    by_cases hk : k < L
    · obtain ⟨j, hj, h1, h2⟩ := exists_leaf_index t.increments (by rw [hcount]; exact hk)
      exact ⟨j, fun _ => ⟨by rwa [PlaneTree.length_increments] at hj, h1, h2⟩⟩
    · exact ⟨0, fun h => (hk h).elim⟩
  choose J hJ using hex
  let w : ℕ → List ℕ := fun k => t.vertices.getD (J k) []
  have hw (k : ℕ) (hk : k < L) : t.vertices[J k]? = some (w k) := by
    have hJk : J k < t.vertices.length := by
      rw [PlaneTree.length_vertices]; exact (hJ k hk).1
    simp only [w, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hJk, Option.getD_some]
  have hlen : t.contour.length = 2 * (ζ - 1) + 1 := PlaneTree.length_contour t
  -- contour index of the first visit
  have hc (k : ℕ) (hk : k < L) : 2 * J k - (w k).length < t.contour.length := by
    have := (hJ k hk).1
    omega
  have hcR (k : ℕ) (hk : k < L) :
      ((2 * J k - (w k).length : ℕ) : ℝ) = 2 * (J k : ℝ) - (w k).length := by
    have hmem : w k ∈ t.vertices := List.mem_of_getElem? (hw k hk)
    have hv := (PlaneTree.mem_vertices_iff t _).mp hmem
    have hbal := PlaneTree.idxOf_vertexContour_add_length t (w k) hv
    have hidx : t.vertices.idxOf (w k) = J k := by
      have hJk : J k < t.vertices.length := by
        rw [PlaneTree.length_vertices]; exact (hJ k hk).1
      have hget : t.vertices[J k] = w k :=
        Option.some.inj ((List.getElem?_eq_getElem hJk).symm.trans (hw k hk))
      rw [← hget]
      exact (PlaneTree.nodup_vertices t).idxOf_getElem _ hJk
    rw [hidx] at hbal
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  let τ : ℕ → unitInterval := fun k =>
    if hk : k < L then t.contourTime ⟨2 * J k - (w k).length, hc k hk⟩ else 0
  have hτ (k : ℕ) (hk : k < L) : τ k = t.contourTime ⟨2 * J k - (w k).length, hc k hk⟩ := by
    simp only [τ, hk, dite_true]
  have hτval (k : ℕ) (hk : k < L) :
      (τ k : ℝ) = (2 * (J k : ℝ) - (w k).length) / (2 * (ζ : ℝ) - 2) := by
    rw [hτ k hk]
    change (((2 * J k - (w k).length : ℕ) : ℝ) / (max (t.contour.length - 1) 1 : ℕ)) = _
    rw [hlen, hcR k hk]
    have : max (2 * (ζ - 1) + 1 - 1) 1 = 2 * (ζ - 1) := by omega
    rw [this]
    push_cast [Nat.cast_sub (show 1 ≤ ζ by omega)]
    ring
  have hfτ (k : ℕ) (hk : k < L) : f (τ k) = (w k).length := by
    rw [hτ k hk, hfdef, contourFunction_contourTime]
    have h := getElem?_contour_first_visit (hw k hk)
    rw [List.getElem?_eq_getElem (hc k hk)] at h
    exact_mod_cast Option.some.inj h
  have hgd (k k' : ℕ) (hk : k < L) (hk' : k' < L) :
      Coding.codingDist f (τ k) (τ k') = graphDist (w k) (w k') := by
    rw [hτ k hk, hτ k' hk']
    exact ContourCoding.codingDist_first_visits (hw k hk) (hw k' hk') _ _ rfl rfl
  have hwnorm (k : ℕ) (hk : k < L) : ((w k).length : ℝ) ≤ ‖f‖ := by
    rw [← hfτ k hk]
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm (τ k))
  have hζR : (2 : ℝ) ≤ ζ := by exact_mod_cast hζ
  -- leaf times against leaf numbers
  have htime (k : ℕ) (hk : k < L) : |(τ k : ℝ) - k / ((L : ℝ) + 1)| ≤ δ / 4 := by
    have hJk := (hJ k hk).1
    have hJR : (J k : ℝ) < ζ := by exact_mod_cast hJk
    let u : unitInterval := ⟨(J k : ℝ) / ζ, by positivity, (div_le_one (by linarith)).mpr hJR.le⟩
    have hclock := abs_excursionLeafTime_sub_le_leafClockError t.increments u
    have hfl : ⌊(t.increments.length : ℝ) * (u : ℝ)⌋₊ = J k := by
      rw [PlaneTree.length_increments]
      change ⌊(ζ : ℝ) * ((J k : ℝ) / ζ)⌋₊ = J k
      rw [mul_div_cancel₀ _ (by linarith)]
      exact Nat.floor_natCast _
    rw [hfl, coe_excursionLeafTime, hcount, (hJ k hk).2.1] at hclock
    change |(k : ℝ) / ((L : ℝ) + 1) - (J k : ℝ) / ζ| ≤ _ at hclock
    have hw' := hwnorm k hk
    have hwpos : (0 : ℝ) ≤ (w k).length := Nat.cast_nonneg _
    rw [hτval k hk]
    have e1 : (2 * (J k : ℝ) - (w k).length) / (2 * (ζ : ℝ) - 2) - (J k : ℝ) / ζ =
        (J k : ℝ) / (ζ * ((ζ : ℝ) - 1)) - ((w k).length : ℝ) / (2 * (ζ : ℝ) - 2) := by
      have hz0 : (ζ : ℝ) ≠ 0 := by linarith
      have hz1 : (ζ : ℝ) - 1 ≠ 0 := by linarith
      have h2 : 2 * (ζ : ℝ) - 2 = 2 * ((ζ : ℝ) - 1) := by ring
      rw [h2]
      field_simp
      ring
    have e2 : (J k : ℝ) / (ζ * ((ζ : ℝ) - 1)) ≤ 1 / ((ζ : ℝ) - 1) := by
      rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
      nlinarith
    have e3 : ((w k).length : ℝ) / (2 * (ζ : ℝ) - 2) ≤ ‖f‖ / (2 * (ζ : ℝ) - 2) :=
      div_le_div_of_nonneg_right hw' (by linarith)
    have e4 : 0 ≤ (J k : ℝ) / (ζ * ((ζ : ℝ) - 1)) := by
      apply div_nonneg (Nat.cast_nonneg _); nlinarith
    have e5 : 0 ≤ ((w k).length : ℝ) / (2 * (ζ : ℝ) - 2) := div_nonneg hwpos (by linarith)
    have hab : |(2 * (J k : ℝ) - (w k).length) / (2 * (ζ : ℝ) - 2) - (J k : ℝ) / ζ| ≤
        1 / ((ζ : ℝ) - 1) + ‖f‖ / (2 * (ζ : ℝ) - 2) := by
      rw [e1, abs_le]
      constructor <;> linarith
    calc |(2 * (J k : ℝ) - (w k).length) / (2 * (ζ : ℝ) - 2) - k / ((L : ℝ) + 1)|
        ≤ |(2 * (J k : ℝ) - (w k).length) / (2 * (ζ : ℝ) - 2) - (J k : ℝ) / ζ| +
          |(k : ℝ) / ((L : ℝ) + 1) - (J k : ℝ) / ζ| := by
          rw [abs_sub_comm ((k : ℝ) / _)]
          exact abs_sub_le _ _ _
      _ ≤ δ / 4 := by linarith
  have hLpos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  -- the constant `M`
  set M : ℕ := ⌈2 * η / s⌉₊ + 1 with hMdef
  have hMR : (M : ℝ) ≤ 2 * η / s + 2 := by
    rw [hMdef]
    push_cast
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * η / s by positivity)
    linarith
  have hgdM (k k' : ℕ) (hk : k < L) (hk' : k' < L)
      (hkk : |(τ k : ℝ) - τ k'| ≤ δ) : graphDist (w k) (w k') + 1 ≤ M := by
    have h1 := codingDist_le_of_modulus f hfmod hkk
    rw [hgd k k' hk hk'] at h1
    have h2 : graphDist (w k) (w k') ≤ ⌈2 * η / s⌉₊ := by
      have h3 : (graphDist (w k) (w k') : ℝ) ≤ ⌈2 * η / s⌉₊ :=
        le_trans (h1.trans_eq (mul_div_assoc 2 η s).symm) (Nat.le_ceil _)
      exact_mod_cast h3
    omega
  have hlenM (k : ℕ) (hk : k < L) (v : unitInterval) (hfv : f v = 0)
      (hkv : |(τ k : ℝ) - v| ≤ δ) : (w k).length + 1 ≤ M := by
    have h1 := hfmod (τ k) v hkv
    rw [hfτ k hk, hfv, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)] at h1
    have h2 : (w k).length ≤ ⌈2 * η / s⌉₊ := by
      have h3 : ((w k).length : ℝ) ≤ ⌈2 * η / s⌉₊ :=
        le_trans (h1.trans (div_le_div_of_nonneg_right (by linarith) hs.le)) (Nat.le_ceil _)
      exact_mod_cast h3
    omega
  have hkdiff (k : ℕ) (hk1 : 1 ≤ k) (hk : k < L) : |(τ (k - 1) : ℝ) - τ k| ≤ δ := by
    have a1 := htime (k - 1) (by omega)
    have a2 := htime k hk
    have hk' : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; simp
    rw [hk'] at a1
    have hd : (k : ℝ) / ((L : ℝ) + 1) - ((k : ℝ) - 1) / ((L : ℝ) + 1) = 1 / ((L : ℝ) + 1) := by
      field_simp; ring
    have h1N : 1 / ((L : ℝ) + 1) ≤ δ / 2 := by
      have : 1 / ((L : ℝ) + 1) ≤ 2 / ((L : ℝ) + 1) :=
        div_le_div_of_nonneg_right (by norm_num) hLpos.le
      linarith
    have h0N : 0 ≤ 1 / ((L : ℝ) + 1) := by positivity
    rw [abs_le] at a1 a2 ⊢
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have hM : ∀ k, 1 ≤ k → k < L →
      graphDist (t.vertices.getD (J (k - 1)) []) (t.vertices.getD (J k) []) + 1 ≤ M :=
    fun k hk1 hk => hgdM (k - 1) k (by omega) hk (hkdiff k hk1 hk)
  have hM0 : (t.vertices.getD (J 0) []).length + 1 ≤ M := by
    apply hlenM 0 (by omega) 0 (by simp [hfdef])
    have := htime 0 (by omega)
    have h0 : |(τ 0 : ℝ)| ≤ δ / 4 := by simpa using this
    simp only [Set.Icc.coe_zero, sub_zero]
    linarith
  have hML : (t.vertices.getD (J (L - 1)) []).length + 1 ≤ M := by
    apply hlenM (L - 1) (by omega) 1 (by simp [hfdef])
    have a1 := htime (L - 1) (by omega)
    have hk' : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by rw [Nat.cast_sub hL]; simp
    rw [hk'] at a1
    have hd : 1 - ((L : ℝ) - 1) / ((L : ℝ) + 1) = 2 / ((L : ℝ) + 1) := by
      field_simp; ring
    simp only [Set.Icc.coe_one]
    have h0N : 0 ≤ 2 / ((L : ℝ) + 1) := by positivity
    rw [abs_le] at a1 ⊢
    constructor <;> linarith [a1.1, a1.2]
  obtain ⟨hI1, hI2⟩ := chordIntersections_graphDist t hnu hL J hJ M hM hM0 hML x y
  -- the leaf associated with a time
  have hkx (z : unitInterval) :
      let k := min ⌊((L : ℝ) + 1) * z⌋₊ (L - 1)
      k < L ∧ |(τ k : ℝ) - z| ≤ δ / 2 := by
    intro k
    have hkL : k < L := by
      have : k ≤ L - 1 := min_le_right _ _
      omega
    refine ⟨hkL, ?_⟩
    have a1 := htime k hkL
    have hz0 : 0 ≤ ((L : ℝ) + 1) * z := mul_nonneg hLpos.le z.2.1
    have hz1 : ((L : ℝ) + 1) * z ≤ (L : ℝ) + 1 := by
      have := z.2.2; nlinarith
    have hkz : |(k : ℝ) - ((L : ℝ) + 1) * z| ≤ 2 := by
      have hfl := Nat.floor_le hz0
      have hfl2 := Nat.lt_floor_add_one (((L : ℝ) + 1) * z)
      rcases le_total ⌊((L : ℝ) + 1) * z⌋₊ (L - 1) with h | h
      · have : k = ⌊((L : ℝ) + 1) * z⌋₊ := min_eq_left h
        rw [this, abs_le]
        constructor <;> linarith
      · have : k = L - 1 := min_eq_right h
        have hL1 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by rw [Nat.cast_sub hL]; simp
        have hle : ((L - 1 : ℕ) : ℝ) ≤ ⌊((L : ℝ) + 1) * z⌋₊ := by exact_mod_cast h
        rw [this, abs_le, hL1]
        rw [hL1] at hle
        constructor <;> linarith
    have hkz' : |(k : ℝ) / ((L : ℝ) + 1) - z| ≤ 2 / ((L : ℝ) + 1) := by
      have : (k : ℝ) / ((L : ℝ) + 1) - z = ((k : ℝ) - ((L : ℝ) + 1) * z) / ((L : ℝ) + 1) := by
        field_simp
      rw [this, abs_div, abs_of_pos hLpos]
      exact div_le_div_of_nonneg_right hkz hLpos.le
    calc |(τ k : ℝ) - z| ≤ |(τ k : ℝ) - k / ((L : ℝ) + 1)| + |(k : ℝ) / ((L : ℝ) + 1) - z| :=
          abs_sub_le _ _ _
      _ ≤ δ / 2 := by linarith
  obtain ⟨hkxL, hkxτ⟩ := hkx x
  obtain ⟨hkyL, hkyτ⟩ := hkx y
  set kx := min ⌊((L : ℝ) + 1) * x⌋₊ (L - 1)
  set ky := min ⌊((L : ℝ) + 1) * y⌋₊ (L - 1)
  have hgdxy := hgd kx ky hkxL hkyL
  have hcomp := abs_codingDist_sub_le f (τ kx) (τ ky) x y
  have hd1 := codingDist_le_of_modulus f hfmod (a := τ kx) (b := x) (by linarith)
  have hd2 := codingDist_le_of_modulus f hfmod (a := τ ky) (b := y) (by linarith)
  rw [hdist, ← mul_assoc, one_div_mul_cancel hs.ne', one_mul]
  have hI1R : (chordIntersections (toPlane (treeDissection t)) x y : ℝ) ≤
      graphDist (w kx) (w ky) + 12 * M + 2 := by exact_mod_cast hI1
  have hI2R : (graphDist (w kx) (w ky) : ℝ) ≤
      chordIntersections (toPlane (treeDissection t)) x y + 12 * M + 2 := by exact_mod_cast hI2
  rw [hgdxy] at hcomp
  have h4 : 4 * (η / s) = 4 * η / s := by ring
  have h28 : 28 * η / s + 26 = 12 * (2 * η / s + 2) + 2 + 4 * η / s := by ring
  rw [abs_le] at hcomp ⊢
  constructor <;> nlinarith [hcomp.1, hcomp.2, hMR]

private theorem codingDist_le_norm (g : C(unitInterval, ℝ)) (u v : unitInterval) :
    Coding.codingDist g u v ≤ 4 * ‖g‖ := by
  obtain ⟨r, -, hmin⟩ := Coding.exists_intervalMin g u v
  have hu := (abs_le.mp (by simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm u)).2
  have hv := (abs_le.mp (by simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm v)).2
  have hr := (abs_le.mp (by simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm r)).1
  rw [Coding.codingDist, hmin]
  linarith

private theorem degreeCount_le_size (t : PlaneTree) : t.degreeCount 0 ≤ t.size := by
  have h := count_neg_one_increments t
  rw [← h, ← PlaneTree.length_increments]
  exact List.count_le_length

/-- **The almost sure limit, sample by sample.** Along a sequence of trees without unary vertices
with `n + 2` leaves, if the scaled contours converge uniformly, the leaf clocks are uniformly
accurate and the scales behave as stated, the normalized chord counts converge uniformly to `c`
times the coded distance of the limit. -/
private theorem tendsto_sup_of_contour (t : ℕ → PlaneTree) (Y : C(unitInterval, ℝ)) (s : ℕ → ℝ)
    {c : ℝ} (hc : 0 ≤ c)
    (hgood : ∀ n, 0 ∉ (t n).increments ∧ (t n).degreeCount 0 = n + 2)
    (hs : ∀ n, 0 < s n)
    (hZ : Tendsto (fun n => s n • (t n).contourFunction) atTop (𝓝 Y))
    (hE : Tendsto (fun n => leafClockError (t n).increments) atTop (𝓝 0))
    (hsζ : Tendsto (fun n => s n * (2 * ((t n).size : ℝ) - 2)) atTop atTop)
    (hR : Tendsto (fun n : ℕ => 1 / (s n * Real.sqrt ((n : ℝ) + 2))) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => ⨆ p : unitInterval × unitInterval,
      |(chordIntersections (toPlane (treeDissection (t n))) p.1 p.2 : ℝ) /
          Real.sqrt ((n : ℝ) + 2) - c * Coding.codingDist Y p.1 p.2|) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- choice of `η` and `δ`
  set η : ℝ := ε / (200 * (c + 1)) with hηdef
  have hη : 0 < η := by positivity
  have huc := CompactSpace.uniformContinuous_of_continuous Y.continuous
  obtain ⟨δ₀, hδ₀, hδ₀Y⟩ := Metric.uniformContinuous_iff.mp huc (η / 2) (by positivity)
  set δ : ℝ := δ₀ / 2 with hδdef
  have hδ : 0 < δ := by positivity
  -- eventual estimates
  have hZnorm : Tendsto (fun n => ‖s n • (t n).contourFunction - Y‖) atTop (𝓝 0) := by
    simpa only [dist_eq_norm] using (tendsto_iff_dist_tendsto_zero.mp hZ)
  have e1 : ∀ᶠ n in atTop, ‖s n • (t n).contourFunction - Y‖ <
      min (η / 4) (ε / (40 * (c + 1))) :=
    (tendsto_order.mp hZnorm).2 _ (by positivity)
  have hζtop : Tendsto (fun n : ℕ => ((t n).size : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) (tendsto_natCast_atTop_atTop.atTop_add
      (tendsto_const_nhds (x := (2 : ℝ))))
    have := degreeCount_le_size (t n)
    rw [(hgood n).2] at this
    exact_mod_cast this
  have hinv : Tendsto (fun n : ℕ => 1 / (((t n).size : ℝ) - 1)) atTop (𝓝 0) := by
    have h := (tendsto_atTop_add_const_right _ (-1) hζtop).inv_tendsto_atTop
    refine h.congr (fun n => ?_)
    simp [sub_eq_add_neg]
  have hnormbd : Tendsto (fun n => ‖s n • (t n).contourFunction‖) atTop (𝓝 ‖Y‖) :=
    (continuous_norm.tendsto _).comp hZ
  have hratio : Tendsto (fun n => ‖s n • (t n).contourFunction‖ /
      (s n * (2 * ((t n).size : ℝ) - 2))) atTop (𝓝 0) := by
    have := hnormbd.mul hsζ.inv_tendsto_atTop
    rw [mul_zero] at this
    refine this.congr (fun n => ?_)
    simp [div_eq_mul_inv]
  have hsum : Tendsto (fun n => leafClockError (t n).increments + 1 / (((t n).size : ℝ) - 1) +
      ‖s n • (t n).contourFunction‖ / (s n * (2 * ((t n).size : ℝ) - 2))) atTop (𝓝 0) := by
    simpa using (hE.add hinv).add hratio
  have e2 : ∀ᶠ n in atTop, leafClockError (t n).increments + 1 / (((t n).size : ℝ) - 1) +
      ‖s n • (t n).contourFunction‖ / (s n * (2 * ((t n).size : ℝ) - 2)) < δ / 4 :=
    (tendsto_order.mp hsum).2 _ (by positivity)
  have hN0 : Tendsto (fun n : ℕ => 2 / (((n + 2 : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    exact tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp
      (tendsto_add_atTop_nat 2))
  have e3 : ∀ᶠ n : ℕ in atTop, 2 / (((n + 2 : ℕ) : ℝ) + 1) < δ / 4 :=
    (tendsto_order.mp hN0).2 _ (by positivity)
  have hsqrt_top : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) + 2)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hsq : Tendsto (fun n : ℕ => 26 / Real.sqrt ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt_top
  have e4 : ∀ᶠ n : ℕ in atTop, 26 / Real.sqrt ((n : ℝ) + 2) < ε / 10 :=
    (tendsto_order.mp hsq).2 _ (by positivity)
  have hRc : Tendsto (fun n : ℕ => |1 / (s n * Real.sqrt ((n : ℝ) + 2)) - c|) atTop (𝓝 0) := by
    have := (hR.sub (tendsto_const_nhds (x := c))).abs
    rwa [sub_self, abs_zero] at this
  have e6 : ∀ᶠ n in atTop, ‖s n • (t n).contourFunction - Y‖ < 1 :=
    (tendsto_order.mp hZnorm).2 _ one_pos
  have e5 : ∀ᶠ n : ℕ in atTop, |1 / (s n * Real.sqrt ((n : ℝ) + 2)) - c| <
      min 1 (ε / (40 * (‖Y‖ + 1))) :=
    (tendsto_order.mp hRc).2 _ (by positivity)
  filter_upwards [e1, e2, e3, e4, e5, e6] with n h1 h2 h3 h4 h5 h6
  set Z := s n • (t n).contourFunction
  set R := 1 / (s n * Real.sqrt ((n : ℝ) + 2))
  have hsn := hs n
  have hsqrt : 0 < Real.sqrt ((n : ℝ) + 2) := Real.sqrt_pos.mpr (by positivity)
  have hZY : ‖Z - Y‖ < η / 4 := lt_of_lt_of_le h1 (min_le_left _ _)
  have hZY' : ‖Z - Y‖ < ε / (40 * (c + 1)) := lt_of_lt_of_le h1 (min_le_right _ _)
  have hR1 : R ≤ c + 1 := by
    have := (abs_lt.mp (lt_of_lt_of_le h5 (min_le_left _ _))).2
    linarith
  have hR0 : 0 ≤ R := by positivity
  have hRc' : |R - c| < ε / (40 * (‖Y‖ + 1)) := lt_of_lt_of_le h5 (min_le_right _ _)
  -- modulus of continuity of `Z`
  have hmod : ∀ u v : unitInterval, |(u : ℝ) - v| ≤ δ →
      |(s n • (t n).contourFunction) u - (s n • (t n).contourFunction) v| ≤ η := by
    intro u v huv
    have hdist : dist u v < δ₀ := by
      rw [Subtype.dist_eq, Real.dist_eq]; linarith
    have hY := hδ₀Y hdist
    rw [Real.dist_eq] at hY
    have hu : |Z u - Y u| ≤ ‖Z - Y‖ := by
      simpa only [ContinuousMap.sub_apply, Real.norm_eq_abs] using (Z - Y).norm_coe_le_norm u
    have hv : |Z v - Y v| ≤ ‖Z - Y‖ := by
      simpa only [ContinuousMap.sub_apply, Real.norm_eq_abs] using (Z - Y).norm_coe_le_norm v
    change |Z u - Z v| ≤ η
    rw [abs_lt] at hY
    rw [abs_le] at hu hv ⊢
    constructor <;> linarith [hY.1, hY.2, hu.1, hu.2, hv.1, hv.2]
  have hL : (t n).degreeCount 0 = n + 2 := (hgood n).2
  have hζ2 : 2 ≤ (t n).size := by
    have := degreeCount_le_size (t n); omega
  have hρ : leafClockError (t n).increments + 1 / (((t n).size : ℝ) - 1) +
      ‖(t n).contourFunction‖ / (2 * ((t n).size : ℝ) - 2) ≤ δ / 4 := by
    have hZn : ‖Z‖ = s n * ‖(t n).contourFunction‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsn]
    have : ‖(t n).contourFunction‖ / (2 * ((t n).size : ℝ) - 2) =
        ‖Z‖ / (s n * (2 * ((t n).size : ℝ) - 2)) := by
      rw [hZn, mul_div_mul_left _ _ hsn.ne']
    rw [this]
    exact h2.le
  have hN : 2 / (((t n).degreeCount 0 : ℝ) + 1) ≤ δ / 4 := by
    rw [hL]; exact h3.le
  have hbound := chordIntersections_contour_bound (t n) (hgood n).1 (by omega) hζ2 hsn hmod hρ hN
  -- the supremum
  have hpt : ∀ p : unitInterval × unitInterval,
      |(chordIntersections (toPlane (treeDissection (t n))) p.1 p.2 : ℝ) /
          Real.sqrt ((n : ℝ) + 2) - c * Coding.codingDist Y p.1 p.2| ≤ 4 * ε / 5 := by
    intro p
    set I := (chordIntersections (toPlane (treeDissection (t n))) p.1 p.2 : ℝ)
    have hb := hbound p.1 p.2
    have hdZ := codingDist_le_norm Z p.1 p.2
    have hdZ0 := Coding.codingDist_nonneg Z p.1 p.2
    have hZnorm : ‖Z‖ ≤ ‖Y‖ + 1 := by
      have := norm_le_insert' Z Y
      linarith [norm_sub_rev Z Y]
    have hYZ := Coding.abs_codingDist_sub_le_norm Z Y p.1 p.2
    have e_a : |I / Real.sqrt ((n : ℝ) + 2) - R * Coding.codingDist Z p.1 p.2| ≤
        28 * η * R + 26 / Real.sqrt ((n : ℝ) + 2) := by
      have : I / Real.sqrt ((n : ℝ) + 2) - R * Coding.codingDist Z p.1 p.2 =
          (I - 1 / s n * Coding.codingDist Z p.1 p.2) / Real.sqrt ((n : ℝ) + 2) := by
        simp only [R]
        field_simp
      rw [this, abs_div, abs_of_pos hsqrt, div_le_iff₀ hsqrt]
      have : (28 * η * R + 26 / Real.sqrt ((n : ℝ) + 2)) * Real.sqrt ((n : ℝ) + 2) =
          28 * η / s n + 26 := by
        simp only [R]
        field_simp
      rw [this]
      exact hb
    have e_b : |R * Coding.codingDist Z p.1 p.2 - c * Coding.codingDist Y p.1 p.2| ≤
        |R - c| * (4 * (‖Y‖ + 1)) + c * (4 * ‖Z - Y‖) := by
      have : R * Coding.codingDist Z p.1 p.2 - c * Coding.codingDist Y p.1 p.2 =
          (R - c) * Coding.codingDist Z p.1 p.2 +
            c * (Coding.codingDist Z p.1 p.2 - Coding.codingDist Y p.1 p.2) := by ring
      rw [this]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg hdZ0]
        exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      · rw [abs_mul, abs_of_nonneg hc]
        exact mul_le_mul_of_nonneg_left hYZ hc
    have f1 : 28 * η * R ≤ ε / 5 := by
      have : 28 * η * R ≤ 28 * η * (c + 1) := by
        exact mul_le_mul_of_nonneg_left hR1 (by positivity)
      have h' : 28 * η * (c + 1) = 28 * ε / 200 := by
        rw [hηdef]; field_simp
      linarith
    have f2 : |R - c| * (4 * (‖Y‖ + 1)) ≤ ε / 10 := by
      have := mul_le_mul_of_nonneg_right hRc'.le (show 0 ≤ 4 * (‖Y‖ + 1) by positivity)
      have h' : ε / (40 * (‖Y‖ + 1)) * (4 * (‖Y‖ + 1)) = ε / 10 := by
        field_simp; ring
      linarith
    have f3 : c * (4 * ‖Z - Y‖) ≤ ε / 10 := by
      have : c * (4 * ‖Z - Y‖) ≤ (c + 1) * (4 * (ε / (40 * (c + 1)))) := by
        apply mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
      have h' : (c + 1) * (4 * (ε / (40 * (c + 1)))) = ε / 10 := by
        field_simp; ring
      linarith
    calc |I / Real.sqrt ((n : ℝ) + 2) - c * Coding.codingDist Y p.1 p.2|
        ≤ |I / Real.sqrt ((n : ℝ) + 2) - R * Coding.codingDist Z p.1 p.2| +
          |R * Coding.codingDist Z p.1 p.2 - c * Coding.codingDist Y p.1 p.2| :=
          abs_sub_le _ _ _
      _ ≤ 4 * ε / 5 := by linarith
  have hsup : (⨆ p : unitInterval × unitInterval,
      |(chordIntersections (toPlane (treeDissection (t n))) p.1 p.2 : ℝ) /
          Real.sqrt ((n : ℝ) + 2) - c * Coding.codingDist Y p.1 p.2|) ≤ 4 * ε / 5 :=
    ciSup_le hpt
  have hsup0 : 0 ≤ (⨆ p : unitInterval × unitInterval,
      |(chordIntersections (toPlane (treeDissection (t n))) p.1 p.2 : ℝ) /
          Real.sqrt ((n : ℝ) + 2) - c * Coding.codingDist Y p.1 p.2|) :=
    (abs_nonneg _).trans (le_ciSup ⟨4 * ε / 5, by rintro _ ⟨p, rfl⟩; exact hpt p⟩
      ((0, 0) : unitInterval × unitInterval))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup0]
  linarith

end ContourEstimates

/-- The frozen coding distance agrees with the library's coding distance. -/
private theorem excursionDistance_eq_codingDist (f : C(unitInterval, ℝ))
    (s t : unitInterval) :
    excursionDistance f s t = BGW.ContinuumTrees.Coding.codingDist f s t := by
  rfl

/-- Conditional proof of Remark 2.4. The hypothesis is a coupling of the trees of the dissections
(no unary vertex, `n + 2` leaves) with a normalized excursion `e` such that, almost surely, the
contours scaled by `s n` converge uniformly to `√2 e`, the leaf clocks are uniformly accurate,
`s n (2ζ - 2) → ∞` and `1/(s n √(n+2)) → (3√2 - 4)^{-1/2}/√2`. The geometry of the chord
intersections (Section 2) is proved here, unconditionally. -/
theorem main_of
    (h : ∃ (T : ℕ → unitInterval → PlaneTree) (e : unitInterval → C(unitInterval, ℝ))
      (s : ℕ → unitInterval → ℝ),
      (∀ n, Measure.map (fun ω => treeDissection (T n ω)) (volume : Measure unitInterval) =
        (uniformDissectionLaw (n + 2) : Measure (NonemptyCompacts ClosedDisk))) ∧
      Measure.map e (volume : Measure unitInterval) =
        (BGW.ContinuumTrees.StandardBrownianExcursion.law : Measure C(unitInterval, ℝ)) ∧
      ∀ᵐ ω ∂(volume : Measure unitInterval),
        (∀ n, 0 ∉ (T n ω).increments ∧ (T n ω).degreeCount 0 = n + 2) ∧ (∀ n, 0 < s n ω) ∧
        Tendsto (fun n => s n ω • (T n ω).contourFunction) atTop (𝓝 (Real.sqrt 2 • e ω)) ∧
        Tendsto (fun n => leafClockError (T n ω).increments) atTop (𝓝 0) ∧
        Tendsto (fun n => s n ω * (2 * ((T n ω).size : ℝ) - 2)) atTop atTop ∧
        Tendsto (fun n : ℕ => 1 / (s n ω * Real.sqrt ((n : ℝ) + 2))) atTop
          (𝓝 (1 / Real.sqrt (3 * Real.sqrt 2 - 4) / Real.sqrt 2))) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (K : ℕ → Ω → NonemptyCompacts ClosedDisk) (e : Ω → C(unitInterval, ℝ)),
      (∀ n, P.map (K n) = (uniformDissectionLaw n : Measure (NonemptyCompacts ClosedDisk))) ∧
        P.map e = (BGW.ContinuumTrees.StandardBrownianExcursion.law :
          Measure C(unitInterval, ℝ)) ∧
        ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => ⨆ p : unitInterval × unitInterval,
          |(chordIntersections (toPlane (K n ω)) p.1 p.2 : ℝ) / Real.sqrt n -
            1 / Real.sqrt (3 * Real.sqrt 2 - 4) * excursionDistance (e ω) p.1 p.2|)
          atTop (𝓝 0) := by
  obtain ⟨T, e, s, hlaw, he, hae⟩ := h
  choose U _ hUlaw using fun n =>
    MeasureTheory.Measure.exists_measurable_map_eq
      (uniformDissectionLaw n : Measure (NonemptyCompacts ClosedDisk))
  let K : ℕ → unitInterval → NonemptyCompacts ClosedDisk := fun n ω =>
    if 2 ≤ n then treeDissection (T (n - 2) ω) else U n ω
  have hKlaw (n : ℕ) : Measure.map (K n) (volume : Measure unitInterval) =
      (uniformDissectionLaw n : Measure (NonemptyCompacts ClosedDisk)) := by
    by_cases hn : 2 ≤ n
    · have hK : K n = fun ω => treeDissection (T (n - 2) ω) := by
        funext ω
        simp [K, hn]
      rw [hK, hlaw (n - 2), Nat.sub_add_cancel hn]
    · have hK : K n = U n := by
        funext ω
        simp [K, hn]
      rw [hK, hUlaw n]
  refine ⟨unitInterval, inferInstance, volume, inferInstance, K, e, hKlaw, he, ?_⟩
  filter_upwards [hae] with ω hω
  obtain ⟨hgood, hs, hZ, hE, hsζ, hR⟩ := hω
  have hc : 0 ≤ 1 / Real.sqrt (3 * Real.sqrt 2 - 4) / Real.sqrt 2 := by positivity
  have hmain := tendsto_sup_of_contour (fun n => T n ω) (Real.sqrt 2 • e ω) (fun n => s n ω)
    hc hgood hs hZ hE hsζ hR
  have hconv (p : unitInterval × unitInterval) :
      1 / Real.sqrt (3 * Real.sqrt 2 - 4) / Real.sqrt 2 *
          Coding.codingDist (Real.sqrt 2 • e ω) p.1 p.2 =
        1 / Real.sqrt (3 * Real.sqrt 2 - 4) * excursionDistance (e ω) p.1 p.2 := by
    rw [Coding.codingDist_smul _ _ (Real.sqrt_nonneg 2), excursionDistance_eq_codingDist]
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
  simp only [hconv] at hmain
  apply (tendsto_add_atTop_iff_nat 2).1
  refine hmain.congr (fun n => ?_)
  have hK : K (n + 2) ω = treeDissection (T n ω) := by simp [K]
  simp only [hK, Nat.cast_add, Nat.cast_ofNat]

/-! ### Constants of the offspring law `μ` -/

section Constants

-- Copied from Lemma1_5 (private there).
private theorem r24sqrt_two_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)

-- Copied from Lemma1_5 (private there).
private theorem r24sqrt_two_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

-- Copied from Lemma1_5 (private there).
private theorem r24one_lt_sqrt_two : 1 < Real.sqrt 2 := by
  nlinarith [r24sqrt_two_sq, r24sqrt_two_pos]

-- Copied from Lemma1_5 (private there).
private theorem r24sqrt_two_lt_two : Real.sqrt 2 < 2 := by
  nlinarith [r24sqrt_two_sq, r24sqrt_two_pos]

-- Copied from Lemma1_5 (private there).
private theorem r24mu_zero_toReal : (mu 0).toReal = 2 - Real.sqrt 2 := by
  have hc := geometricTailCriticalParam_mem
  have hnonneg : 0 ≤ (1 - 2 * geometricTailCriticalParam) /
      (1 - geometricTailCriticalParam) := by
    apply div_nonneg <;> dsimp [geometricTailCriticalParam] at * <;> linarith [hc.2]
  rw [mu, geometricTailCriticalOffspring, geometricTailOffspring_zero,
    ENNReal.toReal_ofReal hnonneg]
  dsimp [geometricTailCriticalParam]
  have hs := r24sqrt_two_pos.ne'
  field_simp
  ring

-- Copied from Lemma1_5 (private there).
private theorem r24mu_critical : IsCritical mu := by
  simpa only [mu] using isCritical_geometricTailCriticalOffspring

-- Copied from Lemma1_5 (private there).
private theorem r24mu_memLp : MemLp (fun j : ℕ => (j : ℝ)) 2 mu.toMeasure := by
  simpa only [mu] using memLp_geometricTailCriticalOffspring

-- Copied from Lemma1_5 (private there).
private theorem r24geometricTail_secondMoment {c : ℝ} (hc : c ∈ Set.Ioo 0 (1 / 2 : ℝ)) :
    ∑' j : ℕ, (j : ℝ) ^ 2 * (geometricTailOffspring hc j).toReal =
      c * (c * (1 + c) / (1 - c) ^ 3 + 4 * (c / (1 - c) ^ 2) +
        4 * (1 - c)⁻¹) := by
  let f : ℕ → ℝ := fun k => (k : ℝ) ^ 2 * (geometricTailOffspring hc k).toReal
  have hc0 : 0 ≤ c := hc.1.le
  have hc1 : c < 1 := by linarith [hc.2]
  have hcNorm : ‖c‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hc0]; exact hc1
  have h2 : HasSum (fun k : ℕ => (k : ℝ) ^ 2 * c ^ k)
      (c * (1 + c) / (1 - c) ^ 3) := hasSum_sq_mul_geometric_of_norm_lt_one hcNorm
  have h1 : HasSum (fun k : ℕ => (k : ℝ) * c ^ k) (c / (1 - c) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hcNorm
  have h0 : HasSum (fun k : ℕ => c ^ k) (1 - c)⁻¹ :=
    hasSum_geometric_of_norm_lt_one hcNorm
  have htail : HasSum (fun k : ℕ => f (k + 2))
      (c * (c * (1 + c) / (1 - c) ^ 3 + 4 * (c / (1 - c) ^ 2) +
        4 * (1 - c)⁻¹)) := by
    have h := h2.add ((h1.mul_left 4).add (h0.mul_left 4))
    have h' := h.mul_left c
    convert h' using 1
    · funext k
      simp only [f, geometricTailOffspring_add_two, ENNReal.toReal_ofReal (pow_nonneg hc0 _)]
      push_cast
      ring
    · ring
  have hsum : HasSum f
      (c * (c * (1 + c) / (1 - c) ^ 3 + 4 * (c / (1 - c) ^ 2) +
        4 * (1 - c)⁻¹) + ∑ k ∈ Finset.range 2, f k) :=
    (hasSum_nat_add_iff 2).1 htail
  rw [show ∑ k ∈ Finset.range 2, f k = 0 by
      norm_num [f, Finset.sum_range_succ, geometricTailOffspring_one], add_zero] at hsum
  exact hsum.tsum_eq

-- Copied from Lemma1_5 (private there).
private theorem r24mu_offspring_secondMoment :
    ∑' j : ℕ, (j : ℝ) ^ 2 * (mu j).toReal = 4 * Real.sqrt 2 - 3 := by
  rw [mu, geometricTailCriticalOffspring, r24geometricTail_secondMoment]
  dsimp [geometricTailCriticalParam]
  have hs := r24sqrt_two_pos.ne'
  have hinv : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    field_simp
    nlinarith [r24sqrt_two_sq]
  rw [hinv]
  have hs3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    calc
      Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
      _ = 2 * Real.sqrt 2 := by rw [r24sqrt_two_sq]
  have hs4 : Real.sqrt 2 ^ 4 = 4 := by nlinarith [r24sqrt_two_sq]
  field_simp
  ring_nf
  nlinarith [r24sqrt_two_sq, hs3, hs4]

-- Copied from Lemma1_5 (private there).
private theorem r24mu_offspring_integral_secondMoment :
    ∫ j : ℕ, (j : ℝ) ^ 2 ∂mu.toMeasure = 4 * Real.sqrt 2 - 3 := by
  have hfin : Integrable (fun j : ℕ => (j : ℝ) ^ 2) mu.toMeasure := r24mu_memLp.integrable_sq
  rw [integral_countable hfin]
  simp_rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    smul_eq_mul]
  rw [show (∑' j : ℕ, (mu j).toReal * (j : ℝ) ^ 2) =
      ∑' j : ℕ, (j : ℝ) ^ 2 * (mu j).toReal by
    apply tsum_congr; intro j; ring]
  exact r24mu_offspring_secondMoment

-- Copied from Lemma1_5 (private there).
private theorem r24mu_step_secondMoment :
    ∫ z : ℤ, (z : ℝ) ^ 2 ∂stepLaw mu = 4 * (Real.sqrt 2 - 1) := by
  have hfin : Integrable (fun j : ℕ => (j : ℝ) ^ 2) mu.toMeasure := r24mu_memLp.integrable_sq
  have hlin : Integrable (fun j : ℕ => 2 * (j : ℝ)) mu.toMeasure :=
    (r24mu_memLp.integrable (by norm_num)).const_mul 2
  have hmap : ∫ z : ℤ, (z : ℝ) ^ 2 ∂stepLaw mu =
      ∫ j : ℕ, (j : ℝ) ^ 2 - 2 * (j : ℝ) + 1 ∂mu.toMeasure := by
    rw [stepLaw, integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with j
    push_cast
    ring
  rw [hmap]
  have hadd := integral_add (μ := mu.toMeasure) (hfin.sub hlin) (integrable_const (1 : ℝ))
  have hsub : (∫ a : ℕ, ((fun j : ℕ => (j : ℝ) ^ 2) - fun j : ℕ => 2 * (j : ℝ)) a
      ∂mu.toMeasure) = (∫ j : ℕ, (j : ℝ) ^ 2 ∂mu.toMeasure) -
        ∫ j : ℕ, 2 * (j : ℝ) ∂mu.toMeasure :=
    integral_sub (μ := mu.toMeasure) hfin hlin
  have hconst := integral_const (μ := mu.toMeasure) (1 : ℝ)
  have hmul : ∫ j : ℕ, 2 * (j : ℝ) ∂mu.toMeasure =
      2 * ∫ j : ℕ, (j : ℝ) ∂mu.toMeasure := integral_const_mul 2 _
  rw [Scalar.offspring_integral_eq_one r24mu_critical] at hmul
  simp only [measure_univ, Measure.real, ENNReal.toReal_one, smul_eq_mul, one_mul] at hconst
  calc
    ∫ j : ℕ, (j : ℝ) ^ 2 - 2 * (j : ℝ) + 1 ∂mu.toMeasure =
        (∫ a : ℕ, ((fun j : ℕ => (j : ℝ) ^ 2) - fun j : ℕ => 2 * (j : ℝ)) a
          ∂mu.toMeasure) + ∫ a : ℕ, (1 : ℝ) ∂mu.toMeasure := hadd
    _ = 4 * (Real.sqrt 2 - 1) := by
      rw [hsub, hmul, hconst, r24mu_offspring_integral_secondMoment]
      ring

-- Copied from Lemma1_5 (private there).
private theorem r24mu_norming (n : ℕ) :
    norming (stepLaw mu) 2 n = Real.sqrt (4 * (Real.sqrt 2 - 1)) * Real.sqrt (n / 2) := by
  have hsq : Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw mu) :=
    (Scalar.memLp_step_of_memLp_offspring r24mu_memLp).integrable_sq
  rw [norming_of_integrable_sq hsq, BGW.Probability.RandomWalk.variance,
    mean_stepLaw r24mu_critical]
  simp only [sub_zero, r24mu_step_secondMoment]

/-- The limit constant: `(2 / σ²) (1 / μ₀) = ((3√2 - 4)^{-1/2} / √2)²`. -/
private theorem r24constant :
    2 / Real.sqrt (4 * (Real.sqrt 2 - 1)) ^ 2 * (1 / (mu 0).toReal) =
      (1 / Real.sqrt (3 * Real.sqrt 2 - 4) / Real.sqrt 2) ^ 2 := by
  have h2 := r24sqrt_two_sq
  have h1 := r24one_lt_sqrt_two
  have hlt := r24sqrt_two_lt_two
  have ha : 0 < 3 * Real.sqrt 2 - 4 := by nlinarith
  rw [r24mu_zero_toReal, Real.sq_sqrt (by linarith), div_pow, div_pow, one_pow,
    Real.sq_sqrt ha.le, h2]
  have hb : (0 : ℝ) < Real.sqrt 2 - 1 := by linarith
  have hc : (0 : ℝ) < 2 - Real.sqrt 2 := by linarith
  rw [div_mul_div_comm, div_div, div_eq_div_iff (by positivity) (by positivity)]
  nlinarith

end Constants

/-! ### The coupling -/

section Coupling

/-- The leaf-conditioned trees with `n + 2` leaves are almost surely finite, without unary
vertex, with `n + 2` leaves. -/
private theorem ae_leafTreeLaw_good (n : ℕ) :
    ∀ᵐ τ ∂(leafTreeLaw mu (n + 2) : Measure LocallyFinite.Tree),
      ∃ t : PlaneTree, τ = t.toLocallyFinite ∧ 0 ∉ t.increments ∧ t.degreeCount 0 = n + 2 := by
  have hadm : LeafAdmissible mu (n + 2) :=
    leafAdmissible_geometricTailOffspring geometricTailCriticalParam_mem (by omega)
  have hmu1 : mu 1 = 0 := by
    rw [mu, geometricTailCriticalOffspring, geometricTailOffspring_one]
  have hNoUnary : ∀ᵐ τ ∂(leafTreeLaw mu (n + 2) : Measure LocallyFinite.Tree),
      0 ∉ (toPlaneTree τ).increments := by
    have h := ae_noUnary_leafTreeLaw hadm hmu1
    rw [ProbabilityMeasure.toMeasure_map,
      ae_map_iff measurable_toPlaneTree.aemeasurable (by exact trivial)] at h
    exact h
  have hleaf : ∀ᵐ τ ∂(leafTreeLaw mu (n + 2) : Measure LocallyFinite.Tree),
      τ ∈ LocallyFinite.leafCountEvent (n + 2) := by
    rw [coe_leafTreeLaw hadm]
    exact ProbabilityTheory.ae_cond_mem (Vervaat.Discrete.measurableSet_leafCountEvent (n + 2))
  filter_upwards [hNoUnary, hleaf] with τ hnu hτ
  obtain ⟨t, rfl, ht⟩ := hτ
  rw [toPlaneTree_toLocallyFinite] at hnu
  exact ⟨t, rfl, hnu, ht⟩

/-- **The coupling.** Skorokhod's lift of the leaf-conditioned trees, observing their scaled
contour, their leaf-clock error and their size ratio, discharges the hypothesis of `main_of`. -/
private theorem exists_tree_coupling :
    ∃ (T : ℕ → unitInterval → PlaneTree) (e : unitInterval → C(unitInterval, ℝ))
      (s : ℕ → unitInterval → ℝ),
      (∀ n, Measure.map (fun ω => treeDissection (T n ω)) (volume : Measure unitInterval) =
        (uniformDissectionLaw (n + 2) : Measure (NonemptyCompacts ClosedDisk))) ∧
      Measure.map e (volume : Measure unitInterval) =
        (BGW.ContinuumTrees.StandardBrownianExcursion.law : Measure C(unitInterval, ℝ)) ∧
      ∀ᵐ ω ∂(volume : Measure unitInterval),
        (∀ n, 0 ∉ (T n ω).increments ∧ (T n ω).degreeCount 0 = n + 2) ∧ (∀ n, 0 < s n ω) ∧
        Tendsto (fun n => s n ω • (T n ω).contourFunction) atTop (𝓝 (Real.sqrt 2 • e ω)) ∧
        Tendsto (fun n => leafClockError (T n ω).increments) atTop (𝓝 0) ∧
        Tendsto (fun n => s n ω * (2 * ((T n ω).size : ℝ) - 2)) atTop atTop ∧
        Tendsto (fun n : ℕ => 1 / (s n ω * Real.sqrt ((n : ℝ) + 2))) atTop
          (𝓝 (1 / Real.sqrt (3 * Real.sqrt 2 - 4) / Real.sqrt 2)) := by
  set B : ℕ → ℝ := norming (stepLaw mu) 2 with hBdef
  set σ : ℝ := Real.sqrt (4 * (Real.sqrt 2 - 1)) with hσdef
  have hσ : 0 < σ := Real.sqrt_pos.mpr (by linarith [r24one_lt_sqrt_two])
  have hB (k : ℕ) : B k = σ * Real.sqrt ((k : ℝ) / 2) := r24mu_norming k
  set μ0 : ℝ := (mu 0).toReal with hμ0def
  let c : ℝ × ℝ := (0, 1 / μ0)
  let Fc : PlaneTree → C(unitInterval, ℝ) := fun t =>
    rescaledContour t.size (B t.size / t.size) t.toLocallyFinite
  let Yo : ℕ → PlaneTree → ℝ × ℝ := fun n t =>
    (leafClockError t.increments, (t.size : ℝ) / ((n + 2 : ℕ) : ℝ))
  let g : ℕ → PlaneTree → C(unitInterval, ℝ) × (ℝ × ℝ) := fun n t => (Fc t, Yo n t)
  let P : ℕ → ProbabilityMeasure PlaneTree := fun n =>
    (leafTreeLaw mu (n + 2)).map toPlaneTree
  let Qc : ProbabilityMeasure C(unitInterval, ℝ) := (excLaw 2).map Prod.snd
  let Q : ProbabilityMeasure (C(unitInterval, ℝ) × (ℝ × ℝ)) := Qc.map (fun x => (x, c))
  have hmeas {Z : Type} [MeasurableSpace Z] (f : PlaneTree → Z) : Measurable f :=
    fun _ _ => MeasurableSpace.measurableSet_top
  have hadm (n : ℕ) : LeafAdmissible mu (n + 2) :=
    leafAdmissible_geometricTailOffspring geometricTailCriticalParam_mem (by omega)
  have hmu1 : mu 1 ≠ 1 := by
    rw [mu, geometricTailCriticalOffspring, geometricTailOffspring_one]
    exact zero_ne_one
  have hSD : StableDomain mu 2 B :=
    stableDomain_norming_finiteVariance isCritical_geometricTailCriticalOffspring hmu1
      memLp_geometricTailCriticalOffspring
  have hDA : ∃ a, StableDomain mu 2 a := ⟨B, hSD⟩
  -- the laws of the scaled contours
  have hlimC : Tendsto (fun n => (P n).map Fc) atTop (𝓝 Qc) := by
    have h := LeafLimitsGeneral.ContourHeightLattice.tendsto_leafTreeLaw_contourHeight
      (μ := mu) (B := B) isCritical_geometricTailCriticalOffspring
      hmu1 isRealStableAttracted_geometricTailCriticalOffspring
      (q := fun n => n + 2) (tendsto_add_atTop_nat 2) hadm
    have h' := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h continuous_fst
    have hQ : ((excLaw 2).map (fun p => (p.2, p.2))).map Prod.fst = Qc := by
      apply ProbabilityMeasure.toMeasure_injective
      change Measure.map Prod.fst (Measure.map (fun p => (p.2, p.2))
        (excLaw 2).toMeasure) = Measure.map Prod.snd (excLaw 2).toMeasure
      rw [Measure.map_map measurable_fst (measurable_snd.prodMk measurable_snd)]
      rfl
    rw [hQ] at h'
    refine h'.congr (fun n => ?_)
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map Prod.fst (Measure.map (fun τ => (codingTriple B τ).2)
        (leafTreeLaw mu (n + 2) : Measure LocallyFinite.Tree)) =
      Measure.map Fc (Measure.map toPlaneTree
        (leafTreeLaw mu (n + 2) : Measure LocallyFinite.Tree))
    rw [Measure.map_map measurable_fst (measurable_codingTriple B).snd,
      Measure.map_map (hmeas Fc) measurable_toPlaneTree]
    apply Measure.map_congr
    filter_upwards [ae_leafTreeLaw_good n] with τ hτ
    obtain ⟨t, rfl, -, -⟩ := hτ
    simp only [Function.comp_apply, toPlaneTree_toLocallyFinite]
    change rescaledContour (treeSize t.toLocallyFinite)
      (B (treeSize t.toLocallyFinite) / treeSize t.toLocallyFinite) t.toLocallyFinite = Fc t
    rw [treeSize_toLocallyFinite]
  -- the error terms
  have herr : ∀ ε > 0, Tendsto (fun n =>
      ((P n : ProbabilityMeasure PlaneTree) : Measure PlaneTree).real
        {t | ε < dist (Yo n t) c}) atTop (𝓝 0) := by
    intro ε hε
    have h1 := tendsto_leafClockError_cond_leafCount hDA (q := fun n => n + 2)
      (tendsto_add_atTop_nat 2) hadm hε
    have h2 := tendsto_treeSize_div_leaf isCritical_geometricTailCriticalOffspring hmu1 hDA
      (q := fun n => n + 2) (tendsto_add_atTop_nat 2) hadm hε
    have h12 := h1.add h2
    rw [add_zero] at h12
    refine squeeze_zero (fun n => measureReal_nonneg) (fun n => ?_) h12
    change (Measure.map toPlaneTree (leafTreeLaw mu (n + 2) : Measure LocallyFinite.Tree)).real
      {t | ε < dist (Yo n t) c} ≤ _
    rw [Measure.real, Measure.map_apply measurable_toPlaneTree (by exact trivial)]
    refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)).trans
      (measureReal_union_le _ _)
    filter_upwards [ae_leafTreeLaw_good n] with τ hτ
    obtain ⟨t, rfl, -, -⟩ := hτ
    intro hmem
    have hmem' : ε < dist (Yo n t) c := by
      simpa only [Set.mem_preimage, Set.mem_ofPred_eq, toPlaneTree_toLocallyFinite] using hmem
    rw [Prod.dist_eq, lt_max_iff] at hmem'
    rcases hmem' with h | h
    · left
      change ε < leafClockError (toPlaneTree t.toLocallyFinite).increments
      rw [toPlaneTree_toLocallyFinite]
      have h' : ε < dist (leafClockError t.increments) 0 := h
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (leafClockError_nonneg _)] at h'
    · right
      change ε < |(treeSize t.toLocallyFinite : ℝ) / ((n + 2 : ℕ) : ℝ) - 1 / (mu 0).toReal|
      rw [treeSize_toLocallyFinite]
      have h' : ε < dist ((t.size : ℝ) / ((n + 2 : ℕ) : ℝ)) (1 / μ0) := h
      rwa [Real.dist_eq] at h'
  have hlim : Tendsto (fun n => (P n).map (g n)) atTop (𝓝 Q) :=
    BGW.Probability.tendsto_map_prodMk_of_tendsto_of_error P (fun _ => hmeas Fc)
      (fun n => hmeas (Yo n)) hlimC herr
  obtain ⟨T, Xo, Yl, hT, hXo, hYl, hjoint, hYlaw, hae⟩ :=
    BGW.Probability.exists_tendsto_ae_observed_lift P g (fun n => hmeas (g n)) Q hlim
  -- laws
  have hTlaw (n : ℕ) : Measure.map (T n) (volume : Measure unitInterval) =
      (P n : Measure PlaneTree) := by
    have h := congrArg (Measure.map Prod.fst) (hjoint n)
    rw [Measure.map_map measurable_fst ((hT n).prodMk (hXo n)),
      Measure.map_map measurable_fst (hmeas (fun c => (c, g n c)))] at h
    have e1 : (Prod.fst ∘ fun ω => (T n ω, Xo n ω)) = T n := rfl
    have e2 : (Prod.fst ∘ fun c => (c, g n c)) = id := rfl
    rw [e1, e2, Measure.map_id] at h
    exact h
  have hDlaw (n : ℕ) : Measure.map (fun ω => treeDissection (T n ω))
      (volume : Measure unitInterval) =
        (uniformDissectionLaw (n + 2) : Measure (NonemptyCompacts ClosedDisk)) := by
    have hdis : Measure.map (fun ω => treeDissection (T n ω)) volume =
        (leafConditionedDissectionLaw mu (n + 2) : Measure (NonemptyCompacts ClosedDisk)) := by
      change Measure.map (treeDissection ∘ T n) volume = _
      rw [← Measure.map_map measurable_treeDissection (hT n), hTlaw n]
      exact Measure.map_map measurable_treeDissection measurable_toPlaneTree
    exact hdis.trans (congrArg ProbabilityMeasure.toMeasure
      (uniformDissectionLaw_eq_leafConditioned geometricTailCriticalParam_mem
        (by omega : 2 ≤ n + 2))).symm
  let Y1 : unitInterval → C(unitInterval, ℝ) := fun ω => (Yl ω).1
  have hY1 : Measurable Y1 := measurable_fst.comp hYl
  have hpair : Measurable (fun x : C(unitInterval, ℝ) => (x, c)) :=
    measurable_id.prodMk measurable_const
  have hY1law : Measure.map Y1 (volume : Measure unitInterval) =
      (Qc : Measure C(unitInterval, ℝ)) := by
    change Measure.map (Prod.fst ∘ Yl) volume = _
    rw [← Measure.map_map measurable_fst hYl, hYlaw]
    change Measure.map Prod.fst (Measure.map (fun x : C(unitInterval, ℝ) => (x, c))
      (Qc : Measure C(unitInterval, ℝ))) = _
    rw [Measure.map_map measurable_fst hpair]
    exact Measure.map_id
  let e : unitInterval → C(unitInterval, ℝ) := fun ω => (Real.sqrt 2)⁻¹ • Y1 ω
  have hscale : Measurable (fun f : C(unitInterval, ℝ) => (Real.sqrt 2)⁻¹ • f) :=
    (continuous_id.const_smul (Real.sqrt 2)⁻¹).measurable
  have hYelaw : Measure.map Y1 volume =
      ((VervaatBridge.law.map (fun e => Real.sqrt 2 • e)) :
        Measure C(unitInterval, ℝ)) := by
    rw [hY1law]
    exact congrArg ProbabilityMeasure.toMeasure BrownianIdentification.excLaw_two_map_snd
  have he : Measure.map e volume =
      (BGW.ContinuumTrees.StandardBrownianExcursion.law : Measure C(unitInterval, ℝ)) := by
    change Measure.map ((fun f : C(unitInterval, ℝ) => (Real.sqrt 2)⁻¹ • f) ∘ Y1) volume = _
    rw [← Measure.map_map hscale hY1, hYelaw]
    change Measure.map (fun f : C(unitInterval, ℝ) => (Real.sqrt 2)⁻¹ • f)
      (Measure.map (fun f : C(unitInterval, ℝ) => Real.sqrt 2 • f) VervaatBridge.law.toMeasure) = _
    have hscale2 : Measurable (fun f : C(unitInterval, ℝ) => Real.sqrt 2 • f) :=
      (continuous_id.const_smul (Real.sqrt 2)).measurable
    rw [Measure.map_map hscale hscale2]
    have hid : (fun f : C(unitInterval, ℝ) => (Real.sqrt 2)⁻¹ • (Real.sqrt 2 • f)) = id := by
      funext f
      ext t
      simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
    change Measure.map (fun f : C(unitInterval, ℝ) => (Real.sqrt 2)⁻¹ • (Real.sqrt 2 • f))
      VervaatBridge.law.toMeasure = _
    rw [hid, Measure.map_id, BGW.ContinuumTrees.StandardBrownianExcursion.law_eq_vervaatBridge]
  -- almost sure facts
  have hYpair : ∀ᵐ ω ∂(volume : Measure unitInterval), (Yl ω).2 = c := by
    apply ae_of_ae_map hYl.aemeasurable (p := fun y : C(unitInterval, ℝ) × (ℝ × ℝ) => y.2 = c)
    rw [hYlaw]
    change ∀ᵐ y ∂(Measure.map (fun x : C(unitInterval, ℝ) => (x, c))
      (Qc : Measure C(unitInterval, ℝ))), y.2 = c
    rw [ae_map_iff hpair.aemeasurable (measurableSet_eq_fun measurable_snd measurable_const)]
    exact Eventually.of_forall fun _ => rfl
  have hTgood (n : ℕ) : ∀ᵐ ω ∂(volume : Measure unitInterval),
      0 ∉ (T n ω).increments ∧ (T n ω).degreeCount 0 = n + 2 := by
    have hP : ∀ᵐ t ∂(P n : Measure PlaneTree),
        0 ∉ t.increments ∧ t.degreeCount 0 = n + 2 := by
      change ∀ᵐ t ∂(Measure.map toPlaneTree
        (leafTreeLaw mu (n + 2) : Measure LocallyFinite.Tree)), _
      rw [ae_map_iff measurable_toPlaneTree.aemeasurable (by exact trivial)]
      filter_upwards [ae_leafTreeLaw_good n] with τ hτ
      obtain ⟨t, rfl, h1, h2⟩ := hτ
      rw [toPlaneTree_toLocallyFinite]
      exact ⟨h1, h2⟩
    rw [← hTlaw n] at hP
    exact (ae_map_iff (hT n).aemeasurable (by exact trivial)).mp hP
  refine ⟨T, e, fun n ω => B (T n ω).size / (T n ω).size, hDlaw, he, ?_⟩
  filter_upwards [hae, hYpair, ae_all_iff.mpr hTgood] with ω hω hYω hgood
  obtain ⟨hgraph, hconv⟩ := hω
  have hYω' : Yl ω = (Y1 ω, c) := Prod.ext rfl hYω
  have hconv' : Tendsto (fun n => g n (T n ω)) atTop (𝓝 (Y1 ω, c)) := by
    rw [← hYω']
    exact hconv.congr (fun n => hgraph n)
  have hF : Tendsto (fun n => Fc (T n ω)) atTop (𝓝 (Y1 ω)) :=
    (continuous_fst.tendsto _).comp hconv'
  have hE : Tendsto (fun n => leafClockError (T n ω).increments) atTop (𝓝 0) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hconv'
  have hζ : Tendsto (fun n => ((T n ω).size : ℝ) / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 (1 / μ0)) :=
    ((continuous_snd.comp continuous_snd).tendsto _).comp hconv'
  -- sizes
  have hζge (n : ℕ) : (n : ℝ) + 2 ≤ (T n ω).size := by
    have h := degreeCount_le_size (T n ω)
    rw [(hgood n).2] at h
    exact_mod_cast h
  have hζpos (n : ℕ) : (0 : ℝ) < (T n ω).size := by
    have := hζge n
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hs (n : ℕ) : B (T n ω).size / (T n ω).size =
      σ * Real.sqrt (((T n ω).size : ℝ) / 2) / (T n ω).size := by rw [hB]
  have hspos (n : ℕ) : 0 < B (T n ω).size / (T n ω).size := by
    rw [hs]
    have hz := hζpos n
    have hq : 0 < Real.sqrt (((T n ω).size : ℝ) / 2) := Real.sqrt_pos.mpr (by positivity)
    exact div_pos (mul_pos hσ hq) hz
  -- the scales tend to zero
  have hsle (n : ℕ) : B (T n ω).size / (T n ω).size ≤ σ / Real.sqrt ((n : ℝ) + 2) := by
    rw [hs]
    have hz := hζpos n
    have hsq : 0 < Real.sqrt ((n : ℝ) + 2) := Real.sqrt_pos.mpr (by positivity)
    rw [div_le_div_iff₀ hz hsq]
    have h1 : Real.sqrt (((T n ω).size : ℝ) / 2) ≤ Real.sqrt ((T n ω).size : ℝ) :=
      Real.sqrt_le_sqrt (by linarith)
    have h2 : Real.sqrt ((n : ℝ) + 2) ≤ Real.sqrt ((T n ω).size : ℝ) :=
      Real.sqrt_le_sqrt (hζge n)
    have h3 : Real.sqrt ((T n ω).size : ℝ) * Real.sqrt ((T n ω).size : ℝ) = (T n ω).size :=
      Real.mul_self_sqrt hz.le
    have h4 := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [h3] at h4
    calc σ * Real.sqrt (((T n ω).size : ℝ) / 2) * Real.sqrt ((n : ℝ) + 2) =
        σ * (Real.sqrt (((T n ω).size : ℝ) / 2) * Real.sqrt ((n : ℝ) + 2)) := by ring
      _ ≤ σ * (T n ω).size := mul_le_mul_of_nonneg_left h4 hσ.le
  have hsqrt_top : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) + 2)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hs0 : Tendsto (fun n => B (T n ω).size / (T n ω).size) atTop (𝓝 0) :=
    squeeze_zero (fun n => (hspos n).le) hsle (tendsto_const_nhds.div_atTop hsqrt_top)
  -- the contour bound
  have hFc (t : PlaneTree) : ‖Fc t - (B t.size / t.size) • t.contourFunction‖ ≤
      2 * |B t.size / t.size| := by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr (fun x => ?_)
    have h := ExactContour.abs_treeContourPath_sub_contourFunction_le B t rfl x
    have hx : (Fc t) x = (ExactContour.treeContourPath B t.size 1 t.toLocallyFinite) x := by
      simp only [Fc]
      rw [rescaledContour_eq_treeContourPath]
      rfl
    simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
      Real.norm_eq_abs, hx]
    exact h
  refine ⟨hgood, hspos, ?_, hE, ?_, ?_⟩
  · -- uniform convergence of the scaled contours
    have hY1e : Real.sqrt 2 • e ω = Y1 ω := by
      ext t
      simp [e, Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
    rw [hY1e, tendsto_iff_dist_tendsto_zero]
    have hdF := tendsto_iff_dist_tendsto_zero.mp hF
    have hbd : Tendsto (fun n => 2 * |B (T n ω).size / (T n ω).size| +
        dist (Fc (T n ω)) (Y1 ω)) atTop (𝓝 0) := by
      have := ((hs0.abs).const_mul 2).add hdF
      simpa using this
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hbd
    calc dist ((B (T n ω).size / (T n ω).size) • (T n ω).contourFunction) (Y1 ω)
        ≤ dist ((B (T n ω).size / (T n ω).size) • (T n ω).contourFunction) (Fc (T n ω)) +
          dist (Fc (T n ω)) (Y1 ω) := dist_triangle _ _ _
      _ ≤ _ := by
        rw [dist_comm, dist_eq_norm]
        exact add_le_add (hFc (T n ω)) le_rfl
  · -- the scales against the sizes
    have hlow (n : ℕ) : σ * Real.sqrt (((n : ℝ) + 2) / 2) ≤
        B (T n ω).size / (T n ω).size * (2 * ((T n ω).size : ℝ) - 2) := by
      rw [hs]
      have hz := hζpos n
      have hz2 : (2 : ℝ) ≤ (T n ω).size := by have := hζge n; linarith
      have h1 : Real.sqrt (((n : ℝ) + 2) / 2) ≤ Real.sqrt (((T n ω).size : ℝ) / 2) :=
        Real.sqrt_le_sqrt (by linarith [hζge n])
      have h2 : 1 ≤ (2 * ((T n ω).size : ℝ) - 2) / (T n ω).size := by
        rw [le_div_iff₀ hz]; linarith
      have h3 : σ * Real.sqrt (((T n ω).size : ℝ) / 2) / (T n ω).size *
          (2 * ((T n ω).size : ℝ) - 2) = σ * Real.sqrt (((T n ω).size : ℝ) / 2) *
            ((2 * ((T n ω).size : ℝ) - 2) / (T n ω).size) := by ring
      rw [h3]
      have h4 : 0 ≤ σ * Real.sqrt (((T n ω).size : ℝ) / 2) := by positivity
      nlinarith
    refine tendsto_atTop_mono hlow (Tendsto.const_mul_atTop hσ ?_)
    exact Real.tendsto_sqrt_atTop.comp ((tendsto_atTop_add_const_right _ 2
      tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num))
  · -- the normalizing ratio
    set R : ℕ → ℝ := fun n => 1 / (B (T n ω).size / (T n ω).size * Real.sqrt ((n : ℝ) + 2))
    have hR0 (n : ℕ) : 0 ≤ R n := by
      have := hspos n
      have : 0 < Real.sqrt ((n : ℝ) + 2) := Real.sqrt_pos.mpr (by positivity)
      positivity
    have hR2 (n : ℕ) : R n ^ 2 = 2 / σ ^ 2 * (((T n ω).size : ℝ) / ((n + 2 : ℕ) : ℝ)) := by
      simp only [R]
      rw [hs]
      have hz := hζpos n
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hσ0 : σ ≠ 0 := hσ.ne'
      have e1 : Real.sqrt (((T n ω).size : ℝ) / 2) ^ 2 = ((T n ω).size : ℝ) / 2 :=
        Real.sq_sqrt (by positivity)
      have e2 : Real.sqrt ((n : ℝ) + 2) ^ 2 = (n : ℝ) + 2 := Real.sq_sqrt hn.le
      have e3 : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
      rw [e3, div_pow, one_pow, mul_pow, div_pow, mul_pow, e1, e2]
      field_simp
    have hR2lim : Tendsto (fun n => R n ^ 2) atTop (𝓝 (2 / σ ^ 2 * (1 / μ0))) :=
      ((tendsto_const_nhds (x := 2 / σ ^ 2)).mul hζ).congr (fun n => (hR2 n).symm)
    have hRlim := (Real.continuous_sqrt.tendsto _).comp hR2lim
    have hc0 : 0 ≤ 1 / Real.sqrt (3 * Real.sqrt 2 - 4) / Real.sqrt 2 := by positivity
    have hval : 2 / σ ^ 2 * (1 / μ0) =
        (1 / Real.sqrt (3 * Real.sqrt 2 - 4) / Real.sqrt 2) ^ 2 := r24constant
    rw [hval, Real.sqrt_sq hc0] at hRlim
    exact hRlim.congr (fun n => Real.sqrt_sq (hR0 n))

end Coupling

/-- **Remark 2.4.** On one probability space, uniform dissections `K n` of `P_{n+1}` and a
normalized excursion `e` such that, almost surely,
`sup_{α,β} |I^{α,β}(K n)/√n - (3√2 - 4)^{-1/2} d_e(α, β)| → 0`. -/
theorem main :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (K : ℕ → Ω → NonemptyCompacts ClosedDisk) (e : Ω → C(unitInterval, ℝ)),
      (∀ n, P.map (K n) = (uniformDissectionLaw n : Measure (NonemptyCompacts ClosedDisk))) ∧
        P.map e = (BGW.ContinuumTrees.StandardBrownianExcursion.law :
          Measure C(unitInterval, ℝ)) ∧
        ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => ⨆ p : unitInterval × unitInterval,
          |(chordIntersections (toPlane (K n ω)) p.1 p.2 : ℝ) / Real.sqrt n -
            1 / Real.sqrt (3 * Real.sqrt 2 - 4) * excursionDistance (e ω) p.1 p.2|)
          atTop (𝓝 0) := by
  exact main_of exists_tree_coupling

end NoncrossingConfigurations.Proofs.Numbered.Remark2_4
