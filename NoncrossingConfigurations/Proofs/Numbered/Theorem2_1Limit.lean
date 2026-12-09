module

public import NoncrossingConfigurations.Defs

/-!
# Proof of the description of the limit of Theorem 2.1

Helper declarations for the proof of the description of the limit of Theorem 2.1. The statement itself is frozen in
`NoncrossingConfigurations.Statements` (`NoncrossingConfigurations.theorem_2_1_limit`), whose proof refers to
the declarations of this module. Empty until the proof.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set Asymptotics
open BGW BGW.Laminations BGW.Combinatorics.Dissection BGW.Combinatorics.NonCrossingTree
open BGW.StableTrees.LeafConditioning (toPlaneTree)
open scoped ENNReal NNReal

namespace NoncrossingConfigurations.Proofs.Numbered.Theorem2_1Limit

private theorem mem_continuousChordRelation_iff (e : C(unitInterval, ℝ))
    (p : unitInterval × unitInterval) :
    p ∈ continuousChordRelation e ↔ e p.1 = e p.2 ∧
      ∀ r, min p.1 p.2 ≤ r → r ≤ max p.1 p.2 → e p.1 ≤ e r := by
  constructor
  · rintro ⟨hend, hmin⟩
    have heq : e p.1 = e p.2 := by
      rcases le_total p.1 p.2 with h | h
      · simpa [min_eq_left h, max_eq_right h] using hend
      · simpa [min_eq_right h, max_eq_left h] using hend.symm
    refine ⟨heq, fun r hrl hru => ?_⟩
    calc
      e p.1 = e (min p.1 p.2) := by
        rcases le_total p.1 p.2 with h | h
        · rw [min_eq_left h]
        · rw [min_eq_right h, heq]
      _ = BGW.ContinuumTrees.Coding.intervalMin e p.1 p.2 := hmin
      _ ≤ e r := BGW.ContinuumTrees.Coding.intervalMin_le e p.1 p.2 ⟨hrl, hru⟩
  · rintro ⟨heq, hlower⟩
    refine ⟨?_, le_antisymm ?_ (BGW.ContinuumTrees.Coding.intervalMin_le e p.1 p.2
      (show min p.1 p.2 ∈ Set.uIcc p.1 p.2 from
        ⟨le_rfl, (min_le_left _ _).trans (le_max_left _ _)⟩))⟩
    · rcases le_total p.1 p.2 with h | h
      · simpa [min_eq_left h, max_eq_right h] using heq
      · simpa [min_eq_right h, max_eq_left h] using heq.symm
    · apply BGW.ContinuumTrees.Coding.le_intervalMin
      intro r hr
      calc
        e (min p.1 p.2) = e p.1 := by
          rcases le_total p.1 p.2 with h | h
          · rw [min_eq_left h]
          · rw [min_eq_right h, heq]
        _ ≤ e r := hlower r hr.1 hr.2

private theorem codedSet_continuousChordRelation (e : C(unitInterval, ℝ)) :
    codedSet (continuousChordRelation e) =
      ⋃ p ∈ continuousChordRelation e, chord p.1 p.2 := by
  apply Set.union_eq_right.mpr
  intro z hz
  exact Set.mem_iUnion.mpr ⟨(0, 0), Set.mem_iUnion.mpr
    ⟨continuousChordRelation_refl e 0, hz⟩⟩

theorem main (e : C(unitInterval, ℝ)) :
    toPlane (continuousCompacts e) =
      ⋃ p ∈ {p : unitInterval × unitInterval | e p.1 = e p.2 ∧
          ∀ r, min p.1 p.2 ≤ r → r ≤ max p.1 p.2 → e p.1 ≤ e r},
        segment ℝ (circlePoint p.1) (circlePoint p.2) := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [coe_continuousCompacts, codedSet_continuousChordRelation] at hw
    obtain ⟨p, hp, hw⟩ := Set.mem_iUnion₂.mp hw
    refine Set.mem_iUnion₂.mpr ⟨p, (mem_continuousChordRelation_iff e p).mp hp, ?_⟩
    simpa only [chord, Set.mem_ofPred_eq, boundaryPoint, circlePoint] using hw
  · intro hz
    obtain ⟨p, hp, hz⟩ := Set.mem_iUnion₂.mp hz
    have hz' : z ∈ segment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ) := by
      simpa only [boundaryPoint, circlePoint] using hz
    have hzDisk : z ∈ ClosedDisk :=
      (convex_closedBall (0 : ℂ) 1).segment_subset (boundaryPoint p.1).property
        (boundaryPoint p.2).property hz'
    refine ⟨⟨z, hzDisk⟩, ?_, rfl⟩
    rw [coe_continuousCompacts, codedSet_continuousChordRelation]
    exact Set.mem_iUnion₂.mpr ⟨p, (mem_continuousChordRelation_iff e p).mpr hp, hz'⟩

end NoncrossingConfigurations.Proofs.Numbered.Theorem2_1Limit
