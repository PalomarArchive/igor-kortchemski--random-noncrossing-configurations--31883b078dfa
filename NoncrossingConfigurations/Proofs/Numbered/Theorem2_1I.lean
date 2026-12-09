module

public import NoncrossingConfigurations.Defs

/-!
# Proof of Theorem 2.1 (i)

Helper declarations for the proof of Theorem 2.1 (i). The statement itself is frozen in
`NoncrossingConfigurations.Statements` (`NoncrossingConfigurations.theorem_2_1_i`), whose proof refers to
the declarations of this module. Empty until the proof.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set Asymptotics
open BGW BGW.Laminations BGW.Combinatorics.Dissection BGW.Combinatorics.NonCrossingTree
open BGW.StableTrees.LeafConditioning (toPlaneTree)
open scoped ENNReal NNReal

namespace NoncrossingConfigurations.Proofs.Numbered.Theorem2_1I

private theorem brownianTriangulationLaw'_eq :
    brownianTriangulationLaw' = brownianTriangulationLaw := by
  rw [brownianTriangulationLaw',
    BGW.ContinuumTrees.StandardBrownianExcursion.law_eq_vervaatBridge,
    ← brownianTriangulationLaw_eq_map]

theorem main : Tendsto uniformDissectionLaw atTop (𝓝 brownianTriangulationLaw') := by
  rw [brownianTriangulationLaw'_eq]
  exact tendsto_uniformDissectionLaw_brownianTriangulation

end NoncrossingConfigurations.Proofs.Numbered.Theorem2_1I
