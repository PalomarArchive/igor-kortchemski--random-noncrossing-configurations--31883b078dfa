module

public import NoncrossingConfigurations.Defs

/-!
# Proof of Theorem 2.1 (ii)

Helper declarations for the proof of Theorem 2.1 (ii). The statement itself is frozen in
`NoncrossingConfigurations.Statements` (`NoncrossingConfigurations.theorem_2_1_ii`), whose proof refers to
the declarations of this module. Empty until the proof.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set Asymptotics
open BGW BGW.Laminations BGW.Combinatorics.Dissection BGW.Combinatorics.NonCrossingTree
open BGW.StableTrees.LeafConditioning (toPlaneTree)
open scoped ENNReal NNReal

namespace NoncrossingConfigurations.Proofs.Numbered.Theorem2_1Ii

theorem main :
    Tendsto (fun n : ℕ => uniformNoncrossingTreeCompactLaw (n + 1) n.succ_pos) atTop
      (𝓝 brownianTriangulationLaw') := by
  rw [brownianTriangulationLaw',
    BGW.ContinuumTrees.StandardBrownianExcursion.law_eq_vervaatBridge,
    ← brownianTriangulationLaw_eq_map]
  exact tendsto_uniformNoncrossingTreeCompactLaw

end NoncrossingConfigurations.Proofs.Numbered.Theorem2_1Ii
