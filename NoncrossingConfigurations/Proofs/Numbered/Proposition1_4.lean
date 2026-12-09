module

public import NoncrossingConfigurations.Defs
public import BGW.Combinatorics.Dissection.Law

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set Asymptotics
open BGW BGW.Laminations BGW.Combinatorics.Dissection BGW.Combinatorics.NonCrossingTree
open BGW.StableTrees.LeafConditioning (toPlaneTree)
open scoped ENNReal NNReal

namespace NoncrossingConfigurations.Proofs.Numbered.Proposition1_4

theorem main {c : ℝ} (hc : c ∈ Set.Ioo 0 (1 / 2 : ℝ)) {n : ℕ} (hn : 2 ≤ n) :
    ((uniformDissectionPMF n).map fun D => (dualTree hn D).toLocallyFinite).toMeasure =
      ProbabilityTheory.cond (LocallyFinite.bienaymeLaw (geometricTailOffspring hc).toMeasure)
        (LocallyFinite.leafCountEvent n) := by
  exact map_uniformDissectionPMF_toMeasure_eq_cond_geometricTailOffspring hc hn

end NoncrossingConfigurations.Proofs.Numbered.Proposition1_4
