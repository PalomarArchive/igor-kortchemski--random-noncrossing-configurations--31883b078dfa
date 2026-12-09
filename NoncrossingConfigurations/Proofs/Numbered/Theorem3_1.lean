module

public import NoncrossingConfigurations.Defs
public import NoncrossingConfigurations.Proofs.Numbered.Remark3_2

/-!
# Proof of Theorem 3.1

The theorem is the specialization of Remark 3.2 to the critical geometric-tail offspring law.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set Asymptotics
open BGW BGW.Laminations BGW.Combinatorics.Dissection BGW.Combinatorics.NonCrossingTree
open BGW.StableTrees.LeafConditioning (toPlaneTree)
open scoped ENNReal NNReal

namespace NoncrossingConfigurations.Proofs.Numbered.Theorem3_1

noncomputable section

theorem main (k : ℕ) (S : Set PlaneTree) :
    Tendsto (fun n : ℕ =>
      ProbabilityTheory.cond (LocallyFinite.bienaymeLaw mu.toMeasure)
        (LocallyFinite.leafCountEvent n) {T | LocallyFinite.truncate k T ∈ S}) atTop
      (𝓝 (kestenLaw mu {T | LocallyFinite.truncate k T ∈ S})) := by
  refine Remark3_2.main isCritical_geometricTailCriticalOffspring
    memLp_geometricTailCriticalOffspring ?_ k S
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact pos_iff_ne_zero.2
    (leafAdmissible_geometricTailOffspring geometricTailCriticalParam_mem hn)

end

end NoncrossingConfigurations.Proofs.Numbered.Theorem3_1
