module

public import NoncrossingConfigurations.Defs
public import BGW.LocallyFinite.Unique
public import BGW.LocallyFinite.Normalization

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set Asymptotics
open BGW BGW.Laminations BGW.Combinatorics.Dissection BGW.Combinatorics.NonCrossingTree
open BGW.StableTrees.LeafConditioning (toPlaneTree)
open scoped ENNReal NNReal

namespace NoncrossingConfigurations.Proofs.Numbered.Definition1_3

theorem main (ρ : PMF ℕ) (h1 : ρ 1 < 1) :
    LocallyFinite.IsBienayme (LocallyFinite.bienaymeLaw ρ.toMeasure) ρ.toMeasure ∧
      (∀ P : Measure LocallyFinite.Tree, IsProbabilityMeasure P →
        LocallyFinite.IsBienayme P ρ.toMeasure → P = LocallyFinite.bienaymeLaw ρ.toMeasure) ∧
      ((∑' j : ℕ, (j : ℝ≥0∞) * ρ j ≤ 1) →
        LocallyFinite.bienaymeLaw ρ.toMeasure (Set.range PlaneTree.toLocallyFinite)ᶜ = 0) := by
  refine ⟨LocallyFinite.exists_unique_bienaymeLaw ρ.toMeasure |>.1,
    LocallyFinite.exists_unique_bienaymeLaw ρ.toMeasure |>.2, fun hmean => ?_⟩
  rw [LocallyFinite.range_toLocallyFinite]
  apply ae_iff.mp
  apply LocallyFinite.ae_finiteVertices_bienaymeLaw
  · rw [lintegral_countable']
    simpa only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] using hmean
  · rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 1)]
    exact ne_of_lt h1

end NoncrossingConfigurations.Proofs.Numbered.Definition1_3
