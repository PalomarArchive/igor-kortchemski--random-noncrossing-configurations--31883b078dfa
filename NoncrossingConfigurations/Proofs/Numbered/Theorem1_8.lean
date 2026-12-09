module

public import NoncrossingConfigurations.Defs
public import BGW.Combinatorics.NonCrossingTree.ShapeLaw

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set Asymptotics
open BGW BGW.Laminations BGW.Combinatorics.Dissection BGW.Combinatorics.NonCrossingTree
open BGW.StableTrees.LeafConditioning (toPlaneTree)
open scoped ENNReal NNReal

namespace NoncrossingConfigurations.Proofs.Numbered.Theorem1_8

theorem main :
    (∃ ν₀ ν : PMF ℕ, (∀ k, ν₀ k = if k = 0 then 0 else 2 / (3 : ℝ≥0∞) ^ k) ∧
      ∀ k, ν k = 4 * (k + 1 : ℝ≥0∞) / (3 : ℝ≥0∞) ^ (k + 2)) ∧
    ∀ (ν₀ ν : PMF ℕ), (∀ k, ν₀ k = if k = 0 then 0 else 2 / (3 : ℝ≥0∞) ^ k) →
      (∀ k, ν k = 4 * (k + 1 : ℝ≥0∞) / (3 : ℝ≥0∞) ^ (k + 2)) → ∀ {n : ℕ} (hn : 3 ≤ n),
      ((uniformNoncrossingTreePMF n (by omega)).map fun θ =>
          (shape (by omega) θ).toLocallyFinite).toMeasure =
        LocallyFinite.rootModifiedCondSize ν₀.toMeasure ν.toMeasure n := by
  constructor
  · exact ⟨uniformTreeRootOffspring, uniformTreeOrdinaryOffspring,
      uniformTreeRootOffspring_apply, uniformTreeOrdinaryOffspring_apply⟩
  · intro ν₀ ν h₀ hν n hn
    have hroot : ν₀ = uniformTreeRootOffspring :=
      PMF.ext fun k => (h₀ k).trans (uniformTreeRootOffspring_apply k).symm
    have hordinary : ν = uniformTreeOrdinaryOffspring :=
      PMF.ext fun k => (hν k).trans (uniformTreeOrdinaryOffspring_apply k).symm
    subst ν₀
    subst ν
    exact map_uniformNoncrossingTreePMF_shape (by omega)

end NoncrossingConfigurations.Proofs.Numbered.Theorem1_8
