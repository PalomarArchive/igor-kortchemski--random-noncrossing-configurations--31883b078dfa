module

public import NoncrossingConfigurations.Defs
public import BGW.Combinatorics.Dissection.DualTree

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set Asymptotics
open BGW BGW.Laminations BGW.Combinatorics.Dissection BGW.Combinatorics.NonCrossingTree
open BGW.StableTrees.LeafConditioning (toPlaneTree)
open scoped ENNReal NNReal

namespace NoncrossingConfigurations.Proofs.Numbered.Proposition1_2

theorem main {n : ℕ} (hn : 2 ≤ n) :
    (∀ (D : PolygonDissection n) (t : PlaneTree), IsFaceSuccessorDual hn D t ↔ t = dualTree hn D) ∧
      Set.BijOn (dualTree hn) Set.univ
        {t : PlaneTree | t.degreeCount 0 = n ∧ t.degreeCount 1 = 0} := by
  refine ⟨fun D t => ⟨eq_dualTree_of_isFaceSuccessorDual hn,
    fun h => h ▸ isFaceSuccessorDual_dualTree hn D⟩, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro D _
    exact ⟨degreeCount_zero_dualTree hn D, degreeCount_one_dualTree hn D⟩
  · intro D _ E _ hDE
    exact (bijective_dualLeafTree hn).injective (Subtype.ext hDE)
  · intro t ht
    obtain ⟨D, hD⟩ := (bijective_dualLeafTree hn).surjective ⟨t, ht.1, ht.2⟩
    exact ⟨D, Set.mem_univ _, congrArg Subtype.val hD⟩

end NoncrossingConfigurations.Proofs.Numbered.Proposition1_2
