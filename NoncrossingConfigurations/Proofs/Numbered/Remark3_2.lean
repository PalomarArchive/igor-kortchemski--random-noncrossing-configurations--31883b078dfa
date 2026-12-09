module

public import NoncrossingConfigurations.Defs
public import BGW.Spine.LeafLocalLimit
public import BGW.LocallyFinite.Supercritical

/-!
# Proof of Remark 3.2

The fixed-depth local limit is specialized from the setwise library theorem. Eventual positivity
of the leaf masses rules out the deterministic one-child offspring law.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set Asymptotics
open BGW BGW.Laminations BGW.Combinatorics.Dissection BGW.Combinatorics.NonCrossingTree
open BGW.StableTrees.LeafConditioning (toPlaneTree)
open scoped ENNReal NNReal

namespace NoncrossingConfigurations.Proofs.Numbered.Remark3_2

noncomputable section

theorem main {ν : PMF ℕ} (hc : BGW.StableTrees.IsCritical ν)
    (hfin : MemLp (fun j : ℕ => (j : ℝ)) 2 ν.toMeasure)
    (hpos : ∀ᶠ n in atTop, 0 < LocallyFinite.bienaymeLaw ν.toMeasure
      (LocallyFinite.leafCountEvent n)) (k : ℕ) (S : Set PlaneTree) :
    Tendsto (fun n : ℕ =>
      ProbabilityTheory.cond (LocallyFinite.bienaymeLaw ν.toMeasure)
        (LocallyFinite.leafCountEvent n) {T | LocallyFinite.truncate k T ∈ S}) atTop
      (𝓝 (kestenLaw ν {T | LocallyFinite.truncate k T ∈ S})) := by
  have hne : ν 1 ≠ 1 := by
    intro h1
    obtain ⟨n, hn⟩ := hpos.exists
    have h1' : ν.toMeasure ({1} : Set ℕ) = 1 := by
      simpa only [PMF.toMeasure_apply_singleton ν 1 (measurableSet_singleton 1)] using h1
    have hzero := LocallyFinite.bienaymeLaw_finiteVertices_eq_zero_of_singleton_one
      ν.toMeasure h1'
    have hsub : LocallyFinite.leafCountEvent n ⊆
        {T : LocallyFinite.Tree | LocallyFinite.FiniteVertices T} := by
      rintro T ⟨t, rfl, ht⟩
      exact t.finiteVertices_toLocallyFinite
    exact (ne_of_gt hn) (measure_mono_null hsub hzero)
  have hm : LocallyFinite.offspringMean ν.toMeasure = 1 :=
    (BGW.StableTrees.isCritical_iff_offspringMean_eq_one ν).mp hc
  have hm0 : LocallyFinite.offspringMean ν.toMeasure ≠ 0 := by rw [hm]; exact one_ne_zero
  have hmfin : LocallyFinite.offspringMean ν.toMeasure ≠ ⊤ := by rw [hm]; exact ENNReal.one_ne_top
  have hpos' : ∀ᶠ n in atTop, 0 < BGW.StableTrees.LeafConditioning.leafProb ν n := by
    filter_upwards [hpos] with n hn
    exact (BGW.StableTrees.LeafConditioning.LeafMass.Arithmetic.leafProb_pos_iff_ne_zero ν n).2
      (ne_of_gt hn)
  have hlim := BGW.Spine.tendsto_cond_leafCount_truncate_mem hc hne hfin hpos' hm0 hmfin k S
  simpa [NoncrossingConfigurations.kestenLaw, hm0, hmfin,
    BGW.StableTrees.LeafConditioning.leafCountEvent] using hlim

end

end NoncrossingConfigurations.Proofs.Numbered.Remark3_2
