module

public import NoncrossingConfigurations.Defs
public import BGW.Laminations.UniformDissection

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set Asymptotics
open BGW BGW.Laminations BGW.Combinatorics.Dissection BGW.Combinatorics.NonCrossingTree
open BGW.StableTrees.LeafConditioning (toPlaneTree)
open scoped ENNReal NNReal

namespace NoncrossingConfigurations.Proofs.Numbered.Proposition1_4Offspring

private theorem criticalParam_eq :
    1 - 1 / Real.sqrt 2 = (2 - Real.sqrt 2) / 2 := by
  have hs0 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp
  nlinarith

private theorem criticalParam_zero_formula :
    (1 - 2 * (1 - 1 / Real.sqrt 2)) / (1 - (1 - 1 / Real.sqrt 2)) =
      2 - Real.sqrt 2 := by
  rw [criticalParam_eq]
  have hs0 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp
  nlinarith

theorem main :
    (∀ (c : ℝ) (hc : c ∈ Set.Ioo 0 (1 / 2 : ℝ)),
      geometricTailOffspring hc 0 = ENNReal.ofReal ((1 - 2 * c) / (1 - c)) ∧
        geometricTailOffspring hc 1 = 0 ∧
        ∀ i, 2 ≤ i → geometricTailOffspring hc i = ENNReal.ofReal (c ^ (i - 1))) ∧
      (∃ hc : 1 - 1 / Real.sqrt 2 ∈ Set.Ioo 0 (1 / 2 : ℝ), mu = geometricTailOffspring hc) ∧
      BGW.StableTrees.IsCritical mu ∧
      mu 0 = ENNReal.ofReal (2 - Real.sqrt 2) ∧ mu 1 = 0 ∧
      ∀ i, 2 ≤ i → mu i = ENNReal.ofReal (((2 - Real.sqrt 2) / 2) ^ (i - 1)) := by
  have hparam : 1 - 1 / Real.sqrt 2 = geometricTailCriticalParam := by
    simp [geometricTailCriticalParam, one_div]
  have hc : 1 - 1 / Real.sqrt 2 ∈ Set.Ioo 0 (1 / 2 : ℝ) := by
    rw [hparam]
    exact geometricTailCriticalParam_mem
  have hmu : mu = geometricTailOffspring hc := by
    rw [mu, geometricTailCriticalOffspring]
    congr 1
    exact hparam.symm
  refine ⟨?_, ⟨hc, hmu⟩, isCritical_geometricTailCriticalOffspring, ?_, ?_, ?_⟩
  · intro c hc
    refine ⟨geometricTailOffspring_zero hc, geometricTailOffspring_one hc, fun i hi => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [show 2 + k = k + 2 by omega, show k + 2 - 1 = k + 1 by omega]
    exact geometricTailOffspring_add_two hc k
  · rw [hmu, geometricTailOffspring_zero, criticalParam_zero_formula]
  · rw [hmu, geometricTailOffspring_one]
  · intro i hi
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [hmu]
    rw [show 2 + k = k + 2 by omega, show k + 2 - 1 = k + 1 by omega]
    rw [geometricTailOffspring_add_two, ← criticalParam_eq]

end NoncrossingConfigurations.Proofs.Numbered.Proposition1_4Offspring
