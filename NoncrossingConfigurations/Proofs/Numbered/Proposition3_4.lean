module

public import NoncrossingConfigurations.Defs
public import NoncrossingConfigurations.Proofs.Numbered.Proposition1_4
public import NoncrossingConfigurations.Proofs.Numbered.Proposition1_4Offspring
public import NoncrossingConfigurations.Proofs.Numbered.Theorem3_1
public import BGW.Spine.SizeBias
public import BGW.Tree.LocallyFinite
public import BGW.Combinatorics.Dissection.DualTreeAux8
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Proof of Proposition 3.4

The root face degree is one more than the dual root degree.  The local limit theorem therefore
reduces the result to the size-biased root degree of the spinal tree.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set Asymptotics
open BGW BGW.Laminations BGW.Combinatorics.Dissection BGW.Combinatorics.NonCrossingTree
open BGW.StableTrees.LeafConditioning (toPlaneTree)
open scoped ENNReal NNReal

namespace NoncrossingConfigurations.Proofs.Numbered.Proposition3_4

noncomputable section

private theorem rootFaceDegree_eq_dual_root_add_one {n : ℕ} (hn : 2 ≤ n)
    (D : PolygonDissection n) :
    rootFaceDegree D = (dualTree hn D).rootDegree + 1 := by
  rw [rootFaceDegree, rootDegree_dualTree hn D]
  have h := BGW.Combinatorics.Dissection.Internal.three_le_faceDegree hn (rootFace_mem_faces (D := D))
  omega

private theorem offspringMean_mu : LocallyFinite.offspringMean mu.toMeasure = 1 :=
  (BGW.StableTrees.isCritical_iff_offspringMean_eq_one mu).mp
    isCritical_geometricTailCriticalOffspring

private theorem kestenLaw_eq_treeLaw :
    kestenLaw mu = Spine.treeLaw mu.toMeasure (by rw [offspringMean_mu]; exact one_ne_zero)
      (by rw [offspringMean_mu]; exact ENNReal.one_ne_top) := by
  rw [kestenLaw]
  split_ifs with h
  · rfl
  · exact (h ⟨by rw [offspringMean_mu]; exact one_ne_zero,
      by rw [offspringMean_mu]; exact ENNReal.one_ne_top⟩).elim

private theorem kesten_rootFaceDegree (k : ℕ) :
    (kestenLaw mu {T : LocallyFinite.Tree | LocallyFinite.degree T + 1 = k}).toReal =
      if 3 ≤ k then ((k : ℝ) - 1) * ((2 - Real.sqrt 2) / 2) ^ (k - 2) else 0 := by
  have hm0 : LocallyFinite.offspringMean mu.toMeasure ≠ 0 := by
    rw [offspringMean_mu]
    exact one_ne_zero
  have hmfin : LocallyFinite.offspringMean mu.toMeasure ≠ ⊤ := by
    rw [offspringMean_mu]
    exact ENNReal.one_ne_top
  have hkesten : kestenLaw mu = Spine.treeLaw mu.toMeasure hm0 hmfin := by
    rw [kestenLaw, dite_eq_left ⟨hm0, hmfin⟩]
  rw [hkesten]
  have hmap := congrArg (fun M : Measure ℕ => M {d | d + 1 = k})
    (Spine.treeLaw_map_degree mu.toMeasure hm0 hmfin)
  rw [Measure.map_apply LocallyFinite.continuous_degree.measurable (Set.to_countable _).measurableSet] at hmap
  change ((Spine.treeLaw mu.toMeasure hm0 hmfin)
    (LocallyFinite.degree ⁻¹' {d | d + 1 = k})).toReal = _
  rw [hmap]
  have hq0 : 0 ≤ (2 - Real.sqrt 2) / 2 := by
    have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsUpper : Real.sqrt 2 < 2 := by nlinarith
    positivity
  by_cases hk : 3 ≤ k
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hset : {d : ℕ | d + 1 = 3 + j} = {j + 2} := by
      ext d
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      omega
    rw [hset, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      Spine.sizeBiased_apply, offspringMean_mu]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      div_one]
    rw [PMF.toMeasure_apply_singleton mu (j + 2) (measurableSet_singleton _)]
    rw [show mu (j + 2) = ENNReal.ofReal (((2 - Real.sqrt 2) / 2) ^ (j + 1)) by
      exact Proposition1_4Offspring.main.2.2.2.2.2 (j + 2) (by omega)]
    simp only [ENNReal.toReal_ofReal (pow_nonneg hq0 _), show 3 ≤ 3 + j by omega, ↓reduceIte]
    push_cast
    rw [show 3 + j - 2 = j + 1 by omega]
    ring
  · have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk' with rfl | rfl | rfl
    · simp
    · have hset : {d : ℕ | d + 1 = 1} = {0} := by ext d; simp
      rw [hset, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        Spine.sizeBiased_zero]
      simp
    · have hset : {d : ℕ | d + 1 = 2} = {1} := by ext d; simp
      rw [hset, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        Spine.sizeBiased_apply, PMF.toMeasure_apply_singleton mu 1 (measurableSet_singleton _),
        Proposition1_4Offspring.main.2.2.2.2.1]
      simp

private theorem hasSum_rootFaceDegree_limit :
    HasSum (fun k : ℕ => if 3 ≤ k then
      ((k : ℝ) - 1) * ((2 - Real.sqrt 2) / 2) ^ (k - 2) else 0) 1 := by
  let q : ℝ := (2 - Real.sqrt 2) / 2
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 < Real.sqrt 2 := by nlinarith
  have hsUpper : Real.sqrt 2 < 2 := by nlinarith
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hnorm : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1
  have hgeo := hasSum_geometric_of_lt_one hq0 hq1
  have hplus : HasSum (fun n : ℕ => ((n : ℝ) + 1) * q ^ n) (1 / (1 - q) ^ 2) := by
    simpa using hasSum_choose_mul_geometric_of_norm_lt_one 1 hnorm
  have hsum := (hplus.add hgeo).mul_left q
  apply (hasSum_nat_add_iff' 3).1
  convert hsum using 1
  · funext n
    simp only [show 3 ≤ n + 3 by omega, ↓reduceIte]
    push_cast
    change ((n : ℝ) + 3 - 1) * q ^ (n + 1) = _
    rw [pow_succ]
    ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    dsimp [q]
    field_simp
    nlinarith

private theorem uniform_rootFaceDegree_eq_cond {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    ((uniformDissectionPMF n).toOuterMeasure {D | rootFaceDegree D = k}).toReal =
      (ProbabilityTheory.cond (LocallyFinite.bienaymeLaw mu.toMeasure)
        (LocallyFinite.leafCountEvent n) {T : LocallyFinite.Tree | LocallyFinite.degree T + 1 = k}).toReal := by
  have hset : {D : PolygonDissection n | rootFaceDegree D = k} =
      (fun D => (dualTree hn D).toLocallyFinite) ⁻¹' {T : LocallyFinite.Tree | LocallyFinite.degree T + 1 = k} := by
    ext D
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [rootFaceDegree_eq_dual_root_add_one hn]
    rfl
  rw [hset, ← PMF.toOuterMeasure_map_apply, ← PMF.toMeasure_apply_eq_toOuterMeasure,
    Proposition1_4.main geometricTailCriticalParam_mem hn]
  rfl

theorem main :
    HasSum (fun k : ℕ => if 3 ≤ k then ((k : ℝ) - 1) * ((2 - Real.sqrt 2) / 2) ^ (k - 2) else 0)
        1 ∧
      ∀ k : ℕ, Tendsto (fun n : ℕ =>
        ((uniformDissectionPMF n).toOuterMeasure {D | rootFaceDegree D = k}).toReal) atTop
        (𝓝 (if 3 ≤ k then ((k : ℝ) - 1) * ((2 - Real.sqrt 2) / 2) ^ (k - 2) else 0)) := by
  refine ⟨hasSum_rootFaceDegree_limit, fun k => ?_⟩
  let S : Set PlaneTree := {t | t.rootDegree + 1 = k}
  have hlocal := Theorem3_1.main 1 S
  have hevent : {T : LocallyFinite.Tree | LocallyFinite.truncate 1 T ∈ S} =
      {T : LocallyFinite.Tree | LocallyFinite.degree T + 1 = k} := by
    ext T
    simp [S, LocallyFinite.truncate, PlaneTree.rootDegree]
  rw [hevent] at hlocal
  let : IsProbabilityMeasure (kestenLaw mu) := by
    rw [kestenLaw_eq_treeLaw]
    infer_instance
  have hreal := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hlocal
  rw [kesten_rootFaceDegree k] at hreal
  apply hreal.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (uniform_rootFaceDegree_eq_cond hn k).symm

end

end NoncrossingConfigurations.Proofs.Numbered.Proposition3_4
