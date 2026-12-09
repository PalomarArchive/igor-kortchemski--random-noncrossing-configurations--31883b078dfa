module

public import NoncrossingConfigurations.Defs
public import NoncrossingConfigurations.Proofs.Numbered.Proposition1_4
public import NoncrossingConfigurations.Proofs.Numbered.Proposition1_4Offspring
public import NoncrossingConfigurations.Proofs.Numbered.Theorem3_1
public import BGW.Spine.Construction
public import BGW.LocallyFinite.Branching
public import BGW.Combinatorics.Dissection.DualTreeEval
public import BGW.Combinatorics.Dissection.DualTreeAux8
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Proof of Proposition 3.6

The rightmost path of the dual tree is decomposed according to its root degree and last child.
Under the ordinary Galton--Watson law this gives a geometric law.  Under the spinal law it gives
the recurrence for the sum of two independent geometric laws.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set Asymptotics
open BGW BGW.Laminations BGW.Combinatorics.Dissection BGW.Combinatorics.NonCrossingTree
open BGW.StableTrees.LeafConditioning (toPlaneTree)
open scoped ENNReal NNReal BigOperators

namespace NoncrossingConfigurations.Proofs.Numbered.Proposition3_6

noncomputable section

open BGW.LocallyFinite
open BGW.Combinatorics.Dissection.Internal

/-- The event that the last-child path from the root first reaches a leaf at depth `d`. -/
private def rightmostLeafDepth : ℕ → Set Tree
  | 0 => {T | degree T = 0}
  | d + 1 => {T | degree T ≠ 0 ∧ child T (degree T) ∈ rightmostLeafDepth d}

/-- The same event, decomposed according to the positive root degree. -/
private def rightmostRootEvent (d k : ℕ) : Set Tree :=
  {T | degree T = k + 1 ∧ child T (k + 1) ∈ rightmostLeafDepth d}

private theorem rightmostLeafDepth_succ (d : ℕ) :
    rightmostLeafDepth (d + 1) = ⋃ k : ℕ, rightmostRootEvent d k := by
  ext T
  simp only [rightmostLeafDepth, Set.mem_ofPred_eq, Set.mem_iUnion, rightmostRootEvent]
  constructor
  · rintro ⟨hdeg, hlast⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hdeg
    exact ⟨k, hk, by
      have hlast' := hlast
      rw [hk] at hlast'
      simpa only [Nat.succ_eq_add_one] using hlast'⟩
  · rintro ⟨k, hdeg, hlast⟩
    exact ⟨by omega, by rwa [hdeg]⟩

private theorem measurableSet_rightmostRootEvent {d : ℕ} (hd : MeasurableSet (rightmostLeafDepth d))
    (k : ℕ) : MeasurableSet (rightmostRootEvent d k) := by
  exact (continuous_degree.measurable (measurableSet_singleton (k + 1))).inter
    (hd.preimage (continuous_child (k + 1)).measurable)

private theorem pairwise_disjoint_rightmostRootEvent (d : ℕ) :
    Pairwise (Function.onFun Disjoint (rightmostRootEvent d)) := by
  intro a b hab
  simp only [Function.onFun, Set.disjoint_left, rightmostRootEvent, Set.mem_ofPred_eq]
  intro T ha hb
  apply hab
  omega

private theorem measurableSet_rightmostLeafDepth (d : ℕ) :
    MeasurableSet (rightmostLeafDepth d) := by
  induction d with
  | zero => exact continuous_degree.measurable (measurableSet_singleton 0)
  | succ d ih =>
    rw [rightmostLeafDepth_succ]
    exact MeasurableSet.iUnion (measurableSet_rightmostRootEvent ih)

private def lastChildEvents (d k : ℕ) (i : Fin (k + 1)) : Set Tree :=
  if (i : ℕ) + 1 = k + 1 then rightmostLeafDepth d else Set.univ

private theorem rightmostRootEvent_eq_childrenEvent (d k : ℕ) :
    rightmostRootEvent d k = childrenEvent (k + 1) (lastChildEvents d k) := by
  ext T
  simp only [rightmostRootEvent, childrenEvent, lastChildEvents, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hdeg, hlast⟩
    refine ⟨hdeg, fun i => ?_⟩
    by_cases hi : (i : ℕ) + 1 = k + 1
    · rw [ite_eq_left hi]
      rwa [hi]
    · rw [ite_eq_right hi]
      exact Set.mem_univ _
  · rintro ⟨hdeg, hall⟩
    refine ⟨hdeg, ?_⟩
    have h := hall (Fin.last k)
    rw [ite_eq_left (by simp)] at h
    simpa [hdeg] using h

private theorem measurableSet_lastChildEvents {d : ℕ} (hd : MeasurableSet (rightmostLeafDepth d))
    (k : ℕ) (i : Fin (k + 1)) : MeasurableSet (lastChildEvents d k i) := by
  by_cases hi : (i : ℕ) + 1 = k + 1
  · rw [lastChildEvents, ite_eq_left hi]
    exact hd
  · rw [lastChildEvents, ite_eq_right hi]
    exact MeasurableSet.univ

private theorem bienayme_rightmostRootEvent (d k : ℕ) :
    bienaymeLaw mu.toMeasure (rightmostRootEvent d k) =
      mu (k + 1) * bienaymeLaw mu.toMeasure (rightmostLeafDepth d) := by
  classical
  rw [rightmostRootEvent_eq_childrenEvent, bienaymeLaw_childrenEvent mu.toMeasure (k + 1) (lastChildEvents d k)
    (measurableSet_lastChildEvents (measurableSet_rightmostLeafDepth d) k)]
  have hprod : (∏ i : Fin (k + 1), bienaymeLaw mu.toMeasure (lastChildEvents d k i)) =
      bienaymeLaw mu.toMeasure (rightmostLeafDepth d) := by
    calc
      _ = bienaymeLaw mu.toMeasure (lastChildEvents d k (Fin.last k)) := by
        apply Finset.prod_eq_single (s := Finset.univ) (Fin.last k)
        · intro i _ hi
          have hik : (i : ℕ) + 1 ≠ k + 1 := by
            intro h
            apply hi
            apply Fin.ext
            have hi' := i.isLt
            simp only [Fin.val_last]
            omega
          have hik' : (i : ℕ) ≠ k := by omega
          simp [lastChildEvents, hik']
        · intro hi
          exact (hi (Finset.mem_univ _)).elim
      _ = _ := by simp [lastChildEvents]
  rw [hprod, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

private theorem bienayme_rightmostLeafDepth_succ (d : ℕ) :
    bienaymeLaw mu.toMeasure (rightmostLeafDepth (d + 1)) =
      (∑' k : ℕ, mu (k + 1)) * bienaymeLaw mu.toMeasure (rightmostLeafDepth d) := by
  rw [rightmostLeafDepth_succ, measure_iUnion (pairwise_disjoint_rightmostRootEvent d)
    (measurableSet_rightmostRootEvent (measurableSet_rightmostLeafDepth d))]
  simp_rw [bienayme_rightmostRootEvent]
  exact ENNReal.tsum_mul_right

-- Copied from random-trees-lean,
-- BGW/StableTrees/IndexOne/Witness.lean (private there).
private def natSuccEquivRightmost : ℕ ≃ {n : ℕ // n ≠ 0} where
  toFun n := ⟨n + 1, Nat.succ_ne_zero _⟩
  invFun n := n.val - 1
  left_inv n := by simp
  right_inv n := by
    rcases n with ⟨n, hn⟩
    apply Subtype.ext
    simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]

-- Copied from random-trees-lean,
-- BGW/StableTrees/IndexOne/Witness.lean (private there).
private lemma tsum_nat_succ_eq_tsum_ne_zero_rightmost (f : ℕ → ℝ≥0∞) :
    ∑' n : ℕ, f (n + 1) = ∑' n : ℕ, @ite ℝ≥0∞ (n = 0) (Classical.propDecidable (n = 0)) 0 (f n) := by
  classical
  calc
    ∑' n : ℕ, f (n + 1) = ∑' n : {n : ℕ // n ≠ 0}, f n.val := by
      simpa [natSuccEquivRightmost] using
        (natSuccEquivRightmost.tsum_eq (fun n : {n : ℕ // n ≠ 0} => f n.val))
    _ = ∑' n : ℕ, @ite ℝ≥0∞ (n = 0) (Classical.propDecidable (n = 0)) 0 (f n) := by
      calc
        _ = ∑' n : ℕ, {n : ℕ | n ≠ 0}.indicator (fun n => f n) n := tsum_subtype _ _
        _ = _ := by
          congr 1
          funext n
          by_cases hn : n = 0 <;> simp [hn]

private theorem offspring_shift_mass :
    mu 0 + (∑' k : ℕ, mu (k + 1)) = 1 := by
  classical
  calc
    mu 0 + (∑' k : ℕ, mu (k + 1)) =
        mu 0 + ∑' k : ℕ, @ite ℝ≥0∞ (k = 0) (Classical.propDecidable (k = 0)) 0 (mu k) := by
      rw [tsum_nat_succ_eq_tsum_ne_zero_rightmost]
    _ = ∑' k : ℕ, mu k := (ENNReal.tsum_eq_add_tsum_ite (f := mu) 0).symm
    _ = 1 := mu.tsum_coe

private theorem offspring_shift_mass_eq :
    (∑' k : ℕ, mu (k + 1)) = 1 - mu 0 := by
  apply ENNReal.eq_sub_of_add_eq (mu.apply_ne_top 0)
  simpa only [add_comm] using offspring_shift_mass

private theorem offspring_shift_weighted :
    (∑' k : ℕ, (k : ℝ≥0∞) * mu (k + 1)) + (∑' k : ℕ, mu (k + 1)) = 1 := by
  have hshift : (∑' k : ℕ, (k : ℝ≥0∞) * mu (k + 1)) +
      (∑' k : ℕ, mu (k + 1)) = ∑' k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞) * mu (k + 1) := by
    rw [← ENNReal.tsum_add]
    apply tsum_congr
    intro k
    simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  rw [hshift]
  have hmean := (BGW.StableTrees.isCritical_iff_offspringMean_eq_one mu).mp
    isCritical_geometricTailCriticalOffspring
  rw [offspringMean_toMeasure] at hmean
  have hsum : (∑' k : ℕ, (k : ℝ≥0∞) * mu k) =
      ∑' k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞) * mu (k + 1) := by
    calc
      (∑' k : ℕ, (k : ℝ≥0∞) * mu k) =
          (0 : ℝ≥0∞) + ∑' k : ℕ, (k : ℝ≥0∞) * mu k := by simp
      _ = ∑' k : ℕ, @ite ℝ≥0∞ (k = 0) (Classical.propDecidable (k = 0)) 0 ((k : ℝ≥0∞) * mu k) := by
        rw [ENNReal.tsum_eq_add_tsum_ite 0]
        simp
      _ = _ := (tsum_nat_succ_eq_tsum_ne_zero_rightmost
        (fun k : ℕ => (k : ℝ≥0∞) * mu k)).symm
  rw [← hsum, hmean]

private theorem offspring_shift_weighted_eq :
    (∑' k : ℕ, (k : ℝ≥0∞) * mu (k + 1)) = mu 0 := by
  have htailtop : (∑' k : ℕ, mu (k + 1)) ≠ ⊤ := by
    have hle : (∑' k : ℕ, mu (k + 1)) ≤ 1 := by
      calc
        _ ≤ mu 0 + ∑' k : ℕ, mu (k + 1) := by simp
        _ = 1 := offspring_shift_mass
    exact ne_of_lt (hle.trans_lt ENNReal.one_lt_top)
  have hw := ENNReal.eq_sub_of_add_eq htailtop offspring_shift_weighted
  have hz : mu 0 = 1 - (∑' k : ℕ, mu (k + 1)) :=
    ENNReal.eq_sub_of_add_eq htailtop (by simpa only [add_comm] using offspring_shift_mass)
  exact hw.trans hz.symm

private theorem bienayme_rightmostLeafDepth_zero :
    bienaymeLaw mu.toMeasure (rightmostLeafDepth 0) = mu 0 := by
  have hmap := congrArg (fun M : Measure ℕ => M {0}) (bienaymeLaw_map_degree mu.toMeasure)
  rw [Measure.map_apply continuous_degree.measurable (measurableSet_singleton 0),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at hmap
  change bienaymeLaw mu.toMeasure (degree ⁻¹' {0}) = mu 0
  exact hmap

private theorem bienayme_rightmostLeafDepth (d : ℕ) :
    bienaymeLaw mu.toMeasure (rightmostLeafDepth d) = mu 0 * (1 - mu 0) ^ d := by
  induction d with
  | zero => simp [bienayme_rightmostLeafDepth_zero]
  | succ d ih =>
    rw [bienayme_rightmostLeafDepth_succ, ih, offspring_shift_mass_eq, pow_succ]
    ac_rfl

private theorem mu_zero_value : mu 0 = ENNReal.ofReal (2 - Real.sqrt 2) :=
  Proposition1_4Offspring.main.2.2.2.1

private theorem one_sub_mu_zero_value : 1 - mu 0 = ENNReal.ofReal (Real.sqrt 2 - 1) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsUpper : Real.sqrt 2 < 2 := by nlinarith
  rw [mu_zero_value, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by nlinarith)]
  congr 1
  ring

private theorem bienayme_rightmostLeafDepth_toReal (d : ℕ) :
    (bienaymeLaw mu.toMeasure (rightmostLeafDepth d)).toReal =
      (2 - Real.sqrt 2) * (Real.sqrt 2 - 1) ^ d := by
  rw [bienayme_rightmostLeafDepth, one_sub_mu_zero_value, mu_zero_value,
    ENNReal.toReal_mul, ENNReal.toReal_pow]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs1 : 1 < Real.sqrt 2 := by nlinarith
  have hsUpper : Real.sqrt 2 < 2 := by nlinarith
  simp [ENNReal.toReal_ofReal (by nlinarith : 0 ≤ 2 - Real.sqrt 2),
    ENNReal.toReal_ofReal (by nlinarith : 0 ≤ Real.sqrt 2 - 1)]


private theorem offspringMean_mu : offspringMean mu.toMeasure = 1 :=
  (BGW.StableTrees.isCritical_iff_offspringMean_eq_one mu).mp
    isCritical_geometricTailCriticalOffspring

private theorem offspringMean_mu_ne_zero : offspringMean mu.toMeasure ≠ 0 := by
  rw [offspringMean_mu]
  exact one_ne_zero

private theorem offspringMean_mu_ne_top : offspringMean mu.toMeasure ≠ ⊤ := by
  rw [offspringMean_mu]
  exact ENNReal.one_ne_top

private def spinalRightmostLeafDepth (d : ℕ) : Set (Tree × (ℕ → ℕ)) :=
  Prod.fst ⁻¹' rightmostLeafDepth d

private def spinalRightmostRootEvent (d k : ℕ) (j : Fin (k + 1)) :
    Set (Tree × (ℕ → ℕ)) :=
  {z | degree z.1 = k + 1 ∧ z.2 0 = j.val + 1 ∧
    (∀ i, child z.1 (i.val + 1) ∈ lastChildEvents d k i) ∧
      (fun n => z.2 (n + 1)) ∈ Set.univ}

private theorem treeLaw_rightmostLeafDepth (d : ℕ) :
    Spine.treeLaw mu.toMeasure offspringMean_mu_ne_zero offspringMean_mu_ne_top
        (rightmostLeafDepth d) =
      Spine.jointLaw mu.toMeasure offspringMean_mu_ne_zero offspringMean_mu_ne_top
        (spinalRightmostLeafDepth d) := by
  rw [Spine.treeLaw, Measure.map_apply measurable_fst (measurableSet_rightmostLeafDepth d)]
  rfl

private theorem measurableSet_spinalRightmostRootEvent (d k : ℕ) (j : Fin (k + 1)) :
    MeasurableSet (spinalRightmostRootEvent d k j) := by
  have hd : MeasurableSet {z : Tree × (ℕ → ℕ) | degree z.1 = k + 1} :=
    (continuous_degree.measurable.comp measurable_fst) (measurableSet_singleton (k + 1))
  have hi : MeasurableSet {z : Tree × (ℕ → ℕ) | z.2 0 = j.val + 1} := by
    have hm : Measurable (fun z : Tree × (ℕ → ℕ) => z.2 0) :=
      (measurable_pi_apply 0).comp measurable_snd
    exact hm (measurableSet_singleton (j.val + 1))
  have hc : MeasurableSet {z : Tree × (ℕ → ℕ) |
      ∀ i, child z.1 (i.val + 1) ∈ lastChildEvents d k i} := by
    rw [show {z : Tree × (ℕ → ℕ) | ∀ i, child z.1 (i.val + 1) ∈ lastChildEvents d k i} =
      ⋂ i, (fun z => child z.1 (i.val + 1)) ⁻¹' lastChildEvents d k i by ext z; simp]
    exact MeasurableSet.iInter fun i =>
      (measurableSet_lastChildEvents (measurableSet_rightmostLeafDepth d) k i).preimage
        ((continuous_child (i.val + 1)).measurable.comp measurable_fst)
  rw [show spinalRightmostRootEvent d k j =
    {z : Tree × (ℕ → ℕ) | degree z.1 = k + 1} ∩
      {z | z.2 0 = j.val + 1} ∩
      {z | ∀ i, child z.1 (i.val + 1) ∈ lastChildEvents d k i} ∩
      {z | (fun n => z.2 (n + 1)) ∈ Set.univ} by
    ext z
    simp only [spinalRightmostRootEvent, Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto]
  exact ((hd.inter hi).inter hc).inter MeasurableSet.univ

private theorem pairwise_disjoint_spinalRightmostRootEvent (d k : ℕ) :
    Pairwise (Function.onFun Disjoint (spinalRightmostRootEvent d k)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro z hzi hzj
  apply hij
  have h := hzi.2.1.symm.trans hzj.2.1
  apply Fin.ext
  omega

private theorem pairwise_disjoint_spinalRightmostRootEvent_degree (d : ℕ) :
    Pairwise (Function.onFun Disjoint (fun k => ⋃ j, spinalRightmostRootEvent d k j)) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  intro z hza hzb
  simp only [Set.mem_iUnion] at hza hzb
  obtain ⟨i, hi⟩ := hza
  obtain ⟨j, hj⟩ := hzb
  apply hab
  exact Nat.add_right_cancel (hi.1.symm.trans hj.1)

-- Copied from random-trees-lean,
-- BGW/Spine/FiniteGeneration.lean (private there).
private theorem valid_spine_ae_rightmost (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) :
    ∀ᵐ z ∂Spine.jointLaw μ hm0 hmfin, 1 ≤ z.2 0 ∧ z.2 0 ≤ degree z.1 := by
  have hm : Measurable (fun z : (ℕ → BGW.Spine.SpineStep) × Offspring =>
      (Spine.spinalTree z.1 z.2, fun n => (z.1 n).1.2)) := by
    apply Spine.measurable_spinalTree.prodMk
    fun_prop
  have hv : MeasurableSet {z : Tree × (ℕ → ℕ) | 1 ≤ z.2 0 ∧ z.2 0 ≤ degree z.1} := by
    have ho : Measurable (fun z : Tree × (ℕ → ℕ) => z.2 0) :=
      (measurable_pi_apply 0).comp measurable_snd
    exact (measurableSet_le measurable_const ho).inter
      (measurableSet_le ho (continuous_degree.measurable.comp measurable_fst))
  rw [Spine.jointLaw, MeasureTheory.ae_map_iff hm.aemeasurable hv]
  exact Filter.Eventually.of_forall fun z => by
    simpa [Spine.spinalTree, Spine.spinalField, Spine.spineAddress] using (z.1 0).2

private theorem spinalRightmostLeafDepth_succ_ae (d : ℕ) :
    (⋃ k, ⋃ j, spinalRightmostRootEvent d k j) =ᵐ[
      Spine.jointLaw mu.toMeasure offspringMean_mu_ne_zero offspringMean_mu_ne_top]
      spinalRightmostLeafDepth (d + 1) := by
  filter_upwards [valid_spine_ae_rightmost mu.toMeasure offspringMean_mu_ne_zero
    offspringMean_mu_ne_top] with z hz
  simp only [Set.mem_iUnion, spinalRightmostRootEvent, spinalRightmostLeafDepth,
    rightmostLeafDepth, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ, and_true]
  apply propext
  constructor
  · rintro ⟨k, j, hdeg, hj, hall⟩
    refine ⟨by omega, ?_⟩
    have hlast := hall (Fin.last k)
    rw [lastChildEvents, ite_eq_left (by simp)] at hlast
    rwa [hdeg]
  · rintro ⟨hdeg, hlast⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hdeg
    have hv : 1 ≤ z.2 0 ∧ z.2 0 ≤ k + 1 := by simpa [hk] using hz
    let j : Fin (k + 1) := ⟨z.2 0 - 1, by omega⟩
    refine ⟨k, j, hk, ?_, ?_⟩
    · dsimp [j]
      omega
    · intro i
      by_cases hi : (i : ℕ) + 1 = k + 1
      · rw [lastChildEvents, ite_eq_left hi]
        have hlast' := hlast
        rw [hk] at hlast'
        have hindex : (i : ℕ) + 1 = k.succ := by omega
        rw [hindex]
        exact hlast'
      · rw [lastChildEvents, ite_eq_right hi]
        exact Set.mem_univ _


private theorem bienayme_lastChildEvents_prod_erase (d k : ℕ) (j : Fin (k + 1)) :
    (∏ i ∈ Finset.univ.erase j, bienaymeLaw mu.toMeasure (lastChildEvents d k i)) =
      if j = Fin.last k then 1 else bienaymeLaw mu.toMeasure (rightmostLeafDepth d) := by
  classical
  by_cases hj : j = Fin.last k
  · subst j
    rw [ite_eq_left rfl]
    apply Finset.prod_eq_one
    intro i hi
    have hine : i ≠ Fin.last k := (Finset.mem_erase.mp hi).1
    have hik : (i : ℕ) + 1 ≠ k + 1 := by
      intro h
      apply hine
      apply Fin.ext
      simp only [Fin.val_last]
      omega
    rw [lastChildEvents, ite_eq_right hik]
    exact measure_univ
  · rw [ite_eq_right hj]
    calc
      _ = bienaymeLaw mu.toMeasure (lastChildEvents d k (Fin.last k)) := by
        apply Finset.prod_eq_single_of_mem (Fin.last k)
        · exact Finset.mem_erase.mpr ⟨Ne.symm hj, Finset.mem_univ _⟩
        · intro i hi hne
          have hik : (i : ℕ) + 1 ≠ k + 1 := by
            intro h
            apply hne
            apply Fin.ext
            simp only [Fin.val_last]
            omega
          rw [lastChildEvents, ite_eq_right hik]
          exact measure_univ
      _ = _ := by simp [lastChildEvents]

private theorem jointLaw_spinalRightmostRootEvent (d k : ℕ) (j : Fin (k + 1)) :
    Spine.jointLaw mu.toMeasure offspringMean_mu_ne_zero offspringMean_mu_ne_top
        (spinalRightmostRootEvent d k j) =
      (mu.toMeasure {k + 1} / offspringMean mu.toMeasure) *
        if j = Fin.last k then
          Spine.jointLaw mu.toMeasure offspringMean_mu_ne_zero offspringMean_mu_ne_top
            (spinalRightmostLeafDepth d)
        else bienaymeLaw mu.toMeasure (rightmostLeafDepth d) := by
  classical
  rw [spinalRightmostRootEvent, Spine.jointLaw_root mu.toMeasure offspringMean_mu_ne_zero
    offspringMean_mu_ne_top j (lastChildEvents d k)
    (measurableSet_lastChildEvents (measurableSet_rightmostLeafDepth d) k) Set.univ
    MeasurableSet.univ, bienayme_lastChildEvents_prod_erase]
  by_cases hj : j = Fin.last k
  · subst j
    rw [ite_eq_left rfl]
    have hrect : lastChildEvents d k (Fin.last k) ×ˢ Set.univ =
        spinalRightmostLeafDepth d := by
      ext z
      simp [lastChildEvents, spinalRightmostLeafDepth]
    rw [hrect]
    simp
  · have hj' : j.val + 1 ≠ k + 1 := by
      intro h
      apply hj
      apply Fin.ext
      simp only [Fin.val_last]
      omega
    have hjval : j.val ≠ k := by omega
    have hrect : lastChildEvents d k j ×ˢ (Set.univ : Set (ℕ → ℕ)) = Set.univ := by
      ext z
      simp [lastChildEvents, hjval]
    rw [hrect]
    simp only [measure_univ, mul_one, hj, ↓reduceIte]


private theorem sum_jointLaw_spinalRightmostRootEvent (d k : ℕ) :
    (∑' j : Fin (k + 1),
      Spine.jointLaw mu.toMeasure offspringMean_mu_ne_zero offspringMean_mu_ne_top
        (spinalRightmostRootEvent d k j)) =
      (mu.toMeasure {k + 1} / offspringMean mu.toMeasure) *
        (Spine.jointLaw mu.toMeasure offspringMean_mu_ne_zero offspringMean_mu_ne_top
            (spinalRightmostLeafDepth d) +
          (k : ℝ≥0∞) * bienaymeLaw mu.toMeasure (rightmostLeafDepth d)) := by
  classical
  rw [tsum_fintype]
  simp_rw [jointLaw_spinalRightmostRootEvent]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Fin.last k))]
  simp only
  have hoff : (∑ j ∈ Finset.univ.erase (Fin.last k),
      (mu.toMeasure {k + 1} / offspringMean mu.toMeasure) *
        if j = Fin.last k then
          Spine.jointLaw mu.toMeasure offspringMean_mu_ne_zero offspringMean_mu_ne_top
            (spinalRightmostLeafDepth d)
        else bienaymeLaw mu.toMeasure (rightmostLeafDepth d)) =
      (k : ℝ≥0∞) * ((mu.toMeasure {k + 1} / offspringMean mu.toMeasure) *
        bienaymeLaw mu.toMeasure (rightmostLeafDepth d)) := by
    have hone : ∀ j ∈ Finset.univ.erase (Fin.last k),
        (mu.toMeasure {k + 1} / offspringMean mu.toMeasure) *
          (if j = Fin.last k then
            Spine.jointLaw mu.toMeasure offspringMean_mu_ne_zero offspringMean_mu_ne_top
              (spinalRightmostLeafDepth d)
          else bienaymeLaw mu.toMeasure (rightmostLeafDepth d)) =
        (mu.toMeasure {k + 1} / offspringMean mu.toMeasure) *
          bienaymeLaw mu.toMeasure (rightmostLeafDepth d) := by
      intro j hj
      rw [ite_eq_right (Finset.mem_erase.mp hj).1]
    rw [Finset.sum_congr rfl hone, Finset.sum_const, Finset.card_erase_of_mem
      (Finset.mem_univ (Fin.last k)), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel, nsmul_eq_mul]
  rw [hoff]
  simp only [ite_true]
  ring

private theorem treeLaw_rightmostLeafDepth_succ (d : ℕ) :
    Spine.treeLaw mu.toMeasure offspringMean_mu_ne_zero offspringMean_mu_ne_top
        (rightmostLeafDepth (d + 1)) =
      (1 - mu 0) * Spine.treeLaw mu.toMeasure offspringMean_mu_ne_zero offspringMean_mu_ne_top
          (rightmostLeafDepth d) +
        mu 0 * bienaymeLaw mu.toMeasure (rightmostLeafDepth d) := by
  classical
  rw [treeLaw_rightmostLeafDepth]
  calc
    _ = Spine.jointLaw mu.toMeasure offspringMean_mu_ne_zero offspringMean_mu_ne_top
        (⋃ k, ⋃ j, spinalRightmostRootEvent d k j) :=
      measure_congr (spinalRightmostLeafDepth_succ_ae d).symm
    _ = ∑' k : ℕ, Spine.jointLaw mu.toMeasure offspringMean_mu_ne_zero offspringMean_mu_ne_top
        (⋃ j, spinalRightmostRootEvent d k j) := by
      rw [measure_iUnion (pairwise_disjoint_spinalRightmostRootEvent_degree d)
        (fun k => MeasurableSet.iUnion (measurableSet_spinalRightmostRootEvent d k))]
    _ = ∑' k : ℕ, ∑' j : Fin (k + 1),
        Spine.jointLaw mu.toMeasure offspringMean_mu_ne_zero offspringMean_mu_ne_top
          (spinalRightmostRootEvent d k j) := by
      apply tsum_congr
      intro k
      exact measure_iUnion (pairwise_disjoint_spinalRightmostRootEvent d k)
        (measurableSet_spinalRightmostRootEvent d k)
    _ = ∑' k : ℕ, mu (k + 1) *
        (Spine.jointLaw mu.toMeasure offspringMean_mu_ne_zero offspringMean_mu_ne_top
            (spinalRightmostLeafDepth d) +
          (k : ℝ≥0∞) * bienaymeLaw mu.toMeasure (rightmostLeafDepth d)) := by
      apply tsum_congr
      intro k
      rw [sum_jointLaw_spinalRightmostRootEvent, PMF.toMeasure_apply_singleton _ _
        (measurableSet_singleton _), offspringMean_mu, div_one]
    _ = (∑' k : ℕ, mu (k + 1) *
          Spine.jointLaw mu.toMeasure offspringMean_mu_ne_zero offspringMean_mu_ne_top
            (spinalRightmostLeafDepth d)) +
        ∑' k : ℕ, mu (k + 1) * ((k : ℝ≥0∞) *
          bienaymeLaw mu.toMeasure (rightmostLeafDepth d)) := by
      simp_rw [mul_add]
      exact ENNReal.tsum_add
    _ = (∑' k : ℕ, mu (k + 1)) *
          Spine.jointLaw mu.toMeasure offspringMean_mu_ne_zero offspringMean_mu_ne_top
            (spinalRightmostLeafDepth d) +
        (∑' k : ℕ, (k : ℝ≥0∞) * mu (k + 1)) *
          bienaymeLaw mu.toMeasure (rightmostLeafDepth d) := by
      congr 1
      · exact ENNReal.tsum_mul_right
      · calc
          _ = ∑' k : ℕ, ((k : ℝ≥0∞) * mu (k + 1)) *
              bienaymeLaw mu.toMeasure (rightmostLeafDepth d) := by
            apply tsum_congr
            intro k
            ac_rfl
          _ = _ := ENNReal.tsum_mul_right
    _ = _ := by
      rw [offspring_shift_mass_eq, offspring_shift_weighted_eq,
        ← treeLaw_rightmostLeafDepth]


private theorem treeLaw_rightmostLeafDepth_zero :
    Spine.treeLaw mu.toMeasure offspringMean_mu_ne_zero offspringMean_mu_ne_top
      (rightmostLeafDepth 0) = 0 := by
  have hmap := congrArg (fun M : Measure ℕ => M {0})
    (Spine.treeLaw_map_degree mu.toMeasure offspringMean_mu_ne_zero offspringMean_mu_ne_top)
  rw [Measure.map_apply continuous_degree.measurable (measurableSet_singleton 0)] at hmap
  change Spine.treeLaw mu.toMeasure offspringMean_mu_ne_zero offspringMean_mu_ne_top
    (degree ⁻¹' {0}) = 0
  rw [hmap, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    Spine.sizeBiased_zero]

private theorem treeLaw_diagonalDepth (k : ℕ) :
    Spine.treeLaw mu.toMeasure offspringMean_mu_ne_zero offspringMean_mu_ne_top
        (rightmostLeafDepth (k + 1)) =
      ((k + 1 : ℕ) : ℝ≥0∞) * mu 0 ^ 2 * (1 - mu 0) ^ k := by
  induction k with
  | zero =>
    have h := treeLaw_rightmostLeafDepth_succ 0
    rw [treeLaw_rightmostLeafDepth_zero, bienayme_rightmostLeafDepth_zero,
      mul_zero, zero_add] at h
    simpa [pow_two] using h
  | succ k ih =>
    rw [treeLaw_rightmostLeafDepth_succ, ih, bienayme_rightmostLeafDepth]
    simp only [Nat.cast_add, Nat.cast_one, pow_succ]
    ring

private theorem kestenLaw_eq_treeLaw :
    kestenLaw mu = Spine.treeLaw mu.toMeasure offspringMean_mu_ne_zero offspringMean_mu_ne_top := by
  rw [kestenLaw, dite_eq_left ⟨offspringMean_mu_ne_zero, offspringMean_mu_ne_top⟩]

private theorem kesten_diagonalDepth_toReal (k : ℕ) :
    (kestenLaw mu (rightmostLeafDepth (k + 1))).toReal =
      ((k : ℝ) + 1) * (2 - Real.sqrt 2) ^ 2 * (Real.sqrt 2 - 1) ^ k := by
  rw [kestenLaw_eq_treeLaw, treeLaw_diagonalDepth, one_sub_mu_zero_value, mu_zero_value]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsUpper : Real.sqrt 2 < 2 := by nlinarith
  simp only [ENNReal.toReal_mul,
    ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by nlinarith : 0 ≤ 2 - Real.sqrt 2),
    ENNReal.toReal_ofReal (by nlinarith : 0 ≤ Real.sqrt 2 - 1), Nat.cast_add, Nat.cast_one]
  norm_cast


private theorem child_toLocallyFinite_truncate_last (d : ℕ) (T : Tree) (hdeg : degree T ≠ 0) :
    child (truncate (d + 2) T).toLocallyFinite (degree T) =
      (truncate (d + 1) (child T (degree T))).toLocallyFinite := by
  have hi : degree T - 1 < degree T := by omega
  have hc : (truncate (d + 2) T).children[degree T - 1]? =
      some (truncate (d + 1) (child T ((degree T - 1) + 1))) := by
    simp [truncate, hi]
  have h := PlaneTree.child_toLocallyFinite (degree T - 1) hc
  simpa [PlaneTree.degree_toLocallyFinite, truncate, PlaneTree.rootDegree,
    Nat.sub_add_cancel (Nat.pos_of_ne_zero hdeg)] using h

private theorem mem_rightmostLeafDepth_iff_truncate (d : ℕ) (T : Tree) :
    T ∈ rightmostLeafDepth d ↔ (truncate (d + 1) T).toLocallyFinite ∈ rightmostLeafDepth d := by
  induction d generalizing T with
  | zero => simp [rightmostLeafDepth, truncate, PlaneTree.rootDegree]
  | succ d ih =>
    simp only [rightmostLeafDepth, Set.mem_ofPred_eq]
    rw [show degree (truncate (d + 1 + 1) T).toLocallyFinite = degree T by
      simp [truncate, PlaneTree.rootDegree]]
    by_cases hdeg : degree T = 0
    · simp [hdeg]
    · rw [child_toLocallyFinite_truncate_last d T hdeg]
      exact and_congr Iff.rfl (ih (child T (degree T)))

private def truncatedRightmostLeafDepth (d : ℕ) : Set PlaneTree :=
  {t | t.toLocallyFinite ∈ rightmostLeafDepth d}

private theorem truncate_mem_rightmostLeafDepth (d : ℕ) :
    {T : Tree | truncate (d + 1) T ∈ truncatedRightmostLeafDepth d} = rightmostLeafDepth d := by
  ext T
  exact (mem_rightmostLeafDepth_iff_truncate d T).symm


private theorem hasSum_geometric_mu :
    HasSum (fun j : ℕ => (2 - Real.sqrt 2) * (Real.sqrt 2 - 1) ^ j) 1 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs1 : 1 < Real.sqrt 2 := by nlinarith
  have hsUpper : Real.sqrt 2 < 2 := by nlinarith
  have hr0 : 0 ≤ Real.sqrt 2 - 1 := by linarith
  have hr1 : Real.sqrt 2 - 1 < 1 := by linarith
  have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (2 - Real.sqrt 2)
  rw [show 1 - (Real.sqrt 2 - 1) = 2 - Real.sqrt 2 by ring,
    mul_inv_cancel₀ (by nlinarith : (2 - Real.sqrt 2) ≠ 0)] at h
  exact h

private theorem geometric_convolution (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1),
      (2 - Real.sqrt 2) * (Real.sqrt 2 - 1) ^ j *
        ((2 - Real.sqrt 2) * (Real.sqrt 2 - 1) ^ (k - j))) =
      ((k : ℝ) + 1) * (2 - Real.sqrt 2) ^ 2 * (Real.sqrt 2 - 1) ^ k := by
  calc
    _ = ∑ _j ∈ Finset.range (k + 1),
        (2 - Real.sqrt 2) ^ 2 * (Real.sqrt 2 - 1) ^ k := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      calc
        _ = (2 - Real.sqrt 2) ^ 2 *
            ((Real.sqrt 2 - 1) ^ j * (Real.sqrt 2 - 1) ^ (k - j)) := by ring
        _ = _ := by rw [← pow_add, Nat.add_sub_of_le hjk]
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring


private theorem nextDart_getLast_kids {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n)
    (P : Span D) (hP : 1 < width P) (hk : kids P ≠ []) :
    nextDart D (fwd ((kids P).getLast hk)) = back P := by
  have hpos : 0 < (kids P).length := List.length_pos_of_ne_nil hk
  have hlen : (cycle P).length = (kids P).length + 1 := by simp [cycle]
  have h := cycle_next hn D P hP (kids P).length (by omega)
  have hmod : (((kids P).length + 1) % (cycle P).length) = 0 := by
    rw [hlen, Nat.mod_self]
  rw [hmod] at h
  have hz : (cycle P)[0]? = some (back P) := by simp [cycle]
  rw [hz] at h
  have hi : (kids P).length - 1 < (kids P).length := by omega
  have hkget : (kids P)[(kids P).length - 1]? =
      some ((kids P)[(kids P).length - 1]) := List.getElem?_eq_getElem hi
  have hmap := List.getElem?_map (f := fwd) (l := kids P) (i := (kids P).length - 1)
  rw [hkget, Option.map_some] at hmap
  have hlast : (cycle P)[(kids P).length]? =
      some (fwd ((kids P)[(kids P).length - 1])) := by
    change (back P :: (kids P).map fwd)[(kids P).length]? = _
    conv_lhs =>
      rw [show (kids P).length = (kids P).length - 1 + 1 by omega]
    simpa only [List.getElem?_cons_succ] using hmap
  rw [hlast, Option.map_some] at h
  have hget : (kids P).getLast hk = (kids P)[(kids P).length - 1] :=
    List.getLast_eq_getElem hk
  rw [hget]
  exact Option.some.inj h

private theorem hi_getLast_kids {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n)
    (P : Span D) (hP : 1 < width P) (hk : kids P ≠ []) :
    hi ((kids P).getLast hk) = hi P := by
  have h := congrArg Prod.fst (nextDart_getLast_kids hn D P hP hk)
  apply cutVertex_injective n
  simpa [nextDart, fwd, back] using h

private theorem child_spanTree_getLast {n : ℕ} {D : PolygonDissection n}
    (P : Span D) (hk : kids P ≠ []) :
    child (spanTree P).toLocallyFinite (spanTree P).rootDegree =
      (spanTree ((kids P).getLast hk)).toLocallyFinite := by
  have hpos : 0 < (kids P).length := List.length_pos_of_ne_nil hk
  have hi : (kids P).length - 1 < (kids P).length := by omega
  have hget : (spanTree P).children[(kids P).length - 1]? =
      some (spanTree ((kids P).getLast hk)) := by
    rw [children_spanTree]
    have hmap := List.getElem?_map (f := spanTree) (l := kids P) (i := (kids P).length - 1)
    have hkget : (kids P)[(kids P).length - 1]? =
        some ((kids P)[(kids P).length - 1]) := List.getElem?_eq_getElem hi
    rw [hkget, Option.map_some] at hmap
    rw [List.getLast_eq_getElem hk]
    exact hmap
  have hchild := PlaneTree.child_toLocallyFinite ((kids P).length - 1) hget
  simpa [BGW.PlaneTree.rootDegree, children_spanTree,
    Nat.sub_add_cancel hpos] using hchild


private noncomputable def rightmostDepthSpan {n : ℕ} {D : PolygonDissection n} (P : Span D) : ℕ :=
  if hk : kids P = [] then 0 else rightmostDepthSpan ((kids P).getLast hk) + 1
termination_by width P
decreasing_by
  exact kid_width_lt (List.getLast_mem _)

private noncomputable def rightmostSpans {n : ℕ} {D : PolygonDissection n} (P : Span D) :
    List (Span D) :=
  if hk : kids P = [] then [] else
    (if 1 < width ((kids P).getLast hk) then [(kids P).getLast hk] else []) ++
      rightmostSpans ((kids P).getLast hk)
termination_by width P
decreasing_by
  exact kid_width_lt (List.getLast_mem _)

private theorem rightmostDepthSpan_toLocallyFinite {n : ℕ} {D : PolygonDissection n}
    (P : Span D) : (spanTree P).toLocallyFinite ∈ rightmostLeafDepth (rightmostDepthSpan P) := by
  generalize hW : width P = m
  induction m using Nat.strong_induction_on generalizing P with
  | h m ih =>
    rw [rightmostDepthSpan]
    split_ifs with hk
    · simp [rightmostLeafDepth, BGW.PlaneTree.rootDegree, children_spanTree, hk]
    · change degree (spanTree P).toLocallyFinite ≠ 0 ∧
        child (spanTree P).toLocallyFinite (spanTree P).rootDegree ∈
          rightmostLeafDepth (rightmostDepthSpan ((kids P).getLast hk))
      have hQ : (kids P).getLast hk ∈ kids P := List.getLast_mem _
      refine ⟨?_, ?_⟩
      · simp [BGW.PlaneTree.rootDegree, children_spanTree, hk]
      · rw [child_spanTree_getLast]
        have hlt : width ((kids P).getLast hk) < m := by
          rw [← hW]
          exact kid_width_lt hQ
        exact ih (width ((kids P).getLast hk)) hlt _ rfl


private theorem rightmostDepthSpan_nil {n : ℕ} {D : PolygonDissection n}
    {P : Span D} (hk : kids P = []) : rightmostDepthSpan P = 0 := by
  rw [rightmostDepthSpan, dite_eq_left hk]

private theorem rightmostDepthSpan_ne_nil {n : ℕ} {D : PolygonDissection n}
    {P : Span D} (hk : kids P ≠ []) :
    rightmostDepthSpan P = rightmostDepthSpan ((kids P).getLast hk) + 1 := by
  rw [rightmostDepthSpan, dite_eq_right hk]

private theorem rightmostSpans_nil {n : ℕ} {D : PolygonDissection n}
    {P : Span D} (hk : kids P = []) : rightmostSpans P = [] := by
  rw [rightmostSpans, dite_eq_left hk]

private theorem rightmostSpans_ne_nil {n : ℕ} {D : PolygonDissection n}
    {P : Span D} (hk : kids P ≠ []) :
    rightmostSpans P =
      (if 1 < width ((kids P).getLast hk) then [(kids P).getLast hk] else []) ++
        rightmostSpans ((kids P).getLast hk) := by
  rw [rightmostSpans, dite_eq_right hk]

private theorem hi_of_mem_rightmostSpans {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    (P : Span D) (hP : 1 < width P) {Q : Span D}
    (hQ : Q ∈ rightmostSpans P) : hi Q = hi P := by
  generalize hW : width P = m
  induction m using Nat.strong_induction_on generalizing P with
  | h m ih =>
    have hk : kids P ≠ [] := by
      intro hknil
      rw [rightmostSpans_nil hknil] at hQ
      simp at hQ
    rw [rightmostSpans_ne_nil hk] at hQ
    let R := (kids P).getLast hk
    have hR : R ∈ kids P := List.getLast_mem _
    have hRlt : width R < m := by
      rw [← hW]
      exact kid_width_lt hR
    by_cases hRnon : 1 < width R
    · rw [ite_eq_left hRnon, List.singleton_append, List.mem_cons] at hQ
      rcases hQ with rfl | hQ
      · exact hi_getLast_kids hn D P hP hk
      · exact (ih (width R) hRlt R hRnon hQ rfl).trans (hi_getLast_kids hn D P hP hk)
    · have hkidsR : kids R = [] := kids_eq_nil_of_width_eq_one (by
        have := span_width_pos R
        omega)
      rw [ite_eq_right hRnon, List.nil_append, rightmostSpans_nil hkidsR] at hQ
      simp at hQ

private theorem width_lt_of_mem_rightmostSpans {n : ℕ} {D : PolygonDissection n}
    (P : Span D) {Q : Span D} (hQ : Q ∈ rightmostSpans P) : width Q < width P := by
  generalize hW : width P = m
  induction m using Nat.strong_induction_on generalizing P with
  | h m ih =>
    have hk : kids P ≠ [] := by
      intro hknil
      rw [rightmostSpans_nil hknil] at hQ
      simp at hQ
    rw [rightmostSpans_ne_nil hk] at hQ
    let R := (kids P).getLast hk
    have hR : R ∈ kids P := List.getLast_mem _
    have hRlt : width R < m := by
      rw [← hW]
      exact kid_width_lt hR
    have hRP : width R < width P := kid_width_lt hR
    by_cases hRnon : 1 < width R
    · rw [ite_eq_left hRnon, List.singleton_append, List.mem_cons] at hQ
      rcases hQ with rfl | hQ
      · exact hRlt
      · exact (ih (width R) hRlt R hQ rfl).trans hRlt
    · have hkidsR : kids R = [] := kids_eq_nil_of_width_eq_one (by
        have := span_width_pos R
        omega)
      rw [ite_eq_right hRnon, List.nil_append, rightmostSpans_nil hkidsR] at hQ
      simp at hQ

private theorem one_lt_width_of_mem_rightmostSpans {n : ℕ} {D : PolygonDissection n}
    (P : Span D) {Q : Span D} (hQ : Q ∈ rightmostSpans P) : 1 < width Q := by
  generalize hW : width P = m
  induction m using Nat.strong_induction_on generalizing P with
  | h m ih =>
    have hk : kids P ≠ [] := by
      intro hknil
      rw [rightmostSpans_nil hknil] at hQ
      simp at hQ
    rw [rightmostSpans_ne_nil hk] at hQ
    let R := (kids P).getLast hk
    have hR : R ∈ kids P := List.getLast_mem _
    have hRlt : width R < m := by
      rw [← hW]
      exact kid_width_lt hR
    by_cases hRnon : 1 < width R
    · rw [ite_eq_left hRnon, List.singleton_append, List.mem_cons] at hQ
      rcases hQ with rfl | hQ
      · exact hRnon
      · exact ih (width R) hRlt R hQ rfl
    · have hkidsR : kids R = [] := kids_eq_nil_of_width_eq_one (by
        have := span_width_pos R
        omega)
      rw [ite_eq_right hRnon, List.nil_append, rightmostSpans_nil hkidsR] at hQ
      simp at hQ

private theorem ne_top_of_mem_rightmostSpans {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    (P : Span D) {Q : Span D} (hQ : Q ∈ rightmostSpans P) : Q ≠ top hn D := by
  generalize hW : width P = m
  induction m using Nat.strong_induction_on generalizing P with
  | h m ih =>
    have hk : kids P ≠ [] := by
      intro hknil
      rw [rightmostSpans_nil hknil] at hQ
      simp at hQ
    rw [rightmostSpans_ne_nil hk] at hQ
    let R := (kids P).getLast hk
    have hR : R ∈ kids P := List.getLast_mem _
    have hRlt : width R < m := by
      rw [← hW]
      exact kid_width_lt hR
    by_cases hRnon : 1 < width R
    · rw [ite_eq_left hRnon, List.singleton_append, List.mem_cons] at hQ
      rcases hQ with rfl | hQ
      · exact ne_top_of_kid hn hR
      · exact ih (width R) hRlt R hQ rfl
    · have hkidsR : kids R = [] := kids_eq_nil_of_width_eq_one (by
        have := span_width_pos R
        omega)
      rw [ite_eq_right hRnon, List.nil_append, rightmostSpans_nil hkidsR] at hQ
      simp at hQ

private theorem nodup_rightmostSpans {n : ℕ} {D : PolygonDissection n}
    (P : Span D) : (rightmostSpans P).Nodup := by
  generalize hW : width P = m
  induction m using Nat.strong_induction_on generalizing P with
  | h m ih =>
    by_cases hk : kids P = []
    · rw [rightmostSpans_nil hk]
      exact List.nodup_nil
    · have hk' := hk
      rw [rightmostSpans_ne_nil hk']
      let R := (kids P).getLast hk
      have hR : R ∈ kids P := List.getLast_mem _
      have hRlt : width R < m := by
        rw [← hW]
        exact kid_width_lt hR
      by_cases hRnon : 1 < width R
      · rw [ite_eq_left hRnon, List.singleton_append, List.nodup_cons]
        refine ⟨?_, ih (width R) hRlt R rfl⟩
        intro hmem
        have hlt := width_lt_of_mem_rightmostSpans R hmem
        exact (lt_irrefl _ hlt).elim
      · have hkidsR : kids R = [] := kids_eq_nil_of_width_eq_one (by
          have := span_width_pos R
          omega)
        rw [ite_eq_right hRnon, List.nil_append, rightmostSpans_nil hkidsR]
        exact List.nodup_nil

private theorem length_rightmostSpans {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    (P : Span D) : (rightmostSpans P).length = rightmostDepthSpan P - 1 := by
  generalize hW : width P = m
  induction m using Nat.strong_induction_on generalizing P with
  | h m ih =>
    by_cases hk : kids P = []
    · rw [rightmostSpans_nil hk, rightmostDepthSpan_nil hk]
      simp
    · have hk' := hk
      rw [rightmostSpans_ne_nil hk', rightmostDepthSpan_ne_nil hk']
      let R := (kids P).getLast hk
      have hR : R ∈ kids P := List.getLast_mem _
      have hRlt : width R < m := by
        rw [← hW]
        exact kid_width_lt hR
      by_cases hRnon : 1 < width R
      · have hface := faceDegree_back hn D R hRnon
        have hthree := BGW.Combinatorics.Dissection.Internal.three_le_faceDegree (D := D) hn (spanFace hn R hRnon).2
        change 3 ≤ faceDegree (faceOf D (back R)) at hthree
        have hkR : kids R ≠ [] := by
          intro hknil
          rw [hknil, List.length_nil, Nat.zero_add] at hface
          omega
        rw [ite_eq_left hRnon, List.singleton_append, List.length_cons,
          ih (width R) hRlt R rfl, rightmostDepthSpan_ne_nil hkR]
        have := span_width_pos R
        omega
      · have hkidsR : kids R = [] := kids_eq_nil_of_width_eq_one (by
          have := span_width_pos R
          omega)
        rw [ite_eq_right hRnon, List.nil_append, rightmostSpans_nil hkidsR,
          rightmostDepthSpan_nil hkidsR]
        simp


private theorem width_lt_of_inside_ne_rightmost {n : ℕ} {D : PolygonDissection n}
    {Q P : Span D} (h : inside Q P) (hne : Q ≠ P) : width Q < width P := by
  have hlo : lo P ≠ lo Q ∨ hi Q ≠ hi P := by
    by_cases hl : lo P = lo Q
    · exact Or.inr (fun hr => hne (Subtype.ext (Prod.ext hl.symm hr)))
    · exact Or.inl hl
  have hlt : (lo Q).val < (hi Q).val := Fin.lt_def.mp Q.property.1
  have hle1 : (lo P).val ≤ (lo Q).val := Fin.le_def.mp h.1
  have hle2 : (hi Q).val ≤ (hi P).val := Fin.le_def.mp h.2
  unfold width
  rcases hlo with hl | hr
  · have := Fin.lt_def.mp (lt_of_le_of_ne h.1 hl)
    omega
  · have := Fin.lt_def.mp (lt_of_le_of_ne h.2 hr)
    omega

private theorem getLast_kids_eq_of_mem_hi {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    (P : Span D) (hP : 1 < width P) {R : Span D} (hR : R ∈ kids P)
    (hRhi : hi R = hi P) (hk : kids P ≠ []) :
    (kids P).getLast hk = R := by
  let L := (kids P).getLast hk
  have hL : L ∈ kids P := List.getLast_mem _
  have hpos : 0 < (kids P).length := List.length_pos_of_ne_nil hk
  have hmax : ∀ S ∈ kids P, lo S ≤ lo L := by
    intro S hS
    simpa [L] using (kids_pairwise_left_le P).rel_getLast hS
  have hLhi : hi L = hi P := hi_getLast_kids hn D P hP hk
  have hin : inside L R := ⟨hmax R hR, le_of_eq (hLhi.trans hRhi.symm)⟩
  rcases (mem_kids.mp hL).2.2 R (mem_kids.mp hR).2.1 hin with heq | heq
  · exact heq.symm
  · exact ((mem_kids.mp hR).1 heq).elim

private theorem fwd_mem_map_rightmostSpans_of_inside {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    (P : Span D) (hP : 1 < width P) (Q : Span D) (hQw : 1 < width Q)
    (hQhi : hi Q = Fin.last n) (hQtop : Q ≠ top hn D)
    (hinside : inside Q P) (hne : Q ≠ P) (hPhi : hi P = Fin.last n) :
    fwd Q ∈ (rightmostSpans P).map fwd := by
  generalize hW : width P = m
  induction m using Nat.strong_induction_on generalizing P with
  | h m ih =>
    obtain ⟨R, ⟨hR, hQR⟩, _⟩ := existsUnique_kid_containing hinside hne
    have hk : kids P ≠ [] := by
      intro hknil
      rw [hknil] at hR
      simp at hR
    have hRhi : hi R = hi P := by
      apply le_antisymm (mem_kids.mp hR).2.1.2
      exact (hQhi.trans hPhi.symm) ▸ hQR.2
    have hlast : (kids P).getLast hk = R := getLast_kids_eq_of_mem_hi hn P hP hR hRhi hk
    have hRnon : 1 < width R := by
      by_cases heq : Q = R
      · simpa [heq] using hQw
      · have hlt := width_lt_of_inside_ne_rightmost hQR heq
        have := span_width_pos R
        omega
    have hRlt : width R < m := by
      rw [← hW]
      exact kid_width_lt hR
    by_cases heq : Q = R
    · subst Q
      have hnonlast : 1 < width ((kids P).getLast hk) := hlast.symm ▸ hQw
      rw [rightmostSpans_ne_nil hk, ite_eq_left hnonlast]
      exact List.mem_map_of_mem (by simp [hlast])
    · have htail := ih (width R) hRlt R hRnon hQR heq (hRhi.trans hPhi) rfl
      rw [rightmostSpans_ne_nil hk, hlast, List.map_append]
      exact List.mem_append_right _ htail

private theorem fwd_mem_diagonals_zero {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    (P : Span D) (hP : 1 < width P) (hPhi : hi P = Fin.last n)
    {Q : Span D} (hQ : Q ∈ rightmostSpans P) :
    s((fwd Q).1, (fwd Q).2) ∈ D.diagonals ∧ (0 : Fin (n + 1)) ∈ s((fwd Q).1, (fwd Q).2) := by
  have hhi : hi Q = hi P := hi_of_mem_rightmostSpans hn P hP hQ
  have hdiag : s((fwd Q).1, (fwd Q).2) ∈ D.diagonals := by
    rw [span_diagonal_iff hn D Q]
    exact ⟨one_lt_width_of_mem_rightmostSpans P hQ,
      ne_top_of_mem_rightmostSpans hn P hQ⟩
  refine ⟨hdiag, (Sym2.mem_iff').mpr (Or.inr ?_)⟩
  change (0 : Fin (n + 1)) = cutVertex (hi Q)
  rw [hhi, hPhi]
  simp [cutVertex]


private theorem nodup_spanEdge_rightmostSpans {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    (P : Span D) (hP : 1 < width P) : ((rightmostSpans P).map spanEdge).Nodup := by
  apply List.Nodup.map_on _ (nodup_rightmostSpans P)
  intro Q hQ R hR heq
  have hhiQ := hi_of_mem_rightmostSpans hn P hP hQ
  have hhiR := hi_of_mem_rightmostSpans hn P hP hR
  rw [spanEdge, spanEdge, Sym2.eq_iff] at heq
  rcases heq with heq | heq
  · exact fwd_injective D (Prod.ext heq.1 heq.2)
  have hs : (fwd Q).2 = (fwd R).2 := by
    simp [fwd, hhiQ.trans hhiR.symm]
  have hbad : hi R = lo R := by
    apply cutVertex_injective n
    simpa [fwd] using hs.symm.trans heq.2
  exact (ne_of_gt R.property.1 hbad).elim

private theorem dualTree_eq_spanTree_rightmost {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n) :
    dualTree hn D = spanTree (top hn D) := by
  rw [dualTree_eq_evaluate hn D]
  exact (spanTree_eq_evaluate (top hn D) n (by simp)).symm

private theorem one_le_rightmostDepthSpan_top {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n) :
    1 ≤ rightmostDepthSpan (top hn D) := by
  have hP : 1 < width (top hn D) := by rw [width_top]; omega
  have hface := faceDegree_back hn D (top hn D) hP
  have hthree := BGW.Combinatorics.Dissection.Internal.three_le_faceDegree
    (D := D) hn (spanFace hn (top hn D) hP).2
  change 3 ≤ faceDegree (faceOf D (back (top hn D))) at hthree
  have hk : kids (top hn D) ≠ [] := by
    intro hknil
    rw [hknil, List.length_nil, Nat.zero_add] at hface
    omega
  rw [rightmostDepthSpan_ne_nil hk]
  omega

private theorem rightmostLeafDepth_unique {d₁ d₂ : ℕ} {T : Tree}
    (h₁ : T ∈ rightmostLeafDepth d₁) (h₂ : T ∈ rightmostLeafDepth d₂) : d₁ = d₂ := by
  induction d₁ generalizing d₂ T with
  | zero =>
    cases d₂ with
    | zero => rfl
    | succ d₂ =>
      simp only [rightmostLeafDepth, Set.mem_ofPred_eq] at h₁ h₂
      exact (h₂.1 h₁).elim
  | succ d₁ ih =>
    cases d₂ with
    | zero =>
      simp only [rightmostLeafDepth, Set.mem_ofPred_eq] at h₁ h₂
      exact (h₁.1 h₂).elim
    | succ d₂ =>
      simp only [rightmostLeafDepth, Set.mem_ofPred_eq] at h₁ h₂
      have := ih h₁.2 h₂.2
      omega

private theorem rootVertexDegree_eq_rightmostDepthSpan_sub_one {n : ℕ} (hn : 2 ≤ n)
    (D : PolygonDissection n) :
    rootVertexDegree D = rightmostDepthSpan (top hn D) - 1 := by
  classical
  change (D.diagonals.filter fun e => 0 ∈ e).card = rightmostDepthSpan (top hn D) - 1
  have htop : 1 < width (top hn D) := by rw [width_top]; omega
  have hlast : hi (top hn D) = Fin.last n := rfl
  have hfin : D.diagonals.filter (fun e => 0 ∈ e) =
      ((rightmostSpans (top hn D)).map spanEdge).toFinset := by
    ext e
    constructor
    · intro he
      have heD := (Finset.mem_filter.mp he).1
      have he0 := (Finset.mem_filter.mp he).2
      obtain ⟨a, ha⟩ := Sym2.mem_iff_exists.mp he0
      subst e
      have ha0 : a ≠ 0 := by
        intro h
        subst a
        exact (D.isDiagonal _ heD).1 rfl
      have hdart : s(a, 0) ∈ D.diagonals := by simpa [Sym2.eq_swap] using heD
      obtain ⟨Q, hQ⟩ := span_of_dart hn (a, 0) (mem_darts.mpr (Or.inl hdart))
      have hQrep : (a, 0) = fwd Q := by
        rcases hQ with hQ | hQ
        · exact hQ
        · have hsecond := congrArg Prod.snd hQ
          have hlozero : cutVertex (lo Q) = 0 := by simpa [back, fwd] using hsecond.symm
          have hlo : lo Q = Fin.last n := by
            apply cutVertex_injective n
            simpa [cutVertex] using hlozero
          have hlt := Q.property.1
          change lo Q < hi Q at hlt
          rw [hlo] at hlt
          exact (not_lt_of_ge (Fin.le_last _) hlt).elim
      have hlastQ : hi Q = Fin.last n := by
        apply cutVertex_injective n
        have hsecond := congrArg Prod.snd hQrep
        have hz : cutVertex (hi Q) = 0 := by simpa [fwd] using hsecond.symm
        simpa [cutVertex] using hz
      have hdiagQ : s((fwd Q).1, (fwd Q).2) ∈ D.diagonals := by
        rw [← hQrep]
        exact hdart
      have hQconds := (span_diagonal_iff hn D Q).mp hdiagQ
      have hin := fwd_mem_map_rightmostSpans_of_inside hn (top hn D) htop Q hQconds.1
        hlastQ hQconds.2 (span_inside_top hn D Q) hQconds.2 hlast
      obtain ⟨R, hR, hfwd⟩ := List.mem_map.mp hin
      apply List.mem_toFinset.mpr
      apply List.mem_map.mpr
      refine ⟨R, hR, ?_⟩
      calc
        spanEdge R = s(a, 0) := by rw [spanEdge, hfwd, ← hQrep]
        _ = s(0, a) := Sym2.eq_swap
    · intro he
      rw [List.mem_toFinset] at he
      obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp he
      have hz := fwd_mem_diagonals_zero hn (top hn D) htop hlast hQ
      exact Finset.mem_filter.mpr ⟨hz.1, hz.2⟩
  rw [hfin, List.toFinset_card_of_nodup (nodup_spanEdge_rightmostSpans hn _ htop),
    List.length_map, length_rightmostSpans hn]

private theorem rootVertexDegree_mem_rightmostLeafDepth {n : ℕ} (hn : 2 ≤ n)
    (D : PolygonDissection n) (k : ℕ) :
    rootVertexDegree D = k ↔ (dualTree hn D).toLocallyFinite ∈ rightmostLeafDepth (k + 1) := by
  let d := rightmostDepthSpan (top hn D)
  have hactual := rightmostDepthSpan_toLocallyFinite (top hn D)
  have hcard := rootVertexDegree_eq_rightmostDepthSpan_sub_one hn D
  have hd : 1 ≤ d := one_le_rightmostDepthSpan_top hn D
  rw [hcard, dualTree_eq_spanTree_rightmost]
  constructor
  · intro hk
    have hdk : d = k + 1 := by omega
    rwa [← hdk]
  · intro hk
    have hdk := rightmostLeafDepth_unique hk hactual
    omega

private theorem uniform_rootVertexDegree_eq_cond {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    ((uniformDissectionPMF n).toOuterMeasure {D | rootVertexDegree D = k}).toReal =
      (ProbabilityTheory.cond (LocallyFinite.bienaymeLaw mu.toMeasure)
        (LocallyFinite.leafCountEvent n) (rightmostLeafDepth (k + 1))).toReal := by
  have hset : {D : PolygonDissection n | rootVertexDegree D = k} =
      (fun D => (dualTree hn D).toLocallyFinite) ⁻¹' rightmostLeafDepth (k + 1) := by
    ext D
    exact rootVertexDegree_mem_rightmostLeafDepth hn D k
  rw [hset, ← PMF.toOuterMeasure_map_apply, ← PMF.toMeasure_apply_eq_toOuterMeasure,
    Proposition1_4.main geometricTailCriticalParam_mem hn]
  rfl

theorem main :
    HasSum (fun j : ℕ => (2 - Real.sqrt 2) * (Real.sqrt 2 - 1) ^ j) 1 ∧
      (∀ k : ℕ, ∑ j ∈ Finset.range (k + 1),
          (2 - Real.sqrt 2) * (Real.sqrt 2 - 1) ^ j * ((2 - Real.sqrt 2) * (Real.sqrt 2 - 1) ^ (k - j)) =
        ((k : ℝ) + 1) * (2 - Real.sqrt 2) ^ 2 * (Real.sqrt 2 - 1) ^ k) ∧
      ∀ k : ℕ, Tendsto (fun n : ℕ =>
        ((uniformDissectionPMF n).toOuterMeasure {D | rootVertexDegree D = k}).toReal) atTop
        (𝓝 (((k : ℝ) + 1) * (2 - Real.sqrt 2) ^ 2 * (Real.sqrt 2 - 1) ^ k)) := by
  refine ⟨hasSum_geometric_mu, geometric_convolution, fun k => ?_⟩
  have hlocal := Theorem3_1.main (k + 2) (truncatedRightmostLeafDepth (k + 1))
  rw [truncate_mem_rightmostLeafDepth] at hlocal
  let : IsProbabilityMeasure (kestenLaw mu) := by
    rw [kestenLaw_eq_treeLaw]
    infer_instance
  have hreal := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hlocal
  rw [kesten_diagonalDepth_toReal k] at hreal
  apply hreal.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (uniform_rootVertexDegree_eq_cond hn k).symm

end

end NoncrossingConfigurations.Proofs.Numbered.Proposition3_6
