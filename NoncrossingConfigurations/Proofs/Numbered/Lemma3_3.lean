module

public import NoncrossingConfigurations.Defs
public import BGW.StableTrees.LeafConditioning.LeafLimitsGeneral.LocalLattice
public import BGW.StableTrees.LeafConditioning.SpineLocalLimit
public import BGW.StableTrees.LeafConditioning.GeneralAInf.BlockStable
public import BGW.StableTrees.LeafConditioning.GeneralA.MarkedSpan
public import BGW.StableTrees.LeafConditioning.Conditioning.Basics
public import BGW.StableTrees.LeafConditioning.LeafMass.YLaw

/-!
# Proof of Lemma 3.3

Helper declarations for the proof of Lemma 3.3. The statement itself is frozen in
`NoncrossingConfigurations.Statements` (`NoncrossingConfigurations.lemma_3_3`), whose proof refers to
the declarations of this module.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set Asymptotics
open BGW BGW.Laminations BGW.Combinatorics.Dissection BGW.Combinatorics.NonCrossingTree
open BGW.StableTrees.LeafConditioning (toPlaneTree)
open scoped ENNReal NNReal

namespace NoncrossingConfigurations.Proofs.Numbered.Lemma3_3

open BGW.StableTrees BGW.StableTrees.Attraction BGW.Probability.RandomWalk
open BGW.StableTrees.LeafConditioning

noncomputable section

private theorem mu_one : mu 1 = 0 := by
  simp [mu, geometricTailCriticalOffspring]

private theorem mu_critical : IsCritical mu := by
  simpa only [mu] using isCritical_geometricTailCriticalOffspring

private theorem mu_memLp : MemLp (fun j : ℕ => (j : ℝ)) 2 mu.toMeasure := by
  simpa only [mu] using memLp_geometricTailCriticalOffspring

private theorem mu_zero_ne_zero : mu.toMeasure ({0} : Set ℕ) ≠ 0 := by
  simpa only [PMF.toMeasure_apply_singleton mu 0 (measurableSet_singleton 0)] using
    mu_critical.apply_zero_ne_zero (by simp [mu_one])

private theorem mu_stableDomain : StableDomain mu 2 (norming (stepLaw mu) 2) :=
  stableDomain_norming_finiteVariance mu_critical (by simp [mu_one]) mu_memLp

private theorem mu_arithFactor : arithFactor mu {0} = 1 := by
  apply BGW.StableTrees.LeafConditioning.arithFactor_zero_eq_one_of_eventually_leafProb_pos mu_critical (by simp [mu_one])
  filter_upwards [eventually_ge_atTop 2] with n hn
  apply (LeafMass.Arithmetic.leafProb_pos_iff_ne_zero mu n).2
  change LeafAdmissible mu n
  simpa only [mu, geometricTailCriticalOffspring] using
    leafAdmissible_geometricTailOffspring geometricTailCriticalParam_mem hn

/-- The two definitions of the finite forest with a prescribed number of leaves agree. -/
private theorem forest_leaf_event_eq (j n : ℕ) :
    NoncrossingConfigurations.forestLeafCountEvent j n =
      BGW.StableTrees.LeafConditioning.forestLeafCountEvent j n := by
  ext F
  constructor
  · rintro ⟨m, hm, hmn⟩
    choose ts hts hleaf using fun a => hm a
    refine Set.mem_iUnion.mpr ⟨∑ a, (ts a).size, ts, rfl, ?_, ?_⟩
    · rw [← hmn]
      exact Finset.sum_congr rfl fun a _ => hleaf a
    · funext a
      exact (hts a).symm
  · rintro h
    obtain ⟨p, ts, hp, hn, rfl⟩ := Set.mem_iUnion.mp h
    refine ⟨fun a => (ts a).degreeCount 0, ?_, hn⟩
    intro a
    exact ⟨ts a, rfl, rfl⟩

/-- The canonical block norming of the leaf-time walk. -/
noncomputable def leafNorm (n : ℕ) : ℝ :=
  normB mu 2 ((n : ℝ) / (mu 0).toReal)

theorem leafNorm_atTop : Tendsto leafNorm atTop atTop := by
  exact LeafLimitsGeneral.LocalLattice.block_norming_atTop mu_critical (by simp [mu_one]) ⟨_ , mu_stableDomain⟩

private theorem leafNorm_eventually_pos : ∀ᶠ n : ℕ in atTop, 0 < leafNorm n :=
  leafNorm_atTop.eventually_gt_atTop 0

/-- Kemperman's identity for the leaf-count probability of a forest. -/
theorem forest_real_eq_walk (j n : ℕ) (hj : 1 ≤ j) (hn : 1 ≤ n) :
    (Measure.pi fun _ : Fin j => LocallyFinite.bienaymeLaw mu.toMeasure).real
        (NoncrossingConfigurations.forestLeafCountEvent j n) =
      (j : ℝ) / n * intWalkProb (blockStep mu {0}) n (-(j : ℤ)) := by
  change ((Measure.pi fun _ : Fin j => LocallyFinite.bienaymeLaw mu.toMeasure)
    (NoncrossingConfigurations.forestLeafCountEvent j n)).toReal = _
  rw [forest_leaf_event_eq]
  change (psi mu n j).toReal = _
  simp only [LeafLimitsGeneral.LocalLattice.psi_eq_blockWalk mu_critical (by simp [mu_one]) hn hj,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    intWalkProb, Measure.real]
  rfl

/-- The one-tree specialization of Kemperman's identity. -/
theorem leaf_real_eq_walk (n : ℕ) (hn : 1 ≤ n) :
    (LocallyFinite.bienaymeLaw mu.toMeasure).real (LocallyFinite.leafCountEvent n) =
      (1 : ℝ) / n * intWalkProb (blockStep mu {0}) n (-1) := by
  change leafProb mu n = _
  unfold leafProb Measure.real
  rw [← Conditioning.Basics.psi_one mu n]
  rw [LeafLimitsGeneral.LocalLattice.psi_eq_blockWalk mu_critical (by simp [mu_one]) hn
    (by omega)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    intWalkProb, Measure.real, Nat.cast_one, one_mul]
  ring

private theorem block_step_mean : mean (blockStep mu {0}) = 0 :=
  (BGW.StableTrees.LeafConditioning.GeneralAInf.BlockStable.blockStep_firstMoment mu_critical mu_zero_ne_zero).2.2

local instance : IsProbabilityMeasure (blockStep mu {0}) :=
  (BGW.StableTrees.LeafConditioning.GeneralAInf.BlockStable.blockStep_firstMoment mu_critical mu_zero_ne_zero).1

/-- Uniform local-limit error for the leaf-time walk at every natural endpoint. -/
theorem leafWalk_lattice_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ j : ℕ,
      |leafNorm n * intWalkProb (blockStep mu {0}) n (-(j : ℤ)) -
        Scalar.stableDensity 2 (-((j : ℝ) / leafNorm n))| ≤ ε := by
  have hp := BGW.StableTrees.LeafConditioning.GeneralAInf.BlockStable.blockStep_firstMoment
    mu_critical mu_zero_ne_zero
  have hattr := BGW.StableTrees.LeafConditioning.GeneralAInf.BlockStable.blockStep_isStableAttracted
    mu_critical (by simp [mu_one]) ⟨_ , mu_stableDomain⟩ mu_zero_ne_zero
  have hmono := BGW.StableTrees.LeafConditioning.GeneralAInf.BlockStable.monotone_norming_floor
    mu_critical (by simp [mu_one]) ⟨_ , mu_stableDomain⟩ mu_zero_ne_zero
  obtain ⟨hspan, hsupp⟩ := BGW.StableTrees.LeafConditioning.GeneralA.MarkedSpan.blockLaw_span
    mu_critical (by simp [mu_one]) mu_zero_ne_zero
  obtain ⟨N, hN⟩ := LeafMass.YLaw.llt_lattice_abstract (blockStep mu {0}) hp.2.1
    (mu_arithFactor ▸ hspan) (-1) (mu_arithFactor ▸ hsupp)
    (by simpa only [leafNorm, normB, PMF.toMeasure_apply_singleton] using hmono)
    (by
      rw [block_step_mean]
      simpa only [leafNorm, normB, PMF.toMeasure_apply_singleton] using hattr) hε
  refine ⟨N, fun n hn j => ?_⟩
  have hbound := hN n hn (-(j : ℤ))
  simp only [one_dvd, ↓reduceIte, Nat.cast_one, one_mul, block_step_mean, mul_zero,
    sub_zero, Int.cast_neg, Int.cast_natCast, neg_div] at hbound
  rw [PMF.toMeasure_apply_singleton mu 0 (measurableSet_singleton 0)] at hbound
  exact hbound

/-- The normalized leaf-time walk has a local limit at any sequence of endpoints whose
normalization tends to zero. -/
theorem tendsto_leafWalkProb_div_norm (j : ℕ → ℕ)
    (hj : Tendsto (fun n : ℕ => (j n : ℝ) / leafNorm n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => leafNorm n *
      intWalkProb (blockStep mu {0}) n (-(j n : ℤ))) atTop
      (𝓝 (Scalar.stableDensity 2 0)) := by
  have hd : Tendsto (fun n : ℕ => Scalar.stableDensity 2 (-((j n : ℝ) / leafNorm n)))
      atTop (𝓝 (Scalar.stableDensity 2 0)) := by
    simpa only [Function.comp_def] using
      ((Scalar.continuous_stableDensity (by norm_num : 1 < (2 : ℝ) ∧ (2 : ℝ) ≤ 2)).tendsto 0).comp
        (by simpa using hj.neg)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := leafWalk_lattice_bound (half_pos hε)
  filter_upwards [eventually_ge_atTop N,
    hd.eventually (Metric.ball_mem_nhds _ (half_pos hε))] with n hn hdn
  have hbound := hN n hn (j n)
  rw [Real.dist_eq] at hdn
  rw [Real.dist_eq]
  calc
    |leafNorm n * intWalkProb (blockStep mu {0}) n (-(j n : ℤ)) -
        Scalar.stableDensity 2 0| ≤
      |leafNorm n * intWalkProb (blockStep mu {0}) n (-(j n : ℤ)) -
        Scalar.stableDensity 2 (-((j n : ℝ) / leafNorm n))| +
      |Scalar.stableDensity 2 (-((j n : ℝ) / leafNorm n)) - Scalar.stableDensity 2 0| := by
        rw [← sub_add_sub_cancel]
        exact abs_add_le _ _
    _ < ε := by linarith


private theorem mu_step_sq : Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw mu) :=
  (Scalar.memLp_step_of_memLp_offspring mu_memLp).integrable_sq

private theorem mu_variance_pos : 0 < variance (stepLaw mu) := by
  have hattr : IsStableAttracted (stepLaw mu) 2 (mean (stepLaw mu))
      (norming (stepLaw mu) 2) := by
    rw [mean_stepLaw mu_critical]
    exact stableDomain_isStableAttracted mu_stableDomain
  exact DomainCriterion.variance_pos_of_integrable_sq hattr (integrable_stepLaw mu_critical)
    mu_step_sq

private theorem standardNorm_pos {n : ℕ} (hn : 1 ≤ n) : 0 < norming (stepLaw mu) 2 n := by
  rw [norming_of_integrable_sq mu_step_sq]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact mul_pos (Real.sqrt_pos.2 mu_variance_pos) (Real.sqrt_pos.2 (div_pos hn0 (by norm_num)))

private theorem tendsto_standardNorm_div_sqrt :
    Tendsto (fun n : ℕ => norming (stepLaw mu) 2 n / Real.sqrt n) atTop
      (𝓝 (Real.sqrt (variance (stepLaw mu)) / Real.sqrt 2)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsn : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 hn0).ne'
  have hs2 : Real.sqrt (2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  rw [norming_of_integrable_sq mu_step_sq, Real.sqrt_div (Nat.cast_nonneg n)]
  field_simp

private theorem tendsto_standardNorm_div_leafNorm :
    Tendsto (fun n : ℕ => norming (stepLaw mu) 2 n / leafNorm n) atTop
      (𝓝 ((mu 0).toReal ^ (1 / (2 : ℝ)))) := by
  have h := BGW.StableTrees.LeafConditioning.GeneralAInf.BlockStable.norming_floor_ratio
    mu_critical (by simp [mu_one]) ⟨_ , mu_stableDomain⟩ mu_zero_ne_zero
  rw [PMF.toMeasure_apply_singleton mu 0 (measurableSet_singleton 0)] at h
  exact h

private theorem tendsto_div_sqrt_zero_of_le_quarter (i : ℕ → ℕ)
    (hi : ∀ n, 1 ≤ n → (i n : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ)) :
    Tendsto (fun n : ℕ => (i n : ℝ) / Real.sqrt n) atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
  · exact Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    calc
      (i n : ℝ) / Real.sqrt n ≤ (n : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt n :=
        div_le_div_of_nonneg_right (hi n hn) (Real.sqrt_nonneg _)
      _ = (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [show Real.sqrt (n : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) by rw [Real.sqrt_eq_rpow],
          ← Real.rpow_sub hn0]
        congr 1
        norm_num

private theorem tendsto_div_leafNorm_zero_of_le_quarter (i : ℕ → ℕ)
    (hi : ∀ n, 1 ≤ n → (i n : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ)) :
    Tendsto (fun n : ℕ => (i n : ℝ) / leafNorm n) atTop (𝓝 0) := by
  have hsmall := tendsto_div_sqrt_zero_of_le_quarter i hi
  have hnorm := tendsto_standardNorm_div_leafNorm.div tendsto_standardNorm_div_sqrt
    (div_ne_zero (Real.sqrt_pos.2 mu_variance_pos).ne'
      (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne')
  have ht := hsmall.mul hnorm
  rw [zero_mul] at ht
  have hL : 0 < Real.sqrt (variance (stepLaw mu)) / Real.sqrt 2 :=
    div_pos (Real.sqrt_pos.2 mu_variance_pos) (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1, leafNorm_eventually_pos,
    tendsto_standardNorm_div_sqrt.eventually (Ioi_mem_nhds hL)]
    with n hn hb hstd
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hB : norming (stepLaw mu) 2 n ≠ 0 := (standardNorm_pos hn).ne'
  have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 hn0).ne'
  have hb0 : leafNorm n ≠ 0 := hb.ne'
  simp only [Pi.div_apply]
  field_simp

/-- Lemma 3.3. -/
theorem main :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i : ℕ → ℕ, (∀ n, 1 ≤ n → 1 ≤ i n ∧ (i n : ℝ) ≤ (n : ℝ) ^ ε) →
      (fun n : ℕ => (Measure.pi fun _ : Fin (i n) =>
          LocallyFinite.bienaymeLaw mu.toMeasure).real (forestLeafCountEvent (i n) n))
        ~[atTop] fun n : ℕ => (i n : ℝ) *
          (LocallyFinite.bienaymeLaw mu.toMeasure).real (LocallyFinite.leafCountEvent n) := by
  refine ⟨1 / 4, by norm_num, fun i hi => ?_⟩
  have hi' : ∀ n, 1 ≤ n → (i n : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    intro n hn
    simpa only [one_div] using (hi n hn).2
  have hforest := tendsto_leafWalkProb_div_norm i (tendsto_div_leafNorm_zero_of_le_quarter i hi')
  have hone : Tendsto (fun n : ℕ => (((1 : ℕ) : ℝ) / leafNorm n)) atTop (𝓝 0) := by
    simpa only [Nat.cast_one] using
      (tendsto_const_nhds.div_atTop (a := (1 : ℝ)) leafNorm_atTop)
  have htree := tendsto_leafWalkProb_div_norm (fun _ => 1) hone
  have hd : Scalar.stableDensity 2 0 ≠ 0 :=
    (Scalar.stableDensity_zero_pos (by norm_num : 1 < (2 : ℝ) ∧ (2 : ℝ) ≤ 2)).ne'
  have hratio := hforest.div htree hd
  rw [div_self hd] at hratio
  apply isEquivalent_of_tendsto_one
  apply hratio.congr'
  filter_upwards [eventually_ge_atTop 1, leafNorm_eventually_pos] with n hn hb
  have hi0 : (i n : ℝ) ≠ 0 := by
    exact_mod_cast (show i n ≠ 0 by have := (hi n hn).1; omega)
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hb0 : leafNorm n ≠ 0 := hb.ne'
  change (leafNorm n * intWalkProb (blockStep mu {0}) n (-(i n : ℤ))) /
    (leafNorm n * intWalkProb (blockStep mu {0}) n (-1)) =
      (Measure.pi fun _ : Fin (i n) => LocallyFinite.bienaymeLaw mu.toMeasure).real
        (forestLeafCountEvent (i n) n) /
        ((i n : ℝ) * (LocallyFinite.bienaymeLaw mu.toMeasure).real
          (LocallyFinite.leafCountEvent n))
  rw [forest_real_eq_walk (i n) n (hi n hn).1 hn, leaf_real_eq_walk n hn]
  by_cases hw : intWalkProb (blockStep mu {0}) n (-1) = 0
  · simp [hw]
  · field_simp

end

end NoncrossingConfigurations.Proofs.Numbered.Lemma3_3

