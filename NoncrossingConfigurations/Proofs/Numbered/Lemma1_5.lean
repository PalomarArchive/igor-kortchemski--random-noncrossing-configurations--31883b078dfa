module

public import NoncrossingConfigurations.Defs
public import BGW.StableTrees.BrownianIdentification
public import BGW.StableTrees.LeafConditioning.LeafMass.LeafLocalLimit
public import BGW.StableTrees.LeafConditioning.SpineLocalLimit
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Proof of Lemma 1.5

Helper declarations for the proof of Lemma 1.5. The statement itself is frozen in
`NoncrossingConfigurations.Statements` (`NoncrossingConfigurations.lemma_1_5`), whose proof refers to
the declarations of this module.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set Asymptotics
open BGW BGW.Laminations BGW.Combinatorics.Dissection BGW.Combinatorics.NonCrossingTree
open BGW.StableTrees BGW.StableTrees.Attraction
open BGW.StableTrees.LeafConditioning (toPlaneTree)
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal

namespace NoncrossingConfigurations.Proofs.Numbered.Lemma1_5

noncomputable section

private theorem sqrt_two_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)

private theorem sqrt_two_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private theorem one_lt_sqrt_two : 1 < Real.sqrt 2 := by
  nlinarith [sqrt_two_sq, sqrt_two_pos]

private theorem sqrt_two_lt_two : Real.sqrt 2 < 2 := by
  nlinarith [sqrt_two_sq, sqrt_two_pos]

private theorem mu_zero_toReal : (mu 0).toReal = 2 - Real.sqrt 2 := by
  have hc := geometricTailCriticalParam_mem
  have hnonneg : 0 ≤ (1 - 2 * geometricTailCriticalParam) /
      (1 - geometricTailCriticalParam) := by
    apply div_nonneg <;> dsimp [geometricTailCriticalParam] at * <;> linarith [hc.2]
  rw [mu, geometricTailCriticalOffspring, geometricTailOffspring_zero,
    ENNReal.toReal_ofReal hnonneg]
  dsimp [geometricTailCriticalParam]
  have hs := sqrt_two_pos.ne'
  field_simp
  ring

private theorem mu_zero_pos : 0 < (mu 0).toReal := by
  rw [mu_zero_toReal]
  linarith [sqrt_two_lt_two]

private theorem mu_one : mu 1 = 0 := by
  simp [mu, geometricTailCriticalOffspring]

private theorem mu_critical : IsCritical mu := by
  simpa only [mu] using isCritical_geometricTailCriticalOffspring

private theorem mu_memLp : MemLp (fun j : ℕ => (j : ℝ)) 2 mu.toMeasure := by
  simpa only [mu] using memLp_geometricTailCriticalOffspring

/-- Explicit second moment of the geometric-tail offspring law. -/
private theorem geometricTail_secondMoment {c : ℝ} (hc : c ∈ Set.Ioo 0 (1 / 2 : ℝ)) :
    ∑' j : ℕ, (j : ℝ) ^ 2 * (geometricTailOffspring hc j).toReal =
      c * (c * (1 + c) / (1 - c) ^ 3 + 4 * (c / (1 - c) ^ 2) +
        4 * (1 - c)⁻¹) := by
  let f : ℕ → ℝ := fun k => (k : ℝ) ^ 2 * (geometricTailOffspring hc k).toReal
  have hc0 : 0 ≤ c := hc.1.le
  have hc1 : c < 1 := by linarith [hc.2]
  have hcNorm : ‖c‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hc0]; exact hc1
  have h2 : HasSum (fun k : ℕ => (k : ℝ) ^ 2 * c ^ k)
      (c * (1 + c) / (1 - c) ^ 3) := hasSum_sq_mul_geometric_of_norm_lt_one hcNorm
  have h1 : HasSum (fun k : ℕ => (k : ℝ) * c ^ k) (c / (1 - c) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hcNorm
  have h0 : HasSum (fun k : ℕ => c ^ k) (1 - c)⁻¹ :=
    hasSum_geometric_of_norm_lt_one hcNorm
  have htail : HasSum (fun k : ℕ => f (k + 2))
      (c * (c * (1 + c) / (1 - c) ^ 3 + 4 * (c / (1 - c) ^ 2) +
        4 * (1 - c)⁻¹)) := by
    have h := h2.add ((h1.mul_left 4).add (h0.mul_left 4))
    have h' := h.mul_left c
    convert h' using 1
    · funext k
      simp only [f, geometricTailOffspring_add_two, ENNReal.toReal_ofReal (pow_nonneg hc0 _)]
      push_cast
      ring
    · ring
  have hsum : HasSum f
      (c * (c * (1 + c) / (1 - c) ^ 3 + 4 * (c / (1 - c) ^ 2) +
        4 * (1 - c)⁻¹) + ∑ k ∈ Finset.range 2, f k) :=
    (hasSum_nat_add_iff 2).1 htail
  rw [show ∑ k ∈ Finset.range 2, f k = 0 by
      norm_num [f, Finset.sum_range_succ, geometricTailOffspring_one], add_zero] at hsum
  exact hsum.tsum_eq

private theorem mu_offspring_secondMoment :
    ∑' j : ℕ, (j : ℝ) ^ 2 * (mu j).toReal = 4 * Real.sqrt 2 - 3 := by
  rw [mu, geometricTailCriticalOffspring, geometricTail_secondMoment]
  dsimp [geometricTailCriticalParam]
  have hs := sqrt_two_pos.ne'
  have hinv : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    field_simp
    nlinarith [sqrt_two_sq]
  rw [hinv]
  have hs3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    calc
      Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
      _ = 2 * Real.sqrt 2 := by rw [sqrt_two_sq]
  have hs4 : Real.sqrt 2 ^ 4 = 4 := by nlinarith [sqrt_two_sq]
  field_simp
  ring_nf
  nlinarith [sqrt_two_sq, hs3, hs4]

private theorem mu_offspring_integral_secondMoment :
    ∫ j : ℕ, (j : ℝ) ^ 2 ∂mu.toMeasure = 4 * Real.sqrt 2 - 3 := by
  have hfin : Integrable (fun j : ℕ => (j : ℝ) ^ 2) mu.toMeasure := mu_memLp.integrable_sq
  rw [integral_countable hfin]
  simp_rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    smul_eq_mul]
  rw [show (∑' j : ℕ, (mu j).toReal * (j : ℝ) ^ 2) =
      ∑' j : ℕ, (j : ℝ) ^ 2 * (mu j).toReal by
    apply tsum_congr; intro j; ring]
  exact mu_offspring_secondMoment

private theorem mu_step_secondMoment :
    ∫ z : ℤ, (z : ℝ) ^ 2 ∂stepLaw mu = 4 * (Real.sqrt 2 - 1) := by
  have hfin : Integrable (fun j : ℕ => (j : ℝ) ^ 2) mu.toMeasure := mu_memLp.integrable_sq
  have hlin : Integrable (fun j : ℕ => 2 * (j : ℝ)) mu.toMeasure :=
    (mu_memLp.integrable (by norm_num)).const_mul 2
  have hmap : ∫ z : ℤ, (z : ℝ) ^ 2 ∂stepLaw mu =
      ∫ j : ℕ, (j : ℝ) ^ 2 - 2 * (j : ℝ) + 1 ∂mu.toMeasure := by
    rw [stepLaw, integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with j
    push_cast
    ring
  rw [hmap]
  have hadd := integral_add (μ := mu.toMeasure) (hfin.sub hlin) (integrable_const (1 : ℝ))
  have hsub : (∫ a : ℕ, ((fun j : ℕ => (j : ℝ) ^ 2) - fun j : ℕ => 2 * (j : ℝ)) a
      ∂mu.toMeasure) = (∫ j : ℕ, (j : ℝ) ^ 2 ∂mu.toMeasure) -
        ∫ j : ℕ, 2 * (j : ℝ) ∂mu.toMeasure :=
    integral_sub (μ := mu.toMeasure) hfin hlin
  have hconst := integral_const (μ := mu.toMeasure) (1 : ℝ)
  have hmul : ∫ j : ℕ, 2 * (j : ℝ) ∂mu.toMeasure =
      2 * ∫ j : ℕ, (j : ℝ) ∂mu.toMeasure := integral_const_mul 2 _
  rw [Scalar.offspring_integral_eq_one mu_critical] at hmul
  simp only [measure_univ, Measure.real, ENNReal.toReal_one, smul_eq_mul, one_mul] at hconst
  calc
    ∫ j : ℕ, (j : ℝ) ^ 2 - 2 * (j : ℝ) + 1 ∂mu.toMeasure =
        (∫ a : ℕ, ((fun j : ℕ => (j : ℝ) ^ 2) - fun j : ℕ => 2 * (j : ℝ)) a
          ∂mu.toMeasure) + ∫ a : ℕ, (1 : ℝ) ∂mu.toMeasure := hadd
    _ = 4 * (Real.sqrt 2 - 1) := by
      rw [hsub, hmul, hconst, mu_offspring_integral_secondMoment]
      ring

private theorem mu_norming (n : ℕ) :
    norming (stepLaw mu) 2 n = Real.sqrt (4 * (Real.sqrt 2 - 1)) * Real.sqrt (n / 2) := by
  have hsq : Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw mu) :=
    (Scalar.memLp_step_of_memLp_offspring mu_memLp).integrable_sq
  rw [norming_of_integrable_sq hsq, BGW.Probability.RandomWalk.variance,
    mean_stepLaw mu_critical]
  simp only [sub_zero, mu_step_secondMoment]

private theorem stable_density_two_zero :
    Scalar.stableDensity 2 0 = 1 / (2 * Real.sqrt Real.pi) := by
  rw [Scalar.stableDensity_zero (by norm_num : 1 < (2 : ℝ) ∧ (2 : ℝ) ≤ 2)]
  rw [show 1 / (2 : ℝ) + 1 = 1 / 2 + 1 by ring,
    Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq,
    Real.sin_pi_div_two]
  field_simp [Real.pi_ne_zero, (Real.sqrt_pos.2 Real.pi_pos).ne']
  nlinarith [Real.sq_sqrt Real.pi_pos.le]

private theorem sqrt_leaf_mul_sqrt_two :
    Real.sqrt (2 - Real.sqrt 2) * Real.sqrt (Real.sqrt 2) =
      Real.sqrt 2 * Real.sqrt (Real.sqrt 2 - 1) := by
  rw [← Real.sqrt_mul (by linarith [sqrt_two_lt_two]),
    ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  nlinarith [sqrt_two_sq]

private theorem mu_one_ne_one : mu 1 ≠ 1 := by rw [mu_one]; exact zero_ne_one

private theorem mu_arithFactor : arithFactor mu {0} = 1 := by
  apply arithFactor_zero_eq_one_of_eventually_leafProb_pos mu_critical mu_one_ne_one
  filter_upwards [eventually_ge_atTop 2] with n hn
  apply (LeafMass.Arithmetic.leafProb_pos_iff_ne_zero mu n).2
  change LocallyFinite.bienaymeLaw mu.toMeasure (LocallyFinite.leafCountEvent n) ≠ 0
  change LeafAdmissible mu n
  simpa only [mu, geometricTailCriticalOffspring] using
    leafAdmissible_geometricTailOffspring geometricTailCriticalParam_mem hn

private theorem tendsto_rpow_neg_three_halves_succ_div :
    Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) /
      ((n : ℝ) ^ (-(3 / 2 : ℝ)))) atTop (𝓝 1) := by
  have hbase : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop 1
  have hpow := hbase.rpow_const (p := (3 / 2 : ℝ)) (Or.inl one_ne_zero)
  simp only [Real.one_rpow] at hpow
  apply hpow.congr'
  filter_upwards with n
  rw [Real.div_rpow (Nat.cast_nonneg n) (by positivity)]
  simp only [Nat.cast_add, Nat.cast_one, Real.rpow_neg (Nat.cast_nonneg _)]
  have hn : 0 < (n : ℝ) + 1 := by positivity
  by_cases hnzero : n = 0
  · subst n
    norm_num
  · have hp : (n : ℝ) ^ (3 / 2 : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    have hp' : ((n : ℝ) + 1) ^ (3 / 2 : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos hn _).ne'
    field_simp [hp, hp']
    rw [← Real.rpow_add hn]
    norm_num

/-- Lemma 1.5. -/
theorem main :
    (fun n : ℕ => (LocallyFinite.bienaymeLaw mu.toMeasure).real (LocallyFinite.leafCountEvent n))
      ~[atTop] fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ)) / (2 * Real.sqrt (Real.pi * Real.sqrt 2)) := by
  let D : ℝ := 2 * Real.sqrt (Real.pi * Real.sqrt 2)
  let A : ℝ := 1 / D
  let V : ℝ := 4 * (Real.sqrt 2 - 1)
  let c : ℝ := Real.sqrt 2 / Real.sqrt V
  have hD : 0 < D := by dsimp [D]; positivity
  have hA : A ≠ 0 := by dsimp [A]; exact one_div_ne_zero hD.ne'
  have htwo : Real.sqrt 2 ≠ 0 := sqrt_two_pos.ne'
  have hV : 0 < V := by dsimp [V]; linarith [one_lt_sqrt_two]
  have hVroot : Real.sqrt V ≠ 0 := (Real.sqrt_pos.2 hV).ne'
  have hπroot : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hsroot : Real.sqrt (Real.sqrt 2) ≠ 0 :=
    (Real.sqrt_pos.2 sqrt_two_pos).ne'
  have hDA : ∃ a, StableDomain mu 2 a :=
    ⟨norming (stepLaw mu) 2,
      stableDomain_norming_finiteVariance mu_critical mu_one_ne_one mu_memLp⟩
  have hgen := LeafMass.LeafLocalLimit.tendsto_mul_norming_mul_leafProb_succ
    mu_critical mu_one_ne_one hDA
  simp only [mu_arithFactor, one_dvd, Set.ofPred_true, principal_univ, inf_top_eq,
    Nat.cast_one, mul_one] at hgen
  have hfun (n : ℕ) (hn : 1 ≤ n) :
      c * ((n : ℝ) * norming (stepLaw mu) 2 n * leafProb mu (n + 1)) =
        (n : ℝ) ^ ((3 : ℝ) / 2) * leafProb mu (n + 1) := by
    have hx : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hpow : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt n := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hx,
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [hpow, mu_norming, Real.sqrt_div hx.le]
    change c * ((n : ℝ) * (Real.sqrt V * (Real.sqrt n / Real.sqrt 2)) *
      leafProb mu (n + 1)) = (n : ℝ) * Real.sqrt n * leafProb mu (n + 1)
    dsimp [c]
    field_simp
  have hconst : c * ((mu 0).toReal ^ (1 / (2 : ℝ)) * Scalar.stableDensity 2 0) = A := by
    rw [mu_zero_toReal, ← Real.sqrt_eq_rpow, stable_density_two_zero]
    change Real.sqrt 2 / Real.sqrt V *
      (Real.sqrt (2 - Real.sqrt 2) * (1 / (2 * Real.sqrt Real.pi))) = 1 / D
    dsimp [D, V]
    rw [Real.sqrt_mul Real.pi_pos.le]
    have hprod := sqrt_leaf_mul_sqrt_two
    have hVroot' : Real.sqrt (4 * (Real.sqrt 2 - 1)) ≠ 0 :=
      (Real.sqrt_pos.2 (by nlinarith [one_lt_sqrt_two])).ne'
    have hVsqrt : Real.sqrt (4 * (Real.sqrt 2 - 1)) =
        2 * Real.sqrt (Real.sqrt 2 - 1) := by
      rw [show 4 * (Real.sqrt 2 - 1) = 2 ^ 2 * (Real.sqrt 2 - 1) by ring,
        Real.sqrt_mul (sq_nonneg (2 : ℝ)), Real.sqrt_sq (by norm_num)]
    rw [hVsqrt]
    have hS : Real.sqrt (Real.sqrt 2 - 1) ≠ 0 :=
      (Real.sqrt_pos.2 (by linarith [one_lt_sqrt_two])).ne'
    field_simp [hVroot', hπroot, hsroot, htwo, hS]
    rw [mul_assoc, hprod]
    have hrootself : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    linear_combination Real.sqrt (Real.sqrt 2 - 1) * hrootself
  have ht := hgen.const_mul c
  change Tendsto (fun n : ℕ => c * ((n : ℝ) * norming (stepLaw mu) 2 n *
    leafProb mu (n + 1))) atTop
    (𝓝 (c * ((mu 0).toReal ^ (1 / (2 : ℝ)) * Scalar.stableDensity 2 0))) at ht
  rw [hconst] at ht
  have hfin : Tendsto (fun n : ℕ => (n : ℝ) ^ ((3 : ℝ) / 2) * leafProb mu (n + 1))
      atTop (𝓝 A) := by
    apply ht.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact hfun n hn
  have htdiv := hfin.div_const A
  rw [div_self hA] at htdiv
  have hsucc : (fun n : ℕ => leafProb mu (n + 1)) ~[atTop]
      (fun n : ℕ => A * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
    apply isEquivalent_of_tendsto_one
    apply htdiv.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hx : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hp : (n : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
    dsimp
    rw [Real.rpow_neg hx.le]
    field_simp
  have hpow : (fun n : ℕ => A * (((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))) ~[atTop]
      (fun n : ℕ => A * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
    have hbase : (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))) ~[atTop]
        (fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
      isEquivalent_of_tendsto_one tendsto_rpow_neg_three_halves_succ_div
    have hscaled := (IsEquivalent.refl (u := fun _ : ℕ => A)).mul hbase
    exact hscaled
  have hshift := (hsucc.trans hpow.symm).comp_tendsto (tendsto_sub_atTop_nat 1)
  change (fun n : ℕ => leafProb mu n) ~[atTop]
    (fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ)) / D)
  refine (hshift.congr_left ?_).congr_right ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Function.comp_apply, Nat.sub_add_cancel hn]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Function.comp_apply, Nat.sub_add_cancel hn, A]
    ring

end

end NoncrossingConfigurations.Proofs.Numbered.Lemma1_5
