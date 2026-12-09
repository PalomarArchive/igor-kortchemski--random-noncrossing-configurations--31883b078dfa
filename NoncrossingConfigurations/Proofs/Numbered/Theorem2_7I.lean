module

public import NoncrossingConfigurations.Proofs.Numbered.Theorem2_7Ii
public import BGW.StableTrees.LeafConditioning.GeneralA.Asymptotic
public import BGW.StableTrees.LeafConditioning.LeafMass.Arithmetic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Proof of Theorem 2.7 (i)

Helper declarations for the proof of Theorem 2.7 (i).
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set Asymptotics
open BGW BGW.Laminations BGW.Combinatorics.Dissection BGW.Combinatorics.NonCrossingTree
open BGW.StableTrees.LeafConditioning (toPlaneTree)
open scoped ENNReal NNReal BigOperators Classical

namespace NoncrossingConfigurations.Proofs.Numbered.Theorem2_7I

noncomputable section

open BGW.StableTrees
open BGW.StableTrees.LeafConditioning
open BGW.Probability.RandomWalk
open Theorem2_7Ii

private def massTermI (A : Set ℕ) (c : ℝ) (i : ℕ) : ℝ := by
  classical
  exact if i + 1 ∈ A then c ^ (i - 1) else 0

-- Copied from Theorem2_7Ii (private there).
private lemma nuA_eq_massTermI {A : Set ℕ} {i : ℕ} (hi : i ≠ 0) :
    nuA A i = massTermI A (cA A) i := by
  simp only [nuA, hi, ite_false, massTermI]

/-- Theorem 2.7: the real second moment of the centred tilted offspring step. -/
private lemma secondMoment_stepLaw_nuAPMF {A : Set ℕ} (hA : A.Nonempty)
    (hA3 : ∀ a ∈ A, 3 ≤ a) :
    ∫ z : ℤ, (z : ℝ) ^ 2 ∂stepLaw (nuAPMF hA hA3) =
      (∑' i : ℕ, (i : ℝ) ^ 2 * nuA A i) - 1 := by
  let μ := nuAPMF hA hA3
  have hfin := memLp_nuAPMF hA hA3
  have hi : Integrable (fun i : ℕ => (i : ℝ)) μ.toMeasure := hfin.integrable (by norm_num)
  have hsq : Integrable (fun i : ℕ => (i : ℝ) ^ 2) μ.toMeasure := by
    exact (memLp_two_iff_integrable_sq (by fun_prop)).1 hfin
  have hcenter : Integrable (fun i : ℕ => ((i : ℝ) - 1) ^ 2) μ.toMeasure := by
    convert (hsq.sub (hi.const_mul 2)).add (integrable_const (1 : ℝ)) using 1
    funext i
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  have hone : ∫ j : ℕ, (j : ℝ) ∂μ.toMeasure = 1 :=
    Scalar.offspring_integral_eq_one (isCritical_nuAPMF hA hA3)
  rw [PMF.integral_eq_tsum μ _ hi] at hone
  have hone' : (∑' j : ℕ, (j : ℝ) * nuA A j) = 1 := by
    rw [← hone]
    apply tsum_congr
    intro j
    simp [μ, nuAPMF_apply, ENNReal.toReal_ofReal (nuA_nonneg hA hA3 j), mul_comm]
  have hs := summable_sq_nuA hA hA3
  have hm : Summable (fun i : ℕ => (i : ℝ) * nuA A i) := by
    rw [← Measure.sum_smul_dirac μ.toMeasure] at hi
    simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at hi
    have hm' := hi.summable_of_dirac
    convert hm' using 1
    funext i
    simp [μ, nuAPMF_apply, ENNReal.toReal_ofReal (nuA_nonneg hA hA3 i), mul_comm]
  have ht : Summable (fun i : ℕ => (2 : ℝ) * ((i : ℝ) * nuA A i)) := hm.mul_left 2
  have hnu := (hasSum_nuA hA hA3).summable
  rw [stepLaw, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
  change (∫ i : ℕ, ((i : ℝ) - 1) ^ 2 ∂μ.toMeasure) = _
  rw [PMF.integral_eq_tsum μ _ hcenter]
  calc
    (∑' i : ℕ, (μ i).toReal • ((i : ℝ) - 1) ^ 2) =
        ∑' i : ℕ, ((i : ℝ) ^ 2 * nuA A i - 2 * ((i : ℝ) * nuA A i) + nuA A i) := by
      apply tsum_congr
      intro i
      simp [μ, nuAPMF_apply, ENNReal.toReal_ofReal (nuA_nonneg hA hA3 i)]
      ring
    _ = (∑' i : ℕ, (i : ℝ) ^ 2 * nuA A i) - 2 * 1 + 1 := by
      rw [(hs.sub ht).tsum_add hnu, hs.tsum_sub ht, tsum_mul_left, hone',
        (hasSum_nuA hA hA3).tsum_eq]
    _ = (∑' i : ℕ, (i : ℝ) ^ 2 * nuA A i) - 1 := by ring

/-- Theorem 2.7: the variance in the statement is the step-law variance. -/
private lemma variance_stepLaw_nuAPMF {A : Set ℕ} (hA : A.Nonempty)
    (hA3 : ∀ a ∈ A, 3 ≤ a) :
    variance (stepLaw (nuAPMF hA hA3)) = sigmaSqA A := by
  rw [variance, Attraction.mean_stepLaw (isCritical_nuAPMF hA hA3)]
  simp only [sub_zero]
  rw [secondMoment_stepLaw_nuAPMF hA hA3]
  have hc := isCritical_nuAPMF hA hA3
  have hone := Scalar.offspring_integral_eq_one hc
  have hi := (memLp_nuAPMF hA hA3).integrable (by norm_num)
  rw [PMF.integral_eq_tsum (nuAPMF hA hA3) _ hi] at hone
  have hone' : (∑' j : ℕ, (j : ℝ) * nuA A j) = 1 := by
    rw [← hone]
    apply tsum_congr
    intro j
    simp [nuAPMF_apply, ENNReal.toReal_ofReal (nuA_nonneg hA hA3 j), mul_comm]
  simp only [sigmaSqA, hone', one_pow]

/-- Theorem 2.7: positivity of the tilted variance. -/
private lemma sigmaSqA_pos {A : Set ℕ} (hA : A.Nonempty) (hA3 : ∀ a ∈ A, 3 ≤ a) :
    0 < sigmaSqA A := by
  rw [← variance_stepLaw_nuAPMF hA hA3]
  rw [variance, Attraction.mean_stepLaw (isCritical_nuAPMF hA hA3)]
  simpa only [sub_zero] using Scalar.step_secondMoment_pos
    (isCritical_nuAPMF hA hA3) (by rw [nuAPMF_one hA hA3]; exact zero_ne_one)
    (memLp_nuAPMF hA hA3)

private def allowedWeightI (A : Set ℕ) (k : ℕ) : ℝ≥0∞ := by
  classical
  exact if k + 1 ∈ A then 1 else 0

private lemma mem_dissectionsWithFaceDegreesI {A : Set ℕ} {n : ℕ} {D : PolygonDissection n} :
    D ∈ dissectionsWithFaceDegrees A n ↔ ∀ F ∈ faces D, faceDegree F ∈ A := by
  classical
  simp [dissectionsWithFaceDegrees]

-- Copied from random-trees-lean, BGW/Combinatorics/Dissection/Law.lean (private there).
private theorem two_le_faceDegree_sub_oneI {n : ℕ} (hn : 2 ≤ n)
    {D : PolygonDissection n} {F : Finset (Dart n)} (hF : F ∈ faces D) :
    2 ≤ faceDegree F - 1 := by
  have hm : faceDegree F - 1 ∈ (faces D).1.map (fun G => faceDegree G - 1) :=
    Multiset.mem_map.mpr ⟨F, Finset.mem_def.mpr hF, rfl⟩
  have hc0 : (dualDegreeMultiset D).count 0 = n := by
    rw [← degrees_dualTree hn D]
    simpa only [BGW.PlaneTree.degreeCount, Multiset.coe_count] using
      degreeCount_zero_dualTree hn D
  have hc1 : (dualDegreeMultiset D).count 1 = 0 := by
    rw [← degrees_dualTree hn D]
    simpa only [BGW.PlaneTree.degreeCount, Multiset.coe_count] using
      degreeCount_one_dualTree hn D
  simp [dualDegreeMultiset, Multiset.count_add, Multiset.count_replicate] at hc0 hc1
  have hz := hc0 F hF
  have ho : faceDegree F - 1 ≠ 1 := by
    intro h
    exact hc1 F hF (by omega)
  omega

-- Copied from Theorem2_7Ii (private there).
private lemma dissectionWeight_allowedI {A : Set ℕ} {n : ℕ} (hn : 2 ≤ n)
    (D : PolygonDissection n) :
    dissectionWeight (allowedWeightI A) D =
      if D ∈ dissectionsWithFaceDegrees A n then 1 else 0 := by
  classical
  rw [dissectionWeight]
  split_ifs with hD
  · apply Finset.prod_eq_one
    intro F hF
    have hdeg := two_le_faceDegree_sub_oneI hn hF
    have hfa := mem_dissectionsWithFaceDegreesI.mp hD F hF
    simp [allowedWeightI, show faceDegree F - 1 + 1 = faceDegree F by omega, hfa]
  · have hD' := hD
    rw [mem_dissectionsWithFaceDegreesI] at hD'
    push Not at hD'
    obtain ⟨F, hF, hfa⟩ := hD'
    apply Finset.prod_eq_zero hF
    have hdeg := two_le_faceDegree_sub_oneI hn hF
    simp [allowedWeightI, show faceDegree F - 1 + 1 = faceDegree F by omega, hfa]

-- Copied from Theorem2_7Ii (private there).
private lemma dissectionWeight_nuAPMFI {A : Set ℕ} (hA : A.Nonempty)
    (hA3 : ∀ a ∈ A, 3 ≤ a) {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n) :
    dissectionWeight (nuAPMF hA hA3) D =
      if D ∈ dissectionsWithFaceDegrees A n then ENNReal.ofReal (cA A) ^ (n - 1) else 0 := by
  classical
  have hc := (cA_spec hA hA3).1
  have hv : ∀ k, 2 ≤ k → nuAPMF hA hA3 k =
      ENNReal.ofReal (cA A) ^ (k - 1) * allowedWeightI A k := by
    intro k hk
    have hk0 : k ≠ 0 := by omega
    rw [nuAPMF_apply, nuA_eq_massTermI hk0]
    simp only [massTermI, allowedWeightI]
    split_ifs <;> simp [ENNReal.ofReal_pow hc.1.le]
  rw [dissectionWeight_tilt (allowedWeightI A) (nuAPMF hA hA3)
    (ENNReal.ofReal (cA A)) hv hn D, dissectionWeight_allowedI hn D]
  split_ifs <;> simp

-- Copied from Theorem2_7Ii (private there).
private lemma polygonBoltzmannNormalizer_nuAPMFI {A : Set ℕ} (hA : A.Nonempty)
    (hA3 : ∀ a ∈ A, 3 ≤ a) {n : ℕ} (hn : 2 ≤ n) :
    polygonBoltzmannNormalizer (nuAPMF hA hA3) n =
      (dissectionsWithFaceDegrees A n).card * ENNReal.ofReal (cA A) ^ (n - 1) := by
  classical
  change dissectionNormalizer (nuAPMF hA hA3) n = _
  rw [dissectionNormalizer]
  simp_rw [dissectionWeight_nuAPMFI hA hA3 hn]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Theorem 2.7: the exact cardinal/leaf-mass identity. -/
private lemma card_dissections_eq {A : Set ℕ} (hA : A.Nonempty)
    (hA3 : ∀ a ∈ A, 3 ≤ a) {n : ℕ} (hn : 2 ≤ n) :
    ((dissectionsWithFaceDegrees A n).card : ℝ) =
      leafProb (nuAPMF hA hA3) n *
        ((pA A) ^ n * (cA A) ^ (n - 1))⁻¹ := by
  let μ := nuAPMF hA hA3
  have hc := (cA_spec hA hA3).1
  have hp : 0 < pA A := nuA_zero_pos hA hA3
  have hmass := bienaymeLaw_leafCountEvent_eq (μ := μ) hn (nuAPMF_one hA hA3)
  rw [polygonBoltzmannNormalizer_nuAPMFI hA hA3 hn] at hmass
  have hprob : leafProb μ n =
      (pA A) ^ n * (((dissectionsWithFaceDegrees A n).card : ℝ) * (cA A) ^ (n - 1)) := by
    change (LocallyFinite.bienaymeLaw μ.toMeasure).real (leafCountEvent n) = _
    rw [Measure.real, hmass]
    simp only [μ, nuAPMF_apply, pA, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (nuA_nonneg hA hA3 0),
      ENNReal.toReal_natCast, ENNReal.toReal_ofReal hc.1.le]
  rw [hprob]
  have hne : (pA A) ^ n * (cA A) ^ (n - 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hp.ne') (pow_ne_zero _ hc.1.ne')
  have hcancel : (pA A) ^ n *
      (((dissectionsWithFaceDegrees A n).card : ℝ) * (cA A) ^ (n - 1)) *
        ((pA A) ^ n * (cA A) ^ (n - 1))⁻¹ =
      ((dissectionsWithFaceDegrees A n).card : ℝ) := by
    rw [show (pA A) ^ n * (((dissectionsWithFaceDegrees A n).card : ℝ) * (cA A) ^ (n - 1)) =
        ((dissectionsWithFaceDegrees A n).card : ℝ) * ((pA A) ^ n * (cA A) ^ (n - 1)) by ring,
      mul_assoc, mul_inv_cancel₀ hne, mul_one]
  exact hcancel.symm

/-- Theorem 2.7: support of the tilted law and the face-degree set. -/
private lemma support_iff {A : Set ℕ} (hA : A.Nonempty) (hA3 : ∀ a ∈ A, 3 ≤ a)
    (i : ℕ) : nuAPMF hA hA3 (i + 1) ≠ 0 ↔ i + 2 ∈ A := by
  rw [nuAPMF_apply, ENNReal.ofReal_ne_zero_iff]
  have hi : i + 1 ≠ 0 := by omega
  rw [nuA_eq_massTermI hi]
  simp only [massTermI]
  have hc := (cA_spec hA hA3).1
  have hpow : 0 < cA A ^ i := pow_pos hc.1 _
  have heq : i + 1 + 1 = i + 2 := by omega
  by_cases hiA : i + 1 + 1 ∈ A <;>
    simp [hiA, hpow, heq]

/-- Theorem 2.7: the semigroup of excess face degrees is the leaf monoid. -/
private lemma leafMonoid_nuAPMF {A : Set ℕ} (hA : A.Nonempty) (hA3 : ∀ a ∈ A, 3 ≤ a) :
    leafMonoid (nuAPMF hA hA3) = semigroupA A := by
  unfold leafMonoid semigroupA
  congr 1
  ext i
  rw [Set.mem_ofPred_eq, support_iff hA hA3]
  constructor
  · intro hi
    exact ⟨i + 2, hi, by simp⟩
  · rintro ⟨a, ha, rfl⟩
    have ha2 : 2 ≤ a := by have := hA3 a ha; omega
    simpa only [Nat.sub_add_cancel ha2] using ha

/-- Theorem 2.7: an allowed face degree gives an atom of the step support. -/
private lemma support_defect {A : Set ℕ} (hA : A.Nonempty) (hA3 : ∀ a ∈ A, 3 ≤ a)
    {a : ℕ} (ha : a ∈ A) : nuAPMF hA hA3 (a - 2 + 1) ≠ 0 := by
  have ha2 : 2 ≤ a := by have := hA3 a ha; omega
  rw [support_iff hA hA3]
  simpa only [Nat.sub_add_cancel ha2] using ha

/-- Theorem 2.7: the two definitions of the lattice span agree. -/
private lemma arithFactor_nuAPMF {A : Set ℕ} (hA : A.Nonempty) (hA3 : ∀ a ∈ A, 3 ≤ a) :
    arithFactor (nuAPMF hA hA3) {0} = spanA A := by
  rw [BGW.StableTrees.LeafConditioning.LeafMass.Arithmetic.arithFactor_zero_eq_setGcd
    (isCritical_nuAPMF hA hA3) (by rw [nuAPMF_one hA hA3]; exact zero_ne_one)]
  let S : Set ℕ := {i : ℕ | nuAPMF hA hA3 (i + 1) ≠ 0}
  let D : Set ℕ := {d : ℕ | ∀ a ∈ A, d ∣ a - 2}
  let a₀ : ℕ := hA.choose
  have ha₀ : a₀ ∈ A := hA.choose_spec
  have ha₀2 : 2 ≤ a₀ := by have := hA3 a₀ ha₀; omega
  have ha₀lt : 2 < a₀ := by have := hA3 a₀ ha₀; omega
  have ha₀pos : 0 < a₀ - 2 := Nat.sub_pos_of_lt ha₀lt
  have ha₀S : a₀ - 2 ∈ S := support_defect hA hA3 ha₀
  have hSpos : 0 < Nat.setGcd S := by
    by_contra h
    have hd := Nat.setGcd_dvd_of_mem ha₀S
    have hz : Nat.setGcd S = 0 := Nat.eq_zero_of_not_pos h
    have hdz : 0 ∣ a₀ - 2 := by simpa only [hz] using hd
    have hzero : a₀ - 2 = 0 := Nat.eq_zero_of_zero_dvd hdz
    exact (Nat.ne_of_gt ha₀pos) hzero
  have hDbdd : BddAbove D := by
    refine ⟨a₀ - 2, ?_⟩
    intro d hd
    exact Nat.le_of_dvd ha₀pos (hd a₀ ha₀)
  have hg : IsGreatest D (Nat.setGcd S) := by
    constructor
    · intro a ha
      exact Nat.setGcd_dvd_of_mem (support_defect hA hA3 ha)
    · intro d hd
      apply Nat.le_of_dvd hSpos
      rw [Nat.dvd_setGcd_iff]
      intro i hi
      have hiA := (support_iff hA hA3 i).1 hi
      simpa only [Nat.add_sub_cancel] using hd (i + 2) hiA
  change Nat.setGcd S = sSup D
  exact hg.csSup_eq.symm


/-- Theorem 2.7: the lattice leaf local limit, reindexed by the face-degree semigroup. -/
private lemma leafProb_asymptotic {A : Set ℕ} (hA : A.Nonempty)
    (hA3 : ∀ a ∈ A, 3 ≤ a) :
    let μ := nuAPMF hA hA3
    let d := arithFactor μ {0}
    let L : ℝ := (d : ℝ) * Real.sqrt (2 * (μ 0).toReal) /
      (2 * Real.sqrt (variance (stepLaw μ)) * Real.sqrt Real.pi)
    (fun n : ℕ => leafProb μ (n - 1)) ~[atTop ⊓ 𝓟 {n | n - 2 ∈ semigroupA A}]
      fun n : ℕ => L * ((n - 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
  dsimp only
  let μ := nuAPMF hA hA3
  let d := arithFactor μ {0}
  let L : ℝ := (d : ℝ) * Real.sqrt (2 * (μ 0).toReal) /
    (2 * Real.sqrt (variance (stepLaw μ)) * Real.sqrt Real.pi)
  let F := atTop ⊓ 𝓟 {n : ℕ | n - 2 ∈ semigroupA A}
  have hc := isCritical_nuAPMF hA hA3
  have hne : μ 1 ≠ 1 := by rw [nuAPMF_one hA hA3]; exact zero_ne_one
  have hvar : Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw μ) :=
    (Scalar.memLp_step_of_memLp_offspring (memLp_nuAPMF hA hA3)).integrable_sq
  have hlim := (GeneralA.Asymptotic.thm81_finiteVariance_leaves hc hne hvar).2
  change Tendsto (fun j : ℕ => ((d * j + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) *
    leafProb μ (d * j + 1)) atTop (𝓝 L) at hlim
  have hd : 0 < d := by
    change 0 < arithFactor μ {0}
    rw [LeafMass.Arithmetic.arithFactor_zero_eq_setGcd hc hne]
    exact lt_of_lt_of_le Nat.zero_lt_one
      (LeafMass.Arithmetic.arithFactor_isGreatest_of_two_le
        (hc.exists_two_le_ne_zero hne)).1.1
  have hp : 0 < (μ 0).toReal :=
    ENNReal.toReal_pos (hc.apply_zero_ne_zero hne) (μ.apply_ne_top 0)
  have hσ : 0 < variance (stepLaw μ) := by
    rw [variance_stepLaw_nuAPMF hA hA3]
    exact sigmaSqA_pos hA hA3
  have hL : 0 < L := by dsimp [L]; positivity
  obtain ⟨N, hN⟩ := LeafMass.Arithmetic.leafMonoid_eventually hc hne
  have hmem : ∀ᶠ n : ℕ in atTop, n - 2 ∈ semigroupA A ↔ d ∣ n - 2 := by
    rw [eventually_atTop]
    refine ⟨N + 2, fun n hn => ?_⟩
    constructor
    · intro hm
      have hm' : n - 2 ∈ leafMonoid μ := by
        rwa [leafMonoid_nuAPMF hA hA3]
      exact LeafMass.Arithmetic.leafMonoid_dvd hc hne hm'
    · intro hm
      have hm' : n - 2 ∈ leafMonoid μ := hN (n - 2) (by omega) hm
      rwa [leafMonoid_nuAPMF hA hA3] at hm'
  have hdvd : ∀ᶠ n in F, d ∣ n - 2 := by
    have hp' : ∀ᶠ n in F, n - 2 ∈ semigroupA A :=
      mem_inf_principal.2 (Eventually.of_forall fun _ hn => hn)
    filter_upwards [hmem.filter_mono inf_le_left, hp'] with n he hn
    exact he.1 hn
  have hq : Tendsto (fun n : ℕ => (n - 2) / d) F atTop := by
    apply tendsto_atTop.2
    intro b
    have hb : ∀ᶠ n in F, d * b + 2 ≤ n :=
      (eventually_ge_atTop (d * b + 2)).filter_mono inf_le_left
    filter_upwards [hb] with n hn
    apply (Nat.le_div_iff_mul_le hd).2
    have hn' : b * d + 2 ≤ n := by simpa only [Nat.mul_comm] using hn
    omega
  have hnorm : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) *
      leafProb μ (n - 1)) F (𝓝 L) := by
    apply (hlim.comp hq).congr'
    filter_upwards [hdvd, (eventually_ge_atTop 2).filter_mono inf_le_left] with n hn hn2
    simp only [Function.comp_apply]
    rw [Nat.mul_div_cancel' hn]
    have hindex : n - 2 + 1 = n - 1 := by omega
    rw [hindex]
  have hratio : Tendsto (fun n : ℕ => leafProb μ (n - 1) /
      (L * ((n - 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))) F (𝓝 1) := by
    have ht := hnorm.div_const L
    rw [div_self hL.ne'] at ht
    apply ht.congr'
    filter_upwards [(eventually_ge_atTop 3).filter_mono inf_le_left] with n hn
    have hx : 0 < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
    rw [Real.rpow_neg (Nat.cast_nonneg _)]
    field_simp [hL.ne', (Real.rpow_pos_of_pos hx ((3 : ℝ) / 2)).ne']
  exact isEquivalent_of_tendsto_one hratio

/-- Theorem 2.7: shifting the power in the asymptotic by one does not change the limit. -/
private lemma equivalent_rpow_neg_sub_one {l : Filter ℕ} (hl : l ≤ atTop) :
    (fun n : ℕ => ((n - 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) ~[l]
      fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hbase0 := (tendsto_natCast_div_add_atTop (1 : ℝ)).comp (tendsto_sub_atTop_nat 1)
  have hbase : Tendsto (fun n : ℕ => (((n - 1 : ℕ) : ℝ) + 1) /
      ((n - 1 : ℕ) : ℝ)) l (𝓝 1) := by
    have hi := (hbase0.inv₀ one_ne_zero).mono_left hl
    simpa only [Function.comp_apply, one_div, div_eq_mul_inv, mul_inv_rev, inv_inv,
      mul_comm, inv_one] using hi
  have hpow := hbase.rpow_const (p := (3 / 2 : ℝ)) (Or.inl one_ne_zero)
  simp only [Real.one_rpow] at hpow
  apply isEquivalent_of_tendsto_one
  apply hpow.congr'
  filter_upwards [(eventually_ge_atTop 1).filter_mono hl] with n hn
  have hcast : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (Nat.sub_add_cancel hn).symm
  change ((((n - 1 : ℕ) : ℝ) + 1) / ((n - 1 : ℕ) : ℝ)) ^ (3 / 2 : ℝ) =
    ((n - 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) / (n : ℝ) ^ (-(3 / 2 : ℝ))
  rw [hcast, Real.div_rpow (by positivity : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) + 1)
    (Nat.cast_nonneg _)]
  simp only [Real.rpow_neg (Nat.cast_nonneg _)]
  by_cases hm : n - 1 = 0
  · have hn1 : n = 1 := by omega
    subst n
    norm_num
  · have hmpos : 0 < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hp : ((n - 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos hmpos _).ne'
    have hp' : (((n - 1 : ℕ) : ℝ) + 1) ^ (3 / 2 : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    field_simp [hp, hp']
    have hxpos : 0 < (((n - 1 : ℕ) : ℝ) + 1) := by linarith
    rw [← Real.rpow_add hxpos]
    norm_num

/-- Theorem 2.7: the exponential factor in the card/leaf-mass identity. -/
private lemma exponential_factor {p c : ℝ} (hp : p ≠ 0) (hc : c ≠ 0) {n : ℕ}
    (hn : 3 ≤ n) :
    (p ^ (n - 1) * c ^ (n - 2))⁻¹ = c ^ 2 * p * (c * p)⁻¹ ^ n := by
  have hpc : p * p⁻¹ ^ n = p⁻¹ ^ (n - 1) := by
    rw [show n = 1 + (n - 1) by omega, pow_add, pow_one, ← mul_assoc,
      mul_inv_cancel₀ hp, one_mul]
    congr 1
    omega
  have hcc : c ^ 2 * c⁻¹ ^ n = c⁻¹ ^ (n - 2) := by
    rw [show n = 2 + (n - 2) by omega, pow_add, inv_pow, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 2 hc), one_mul]
    congr 1
    omega
  rw [mul_inv, ← inv_pow, ← inv_pow]
  calc
    p⁻¹ ^ (n - 1) * c⁻¹ ^ (n - 2) = (p * p⁻¹ ^ n) * (c ^ 2 * c⁻¹ ^ n) := by
      rw [hpc, hcc]
    _ = c ^ 2 * p * (c * p)⁻¹ ^ n := by
      simp only [mul_inv, mul_pow, inv_pow]
      ring

/-- Theorem 2.7: the square-root part of the stated constant. -/
private lemma constant_algebra {A : Set ℕ} (hA : A.Nonempty) (hA3 : ∀ a ∈ A, 3 ≤ a) :
    ((spanA A : ℝ) * Real.sqrt (2 * pA A) /
        (2 * Real.sqrt (sigmaSqA A) * Real.sqrt Real.pi)) * (cA A ^ 2 * pA A) =
      (spanA A : ℝ) * cA A ^ 2 * pA A ^ (3 / 2 : ℝ) /
        Real.sqrt (2 * Real.pi * sigmaSqA A) := by
  have hp : 0 < pA A := nuA_zero_pos hA hA3
  have hσ := sigmaSqA_pos hA hA3
  have hpow : pA A ^ (3 / 2 : ℝ) = pA A * Real.sqrt (pA A) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hp,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hpow, Real.sqrt_mul (show (0 : ℝ) ≤ 2 by norm_num),
    Real.sqrt_mul (show (0 : ℝ) ≤ 2 * Real.pi by positivity),
    Real.sqrt_mul (show (0 : ℝ) ≤ 2 by norm_num : (0 : ℝ) ≤ 2) Real.pi]
  have h2 : Real.sqrt (2 : ℝ) ≠ 0 := by positivity
  have hpi : Real.sqrt Real.pi ≠ 0 := by positivity
  have hs : Real.sqrt (sigmaSqA A) ≠ 0 := by positivity
  field_simp [h2, hpi, hs]
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]


/-- Theorem 2.7: asymptotic number of dissections with prescribed face degrees. -/
private lemma dissections_asymptotic {A : Set ℕ} (hA : A.Nonempty)
    (hA3 : ∀ a ∈ A, 3 ≤ a) :
    (fun n : ℕ => ((dissectionsWithFaceDegrees A (n - 1)).card : ℝ)) ~[atTop ⊓ 𝓟 {n | n - 2 ∈ semigroupA A}]
      fun n : ℕ => (spanA A : ℝ) * cA A ^ 2 * pA A ^ (3 / 2 : ℝ) /
        Real.sqrt (2 * Real.pi * sigmaSqA A) * (n : ℝ) ^ (-(3 / 2 : ℝ)) *
        (cA A * pA A)⁻¹ ^ n := by
  let μ := nuAPMF hA hA3
  let d := arithFactor μ {0}
  let L : ℝ := (d : ℝ) * Real.sqrt (2 * (μ 0).toReal) /
    (2 * Real.sqrt (variance (stepLaw μ)) * Real.sqrt Real.pi)
  let F := atTop ⊓ 𝓟 {n : ℕ | n - 2 ∈ semigroupA A}
  let Q : ℕ → ℝ := fun n => (pA A ^ (n - 1) * cA A ^ (n - 2))⁻¹
  have hP := leafProb_asymptotic hA hA3
  change (fun n : ℕ => leafProb μ (n - 1)) ~[F]
    (fun n : ℕ => L * ((n - 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) at hP
  have hQ := hP.mul (IsEquivalent.refl (u := Q))
  have hshift := equivalent_rpow_neg_sub_one (l := F) inf_le_left
  have hR : (fun n : ℕ => (L * ((n - 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) * Q n) ~[F]
      (fun n : ℕ => (L * (n : ℝ) ^ (-(3 / 2 : ℝ))) * Q n) := by
    exact ((IsEquivalent.refl (u := fun _ : ℕ => L)).mul hshift).mul
      (IsEquivalent.refl (u := Q))
  have hcard := hQ.trans hR
  have hleft : (fun n : ℕ => ((dissectionsWithFaceDegrees A (n - 1)).card : ℝ)) ~[F]
      (fun n : ℕ => (L * (n : ℝ) ^ (-(3 / 2 : ℝ))) * Q n) := by
    apply hcard.congr_left
    filter_upwards [(eventually_ge_atTop 3).filter_mono inf_le_left] with n hn
    change leafProb μ (n - 1) * Q n =
      ((dissectionsWithFaceDegrees A (n - 1)).card : ℝ)
    dsimp [Q]
    rw [card_dissections_eq hA hA3 (n := n - 1) (by omega)]
    have hidx : n - 1 - 1 = n - 2 := by omega
    rw [hidx]
  apply hleft.congr_right
  filter_upwards [(eventually_ge_atTop 3).filter_mono inf_le_left] with n hn
  have hc := (cA_spec hA hA3).1
  have hp := nuA_zero_pos hA hA3
  have hμ0 : (μ 0).toReal = pA A := by
    simp [μ, nuAPMF_apply, pA, ENNReal.toReal_ofReal (nuA_nonneg hA hA3 0)]
  have hconst : L * (cA A ^ 2 * pA A) =
      (spanA A : ℝ) * cA A ^ 2 * pA A ^ (3 / 2 : ℝ) /
        Real.sqrt (2 * Real.pi * sigmaSqA A) := by
    dsimp [L, d]
    rw [arithFactor_nuAPMF hA hA3, variance_stepLaw_nuAPMF hA hA3, hμ0]
    exact constant_algebra hA hA3
  change (L * (n : ℝ) ^ (-(3 / 2 : ℝ))) * Q n = _
  dsimp [Q]
  rw [exponential_factor (p := pA A) (c := cA A) hp.ne' hc.1.ne' hn]
  calc
    L * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (cA A ^ 2 * pA A * (cA A * pA A)⁻¹ ^ n) =
        (L * (cA A ^ 2 * pA A)) * (n : ℝ) ^ (-(3 / 2 : ℝ)) *
          (cA A * pA A)⁻¹ ^ n := by ring
    _ = _ := by rw [hconst]

public theorem main {A : Set ℕ} (hA : A.Nonempty) (hA3 : ∀ a ∈ A, 3 ≤ a) :
    (cA A ∈ Set.Ioo 0 1 ∧ degreeMeanSeries A (cA A) = 1 ∧
      ∀ c ∈ Set.Ioo (0 : ℝ) 1, degreeMeanSeries A c = 1 → c = cA A) ∧
    ((∀ i, 0 ≤ nuA A i) ∧ HasSum (nuA A) 1 ∧
      Summable (fun i : ℕ => (i : ℝ) ^ 2 * nuA A i) ∧ 0 < sigmaSqA A) ∧
    (fun n : ℕ => ((dissectionsWithFaceDegrees A (n - 1)).card : ℝ)) ~[atTop ⊓ 𝓟 {n | n - 2 ∈ semigroupA A}]
      fun n : ℕ => (spanA A : ℝ) * cA A ^ 2 * pA A ^ (3 / 2 : ℝ) /
        Real.sqrt (2 * Real.pi * sigmaSqA A) * (n : ℝ) ^ (-(3 / 2 : ℝ)) *
        (cA A * pA A)⁻¹ ^ n := by
  refine ⟨cA_spec hA hA3, ⟨nuA_nonneg hA hA3, hasSum_nuA hA hA3,
    summable_sq_nuA hA hA3, sigmaSqA_pos hA hA3⟩, dissections_asymptotic hA hA3⟩

end

end NoncrossingConfigurations.Proofs.Numbered.Theorem2_7I

