module

public import NoncrossingConfigurations.Defs
public import BGW.Laminations.ConditionedDissection
public import BGW.StableTrees.Scalar.FiniteVariance
public import BGW.StableTrees.RealAttractionInteger
public import BGW.StableTrees.OffspringMean
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Proof of Theorem 2.7 (ii)

Helper declarations for the proof of Theorem 2.7 (ii).
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set Asymptotics
open BGW BGW.Laminations BGW.Combinatorics.Dissection BGW.Combinatorics.NonCrossingTree
open BGW.StableTrees.LeafConditioning (toPlaneTree)
open scoped ENNReal NNReal BigOperators Classical

namespace NoncrossingConfigurations.Proofs.Numbered.Theorem2_7Ii

noncomputable section

/-- The terms of the face-mass and face-mean series. -/
private def massTerm (A : Set ℕ) (c : ℝ) (i : ℕ) : ℝ := by
  classical
  exact if i + 1 ∈ A then c ^ (i - 1) else 0

private def meanTerm (A : Set ℕ) (c : ℝ) (i : ℕ) : ℝ := by
  classical
  exact if i + 1 ∈ A then (i : ℝ) * c ^ (i - 1) else 0

private lemma massTerm_nonneg {A : Set ℕ} {c : ℝ} (hc : 0 ≤ c) (i : ℕ) :
    0 ≤ massTerm A c i := by
  unfold massTerm
  split_ifs <;> positivity

private lemma meanTerm_nonneg {A : Set ℕ} {c : ℝ} (hc : 0 ≤ c) (i : ℕ) :
    0 ≤ meanTerm A c i := by
  unfold meanTerm
  split_ifs <;> positivity

private lemma summable_meanTerm {A : Set ℕ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    Summable (meanTerm A c) := by
  have hg : Summable (fun i : ℕ => (i : ℝ) * c ^ (i - 1)) := by
    have h := summable_pow_mul_geometric_of_norm_lt_one 1
      (R := ℝ) (r := c) (by simpa [abs_of_nonneg hc0] using hc1)
    have hs : Summable (fun i : ℕ => (i : ℝ) * c ^ i) := by simpa using h
    have hgeo : Summable (fun i : ℕ => c ^ i) := summable_geometric_of_lt_one hc0 hc1
    rw [← summable_nat_add_iff 1]
    have hsum := hs.add hgeo
    apply hsum.congr
    intro i
    simp only [Nat.add_sub_cancel]
    push_cast
    ring
  exact hg.of_nonneg_of_le (meanTerm_nonneg hc0) (fun i => by
    unfold meanTerm
    split_ifs
    · exact le_rfl
    · positivity)

private lemma summable_massTerm {A : Set ℕ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    Summable (massTerm A c) := by
  have hg : Summable (fun i : ℕ => c ^ (i - 1)) := by
    rw [← summable_nat_add_iff 1]
    simpa using summable_geometric_of_lt_one hc0 hc1
  apply hg.of_nonneg_of_le (massTerm_nonneg hc0)
  intro i
  unfold massTerm
  split_ifs
  · exact le_rfl
  · positivity

private lemma degreeMeanSeries_eq (A : Set ℕ) (c : ℝ) :
    degreeMeanSeries A c = ∑' i, meanTerm A c i := by
  rfl

private lemma continuousOn_degreeMeanSeries {A : Set ℕ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) : ContinuousOn (degreeMeanSeries A) (Set.Icc 0 r) := by
  change ContinuousOn (fun c => ∑' i, meanTerm A c i) (Set.Icc 0 r)
  apply continuousOn_tsum (u := fun i : ℕ => (i : ℝ) * r ^ (i - 1))
  · intro i
    unfold meanTerm
    split_ifs <;> fun_prop
  · have h := summable_pow_mul_geometric_of_norm_lt_one 1
      (R := ℝ) (r := r) (by simpa [abs_of_nonneg hr0] using hr1)
    have hs : Summable (fun i : ℕ => (i : ℝ) * r ^ i) := by simpa using h
    rw [← summable_nat_add_iff 1]
    have hsum := hs.add (summable_geometric_of_lt_one hr0 hr1)
    apply hsum.congr
    intro i
    simp only [Nat.add_sub_cancel]
    push_cast
    ring
  · intro i c hc
    rw [Real.norm_eq_abs, abs_of_nonneg (meanTerm_nonneg hc.1 i)]
    unfold meanTerm
    split_ifs with hi
    · gcongr
      exact hc.1
      exact hc.2
    · positivity

private lemma degreeMeanSeries_zero {A : Set ℕ} (hA3 : ∀ a ∈ A, 3 ≤ a) :
    degreeMeanSeries A 0 = 0 := by
  rw [degreeMeanSeries_eq]
  calc
    (∑' i, meanTerm A 0 i) = ∑' _i : ℕ, (0 : ℝ) := by
      apply tsum_congr
      intro i
      unfold meanTerm
      split_ifs with hiA
      · by_cases hi : i = 0
        · simp [hi]
        · have hi2 : 2 ≤ i := by have := hA3 (i + 1) hiA; omega
          have hexp : i - 1 ≠ 0 := by omega
          simp [zero_pow hexp]
      · rfl
    _ = 0 := tsum_zero

private lemma strictMono_degreeMeanSeries {A : Set ℕ} {a : ℕ} (ha : a ∈ A)
    (ha3 : 3 ≤ a) : StrictMonoOn (degreeMeanSeries A) (Set.Ioo 0 1) := by
  intro c hc d hd hcd
  rw [degreeMeanSeries_eq, degreeMeanSeries_eq]
  refine (summable_meanTerm hd.1.le hd.2).tsum_lt_tsum_of_nonneg
    (f := meanTerm A c) (g := meanTerm A d) (i := a - 1)
    (meanTerm_nonneg hc.1.le) ?_ ?_
  · intro i
    unfold meanTerm
    split_ifs
    · gcongr
      exact hc.1.le
    · simp
  · have hai : a - 1 + 1 = a := by omega
    simp only [meanTerm, hai, ha, ite_true]
    have hpos : 0 < (↑(a - 1) : ℝ) := by exact_mod_cast (show 0 < a - 1 by omega)
    have hexp : a - 1 - 1 ≠ 0 := by omega
    have hp : c ^ (a - 1 - 1) < d ^ (a - 1 - 1) := pow_lt_pow_left₀ hcd hc.1.le hexp
    exact mul_lt_mul_of_pos_left hp hpos


private lemma exists_degreeMeanSeries_eq_one {A : Set ℕ} {a : ℕ} (ha : a ∈ A)
    (ha3 : 3 ≤ a) (hA3 : ∀ b ∈ A, 3 ≤ b) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, degreeMeanSeries A c = 1 := by
  let m : ℕ := a - 1
  let k : ℕ := m - 1
  let r : ℝ := Real.exp (-Real.log (m : ℝ) / (k : ℝ))
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hk : 0 < k := by dsimp [k]; omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (Real.log_pos (by exact_mod_cast (show 1 < m by omega)))) hk0
  have hpow : r ^ k = (m : ℝ)⁻¹ := by
    rw [← Real.exp_nat_mul]
    have hmul : (k : ℝ) * (-Real.log (m : ℝ) / (k : ℝ)) = -Real.log (m : ℝ) := by
      field_simp
    rw [hmul, Real.exp_neg, Real.exp_log hm0]
  have hmean : meanTerm A r m = 1 := by
    have hma : m + 1 = a := by dsimp [m]; omega
    simp only [meanTerm, hma, ha, ite_true]
    rw [hpow]
    field_simp
  have hrmean : 1 ≤ degreeMeanSeries A r := by
    rw [← hmean, degreeMeanSeries_eq]
    exact (summable_meanTerm hr0.le hr1).le_tsum m
      (fun j _ => meanTerm_nonneg hr0.le j)
  by_cases hr : degreeMeanSeries A r = 1
  · exact ⟨r, ⟨hr0, hr1⟩, hr⟩
  have hrlt : 1 < degreeMeanSeries A r := lt_of_le_of_ne hrmean (Ne.symm hr)
  obtain ⟨c, hc, hval⟩ := intermediate_value_Ioo hr0.le
    (continuousOn_degreeMeanSeries hr0.le hr1)
    (show (1 : ℝ) ∈ Set.Ioo (degreeMeanSeries A 0) (degreeMeanSeries A r) by
      rw [degreeMeanSeries_zero hA3]
      exact ⟨zero_lt_one, hrlt⟩)
  exact ⟨c, ⟨hc.1, hc.2.trans hr1⟩, hval⟩

/-- Theorem 2.7: characterization of the root defining `ν_A`. -/
public lemma cA_spec {A : Set ℕ} (hA : A.Nonempty) (hA3 : ∀ a ∈ A, 3 ≤ a) :
    cA A ∈ Set.Ioo 0 1 ∧ degreeMeanSeries A (cA A) = 1 ∧
      ∀ c ∈ Set.Ioo (0 : ℝ) 1, degreeMeanSeries A c = 1 → c = cA A := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨c, hc, hval⟩ := exists_degreeMeanSeries_eq_one ha (hA3 a ha) hA3
  have hu : ∀ x ∈ Set.Ioo (0 : ℝ) 1, degreeMeanSeries A x = 1 → x = c := by
    intro x hx hxval
    exact (strictMono_degreeMeanSeries ha (hA3 a ha)).injOn hx hc (hxval.trans hval.symm)
  have hset : {x : ℝ | x ∈ Set.Ioo 0 1 ∧ degreeMeanSeries A x = 1} = {c} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun hx => hu x hx.1 hx.2, fun hx => hx ▸ ⟨hc, hval⟩⟩
  have hcA : cA A = c := by rw [cA, hset, csInf_singleton]
  rw [hcA]
  exact ⟨hc, hval, hu⟩


private lemma nuA_zero_eq (A : Set ℕ) :
    nuA A 0 = 1 - ∑' j, massTerm A (cA A) j := by
  simp only [nuA, ite_eq_left, massTerm]

private lemma nuA_eq_massTerm {A : Set ℕ} {i : ℕ} (hi : i ≠ 0) :
    nuA A i = massTerm A (cA A) i := by
  simp only [nuA, hi, ite_false, massTerm]

private lemma massTerm_zero {A : Set ℕ} (hA3 : ∀ a ∈ A, 3 ≤ a) (c : ℝ) :
    massTerm A c 0 = 0 := by
  have h1 : 1 ∉ A := by intro h; have := hA3 1 h; omega
  simp [massTerm, h1]

private lemma mul_nuA_eq_meanTerm {A : Set ℕ} (i : ℕ) :
    (i : ℝ) * nuA A i = meanTerm A (cA A) i := by
  by_cases hi : i = 0
  · simp [hi, meanTerm]
  · rw [nuA_eq_massTerm hi]
    unfold massTerm meanTerm
    split_ifs <;> simp

private lemma tsum_massTerm_lt_one {A : Set ℕ} {a : ℕ} (ha : a ∈ A)
    (hA3 : ∀ b ∈ A, 3 ≤ b) (hc : cA A ∈ Set.Ioo (0 : ℝ) 1)
    (hmean : degreeMeanSeries A (cA A) = 1) :
    ∑' j, massTerm A (cA A) j < 1 := by
  rw [← hmean, degreeMeanSeries_eq]
  refine (summable_meanTerm hc.1.le hc.2).tsum_lt_tsum_of_nonneg
    (f := massTerm A (cA A)) (g := meanTerm A (cA A)) (i := a - 1)
    (massTerm_nonneg hc.1.le) ?_ ?_
  · intro i
    unfold massTerm meanTerm
    split_ifs with hiA
    · have hi2 : 2 ≤ i := by have := hA3 (i + 1) hiA; omega
      have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
      have hp : 0 ≤ cA A ^ (i - 1) := pow_nonneg hc.1.le _
      nlinarith
    · exact le_rfl
  · have hma : a - 1 + 1 = a := by have := hA3 a ha; omega
    simp only [massTerm, meanTerm, hma, ha, ite_true]
    have hm1 : (1 : ℝ) < (a - 1 : ℕ) := by
      exact_mod_cast (show 1 < a - 1 by have := hA3 a ha; omega)
    have hp : 0 < cA A ^ (a - 1 - 1) := pow_pos hc.1 _
    nlinarith

/-- Theorem 2.7: positivity of the leaf mass of `ν_A`. -/
public lemma nuA_zero_pos {A : Set ℕ} (hA : A.Nonempty) (hA3 : ∀ a ∈ A, 3 ≤ a) :
    0 < nuA A 0 := by
  obtain ⟨a, ha⟩ := hA
  have hspec := cA_spec ⟨a, ha⟩ hA3
  rw [nuA_zero_eq]
  exact sub_pos.mpr (tsum_massTerm_lt_one ha hA3 hspec.1 hspec.2.1)

/-- Theorem 2.7: all coefficients of `ν_A` are nonnegative. -/
public lemma nuA_nonneg {A : Set ℕ} (hA : A.Nonempty) (hA3 : ∀ a ∈ A, 3 ≤ a) (i : ℕ) :
    0 ≤ nuA A i := by
  by_cases hi : i = 0
  · subst i
    exact (nuA_zero_pos hA hA3).le
  · rw [nuA_eq_massTerm hi]
    exact massTerm_nonneg (cA_spec hA hA3).1.1.le i

/-- Theorem 2.7: the coefficients of `ν_A` sum to one. -/
public lemma hasSum_nuA {A : Set ℕ} (hA : A.Nonempty) (hA3 : ∀ a ∈ A, 3 ≤ a) :
    HasSum (nuA A) 1 := by
  have hc := (cA_spec hA hA3).1
  have hfun : nuA A = fun i => (if i = 0 then nuA A 0 else 0) + massTerm A (cA A) i := by
    funext i
    by_cases hi : i = 0
    · subst i
      simp [nuA_zero_eq, massTerm_zero hA3]
    · simp [hi, nuA_eq_massTerm hi]
  rw [hfun]
  convert (hasSum_ite_eq 0 (nuA A 0)).add (summable_massTerm hc.1.le hc.2).hasSum using 1
  rw [nuA_zero_eq]
  ring

/-- Theorem 2.7: `ν_A` as a probability mass function. -/
public noncomputable def nuAPMF {A : Set ℕ} (hA : A.Nonempty) (hA3 : ∀ a ∈ A, 3 ≤ a) : PMF ℕ :=
  ⟨fun i => ENNReal.ofReal (nuA A i), by
    have hs := hasSum_nuA hA hA3
    have heq : ∑' i, ENNReal.ofReal (nuA A i) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (nuA_nonneg hA hA3) hs.summable,
        hs.tsum_eq, ENNReal.ofReal_one]
    exact heq ▸ ENNReal.summable.hasSum⟩

@[simp] public lemma nuAPMF_apply {A : Set ℕ} (hA : A.Nonempty) (hA3 : ∀ a ∈ A, 3 ≤ a)
    (i : ℕ) : nuAPMF hA hA3 i = ENNReal.ofReal (nuA A i) := rfl

/-- Theorem 2.7: there are no unary vertices under `ν_A`. -/
public lemma nuAPMF_one {A : Set ℕ} (hA : A.Nonempty) (hA3 : ∀ a ∈ A, 3 ≤ a) :
    nuAPMF hA hA3 1 = 0 := by
  have h2 : 2 ∉ A := by intro h; have := hA3 2 h; omega
  simp [nuAPMF_apply, nuA, h2]

private lemma tsum_firstMoment_nuA {A : Set ℕ} (hA : A.Nonempty) (hA3 : ∀ a ∈ A, 3 ≤ a) :
    ∑' i : ℕ, (i : ℝ) * nuA A i = 1 := by
  have hspec := cA_spec hA hA3
  rw [← hspec.2.1, degreeMeanSeries_eq]
  exact tsum_congr mul_nuA_eq_meanTerm

/-- Theorem 2.7: `ν_A` is critical. -/
public lemma isCritical_nuAPMF {A : Set ℕ} (hA : A.Nonempty) (hA3 : ∀ a ∈ A, 3 ≤ a) :
    BGW.StableTrees.IsCritical (nuAPMF hA hA3) := by
  rw [BGW.StableTrees.IsCritical]
  calc
    (∑' j : ℕ, (j : ℝ≥0∞) * nuAPMF hA hA3 j) =
        ∑' j : ℕ, ENNReal.ofReal ((j : ℝ) * nuA A j) := by
      apply tsum_congr
      intro j
      rw [nuAPMF_apply, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ = ENNReal.ofReal (∑' j : ℕ, (j : ℝ) * nuA A j) := by
      symm
      apply ENNReal.ofReal_tsum_of_nonneg
      · intro j
        exact mul_nonneg (Nat.cast_nonneg _) (nuA_nonneg hA hA3 j)
      · exact (summable_meanTerm (cA_spec hA hA3).1.1.le (cA_spec hA hA3).1.2).congr
          (fun i => (mul_nuA_eq_meanTerm i).symm)
    _ = 1 := by rw [tsum_firstMoment_nuA hA hA3, ENNReal.ofReal_one]

private lemma summable_sq_massTerm {A : Set ℕ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    Summable (fun i : ℕ => (i : ℝ) ^ 2 * massTerm A c i) := by
  have hg : Summable (fun i : ℕ => (i : ℝ) ^ 2 * c ^ (i - 1)) := by
    have h2 : Summable (fun i : ℕ => (i : ℝ) ^ 2 * c ^ i) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 2
        (R := ℝ) (r := c) (by simpa [abs_of_nonneg hc0] using hc1)
    have h1 : Summable (fun i : ℕ => (i : ℝ) * c ^ i) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1
        (R := ℝ) (r := c) (by simpa [abs_of_nonneg hc0] using hc1)
    have h0 : Summable (fun i : ℕ => c ^ i) := summable_geometric_of_lt_one hc0 hc1
    rw [← summable_nat_add_iff 1]
    have hsum := (h2.add (h1.mul_left 2)).add h0
    apply hsum.congr
    intro i
    simp only [Nat.add_sub_cancel]
    push_cast
    ring
  apply hg.of_nonneg_of_le
  · intro i
    exact mul_nonneg (sq_nonneg _) (massTerm_nonneg hc0 i)
  · intro i
    unfold massTerm
    split_ifs
    · exact le_rfl
    · simp only [mul_zero]
      positivity

/-- Theorem 2.7: `ν_A` has finite second moment. -/
public lemma summable_sq_nuA {A : Set ℕ} (hA : A.Nonempty) (hA3 : ∀ a ∈ A, 3 ≤ a) :
    Summable (fun i : ℕ => (i : ℝ) ^ 2 * nuA A i) := by
  have hc := (cA_spec hA hA3).1
  apply (summable_sq_massTerm hc.1.le hc.2).of_nonneg_of_le
  · intro i
    exact mul_nonneg (sq_nonneg _) (nuA_nonneg hA hA3 i)
  · intro i
    by_cases hi : i = 0
    · simp [hi]
    · rw [nuA_eq_massTerm hi]

private lemma integrable_pmf_iff' (μ : PMF ℕ) (f : ℕ → ℝ) :
    Integrable f μ.toMeasure ↔ Summable (fun j => (μ j).toReal * ‖f j‖) := by
  rw [← Measure.sum_smul_dirac μ.toMeasure]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact integrable_sum_dirac_iff (x := fun j : ℕ => j) (c := fun j => μ j) (f := f)
    (fun j => PMF.apply_ne_top μ j)

/-- Theorem 2.7: finite variance in the form used by the BGW Brownian limit. -/
public lemma memLp_nuAPMF {A : Set ℕ} (hA : A.Nonempty) (hA3 : ∀ a ∈ A, 3 ≤ a) :
    MemLp (fun j : ℕ => (j : ℝ)) 2 (nuAPMF hA hA3).toMeasure := by
  rw [memLp_two_iff_integrable_sq (by fun_prop), integrable_pmf_iff']
  have hs := summable_sq_nuA hA hA3
  apply hs.congr
  intro j
  rw [nuAPMF_apply, Real.norm_of_nonneg (sq_nonneg _), ENNReal.toReal_ofReal (nuA_nonneg hA hA3 j)]
  ring


private def allowedWeight (A : Set ℕ) (k : ℕ) : ℝ≥0∞ := by
  classical
  exact if k + 1 ∈ A then 1 else 0

private lemma mem_dissectionsWithFaceDegrees {A : Set ℕ} {n : ℕ} {D : PolygonDissection n} :
    D ∈ dissectionsWithFaceDegrees A n ↔ ∀ F ∈ faces D, faceDegree F ∈ A := by
  classical
  simp [dissectionsWithFaceDegrees]

-- Copied from random-trees-lean, BGW/Combinatorics/Dissection/Law.lean (private there).
private theorem two_le_faceDegree_sub_one' {n : ℕ} (hn : 2 ≤ n)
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

private lemma dissectionWeight_allowed {A : Set ℕ} {n : ℕ} (hn : 2 ≤ n)
    (D : PolygonDissection n) :
    dissectionWeight (allowedWeight A) D =
      if D ∈ dissectionsWithFaceDegrees A n then 1 else 0 := by
  classical
  rw [dissectionWeight]
  split_ifs with hD
  · apply Finset.prod_eq_one
    intro F hF
    have hdeg := two_le_faceDegree_sub_one' hn hF
    have hfa := mem_dissectionsWithFaceDegrees.mp hD F hF
    simp [allowedWeight, show faceDegree F - 1 + 1 = faceDegree F by omega, hfa]
  · have hD' := hD
    rw [mem_dissectionsWithFaceDegrees] at hD'
    push Not at hD'
    obtain ⟨F, hF, hfa⟩ := hD'
    apply Finset.prod_eq_zero hF
    have hdeg := two_le_faceDegree_sub_one' hn hF
    simp [allowedWeight, show faceDegree F - 1 + 1 = faceDegree F by omega, hfa]

private lemma dissectionWeight_nuAPMF {A : Set ℕ} (hA : A.Nonempty)
    (hA3 : ∀ a ∈ A, 3 ≤ a) {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n) :
    dissectionWeight (nuAPMF hA hA3) D =
      if D ∈ dissectionsWithFaceDegrees A n then ENNReal.ofReal (cA A) ^ (n - 1) else 0 := by
  classical
  have hc := (cA_spec hA hA3).1
  have hv : ∀ k, 2 ≤ k → nuAPMF hA hA3 k =
      ENNReal.ofReal (cA A) ^ (k - 1) * allowedWeight A k := by
    intro k hk
    have hk0 : k ≠ 0 := by omega
    rw [nuAPMF_apply, nuA_eq_massTerm hk0]
    simp only [massTerm, allowedWeight]
    split_ifs <;> simp [ENNReal.ofReal_pow hc.1.le]
  rw [dissectionWeight_tilt (allowedWeight A) (nuAPMF hA hA3)
    (ENNReal.ofReal (cA A)) hv hn D, dissectionWeight_allowed hn D]
  split_ifs <;> simp

private lemma polygonBoltzmannNormalizer_nuAPMF {A : Set ℕ} (hA : A.Nonempty)
    (hA3 : ∀ a ∈ A, 3 ≤ a) {n : ℕ} (hn : 2 ≤ n) :
    polygonBoltzmannNormalizer (nuAPMF hA hA3) n =
      (dissectionsWithFaceDegrees A n).card * ENNReal.ofReal (cA A) ^ (n - 1) := by
  classical
  change dissectionNormalizer (nuAPMF hA hA3) n = _
  rw [dissectionNormalizer]
  simp_rw [dissectionWeight_nuAPMF hA hA3 hn]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Theorem 2.7: every nonempty constrained dissection class is leaf-admissible. -/
public lemma leafAdmissible_nuAPMF {A : Set ℕ} (hA : A.Nonempty)
    (hA3 : ∀ a ∈ A, 3 ≤ a) {n : ℕ} (hn : 2 ≤ n)
    (hD : (dissectionsWithFaceDegrees A n).Nonempty) :
    BGW.StableTrees.LeafConditioning.LeafAdmissible (nuAPMF hA hA3) n := by
  have hc := (cA_spec hA hA3).1
  have hμ0 : nuAPMF hA hA3 0 ≠ 0 := by
    rw [nuAPMF_apply]
    exact ENNReal.ofReal_ne_zero_iff.mpr (nuA_zero_pos hA hA3)
  change LocallyFinite.bienaymeLaw (nuAPMF hA hA3).toMeasure
    (BGW.StableTrees.LeafConditioning.leafCountEvent n) ≠ 0
  rw [bienaymeLaw_leafCountEvent_eq hn (nuAPMF_one hA hA3),
    polygonBoltzmannNormalizer_nuAPMF hA hA3 hn]
  have hcard : 0 < (dissectionsWithFaceDegrees A n).card := Finset.card_pos.mpr hD
  exact mul_ne_zero (pow_ne_zero n hμ0)
    (mul_ne_zero (by exact_mod_cast (show (dissectionsWithFaceDegrees A n).card ≠ 0 by omega))
      (pow_ne_zero (n - 1) (ENNReal.ofReal_ne_zero_iff.mpr hc.1)))

private lemma constrainedDissectionLaw_apply_compact {A : Set ℕ} {n : ℕ}
    (hn : 2 ≤ n) (hD : (dissectionsWithFaceDegrees A n).Nonempty)
    (D : PolygonDissection n) :
    (constrainedDissectionLaw A n : Measure (NonemptyCompacts ClosedDisk))
        {polygonDissectionCompact D} =
      if D ∈ dissectionsWithFaceDegrees A n then
        ((dissectionsWithFaceDegrees A n).card : ℝ≥0∞)⁻¹ else 0 := by
  classical
  let _ : MeasurableSpace (PolygonDissection n) := ⊤
  have hlaw : constrainedDissectionLaw A n =
      ⟨((uniformOnFinset (dissectionsWithFaceDegrees A n) hD).map
        polygonDissectionCompact).toMeasure, inferInstance⟩ := dite_eq_left hD
  rw [hlaw]
  change ((uniformOnFinset (dissectionsWithFaceDegrees A n) hD).map polygonDissectionCompact).toMeasure
    {polygonDissectionCompact D} = _
  rw [PMF.toMeasure_map_apply _ _ _ (measurable_of_countable _)
    (measurableSet_singleton _)]
  have hpre : polygonDissectionCompact ⁻¹' {polygonDissectionCompact D} = {D} := by
    ext E
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => polygonDissectionCompact_injective hn h, fun h => by rw [h]⟩
  rw [hpre, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  by_cases hmem : D ∈ dissectionsWithFaceDegrees A n <;>
    simp [uniformOnFinset, hmem]

private lemma leafConditionedDissectionLaw_apply_compact {A : Set ℕ} (hA : A.Nonempty)
    (hA3 : ∀ a ∈ A, 3 ≤ a) {n : ℕ} (hn : 2 ≤ n)
    (hD : (dissectionsWithFaceDegrees A n).Nonempty) (D : PolygonDissection n) :
    (leafConditionedDissectionLaw (nuAPMF hA hA3) n :
        Measure (NonemptyCompacts ClosedDisk)) {polygonDissectionCompact D} =
      if D ∈ dissectionsWithFaceDegrees A n then
        ((dissectionsWithFaceDegrees A n).card : ℝ≥0∞)⁻¹ else 0 := by
  classical
  rw [leafConditionedDissectionLaw_apply_singleton_boltzmann hn
    (leafAdmissible_nuAPMF hA hA3 hn hD) (nuAPMF_one hA hA3)]
  change dissectionWeight (nuAPMF hA hA3) D /
    polygonBoltzmannNormalizer (nuAPMF hA hA3) n = _
  rw [dissectionWeight_nuAPMF hA hA3 hn,
    polygonBoltzmannNormalizer_nuAPMF hA hA3 hn]
  have hc := (cA_spec hA hA3).1
  have ha0 : ENNReal.ofReal (cA A) ^ (n - 1) ≠ 0 :=
    pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr hc.1)
  have hatop : ENNReal.ofReal (cA A) ^ (n - 1) ≠ ∞ :=
    ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  split_ifs
  · rw [← one_div ((dissectionsWithFaceDegrees A n).card : ℝ≥0∞),
      ← ENNReal.mul_div_mul_right 1 _ ha0 hatop, one_mul]
  · simp


-- Copied from random-trees-lean, BGW/Laminations/UniformDissection.lean (private there).
private theorem measure_ext_of_finite_support' {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ ν : Measure α} (S : Finset α)
    (hμ : μ (↑S : Set α)ᶜ = 0) (hν : ν (↑S : Set α)ᶜ = 0)
    (h : ∀ x, μ {x} = ν {x}) : μ = ν := by
  ext A hA
  have expand (ρ : Measure α) (hρ : ρ (↑S : Set α)ᶜ = 0) :
      ρ A = ∑' k : (S : Set α), ρ (A ∩ {k.1}) := by
    have hdiff : ρ (A \ (↑S : Set α)) = 0 := measure_mono_null (fun _ hx => hx.2) hρ
    have hinter : ρ A = ρ (A ∩ (↑S : Set α)) := by
      rw [← measure_inter_add_sdiff A S.measurableSet, hdiff, add_zero]
    have hunion : A ∩ (↑S : Set α) = ⋃ k : (S : Set α), A ∩ {k.1} := by
      ext x
      constructor
      · intro hx
        exact Set.mem_iUnion.2 ⟨⟨x, hx.2⟩, hx.1, rfl⟩
      · intro hx
        obtain ⟨k, hxA, hxk⟩ := Set.mem_iUnion.1 hx
        refine ⟨hxA, ?_⟩
        have heq : x = k.1 := by simpa using hxk
        simp [heq]
    have hdisjoint : Pairwise (Function.onFun Disjoint fun k : (S : Set α) => A ∩ {k.1}) := by
      intro k l hkl
      simp only [Function.onFun, Set.disjoint_left, Set.mem_inter_iff, Set.mem_singleton_iff]
      rintro x ⟨-, hx⟩ ⟨-, hx'⟩
      exact hkl (Subtype.ext (hx.symm.trans hx'))
    rw [hinter, hunion, measure_iUnion hdisjoint
      (fun k => hA.inter (measurableSet_singleton k.1))]
  rw [expand μ hμ, expand ν hν]
  apply tsum_congr
  intro k
  by_cases hk : k.1 ∈ A <;> simp [hk, h k.1]

/-- Theorem 2.7: the uniform constrained law is a leaf-conditioned BGW dissection law. -/
public lemma constrainedDissectionLaw_eq_leafConditioned {A : Set ℕ} (hA : A.Nonempty)
    (hA3 : ∀ a ∈ A, 3 ≤ a) {n : ℕ} (hn : 2 ≤ n)
    (hD : (dissectionsWithFaceDegrees A n).Nonempty) :
    constrainedDissectionLaw A n =
      leafConditionedDissectionLaw (nuAPMF hA hA3) n := by
  classical
  let μ := nuAPMF hA hA3
  let K := NonemptyCompacts ClosedDisk
  let S : Finset K := Finset.univ.image (polygonDissectionCompact (n := n))
  have hadm : BGW.StableTrees.LeafConditioning.LeafAdmissible μ n :=
    leafAdmissible_nuAPMF hA hA3 hn hD
  let _ : MeasurableSpace PlaneTree := ⊤
  let _ : MeasurableSpace (PolygonDissection n) := ⊤
  have hNoUnary : ∀ᵐ τ ∂(BGW.StableTrees.LeafConditioning.leafTreeLaw μ n :
      Measure LocallyFinite.Tree), 0 ∉ (toPlaneTree τ).increments := by
    have h := ae_noUnary_leafTreeLaw hadm (nuAPMF_one hA hA3)
    rw [ProbabilityMeasure.toMeasure_map,
      ae_map_iff BGW.StableTrees.LeafConditioning.measurable_toPlaneTree.aemeasurable
        (by exact trivial)] at h
    exact h
  have hleaf : ∀ᵐ τ ∂(BGW.StableTrees.LeafConditioning.leafTreeLaw μ n :
      Measure LocallyFinite.Tree), τ ∈ LocallyFinite.leafCountEvent n := by
    rw [BGW.StableTrees.LeafConditioning.coe_leafTreeLaw hadm]
    exact ProbabilityTheory.ae_cond_mem (BGW.StableTrees.LeafConditioning.Vervaat.Discrete.measurableSet_leafCountEvent n)
  have hK : MeasurableSet (↑S : Set K) := S.measurableSet
  have hF : Measurable (treeDissection ∘ toPlaneTree) :=
    measurable_treeDissection_comp_toPlaneTree
  have hright : (leafConditionedDissectionLaw μ n : Measure K) (↑S : Set K)ᶜ = 0 := by
    rw [leafConditionedDissectionLaw, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply hF hK.compl, measure_eq_zero_iff_ae_notMem]
    filter_upwards [hNoUnary, hleaf] with τ hnu hτ
    simp only [Set.mem_preimage, Set.mem_compl_iff, not_not]
    obtain ⟨t, rfl, ht⟩ := hτ
    rw [BGW.StableTrees.LeafConditioning.toPlaneTree_toLocallyFinite] at hnu
    have hmem : treeDissection t ∈
        treeDissection '' {t : PlaneTree | 0 ∉ t.increments ∧ t.degreeCount 0 = n} :=
      ⟨t, ⟨hnu, ht⟩, rfl⟩
    rw [treeDissection_range_eq_polygonDissectionCompact hn] at hmem
    obtain ⟨D, -, hD'⟩ := hmem
    apply Finset.mem_image.mpr ⟨D, Finset.mem_univ _, ?_⟩
    simpa only [Function.comp_apply,
      BGW.StableTrees.LeafConditioning.toPlaneTree_toLocallyFinite] using hD'
  have hleft : (constrainedDissectionLaw A n : Measure K) (↑S : Set K)ᶜ = 0 := by
    have hlaw : constrainedDissectionLaw A n =
        ⟨((uniformOnFinset (dissectionsWithFaceDegrees A n) hD).map
          polygonDissectionCompact).toMeasure, inferInstance⟩ := dite_eq_left hD
    rw [hlaw]
    change ((uniformOnFinset (dissectionsWithFaceDegrees A n) hD).map
      polygonDissectionCompact).toMeasure (↑S : Set K)ᶜ = 0
    rw [← PMF.toMeasure_map _ _ (measurable_of_countable _),
      Measure.map_apply (measurable_of_countable _) hK.compl]
    have hzero : (polygonDissectionCompact (n := n)) ⁻¹' (↑S : Set K)ᶜ = ∅ := by
      ext D
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false]
      intro h
      exact h (Finset.mem_image.mpr ⟨D, Finset.mem_univ _, rfl⟩)
    rw [hzero]
    exact measure_empty
  have hatom (L : K) : (constrainedDissectionLaw A n : Measure K) {L} =
      (leafConditionedDissectionLaw μ n : Measure K) {L} := by
    by_cases hL : L ∈ (↑S : Set K)
    · obtain ⟨D, -, rfl⟩ := Finset.mem_image.mp hL
      rw [constrainedDissectionLaw_apply_compact hn hD,
        leafConditionedDissectionLaw_apply_compact hA hA3 hn hD]
    · have hnot : {L} ⊆ (↑S : Set K)ᶜ := Set.singleton_subset_iff.mpr hL
      rw [measure_mono_null hnot hleft, measure_mono_null hnot hright]
  apply ProbabilityMeasure.toMeasure_injective
  exact measure_ext_of_finite_support' S hleft hright hatom


private lemma brownianTriangulationLaw'_eq :
    brownianTriangulationLaw' = brownianTriangulationLaw := by
  rw [brownianTriangulationLaw',
    BGW.ContinuumTrees.StandardBrownianExcursion.law_eq_vervaatBridge,
    brownianTriangulationLaw_eq_map]

/-- Theorem 2.7: the BGW Brownian limit along every admissible sequence. -/
public lemma tendsto_leafConditioned_nuAPMF {A : Set ℕ} (hA : A.Nonempty)
    (hA3 : ∀ a ∈ A, 3 ≤ a) {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, BGW.StableTrees.LeafConditioning.LeafAdmissible (nuAPMF hA hA3) (q k)) :
    Tendsto (fun k => leafConditionedDissectionLaw (nuAPMF hA hA3) (q k)) atTop
      (𝓝 brownianTriangulationLaw') := by
  let B : ℕ → ℝ := fun n =>
    (Real.sqrt (∫ z : ℤ, (z : ℝ) ^ 2 ∂BGW.StableTrees.stepLaw (nuAPMF hA hA3)) /
      Real.sqrt 2) * Real.sqrt n
  have hc := isCritical_nuAPMF hA hA3
  have h1 := nuAPMF_one hA hA3
  have hdom : BGW.StableTrees.StableDomain (nuAPMF hA hA3) 2 B :=
    BGW.StableTrees.Scalar.stableDomain_of_finiteVariance hc (by rw [h1]; exact zero_ne_one)
      (memLp_nuAPMF hA hA3)
  rw [brownianTriangulationLaw'_eq]
  exact tendsto_leafConditionedDissectionLaw_brownian hc h1
    hdom.isRealStableAttracted hqtop hq

public theorem main {A : Set ℕ} (hA : A.Nonempty) (hA3 : ∀ a ∈ A, 3 ≤ a) :
    Tendsto (fun n : ℕ => constrainedDissectionLaw A n)
      (atTop ⊓ 𝓟 {n | (dissectionsWithFaceDegrees A n).Nonempty})
      (𝓝 brownianTriangulationLaw') := by
  apply Filter.tendsto_of_seq_tendsto
  intro x hx
  rw [tendsto_inf, tendsto_principal] at hx
  have hev : ∀ᶠ k in atTop,
      2 ≤ x k ∧ (dissectionsWithFaceDegrees A (x k)).Nonempty :=
    (hx.1.eventually (eventually_ge_atTop 2)).and hx.2
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  let q : ℕ → ℕ := fun k => x (k + N)
  have hqtop : Tendsto q atTop atTop := hx.1.comp (tendsto_add_atTop_nat N)
  have hq (k : ℕ) :
      BGW.StableTrees.LeafConditioning.LeafAdmissible (nuAPMF hA hA3) (q k) := by
    have hk := hN (k + N) (Nat.le_add_left N k)
    exact leafAdmissible_nuAPMF hA hA3 hk.1 hk.2
  have hlim := tendsto_leafConditioned_nuAPMF hA hA3 hqtop hq
  have heq (k : ℕ) : constrainedDissectionLaw A (q k) =
      leafConditionedDissectionLaw (nuAPMF hA hA3) (q k) := by
    have hk := hN (k + N) (Nat.le_add_left N k)
    exact constrainedDissectionLaw_eq_leafConditioned hA hA3 hk.1 hk.2
  have hshift : Tendsto (fun k => constrainedDissectionLaw A (x (k + N))) atTop
      (𝓝 brownianTriangulationLaw') := by
    apply hlim.congr'
    exact Eventually.of_forall (fun k => (heq k).symm)
  exact (tendsto_add_atTop_iff_nat N).1 (by
    simpa only [Function.comp_apply] using hshift)

end

end NoncrossingConfigurations.Proofs.Numbered.Theorem2_7Ii
