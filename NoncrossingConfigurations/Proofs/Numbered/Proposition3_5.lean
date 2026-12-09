module

public import NoncrossingConfigurations.Defs
public import NoncrossingConfigurations.Proofs.Numbered.Lemma1_5
public import NoncrossingConfigurations.Proofs.Numbered.Lemma3_3
public import BGW.StableTrees.Scalar.ForestDegreeTails
public import BGW.StableTrees.Scalar.FiniteVariance
public import BGW.StableTrees.LeafConditioning.GeneralA.MarkedSeries
public import BGW.StableTrees.LeafConditioning.GeneralA.MarkedTime
public import BGW.StableTrees.LeafConditioning.GeneralAInf.BlockStable
public import BGW.Probability.RandomWalk.Basic
public import BGW.LocallyFinite.MarkedConditioning.LeafOnly
public import BGW.StableTrees.LeafConditioning.LeafMass.LeafCountDeviation
public import BGW.Laminations.UniformDissection
public import BGW.Probability.WordStatistics.DeleteMaximum
public import BGW.Combinatorics.Dissection.DualTreeAux8
public import BGW.Analysis.RegularVariation.SlowVariation
public import BGW.Analysis.RegularVariation.Bridges
public import BGW.StableTrees.LeafConditioning.LeafMass.LeafLocalLimit

/-!
# Proof of Proposition 3.5

Helper declarations for the proof of Proposition 3.5. The statement itself is frozen in
`NoncrossingConfigurations.Statements` (`NoncrossingConfigurations.proposition_3_5`), whose proof refers to
the declarations of this module.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set Asymptotics
open BGW BGW.Laminations BGW.Combinatorics.Dissection BGW.Combinatorics.NonCrossingTree
open BGW.StableTrees.LeafConditioning (toPlaneTree)
open scoped ENNReal NNReal BigOperators

open ProbabilityTheory
open BGW BGW.LocallyFinite
open BGW.StableTrees BGW.StableTrees.Scalar BGW.StableTrees.Attraction
open BGW.Combinatorics.Dissection.Internal
open BGW.StableTrees.LeafConditioning BGW.StableTrees.LeafConditioning.LeafMass
open BGW.Analysis.RegularVariation BGW.Analysis.RegularVariation.SlowVariation
open BGW.Probability BGW.Probability.WordStatistics BGW.Probability.RandomWalk

namespace NoncrossingConfigurations.Proofs.Numbered.Proposition3_5

noncomputable section

attribute [local instance] Classical.propDecidable

-- Copied from random-trees-lean,
-- BGW/StableTrees/LeafConditioning/GeneralA/MarkedSeries.lean (private there).
private theorem treeAWeight_eq_walk_aux (w : ℕ → ℝ≥0∞) (A : Set ℕ) {p : ℕ} (hp : 0 < p)
    (n : ℕ) :
    GeneralA.MarkedSeries.treeAWeight w A p n = (p : ℝ≥0∞)⁻¹ *
      GeneralA.MarkedWalk.markedWalk w A p n {(-1 : ℤ)} := by
  rw [← GeneralA.MarkedSeries.natCast_mul_treeAWeight, ← mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast hp.ne') (by simp), one_mul]

/-- Arbitrary-weight form of the leaf block-walk identity. Unlike the probability-law
statement, this form also applies to offspring weights restricted to a finite set of degrees. -/
private theorem tsum_treeLeafWeight_eq_blockWalk (w : ℕ → ℝ≥0∞) (n : ℕ) :
    (∑' p : ℕ, GeneralA.MarkedSeries.treeAWeight w {0} p (n + 1)) =
      ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ *
        intWalk (GeneralA.Regroup.blockLaw
          (GeneralA.MarkedWalk.markedStep w {0})
          (GeneralA.MarkedWalk.unmarkedStep w {0})) (n + 1) {(-1 : ℤ)} := by
  open GeneralA MarkedSeries MarkedWalk Regroup in
    have hseries : (∑' p : ℕ, treeAWeight w {0} p (n + 1)) =
        ∑' p : ℕ, (p : ℝ≥0∞)⁻¹ * markedWalk w {0} p (n + 1) {(-1 : ℤ)} := by
      apply tsum_congr
      intro p
      rcases p with _ | p
      · simp [GeneralA.MarkedSeries.treeAWeight, (PlaneTree.size_pos _).ne',
        GeneralA.MarkedWalk.markedWalk_zero]
      · exact treeAWeight_eq_walk_aux w {0} (by omega) (n + 1)
  rw [hseries]
  let f : ℕ → ℝ≥0∞ := fun p => (p : ℝ≥0∞)⁻¹ *
    GeneralA.MarkedWalk.markedWalk w {0} p (n + 1) {(-1 : ℤ)}
  have hs : Function.support f ⊆ Set.range (fun k : ℕ => k + (n + 1)) := by
    intro p hp
    have hle : n + 1 ≤ p := by
      by_contra h
      apply hp
      simp [f, GeneralA.MarkedWalk.markedWalk_eq_zero_of_lt w {0} (by omega : p < n + 1)]
    exact ⟨p - (n + 1), Nat.sub_add_cancel hle⟩
  have he := (show Function.Injective (fun k : ℕ => k + (n + 1)) from
    fun _ _ h => Nat.add_right_cancel h).tsum_eq hs
  change (∑' p, f p) = _
  rw [← he, GeneralA.Regroup.blockLaw_walk,
    Measure.sum_apply _ (measurableSet_singleton _), ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro k
  dsimp [f]
  rw [GeneralA.MarkedWalk.markedWalk_binomial]
  simp only [Nat.add_sub_cancel, Measure.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc]
  rw [show k + (n + 1) = k + n + 1 by omega]
  have hchoose : ((k + n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ((k + n + 1).choose (n + 1) : ℝ≥0∞) =
      ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ((k + n).choose n : ℝ≥0∞) := by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).1
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have h := Nat.add_one_mul_choose_eq (k + n) n
    have hr : ((k + n + 1 : ℕ) : ℝ) * ((k + n).choose n : ℝ) =
        ((k + n + 1).choose (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) := by exact_mod_cast h
    have hpR : ((k + n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hnR : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
    nlinarith [hr]
  rw [hchoose]

private theorem measureSum_mono_aux {ι : Type*} [Countable ι] {ρ σ : ι → Measure ℤ}
    (h : ∀ i, ρ i ≤ σ i) : Measure.sum ρ ≤ Measure.sum σ := by
  intro s
  have hs : MeasurableSet s := (Set.to_countable s).measurableSet
  simp only [Measure.sum_apply _ hs]
  exact ENNReal.tsum_le_tsum fun i => h i s

private theorem intWalk_sfinite_aux (ν : Measure ℤ) [SFinite ν] (n : ℕ) :
    SFinite (intWalk ν n) := by
  induction n with
  | zero => simp only [intWalk]; infer_instance
  | succ n ih => simpa only [intWalk] using
      (inferInstance : SFinite ((intWalk ν n).conv ν))

attribute [local instance] intWalk_sfinite_aux

private theorem intWalk_mono_aux {ν η : Measure ℤ} [SFinite ν] [SFinite η]
    (h : η ≤ ν) (n : ℕ) : intWalk η n ≤ intWalk ν n := by
  induction n with
  | zero => simp [intWalk]
  | succ n ih =>
      rw [intWalk, intWalk, Measure.conv]
      exact Measure.map_mono (Measure.prod_mono ih h) (by fun_prop)

private theorem conv_mono_aux {ρ ρ' σ σ' : Measure ℤ} [SFinite σ']
    (hρ : ρ ≤ ρ') (hσ : σ ≤ σ') : ρ.conv σ ≤ ρ'.conv σ' := by
  rw [Measure.conv, Measure.conv]
  exact Measure.map_mono (Measure.prod_mono hρ hσ) (by fun_prop)

private theorem intWalk_add_aux (ν : Measure ℤ) [SFinite ν] (i j : ℕ) :
    intWalk ν (i + j) = (intWalk ν i).conv (intWalk ν j) := by
  induction j with
  | zero => simp [intWalk, Measure.conv_dirac]
  | succ j ih => rw [Nat.add_succ, intWalk, ih, Measure.conv_assoc]; rfl

private theorem conv_univ_aux (ρ σ : Measure ℤ) [SFinite σ] :
    (ρ.conv σ) Set.univ = ρ Set.univ * σ Set.univ := by
  rw [Measure.conv, Measure.map_apply (by fun_prop) MeasurableSet.univ]
  change (ρ.prod σ) Set.univ = _
  rw [← Set.univ_prod_univ, Measure.prod_prod]

private theorem intWalk_univ_aux (ν : Measure ℤ) [SFinite ν] (n : ℕ) :
    intWalk ν n Set.univ = (ν Set.univ) ^ n := by
  induction n with
  | zero => simp [intWalk]
  | succ n ih => rw [intWalk, conv_univ_aux, ih, pow_succ]

private theorem blockLaw_univ_aux (α β : Measure ℤ) [SFinite α] :
    (GeneralA.Regroup.blockLaw α β) Set.univ =
      α Set.univ * (1 - β Set.univ)⁻¹ := by
  rw [GeneralA.Regroup.blockLaw, conv_univ_aux]
  congr 1
  simp only [Measure.sum_apply _ MeasurableSet.univ, intWalk_univ_aux]
  exact ENNReal.tsum_geometric _

private theorem conv_singleton_le_aux (ρ σ : Measure ℤ) [SFinite σ]
    (B : ℝ≥0∞) (hB : ∀ w : ℤ, σ {w} ≤ B) (z : ℤ) :
    (ρ.conv σ) {z} ≤ B * ρ Set.univ := by
  rw [Measure.conv, Measure.map_apply (by fun_prop) (measurableSet_singleton z),
    Measure.prod_apply ((by fun_prop : Measurable fun p : ℤ × ℤ => p.1 + p.2)
      (measurableSet_singleton z))]
  have hset (x : ℤ) : Prod.mk x ⁻¹' ((fun p : ℤ × ℤ => p.1 + p.2) ⁻¹' ({z} : Set ℤ)) =
      {z - x} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor <;> intro h <;> omega
  simp_rw [hset]
  calc
    (∫⁻ x, σ {z - x} ∂ρ) ≤ (⨆ x, σ {z - x}) * ρ Set.univ :=
      MeasureTheory.lintegral_le_iSup_mul _
    _ ≤ B * ρ Set.univ := by gcongr; exact iSup_le fun x => hB _

private theorem conv_singleton_le_add_aux (ρ σ τ : Measure ℤ) [SFinite σ] [SFinite τ]
    (A : ℝ≥0∞) (h : ∀ w : ℤ, σ {w} ≤ τ {w} + A) (z : ℤ) :
    (ρ.conv σ) {z} ≤ (ρ.conv τ) {z} + A * ρ Set.univ := by
  rw [Measure.conv, Measure.conv,
    Measure.map_apply (by fun_prop) (measurableSet_singleton z),
    Measure.map_apply (by fun_prop) (measurableSet_singleton z),
    Measure.prod_apply ((by fun_prop : Measurable fun p : ℤ × ℤ => p.1 + p.2)
      (measurableSet_singleton z)),
    Measure.prod_apply ((by fun_prop : Measurable fun p : ℤ × ℤ => p.1 + p.2)
      (measurableSet_singleton z))]
  have hset (x : ℤ) : Prod.mk x ⁻¹' ((fun p : ℤ × ℤ => p.1 + p.2) ⁻¹' ({z} : Set ℤ)) =
      {z - x} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor <;> intro h <;> omega
  simp_rw [hset]
  calc
    (∫⁻ x, σ {z - x} ∂ρ) ≤ ∫⁻ x, (τ {z - x} + A) ∂ρ :=
      lintegral_mono fun x => h _
    _ = (∫⁻ x, τ {z - x} ∂ρ) + A * ρ Set.univ := by
      rw [lintegral_add_left (measurable_of_countable _), lintegral_const]

/-- Telescoping at the first bad block. -/
private theorem intWalk_eq_good_add_firstBad {ν η : Measure ℤ} [SFinite ν] [SFinite η]
    (δ : Measure ℤ) [SFinite δ] (hdecomp : ν = η + δ) (n : ℕ) :
    intWalk ν n = intWalk η n + Measure.sum (fun a : Fin n =>
      ((intWalk η a.1).conv δ).conv (intWalk ν (n - 1 - a.1))) := by
  classical
  induction n with
  | zero => simp [intWalk]
  | succ n ih =>
      rw [intWalk, ih, hdecomp]
      let E : (n : ℕ) → Fin n → Measure ℤ := fun n a =>
        ((intWalk η a.1).conv δ).conv (intWalk (η + δ) (n - 1 - a.1))
      change (intWalk η n + Measure.sum (E n)).conv (η + δ) =
        intWalk η (n + 1) + Measure.sum (E (n + 1))
      have hgood : intWalk η (n + 1) = (intWalk η n).conv η := rfl
      have hold (a : Fin n) : (E n a).conv (η + δ) = E (n + 1) (Fin.castSucc a) := by
        dsimp [E]
        rw [show n - a.1 = (n - 1 - a.1) + 1 by omega, intWalk,
          Measure.conv_assoc]
      have hlast : E (n + 1) (Fin.last n) = (intWalk η n).conv δ := by
        simp [E, intWalk]
      have hsum : (Measure.sum (E n)).conv (η + δ) =
          Measure.sum (fun a : Fin n => E (n + 1) (Fin.castSucc a)) := by
        rw [GeneralA.Regroup.conv_sum_left]
        congr 1
        funext a
        exact hold a
      calc
        (intWalk η n + Measure.sum (E n)).conv (η + δ) =
            ((intWalk η n).conv η + (intWalk η n).conv δ) +
              (Measure.sum (E n)).conv (η + δ) := by
                rw [Measure.add_conv, Measure.conv_add]
        _ = intWalk η (n + 1) + (E (n + 1) (Fin.last n) +
              Measure.sum (fun a : Fin n => E (n + 1) (Fin.castSucc a))) := by
                rw [← hgood, ← hlast, hsum]
                ac_rfl
        _ = _ := by
                conv_rhs => rw [Measure.sum_fintype (E (n + 1)), Fin.sum_univ_castSucc]
                rw [Measure.sum_fintype (fun a : Fin n => E (n + 1) (Fin.castSucc a))]
                ac_rfl

private theorem intWalk_firstBad_singleton_le {ν η : Measure ℤ} [SFinite ν] [SFinite η]
    (δ : Measure ℤ) [SFinite δ] (hdecomp : ν = η + δ) (hη : η ≤ ν)
    {n : ℕ} (hn : 1 ≤ n) (B : ℝ≥0∞)
    (hB : ∀ w : ℤ, intWalk ν (n - 1) {w} ≤ B) (z : ℤ) :
    intWalk ν n {z} ≤ intWalk η n {z} + (n : ℝ≥0∞) * (B * δ Set.univ) := by
  classical
  rw [intWalk_eq_good_add_firstBad δ hdecomp]
  simp only [Measure.add_apply, Measure.sum_apply _ (measurableSet_singleton z), tsum_fintype]
  apply add_le_add_right
  calc
    (∑ a : Fin n, ((intWalk η a.1).conv δ).conv (intWalk ν (n - 1 - a.1)) {z}) ≤
        ∑ _a : Fin n, B * δ Set.univ := by
      apply Finset.sum_le_sum
      intro a ha
      have hrewrite : ((intWalk ν a.1).conv δ).conv (intWalk ν (n - 1 - a.1)) =
          δ.conv (intWalk ν (n - 1)) := by
        rw [Measure.conv_comm (intWalk ν a.1) δ, Measure.conv_assoc,
          ← intWalk_add_aux]
        congr 2
        omega
      calc
        ((intWalk η a.1).conv δ).conv (intWalk ν (n - 1 - a.1)) {z} ≤
            ((intWalk ν a.1).conv δ).conv (intWalk ν (n - 1 - a.1)) {z} := by
          apply conv_mono_aux
          · exact conv_mono_aux (intWalk_mono_aux hη _) le_rfl
          · exact le_rfl
        _ = δ.conv (intWalk ν (n - 1)) {z} := by rw [hrewrite]
        _ ≤ B * δ Set.univ := conv_singleton_le_aux _ _ B hB z
    _ = (n : ℝ≥0∞) * (B * δ Set.univ) := by simp

private theorem intWalk_good_split_singleton_le {ν η : Measure ℤ} [SFinite ν] [SFinite η]
    (hη : η ≤ ν) (m r : ℕ) (B : ℝ≥0∞)
    (hB : ∀ w : ℤ, intWalk ν r {w} ≤ B) (z : ℤ) :
    intWalk η (m + r) {z} ≤ B * (η Set.univ) ^ m := by
  rw [intWalk_add_aux]
  calc
    ((intWalk η m).conv (intWalk η r)) {z} ≤
        ((intWalk η m).conv (intWalk ν r)) {z} := by
      exact (conv_mono_aux le_rfl (intWalk_mono_aux hη _)) {z}
    _ ≤ B * intWalk η m Set.univ := conv_singleton_le_aux _ _ B hB z
    _ = B * (η Set.univ) ^ m := by rw [intWalk_univ_aux]

private def truncatedWeight (μ : PMF ℕ) (k : ℕ) : ℕ → ℝ≥0∞ :=
  fun j => if j ≤ k then μ j else 0

private def truncatedBlockStep (μ : PMF ℕ) (k : ℕ) : Measure ℤ :=
  GeneralA.Regroup.blockLaw
    (GeneralA.MarkedWalk.markedStep (truncatedWeight μ k) {0})
    (GeneralA.MarkedWalk.unmarkedStep (truncatedWeight μ k) {0})

private def badBlockStep (μ : PMF ℕ) (k : ℕ) : Measure ℤ :=
  blockStep μ {0} - truncatedBlockStep μ k

private theorem markedStep_truncatedWeight (μ : PMF ℕ) (k : ℕ) :
    GeneralA.MarkedWalk.markedStep (truncatedWeight μ k) {0} =
      GeneralA.MarkedWalk.markedStep (fun j => μ j) {0} := by
  unfold GeneralA.MarkedWalk.markedStep GeneralA.MarkedWalk.weightedStep truncatedWeight
  congr 1
  funext j
  by_cases hj : j = 0
  · subst j
    simp
  · simp [hj]

private theorem unmarkedStep_truncatedWeight_le (μ : PMF ℕ) (k : ℕ) :
    GeneralA.MarkedWalk.unmarkedStep (truncatedWeight μ k) {0} ≤
      GeneralA.MarkedWalk.unmarkedStep (fun j => μ j) {0} := by
  unfold GeneralA.MarkedWalk.unmarkedStep GeneralA.MarkedWalk.markedStep
    GeneralA.MarkedWalk.weightedStep truncatedWeight
  apply measureSum_mono_aux
  intro j
  by_cases hj : j ≤ k
  · simp [hj]
  · simp [hj]
    exact Measure.zero_le _

private theorem truncatedBlockStep_le (μ : PMF ℕ) (k : ℕ) :
    truncatedBlockStep μ k ≤ blockStep μ {0} := by
  unfold truncatedBlockStep blockStep GeneralA.Regroup.blockLaw
  apply conv_mono_aux
  · rw [markedStep_truncatedWeight]
  · apply measureSum_mono_aux
    intro j
    exact intWalk_mono_aux (unmarkedStep_truncatedWeight_le μ k) j

private theorem blockStep_eq_truncated_add_bad (μ : PMF ℕ) (k : ℕ)
    [IsProbabilityMeasure (blockStep μ {0})] :
    blockStep μ {0} = truncatedBlockStep μ k + badBlockStep μ k := by
  let : IsFiniteMeasure (truncatedBlockStep μ k) :=
    isFiniteMeasure_of_le _ (truncatedBlockStep_le μ k)
  rw [badBlockStep, add_comm]
  exact (Measure.sub_add_cancel_of_le (truncatedBlockStep_le μ k)).symm

private theorem badBlockStep_univ (μ : PMF ℕ) (k : ℕ)
    [IsProbabilityMeasure (blockStep μ {0})] :
    badBlockStep μ k Set.univ = 1 - truncatedBlockStep μ k Set.univ := by
  let : IsFiniteMeasure (truncatedBlockStep μ k) :=
    isFiniteMeasure_of_le _ (truncatedBlockStep_le μ k)
  rw [badBlockStep, Measure.sub_apply MeasurableSet.univ (truncatedBlockStep_le μ k),
    measure_univ]

private theorem truncatedBlockStep_univ (μ : PMF ℕ) (k : ℕ) :
    truncatedBlockStep μ k Set.univ =
      μ 0 * (1 - GeneralA.MarkedWalk.unmarkedStep (truncatedWeight μ k) {0} Set.univ)⁻¹ := by
  rw [truncatedBlockStep, blockLaw_univ_aux, markedStep_truncatedWeight,
    BGW.StableTrees.LeafConditioning.GeneralA.MarkedTime.markedStep_mass]
  congr 1
  exact PMF.toMeasure_apply_singleton μ 0 (measurableSet_singleton 0)

private theorem degrees_ne_nil (t : PlaneTree) : t.degrees ≠ [] := by
  intro h
  have hl := congrArg List.length h
  have hs := PlaneTree.size_pos t
  simp only [PlaneTree.length_degrees, List.length_nil] at hl
  omega

/-- The largest interior face degree is one more than the largest dual outdegree. -/
private theorem maxFaceDegree_eq_maxDegree_add_one {n : ℕ} (hn : 2 ≤ n)
    (D : PolygonDissection n) :
    maxFaceDegree D = (dualTree hn D).maxDegree + 1 := by
  classical
  let t := dualTree hn D
  have hmem : t.maxDegree ∈ t.degrees := by
    exact listMaxDegree_mem (degrees_ne_nil t)
  have hmem' : t.maxDegree ∈ dualDegreeMultiset D := by
    rw [← degrees_dualTree hn D]
    exact hmem
  have hbound : t.maxDegree + 1 ≤ maxFaceDegree D := by
    rw [dualDegreeMultiset, Multiset.mem_add] at hmem'
    rcases hmem' with hface | hzero
    · obtain ⟨F, hF, hdeg⟩ := Multiset.mem_map.mp hface
      have hthree := three_le_faceDegree hn (Finset.mem_def.mpr hF)
      rw [maxFaceDegree]
      rw [show t.maxDegree + 1 = faceDegree F by omega]
      exact Finset.le_sup (f := faceDegree) hF
    · have hz : t.maxDegree = 0 := Multiset.eq_of_mem_replicate hzero
      have hroot : rootFace D ∈ faces D := rootFace_mem_faces
      have hthree := three_le_faceDegree hn hroot
      rw [maxFaceDegree, hz]
      exact (by omega : 1 ≤ faceDegree (rootFace D)).trans
        (Finset.le_sup (f := faceDegree) hroot)
  apply Nat.le_antisymm
  · rw [maxFaceDegree]
    apply Finset.sup_le
    intro F hF
    have hdmem : faceDegree F - 1 ∈ t.degrees := by
      have : faceDegree F - 1 ∈ dualDegreeMultiset D := by
        rw [dualDegreeMultiset, Multiset.mem_add]
        left
        exact Multiset.mem_map.mpr ⟨F, hF, rfl⟩
      rw [← degrees_dualTree hn D] at this
      exact this
    have hle := le_listMaxDegree_of_mem hdmem
    have hthree := three_le_faceDegree hn hF
    change faceDegree F ≤ listMaxDegree t.degrees + 1
    omega
  · exact hbound

private theorem finiteTreeEvent_eq_image (Q : PlaneTree → Prop) :
    finiteTreeEvent Q = PlaneTree.toLocallyFinite '' {t | Q t} := by
  ext T
  constructor
  · rintro ⟨t, rfl, ht⟩
    exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, rfl, ht⟩

-- Copied from random-trees-lean,
-- BGW/StableTrees/LeafConditioning/LeafMass/LeafCountDeviation.lean (private there).
private theorem cond_real_eq_div_aux (P : Measure LocallyFinite.Tree) [IsFiniteMeasure P]
    {s A : Set LocallyFinite.Tree} (hs : MeasurableSet s) :
    (P[|s]).real A = P.real (s ∩ A) / P.real s := by
  simp only [measureReal_def, cond_apply hs, ENNReal.toReal_mul, ENNReal.toReal_inv,
    div_eq_mul_inv, mul_comm]

-- Copied from random-trees-lean,
-- BGW/LocallyFinite/MarkedConditioning/LeafOnly.lean (private there).
private theorem bienaymeLaw_inter_finiteTreeEvent_aux (μ : PMF ℕ) (Q : PlaneTree → Prop)
    (A : Set LocallyFinite.Tree) (hA : MeasurableSet A) :
    LocallyFinite.bienaymeLaw μ.toMeasure (A ∩ finiteTreeEvent Q) = ∑' t : PlaneTree,
      if t.toLocallyFinite ∈ A ∧ Q t then PlaneTree.weight μ t else 0 := by
  classical
  have hE : MeasurableSet (finiteTreeEvent Q) := measurableSet_finiteTreeEvent _
  have hsub : A ∩ finiteTreeEvent Q ⊆ {T : LocallyFinite.Tree | LocallyFinite.FiniteVertices T} := by
    rintro T ⟨hT, s, hs, hQ⟩
    rw [← hs]
    exact s.finiteVertices_toLocallyFinite
  have h : LocallyFinite.bienaymeLaw μ.toMeasure (A ∩ finiteTreeEvent Q) =
      (LocallyFinite.bienaymeLaw μ.toMeasure).restrict
        {T : LocallyFinite.Tree | LocallyFinite.FiniteVertices T} (A ∩ finiteTreeEvent Q) := by
    rw [Measure.restrict_apply (hA.inter hE), Set.inter_eq_left.mpr hsub]
  rw [h, LocallyFinite.bienaymeLaw_restrict_finiteVertices,
    Measure.sum_apply _ (hA.inter hE)]
  apply tsum_congr
  intro t
  rw [Measure.smul_apply, Measure.dirac_apply' _ (hA.inter hE), smul_eq_mul]
  by_cases ht : t.toLocallyFinite ∈ A ∧ Q t
  · have hmem : t.toLocallyFinite ∈ A ∩ finiteTreeEvent Q :=
      ⟨ht.1, (toLocallyFinite_mem_finiteTreeEvent_iff Q t).mpr ht.2⟩
    rw [Set.indicator_of_mem hmem, ite_eq_left ht]
    simp only [Pi.one_apply, mul_one]
    congr 1
    funext d
    exact PMF.toMeasure_apply_singleton μ d (measurableSet_singleton d)
  · have hmem : t.toLocallyFinite ∉ A ∩ finiteTreeEvent Q := by
      intro h
      exact ht ⟨h.1, (toLocallyFinite_mem_finiteTreeEvent_iff Q t).mp h.2⟩
    rw [Set.indicator_of_notMem hmem, ite_eq_right ht]
    simp

private theorem weight_truncated (μ : PMF ℕ) (k : ℕ) (t : PlaneTree) :
    PlaneTree.weight (truncatedWeight μ k) t =
      if t.maxDegree ≤ k then PlaneTree.weight μ t else 0 := by
  classical
  by_cases h : t.maxDegree ≤ k
  · rw [ite_eq_left h]
    unfold PlaneTree.weight truncatedWeight
    congr 1
    apply List.map_congr_left
    intro d hd
    rw [ite_eq_left ((le_listMaxDegree_of_mem hd).trans h)]
  · rw [ite_eq_right h]
    apply (PlaneTree.weight_eq_zero_iff _ _).2
    refine ⟨t.maxDegree, listMaxDegree_mem (degrees_ne_nil t), ?_⟩
    simp [truncatedWeight, h]

private theorem leafWeight_eq_treeAWeight (w : ℕ → ℝ≥0∞) (n : ℕ) :
    (∑' t : PlaneTree, if t.degreeCount 0 = n then PlaneTree.weight w t else 0) =
      ∑' p : ℕ, GeneralA.MarkedSeries.treeAWeight w {0} p n := by
  symm
  calc
    (∑' p : ℕ, GeneralA.MarkedSeries.treeAWeight w {0} p n) =
        ∑' p : ℕ, ∑' t : PlaneTree,
          if t.size = p ∧ PlaneTree.treeACount {0} t = n then PlaneTree.weight w t else 0 := rfl
    _ = ∑' t : PlaneTree, ∑' p : ℕ,
          if t.size = p ∧ PlaneTree.treeACount {0} t = n then PlaneTree.weight w t else 0 :=
      ENNReal.tsum_comm
    _ = _ := by
      apply tsum_congr
      intro t
      by_cases hn : t.degreeCount 0 = n
      · rw [tsum_eq_single t.size]
        · simp [hn, PlaneTree.treeACount_singleton]
        · intro p hp
          simp [Ne.symm hp]
      · simp [hn, PlaneTree.treeACount_singleton]

private theorem leafCountMeasure_eq_treeAWeight (μ : PMF ℕ) (n : ℕ) :
    LocallyFinite.bienaymeLaw μ.toMeasure (LocallyFinite.leafCountEvent n) =
      ∑' p : ℕ, GeneralA.MarkedSeries.treeAWeight (fun j => μ j) {0} p n := by
  have h := bienaymeLaw_inter_finiteTreeEvent_aux μ (fun t => t.degreeCount 0 = n)
    Set.univ MeasurableSet.univ
  rw [Set.univ_inter] at h
  change LocallyFinite.bienaymeLaw μ.toMeasure (finiteTreeEvent fun t => t.degreeCount 0 = n) = _
  rw [h]
  simp only [Set.mem_univ, true_and]
  exact leafWeight_eq_treeAWeight (fun j => μ j) n

private theorem goodLeafMeasure_eq_treeAWeight (μ : PMF ℕ) (n k : ℕ) :
    LocallyFinite.bienaymeLaw μ.toMeasure
        (LocallyFinite.leafCountEvent n ∩ finiteTreeEvent fun t => t.maxDegree ∈ Set.Iic k) =
      ∑' p : ℕ, GeneralA.MarkedSeries.treeAWeight (truncatedWeight μ k) {0} p n := by
  have h := bienaymeLaw_inter_finiteTreeEvent_aux μ
    (fun t => t.degreeCount 0 = n ∧ t.maxDegree ≤ k) Set.univ MeasurableSet.univ
  rw [Set.univ_inter] at h
  have hevent : LocallyFinite.leafCountEvent n ∩
      finiteTreeEvent (fun t => t.maxDegree ∈ Set.Iic k) =
      finiteTreeEvent (fun t => t.degreeCount 0 = n ∧ t.maxDegree ≤ k) := by
    ext T
    constructor
    · rintro ⟨⟨t, rfl, hn⟩, ht⟩
      exact ⟨t, rfl, hn, (toLocallyFinite_mem_finiteTreeEvent_iff _ t).mp ht⟩
    · rintro ⟨t, rfl, hn, hk⟩
      exact ⟨⟨t, rfl, hn⟩, (toLocallyFinite_mem_finiteTreeEvent_iff _ t).mpr hk⟩
  rw [hevent, h]
  simp only [Set.mem_univ, true_and]
  calc
    (∑' t : PlaneTree, if t.degreeCount 0 = n ∧ t.maxDegree ≤ k then
        PlaneTree.weight μ t else 0) =
        ∑' t : PlaneTree, if t.degreeCount 0 = n then
          PlaneTree.weight (truncatedWeight μ k) t else 0 := by
      apply tsum_congr
      intro t
      rw [weight_truncated]
      by_cases hn : t.degreeCount 0 = n <;> by_cases hk : t.maxDegree ≤ k <;>
        simp [hn, hk]
    _ = _ := leafWeight_eq_treeAWeight (truncatedWeight μ k) n

private theorem goodLeafMeasure_eq_blockWalk (μ : PMF ℕ) (n k : ℕ) :
    LocallyFinite.bienaymeLaw μ.toMeasure
        (LocallyFinite.leafCountEvent (n + 1) ∩ finiteTreeEvent fun t => t.maxDegree ∈ Set.Iic k) =
      ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * intWalk (truncatedBlockStep μ k) (n + 1) {(-1 : ℤ)} := by
  rw [goodLeafMeasure_eq_treeAWeight]
  exact tsum_treeLeafWeight_eq_blockWalk (truncatedWeight μ k) n

private theorem leafCountMeasure_eq_blockWalk (μ : PMF ℕ) (n : ℕ) :
    LocallyFinite.bienaymeLaw μ.toMeasure (LocallyFinite.leafCountEvent (n + 1)) =
      ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * intWalk (blockStep μ {0}) (n + 1) {(-1 : ℤ)} := by
  rw [leafCountMeasure_eq_treeAWeight]
  exact tsum_treeLeafWeight_eq_blockWalk (fun j => μ j) n

private theorem leafOnly_size_bounds {n : ℕ} (t : PlaneTree)
    (ht0 : t.degreeCount 0 = n) (ht1 : t.degreeCount 1 = 0) :
    n ≤ t.size ∧ t.size < 2 * n := by
  have hlow := PlaneTree.degreeCount_le_size t 0
  have hhigh := PlaneTree.size_add_one_le_two_mul_degreeCount_zero t ht1
  omega

/-- Decompose an event on no-unary trees with `n` leaves according to their total size. -/
private theorem leafOnly_inter_eq_biUnion (n : ℕ) (A : Set LocallyFinite.Tree) :
    LocallyFinite.leafOnlyEvent n ∩ A =
      ⋃ m ∈ Finset.Ico n (2 * n), sizeEvent m ∩ (LocallyFinite.leafOnlyEvent n ∩ A) := by
  ext T
  constructor
  · rintro ⟨⟨t, rfl, ht0, ht1⟩, hA⟩
    have hs := leafOnly_size_bounds t ht0 ht1
    have hsize : t.toLocallyFinite ∈ sizeEvent t.size :=
      (LocallyFinite.toLocallyFinite_mem_sizeEvent_iff t t.size).2 rfl
    exact Set.mem_biUnion (Finset.mem_Ico.mpr hs) ⟨hsize, ⟨t, rfl, ht0, ht1⟩, hA⟩
  · intro hT
    obtain ⟨m, hT⟩ := Set.mem_iUnion.mp hT
    obtain ⟨hm, hsize, hleaf, hA⟩ := Set.mem_iUnion.mp hT
    exact ⟨hleaf, hA⟩

private theorem sizeEvent_disjoint {m p : ℕ} (h : m ≠ p) :
    Disjoint (sizeEvent m) (sizeEvent p) := by
  apply Set.disjoint_left.mpr
  intro T hm hp
  exact h (hm.2.symm.trans hp.2)

private theorem size_inter_disjoint {A : Set LocallyFinite.Tree} {m p : ℕ} (h : m ≠ p) :
    Disjoint (sizeEvent m ∩ A) (sizeEvent p ∩ A) :=
  (sizeEvent_disjoint h).mono Set.inter_subset_left Set.inter_subset_left

private theorem measurable_leafOnlyEvent (n : ℕ) :
    MeasurableSet (LocallyFinite.leafOnlyEvent n) := by
  exact measurableSet_finiteTreeEvent _

/-- Size-conditioned bounds imply a bound after leaf conditioning, with only a finite sum of
size probabilities as overhead. -/
private theorem cond_leaf_le_sum_size {μ : PMF ℕ} (hμ1 : μ 1 = 0) {n : ℕ} (_hn : 1 ≤ n)
    (Q : PlaneTree → Prop) (B : ℕ → ℝ)
    (hsize : ∀ m ∈ Finset.Ico n (2 * n),
      ((LocallyFinite.bienaymeLaw μ.toMeasure)[|sizeEvent m]).real (finiteTreeEvent Q) ≤ B m) :
    ((LocallyFinite.bienaymeLaw μ.toMeasure)[|LocallyFinite.leafCountEvent n]).real
        (finiteTreeEvent Q) ≤
      (∑ m ∈ Finset.Ico n (2 * n), B m *
        (LocallyFinite.bienaymeLaw μ.toMeasure).real (sizeEvent m)) / leafProb μ n := by
  let ν := LocallyFinite.bienaymeLaw μ.toMeasure
  let A := finiteTreeEvent Q
  let L := LocallyFinite.leafCountEvent n
  let L0 := LocallyFinite.leafOnlyEvent n
  have hA : MeasurableSet A := measurableSet_finiteTreeEvent Q
  have hL : MeasurableSet L := measurableSet_finiteTreeEvent _
  have hnum0 : ν.real (L ∩ A) = ν.real (L0 ∩ A) := by
    have hr := congrArg (fun ρ : Measure LocallyFinite.Tree => ρ A)
      (LocallyFinite.restrict_leafCountEvent_eq_restrict_leafOnlyEvent μ hμ1 n)
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA] at hr
    simpa only [Measure.real, Set.inter_comm] using congrArg ENNReal.toReal hr
  have hpart : L0 ∩ A = ⋃ m ∈ Finset.Ico n (2 * n), sizeEvent m ∩ (L0 ∩ A) :=
    leafOnly_inter_eq_biUnion n A
  have hpieces (m : ℕ) (hm : m ∈ Finset.Ico n (2 * n)) :
      ν.real (sizeEvent m ∩ (L0 ∩ A)) ≤ B m * ν.real (sizeEvent m) := by
    have hsub : ν.real (sizeEvent m ∩ (L0 ∩ A)) ≤ ν.real (sizeEvent m ∩ A) := by
      apply measureReal_mono _ (measure_ne_top _ _)
      intro T hT
      exact ⟨hT.1, hT.2.2⟩
    refine hsub.trans ?_
    by_cases hz : ν (sizeEvent m) = 0
    · have hnull : ν.real (sizeEvent m ∩ A) = 0 :=
        measureReal_mono_null Set.inter_subset_left ((measureReal_eq_zero_iff (μ := ν)).2 hz)
      rw [hnull, (measureReal_eq_zero_iff (μ := ν)).2 hz, mul_zero]
    · have hpos : 0 < ν.real (sizeEvent m) :=
        ENNReal.toReal_pos hz (measure_ne_top _ _)
      have hs := hsize m hm
      rw [cond_real_eq_div_aux ν (measurableSet_sizeEvent m)] at hs
      exact (div_le_iff₀ hpos).mp hs
  have hnum : ν.real (L0 ∩ A) ≤
      ∑ m ∈ Finset.Ico n (2 * n), B m * ν.real (sizeEvent m) := by
    rw [hpart, measureReal_biUnion_finset]
    · exact Finset.sum_le_sum hpieces
    · intro m hm p hp hmp
      exact size_inter_disjoint hmp
    · intro m hm
      exact (measurableSet_sizeEvent m).inter
        ((measurable_leafOnlyEvent n).inter hA)
  rw [cond_real_eq_div_aux ν hL, hnum0]
  exact div_le_div_of_nonneg_right hnum measureReal_nonneg

private theorem geometricTailCritical_two_ne_zero :
    geometricTailCriticalOffspring 2 ≠ 0 := by
  rw [geometricTailCriticalOffspring, show 2 = 0 + 2 by omega,
    geometricTailOffspring_add_two]
  exact ENNReal.ofReal_ne_zero_iff.mpr (pow_pos geometricTailCriticalParam_mem.1 1)

private theorem geometricTailCritical_three_ne_zero :
    geometricTailCriticalOffspring 3 ≠ 0 := by
  rw [geometricTailCriticalOffspring, show 3 = 1 + 2 by omega,
    geometricTailOffspring_add_two]
  exact ENNReal.ofReal_ne_zero_iff.mpr (pow_pos geometricTailCriticalParam_mem.1 2)

-- Copied from random-trees-lean,
-- BGW/StableTrees/LeafConditioning/LeafMass/LeafCountDeviation.lean (private there).
private theorem leafProb_poly_lower_aux {μ : PMF ℕ} {θ : ℝ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hDA : ∃ a, StableDomain μ θ a) :
    ∃ (A : ℝ) (N : ℕ), ∀ n : ℕ, N ≤ n → 1 ≤ n → arithFactor μ {0} ∣ n - 1 →
      (n : ℝ) ^ (-A) ≤ leafProb μ n := by
  obtain ⟨a, ha⟩ := hDA
  have hθ := (stableDomain_isStableAttracted ha).alpha_mem
  have hθ1 : 1 < θ := hθ.1
  have hq : 0 < (μ 0).toReal :=
    ENNReal.toReal_pos (hc.apply_zero_ne_zero hne) (μ.apply_ne_top 0)
  have hg : 0 < arithFactor μ {0} := by
    rw [Arithmetic.arithFactor_zero_eq_setGcd hc hne]
    exact lt_of_lt_of_le Nat.zero_lt_one
      (Arithmetic.arithFactor_isGreatest_of_two_le (hc.exists_two_le_ne_zero hne)).1.1
  set L := (μ 0).toReal ^ (1 / θ) * Scalar.stableDensity θ 0 * (arithFactor μ {0} : ℝ) with hLdef
  have hL : 0 < L := mul_pos (mul_pos (Real.rpow_pos_of_pos hq _)
    (Scalar.stableDensity_zero_pos hθ)) (by exact_mod_cast hg)
  have hlim := LeafLocalLimit.tendsto_mul_norming_mul_leafProb_succ hc hne ⟨a, ha⟩
  have hev1 := hlim.eventually (lt_mem_nhds (half_lt_self hL))
  rw [eventually_inf_principal] at hev1
  have hSV : SlowlyVarying (hSlow μ θ) := hSlow_slowlyVarying hc ⟨a, ha⟩
  have hSVabs : SlowlyVarying (fun x : ℝ => |hSlow μ θ x|) := by
    intro c hc'
    simpa only [← abs_div, abs_one] using (hSV c hc').abs
  have hmeas : Measurable (fun x : ℝ => |hSlow μ θ x|) :=
    continuous_abs.measurable.comp (measurable_floor_ratio (norming (stepLaw μ) θ) (1 / θ))
  have hs := BGW.Analysis.RegularVariation.SlowVariation.slow_rpow_neg_mul_tendsto_zero hmeas (fun _
    _ => abs_nonneg _) hSVabs
    (ε := 1) zero_lt_one
  have hs' := (hs.comp tendsto_natCast_atTop_atTop).eventually (eventually_lt_nhds (zero_lt_one' ℝ))
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (hev1.and (hs'.and (eventually_ge_atTop 1)))
  set q : ℝ := 2 + 1 / θ with hqdef
  have hq0 : 0 ≤ q := by rw [hqdef]; have : 0 < 1 / θ := by positivity
                         linarith
  obtain ⟨N1, hN1⟩ := exists_nat_gt (2 / L)
  refine ⟨q + 1, max N0 N1 + 1, fun n hn hn1 hdvd => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hdvd' : arithFactor μ {0} ∣ m := by simpa using hdvd
  have hm0 : N0 ≤ m := by omega
  have hm1 : N1 ≤ m := by omega
  obtain ⟨hlt, hsm, hm1'⟩ := hN0 m hm0
  have hlt := hlt hdvd'
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1'
  have hB : norming (stepLaw μ) θ m = hSlow μ θ m * (m : ℝ) ^ (1 / θ) := by
    have : (m : ℝ) ^ (1 / θ) ≠ 0 := (Real.rpow_pos_of_pos hmpos _).ne'
    simp only [hSlow, Nat.floor_natCast]
    field_simp
  have hsm' : |hSlow μ θ m| < m := by
    have h := hsm
    simp only [Function.comp_apply, Real.rpow_neg_one] at h
    rw [inv_mul_lt_iff₀ hmpos] at h
    simpa using h
  have hBle : norming (stepLaw μ) θ m ≤ (m : ℝ) * (m : ℝ) ^ (1 / θ) := by
    rw [hB]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hsm'.le)
      (Real.rpow_nonneg hmpos.le _)
  have hlp : 0 ≤ leafProb μ (m + 1) := measureReal_nonneg
  have hmain : L / 2 < (m : ℝ) * ((m : ℝ) * (m : ℝ) ^ (1 / θ)) * leafProb μ (m + 1) := by
    refine lt_of_lt_of_le hlt ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBle hmpos.le) hlp
  have hmq : (m : ℝ) * ((m : ℝ) * (m : ℝ) ^ (1 / θ)) = (m : ℝ) ^ q := by
    rw [hqdef, Real.rpow_add hmpos]
    have : (m : ℝ) ^ (2 : ℝ) = (m : ℝ) * m := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    rw [this]; ring
  rw [hmq] at hmain
  have hmq0 : 0 < (m : ℝ) ^ q := Real.rpow_pos_of_pos hmpos _
  have hN1' : 2 / L < ((m : ℝ) + 1) := by
    have : (N1 : ℝ) ≤ m := by exact_mod_cast hm1
    linarith
  have hmp1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  push_cast at hmp1 ⊢
  have hle : (m : ℝ) ^ q ≤ ((m : ℝ) + 1) ^ q :=
    Real.rpow_le_rpow hmpos.le (by linarith) hq0
  have hrw : ((m : ℝ) + 1) ^ (-(q + 1)) = (((m : ℝ) + 1) ^ q * ((m : ℝ) + 1))⁻¹ := by
    rw [Real.rpow_neg hmp1.le, Real.rpow_add hmp1, Real.rpow_one]
  rw [hrw]
  have h2L : 2 / L * (L / 2) = 1 := by field_simp
  have hbig : (m : ℝ) ^ q * (2 / L) ≤ ((m : ℝ) + 1) ^ q * ((m : ℝ) + 1) := by
    exact mul_le_mul hle hN1'.le (by positivity) (by positivity)
  have : (((m : ℝ) + 1) ^ q * ((m : ℝ) + 1))⁻¹ ≤ (L / 2) / (m : ℝ) ^ q := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hmq0]
    have hL2 : 0 < L / 2 := by positivity
    calc 1 * (m : ℝ) ^ q = (L / 2) * ((m : ℝ) ^ q * (2 / L)) := by field_simp
      _ ≤ (L / 2) * (((m : ℝ) + 1) ^ q * ((m : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hbig hL2.le
  refine this.trans ?_
  rw [div_le_iff₀ hmq0]
  linarith [hmain]

private theorem latticeSpan_geometricTailCritical :
    latticeSpan geometricTailCriticalOffspring = 1 := by
  have hd := latticeSpan_dvd geometricTailCriticalOffspring
    geometricTailCritical_two_ne_zero geometricTailCritical_three_ne_zero
  norm_num at hd
  have hnat : latticeSpan geometricTailCriticalOffspring ∣ 1 := by
    exact_mod_cast hd
  exact Nat.dvd_one.mp hnat

private theorem arithFactor_geometricTailCritical_dvd (n : ℕ) :
    arithFactor geometricTailCriticalOffspring {0} ∣ n - 1 := by
  have hd : arithFactor geometricTailCriticalOffspring {0} ∣ 1 := by
    rw [LeafMass.Arithmetic.arithFactor_zero_eq_setGcd
      isCritical_geometricTailCriticalOffspring]
    · apply Nat.setGcd_dvd_of_mem
      simpa using geometricTailCritical_two_ne_zero
    · rw [geometricTailCriticalOffspring, geometricTailOffspring_one]
      exact zero_ne_one
  exact hd.trans (one_dvd _)

private theorem stableDomain_geometricTailCritical :
    StableDomain geometricTailCriticalOffspring 2
      (norming (stepLaw geometricTailCriticalOffspring) 2) := by
  exact stableDomain_norming_finiteVariance isCritical_geometricTailCriticalOffspring
    (by rw [geometricTailCriticalOffspring, geometricTailOffspring_one]; exact zero_ne_one)
    memLp_geometricTailCriticalOffspring

private theorem sum_sizeReal_le_one (μ : PMF ℕ) (s : Finset ℕ) :
    ∑ m ∈ s, (LocallyFinite.bienaymeLaw μ.toMeasure).real (sizeEvent m) ≤ 1 := by
  have h := sum_measureReal_le_measureReal_univ
    (μ := LocallyFinite.bienaymeLaw μ.toMeasure) (s := s) (t := sizeEvent)
    (fun m _ => measurableSet_sizeEvent m) (by
      intro m hm p hp hmp
      exact sizeEvent_disjoint hmp)
  simpa using h

/-- The size-conditioned maximum-degree estimates transfer to leaf conditioning. The loss is
only an inverse leaf probability. -/
private theorem exists_leafMaxDegree_tail_bounds :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      ((LocallyFinite.bienaymeLaw geometricTailCriticalOffspring.toMeasure)[|
          LocallyFinite.leafCountEvent n]).real
          (finiteTreeEvent fun t => t.maxDegree ∈ Set.Iic k) ≤
        (C₁ * Real.exp (-C₂ * (n : ℝ) *
          (upperTail geometricTailCriticalOffspring (k + 1)).toReal)) /
          leafProb geometricTailCriticalOffspring n ∧
      ((LocallyFinite.bienaymeLaw geometricTailCriticalOffspring.toMeasure)[|
          LocallyFinite.leafCountEvent n]).real
          (finiteTreeEvent fun t => t.maxDegree ∈ Set.Ici k) ≤
        (C₁ * (2 * n : ℕ) * (upperTail geometricTailCriticalOffspring k).toReal) /
          leafProb geometricTailCriticalOffspring n := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hb⟩ := exists_treeMaxDegree_tail_bounds
    stableDomain_geometricTailCritical latticeSpan_geometricTailCritical
  refine ⟨C₁, C₂, hC₁, hC₂, fun n k hn hk => ?_⟩
  let μ := geometricTailCriticalOffspring
  let ν := LocallyFinite.bienaymeLaw μ.toMeasure
  let p : ℕ → ℝ := fun j => (upperTail μ j).toReal
  let s := Finset.Ico n (2 * n)
  have hμ1 : μ 1 = 0 := by
    exact geometricTailOffspring_one geometricTailCriticalParam_mem
  have hm (m : ℕ) (hms : m ∈ s) : n ≤ m ∧ m < 2 * n := Finset.mem_Ico.mp hms
  have h₁ : (ν[|LocallyFinite.leafCountEvent n]).real
      (finiteTreeEvent fun t => t.maxDegree ∈ Set.Iic k) ≤
      (C₁ * Real.exp (-C₂ * (n : ℝ) * p (k + 1))) / leafProb μ n := by
    have htransfer := cond_leaf_le_sum_size hμ1 hn (fun t => t.maxDegree ∈ Set.Iic k)
      (fun m => C₁ * Real.exp (-C₂ * (m : ℝ) * p (k + 1))) (by
        intro m hms
        rw [finiteTreeEvent_eq_image]
        exact (hb m k (hn.trans (hm m hms).1) hk).1)
    refine htransfer.trans (div_le_div_of_nonneg_right ?_ measureReal_nonneg)
    let E := C₁ * Real.exp (-C₂ * (n : ℝ) * p (k + 1))
    have hE : 0 ≤ E := by positivity
    calc
      ∑ m ∈ s, C₁ * Real.exp (-C₂ * (m : ℝ) * p (k + 1)) * ν.real (sizeEvent m)
          ≤ ∑ m ∈ s, E * ν.real (sizeEvent m) := by
        apply Finset.sum_le_sum
        intro m hms
        apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
        apply mul_le_mul_of_nonneg_left _ hC₁.le
        apply Real.exp_le_exp.mpr
        have hmn : (n : ℝ) ≤ m := by exact_mod_cast (hm m hms).1
        have hp0 : 0 ≤ p (k + 1) := by
          exact ENNReal.toReal_nonneg
        have hprod : C₂ * (n : ℝ) * p (k + 1) ≤ C₂ * (m : ℝ) * p (k + 1) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmn hC₂.le) hp0
        calc
          -C₂ * (m : ℝ) * p (k + 1) = -(C₂ * (m : ℝ) * p (k + 1)) := by ring
          _ ≤ -(C₂ * (n : ℝ) * p (k + 1)) := neg_le_neg hprod
          _ = -C₂ * (n : ℝ) * p (k + 1) := by ring
      _ = E * ∑ m ∈ s, ν.real (sizeEvent m) := by rw [Finset.mul_sum]
      _ ≤ E * 1 := mul_le_mul_of_nonneg_left (sum_sizeReal_le_one μ s) hE
      _ = E := mul_one E
  have h₂ : (ν[|LocallyFinite.leafCountEvent n]).real
      (finiteTreeEvent fun t => t.maxDegree ∈ Set.Ici k) ≤
      (C₁ * (2 * n : ℕ) * p k) / leafProb μ n := by
    have htransfer := cond_leaf_le_sum_size hμ1 hn (fun t => t.maxDegree ∈ Set.Ici k)
      (fun m => C₁ * (m : ℝ) * p k) (by
        intro m hms
        rw [finiteTreeEvent_eq_image]
        exact (hb m k (hn.trans (hm m hms).1) hk).2)
    refine htransfer.trans (div_le_div_of_nonneg_right ?_ measureReal_nonneg)
    have hweighted : ∑ m ∈ s, (m : ℝ) * ν.real (sizeEvent m) ≤ (2 * n : ℕ) := by
      calc
        ∑ m ∈ s, (m : ℝ) * ν.real (sizeEvent m)
            ≤ ∑ m ∈ s, ((2 * n : ℕ) : ℝ) * ν.real (sizeEvent m) := by
          apply Finset.sum_le_sum
          intro m hms
          apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
          exact_mod_cast (hm m hms).2.le
        _ = ((2 * n : ℕ) : ℝ) * ∑ m ∈ s, ν.real (sizeEvent m) := by rw [Finset.mul_sum]
        _ ≤ ((2 * n : ℕ) : ℝ) * 1 := by
          apply mul_le_mul_of_nonneg_left (sum_sizeReal_le_one μ s)
          positivity
        _ = ((2 * n : ℕ) : ℝ) := mul_one _
    calc
      ∑ m ∈ s, C₁ * (m : ℝ) * p k * ν.real (sizeEvent m) =
          C₁ * p k * ∑ m ∈ s, (m : ℝ) * ν.real (sizeEvent m) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m hm
        ring
      _ ≤ C₁ * p k * ((2 * n : ℕ) : ℝ) := by
        apply mul_le_mul_of_nonneg_left hweighted
        exact mul_nonneg hC₁.le ENNReal.toReal_nonneg
      _ = C₁ * ((2 * n : ℕ) : ℝ) * p k := by ring
  exact ⟨h₁, h₂⟩

private theorem inverse_leafProb_le_rpow {A : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hlow : (n : ℝ) ^ (-A) ≤ leafProb geometricTailCriticalOffspring n) :
    (leafProb geometricTailCriticalOffspring n)⁻¹ ≤ (n : ℝ) ^ A := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlo : (n : ℝ) ^ (-A) < leafProb geometricTailCriticalOffspring n ∨
      (n : ℝ) ^ (-A) = leafProb geometricTailCriticalOffspring n := hlow.lt_or_eq
  have hleaf : 0 < leafProb geometricTailCriticalOffspring n :=
    (Real.rpow_pos_of_pos hnpos _).trans_le hlow
  calc
    (leafProb geometricTailCriticalOffspring n)⁻¹ ≤ ((n : ℝ) ^ (-A))⁻¹ :=
      inv_anti₀ (Real.rpow_pos_of_pos hnpos _) hlow
    _ = (n : ℝ) ^ A := by
      rw [← Real.rpow_neg hnpos.le, neg_neg]

/-- Polynomial losses from the inverse leaf mass are enough for both tail estimates. -/
private theorem exists_eventual_leafMaxDegree_polynomial_bounds :
    ∃ C₁ C₂ A : ℝ, ∃ N : ℕ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ n k : ℕ, N ≤ n → 1 ≤ k →
      ((LocallyFinite.bienaymeLaw geometricTailCriticalOffspring.toMeasure)[|
          LocallyFinite.leafCountEvent n]).real
          (finiteTreeEvent fun t => t.maxDegree ∈ Set.Iic k) ≤
        C₁ * (n : ℝ) ^ A * Real.exp (-C₂ * (n : ℝ) *
          (upperTail geometricTailCriticalOffspring (k + 1)).toReal) ∧
      ((LocallyFinite.bienaymeLaw geometricTailCriticalOffspring.toMeasure)[|
          LocallyFinite.leafCountEvent n]).real
          (finiteTreeEvent fun t => t.maxDegree ∈ Set.Ici k) ≤
        C₁ * (2 * n : ℕ) * (upperTail geometricTailCriticalOffspring k).toReal *
          (n : ℝ) ^ (A + 1) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hb⟩ := exists_leafMaxDegree_tail_bounds
  obtain ⟨A, N, hN⟩ := leafProb_poly_lower_aux isCritical_geometricTailCriticalOffspring
    (by rw [geometricTailCriticalOffspring, geometricTailOffspring_one]; exact zero_ne_one)
    ⟨norming (stepLaw geometricTailCriticalOffspring) 2, stableDomain_geometricTailCritical⟩
  refine ⟨C₁, C₂, A, max N 2, hC₁, hC₂, fun n k hn hk => ?_⟩
  have hnN : N ≤ n := (le_max_left N 2).trans hn
  have hn1 : 1 ≤ n := by omega
  have hlow := hN n hnN hn1 (arithFactor_geometricTailCritical_dvd n)
  have hinv := inverse_leafProb_le_rpow hn1 hlow
  have hinv1 : (leafProb geometricTailCriticalOffspring n)⁻¹ ≤ (n : ℝ) ^ (A + 1) := by
    refine hinv.trans ?_
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
  have htail := hb n k hn1 hk
  constructor
  · calc
      _ ≤ (C₁ * Real.exp (-C₂ * (n : ℝ) *
          (upperTail geometricTailCriticalOffspring (k + 1)).toReal)) /
          leafProb geometricTailCriticalOffspring n := htail.1
      _ ≤ (C₁ * Real.exp (-C₂ * (n : ℝ) *
          (upperTail geometricTailCriticalOffspring (k + 1)).toReal)) * (n : ℝ) ^ A := by
        rw [div_eq_mul_inv]
        apply mul_le_mul_of_nonneg_left hinv
        positivity
      _ = C₁ * (n : ℝ) ^ A * Real.exp (-C₂ * (n : ℝ) *
          (upperTail geometricTailCriticalOffspring (k + 1)).toReal) := by ring
  · calc
      _ ≤ (C₁ * (2 * n : ℕ) * (upperTail geometricTailCriticalOffspring k).toReal) /
          leafProb geometricTailCriticalOffspring n := htail.2
      _ ≤ (C₁ * (2 * n : ℕ) * (upperTail geometricTailCriticalOffspring k).toReal) *
          (n : ℝ) ^ (A + 1) := by
        rw [div_eq_mul_inv]
        apply mul_le_mul_of_nonneg_left hinv1
        positivity
      _ = C₁ * (2 * n : ℕ) * (upperTail geometricTailCriticalOffspring k).toReal *
          (n : ℝ) ^ (A + 1) := rfl

private theorem beta_pos : 0 < 2 + Real.sqrt 2 := by positivity

private theorem one_lt_beta : 1 < 2 + Real.sqrt 2 := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  linarith

private theorem criticalParam_eq_beta_inv :
    geometricTailCriticalParam = (2 + Real.sqrt 2)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsi : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
  dsimp [geometricTailCriticalParam]
  nlinarith

private theorem log_criticalParam :
    Real.log geometricTailCriticalParam = -Real.log (2 + Real.sqrt 2) := by
  rw [criticalParam_eq_beta_inv, Real.log_inv]

private theorem geometricTail_upperTail_toReal {k : ℕ} (hk : 2 ≤ k) :
    (upperTail geometricTailCriticalOffspring k).toReal =
      (1 - geometricTailCriticalParam)⁻¹ * geometricTailCriticalParam ^ (k - 1) := by
  let r := geometricTailCriticalParam
  let μ := geometricTailCriticalOffspring
  have hr0 := geometricTailCriticalParam_mem.1
  have hr1 : r < 1 := by linarith [geometricTailCriticalParam_mem.2]
  have htail : HasSum (fun j : ℕ => r ^ (k - 1) * r ^ j)
      (r ^ (k - 1) * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0.le hr1).mul_left (r ^ (k - 1))
  have hshift : HasSum (fun j : ℕ =>
      if k ≤ j + k then ((μ (j + k)).toReal) else 0)
      (r ^ (k - 1) * (1 - r)⁻¹) := by
    apply htail.congr_fun
    intro j
    have hkj : 2 ≤ j + k := by omega
    rw [ite_eq_left (by omega : k ≤ j + k)]
    change (geometricTailOffspring geometricTailCriticalParam_mem (j + k)).toReal = _
    rw [show j + k = (j + k - 2) + 2 by omega, geometricTailOffspring_add_two]
    rw [ENNReal.toReal_ofReal (pow_nonneg hr0.le _)]
    have hexp : j + k - 2 + 1 = (k - 1) + j := by omega
    rw [hexp, pow_add]
  have horig : HasSum (fun j : ℕ => if k ≤ j then (μ j).toReal else 0)
      (r ^ (k - 1) * (1 - r)⁻¹) := by
    have h := (hasSum_nat_add_iff
      (f := fun j : ℕ => if k ≤ j then (μ j).toReal else 0) k).1 hshift
    have hz : ∑ j ∈ Finset.range k, (if k ≤ j then (μ j).toReal else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp only [Finset.mem_range] at hj
      simp [Nat.not_le.mpr hj]
    rw [hz, add_zero] at h
    exact h
  rw [upperTail, PMF.toMeasure_apply_eq_tsum,
    ENNReal.tsum_toReal_eq (fun j => by
      by_cases hj : k ≤ j
      · rw [Set.indicator_of_mem (show j ∈ {j : ℕ | k ≤ j} from hj)]
        exact μ.apply_ne_top j
      · rw [Set.indicator_of_notMem (show j ∉ {j : ℕ | k ≤ j} from hj)]
        exact ENNReal.zero_ne_top)]
  have hfun : (fun j : ℕ => (({j : ℕ | k ≤ j}).indicator μ j).toReal) =
      (fun j : ℕ => if k ≤ j then (μ j).toReal else 0) := by
    funext j
    by_cases hj : k ≤ j <;> simp [Set.indicator, hj]
  rw [hfun, horig.tsum_eq]
  ring

private theorem geometricTail_upperTail_ge_atom {k : ℕ} (hk : 1 ≤ k) :
    geometricTailCriticalParam ^ k ≤
      (upperTail geometricTailCriticalOffspring (k + 1)).toReal := by
  let r := geometricTailCriticalParam
  let μ := geometricTailCriticalOffspring
  have hsingleton : μ.toMeasure {k + 1} ≤ μ.toMeasure {j | k + 1 ≤ j} := by
    apply measure_mono
    intro j hj
    have hje : j = k + 1 := by simpa using hj
    subst j
    exact show k + 1 ≤ k + 1 from le_rfl
  have hreal := ENNReal.toReal_mono (measure_ne_top _ _) hsingleton
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at hreal
  have hr : (μ (k + 1)).toReal = r ^ k := by
    change (geometricTailOffspring geometricTailCriticalParam_mem (k + 1)).toReal = r ^ k
    rw [show k + 1 = (k - 1) + 2 by omega,
      geometricTailOffspring_add_two, ENNReal.toReal_ofReal]
    · congr 1
      exact Nat.sub_add_cancel hk
    · exact pow_nonneg geometricTailCriticalParam_mem.1.le _
  exact hr ▸ hreal

private theorem unmarkedStep_truncatedWeight_eq (μ : PMF ℕ) (k : ℕ) :
    GeneralA.MarkedWalk.unmarkedStep (truncatedWeight μ k) {0} =
      GeneralA.MarkedWalk.markedStep (fun j => μ j) ({0}ᶜ ∩ Set.Iic k) := by
  unfold GeneralA.MarkedWalk.unmarkedStep GeneralA.MarkedWalk.markedStep
    GeneralA.MarkedWalk.weightedStep truncatedWeight
  congr 1
  funext j
  by_cases hj0 : j = 0 <;> by_cases hjk : j ≤ k <;>
    simp [hj0, hjk]

private theorem nonleaf_mass_eq_good_add_tail (μ : PMF ℕ) (k : ℕ) :
    μ.toMeasure {0}ᶜ = GeneralA.MarkedWalk.unmarkedStep (truncatedWeight μ k) {0} Set.univ +
      upperTail μ (k + 1) := by
  rw [unmarkedStep_truncatedWeight_eq,
    BGW.StableTrees.LeafConditioning.GeneralA.MarkedTime.markedStep_mass]
  have hset : {0}ᶜ = ({0}ᶜ ∩ Set.Iic k) ∪ Set.Ici (k + 1) := by
    ext j
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_Iic,
      Set.mem_union, Set.mem_Ici]
    constructor <;> intro h <;> omega
  calc
    μ.toMeasure {0}ᶜ = μ.toMeasure (({0}ᶜ ∩ Set.Iic k) ∪ Set.Ici (k + 1)) :=
      congrArg (fun s : Set ℕ => μ.toMeasure s) hset
    _ = μ.toMeasure ({0}ᶜ ∩ Set.Iic k) + μ.toMeasure (Set.Ici (k + 1)) := by
      apply measure_union
      · exact Set.disjoint_left.mpr fun j hjk hkj => by
          simp only [Set.mem_inter_iff, Set.mem_Iic] at hjk
          simp only [Set.mem_Ici] at hkj
          omega
      · exact MeasurableSet.of_discrete
    _ = _ := rfl

private theorem geometricTail_zero_ne_zero : geometricTailCriticalOffspring 0 ≠ 0 := by
  have h := isCritical_geometricTailCriticalOffspring.apply_zero_ne_zero
    (by simp [geometricTailCriticalOffspring])
  simpa only [PMF.toMeasure_apply_singleton geometricTailCriticalOffspring 0
    (measurableSet_singleton 0)] using h

private theorem goodBlockStep_real_mass (k : ℕ) :
    let μ := geometricTailCriticalOffspring
    let a := (μ 0).toReal
    let q := (upperTail μ (k + 1)).toReal
    (truncatedBlockStep μ k Set.univ).toReal = a / (a + q) := by
  dsimp only
  let μ := geometricTailCriticalOffspring
  let β := GeneralA.MarkedWalk.unmarkedStep (truncatedWeight μ k) {0} Set.univ
  let q := upperTail μ (k + 1)
  have htail : μ.toMeasure {0}ᶜ = β + q := nonleaf_mass_eq_good_add_tail μ k
  have hprob : μ.toMeasure {0} + β + q = 1 := by
    rw [add_assoc, ← htail]
    have hdisj : Disjoint ({0} : Set ℕ) {0}ᶜ := disjoint_compl_right
    rw [← measure_union hdisj (MeasurableSet.of_discrete),
      Set.union_compl_self, measure_univ]
  have hβ1 : β ≤ 1 := by
    calc
      β ≤ β + q := by simp
      _ = μ.toMeasure {0}ᶜ := htail.symm
      _ ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  have hmass := truncatedBlockStep_univ μ k
  change (truncatedBlockStep μ k Set.univ).toReal = _
  rw [hmass]
  change (μ 0 * (1 - β)⁻¹).toReal = _
  have hreal : (μ 0).toReal + β.toReal + q.toReal = 1 := by
    have hβtop : β ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hβ1
    have hqtop : q ≠ ∞ := measure_ne_top _ _
    have hμβtop : μ.toMeasure {0} + β ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, hβtop⟩
    have h := congrArg ENNReal.toReal hprob
    rw [ENNReal.toReal_add hμβtop hqtop,
      ENNReal.toReal_add (measure_ne_top _ _) hβtop, ENNReal.toReal_one,
      PMF.toMeasure_apply_singleton μ 0 (measurableSet_singleton 0)] at h
    exact h
  have hsub : (1 - β).toReal = (μ 0).toReal + q.toReal := by
    rw [ENNReal.toReal_sub_of_le hβ1 ENNReal.one_ne_top, ENNReal.toReal_one]
    linarith
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, hsub, div_eq_mul_inv]

private theorem badBlockStep_real_mass (k : ℕ) :
    let μ := geometricTailCriticalOffspring
    let a := (μ 0).toReal
    let q := (upperTail μ (k + 1)).toReal
    (badBlockStep μ k Set.univ).toReal = q / (a + q) := by
  dsimp only
  let μ := geometricTailCriticalOffspring
  have hμ0 : μ.toMeasure {0} ≠ 0 := by
    rw [PMF.toMeasure_apply_singleton μ 0 (measurableSet_singleton 0)]
    exact geometricTail_zero_ne_zero
  let : IsProbabilityMeasure (blockStep μ {0}) :=
    (BGW.StableTrees.LeafConditioning.GeneralAInf.BlockStable.blockStep_firstMoment
      isCritical_geometricTailCriticalOffspring hμ0).1
  rw [badBlockStep_univ, ENNReal.toReal_sub_of_le]
  · rw [goodBlockStep_real_mass]
    let a := (μ 0).toReal
    let q := (upperTail μ (k + 1)).toReal
    have ha : 0 < a := ENNReal.toReal_pos geometricTail_zero_ne_zero (μ.apply_ne_top 0)
    have hq : 0 ≤ q := ENNReal.toReal_nonneg
    rw [ENNReal.toReal_one]
    change 1 - a / (a + q) = q / (a + q)
    have hsum : a + q ≠ 0 := (add_pos_of_pos_of_nonneg ha hq).ne'
    field_simp [hsum]
    ring
  · calc
      truncatedBlockStep μ k Set.univ ≤ blockStep μ {0} Set.univ :=
        truncatedBlockStep_le μ k Set.univ
      _ = 1 := measure_univ
  · exact ENNReal.one_ne_top

private theorem arithFactor_geometricTailCritical : arithFactor geometricTailCriticalOffspring {0} = 1 :=
  Nat.dvd_one.mp (arithFactor_geometricTailCritical_dvd 2)

private theorem blockWalk_local_sqrt_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ z : ℤ,
      intWalkProb (blockStep geometricTailCriticalOffspring {0}) n z ≤ C / Real.sqrt n := by
  let μ := geometricTailCriticalOffspring
  let ν := blockStep μ {0}
  have hμ0 : μ.toMeasure {0} ≠ 0 := by
    rw [PMF.toMeasure_apply_singleton μ 0 (measurableSet_singleton 0)]
    exact geometricTail_zero_ne_zero
  have hp := BGW.StableTrees.LeafConditioning.GeneralAInf.BlockStable.blockStep_firstMoment
    isCritical_geometricTailCriticalOffspring hμ0
  let : IsProbabilityMeasure ν := hp.1
  have hmean : mean ν = 0 := hp.2.2
  have hattr := BGW.StableTrees.LeafConditioning.GeneralAInf.BlockStable.blockStep_isStableAttracted
    isCritical_geometricTailCriticalOffspring (by simp [geometricTailCriticalOffspring])
      ⟨_ , stableDomain_geometricTailCritical⟩ hμ0
  have hmono := BGW.StableTrees.LeafConditioning.GeneralAInf.BlockStable.monotone_norming_floor
    isCritical_geometricTailCriticalOffspring (by simp [geometricTailCriticalOffspring])
      ⟨_ , stableDomain_geometricTailCritical⟩ hμ0
  obtain ⟨hspan, hsupp⟩ := BGW.StableTrees.LeafConditioning.GeneralA.MarkedSpan.blockLaw_span
    isCritical_geometricTailCriticalOffspring (by simp [geometricTailCriticalOffspring]) hμ0
  obtain ⟨N, hN⟩ := LeafMass.YLaw.llt_lattice_abstract ν hp.2.1
    (arithFactor_geometricTailCritical ▸ hspan) (-1)
    (arithFactor_geometricTailCritical ▸ hsupp)
    (by simpa only [Lemma3_3.leafNorm, normB, PMF.toMeasure_apply_singleton] using hmono)
    (by
      rw [hmean]
      simpa only [Lemma3_3.leafNorm, normB, PMF.toMeasure_apply_singleton] using hattr)
    zero_lt_one
  obtain ⟨M, hM0, hM⟩ := Scalar.exists_stableDensity_le (α := 2)
  let M0 := M + 1
  have hM0 : 0 < M0 := by dsimp [M0]; positivity
  obtain ⟨c, hc, hequiv⟩ := Scalar.exists_norming_isEquivalent_sqrt
    stableDomain_geometricTailCritical memLp_geometricTailCriticalOffspring
  let A : ℕ → ℝ := Lemma3_3.leafNorm
  let B : ℕ → ℝ := fun n => norming (stepLaw μ) 2 n
  let L : ℝ := (μ 0).toReal ^ (1 / (2 : ℝ))
  have hL : 0 < L := Real.rpow_pos_of_pos
    (ENNReal.toReal_pos geometricTail_zero_ne_zero (μ.apply_ne_top 0)) _
  have hratio : Tendsto (fun n => B n / A n) atTop (𝓝 L) := by
    have h := BGW.StableTrees.LeafConditioning.GeneralAInf.BlockStable.norming_floor_ratio
      isCritical_geometricTailCriticalOffspring (by simp [geometricTailCriticalOffspring])
        ⟨_ , stableDomain_geometricTailCritical⟩ hμ0
    rw [PMF.toMeasure_apply_singleton geometricTailCriticalOffspring 0
      (measurableSet_singleton 0)] at h
    simpa only [A, B, L, Lemma3_3.leafNorm, normB,
      NoncrossingConfigurations.mu, μ] using h
  have hsqrtne : ∀ᶠ n : ℕ in atTop, c * Real.sqrt n ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    exact (mul_pos hc (Real.sqrt_pos.2 hn0)).ne'
  have hBtoOne : Tendsto (fun n => B n / (c * Real.sqrt n)) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one hsqrtne).1 hequiv
  have htarget : Tendsto (fun n : ℕ => (c * Real.sqrt n) / A n) atTop (𝓝 L) := by
    have ht := hratio.div hBtoOne one_ne_zero
    rw [div_one] at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop 1, Lemma3_3.leafNorm_atTop.eventually_gt_atTop 0,
      hsqrtne] with n hn hA hcs
    have hB : B n ≠ 0 := (stableDomain_geometricTailCritical.pos n hn).ne'
    have hv : c * Real.sqrt n ≠ 0 := hcs
    change (B n / A n) / (B n / (c * Real.sqrt n)) = (c * Real.sqrt n) / A n
    field_simp
  have htargetC : Tendsto (fun n : ℕ => Real.sqrt n / A n) atTop (𝓝 (L / c)) := by
    have ht := htarget.div_const c
    apply ht.congr'
    filter_upwards [] with n
    field_simp
  obtain ⟨N0, hN0⟩ := eventually_atTop.1
    (Lemma3_3.leafNorm_atTop.eventually_gt_atTop 0)
  obtain ⟨N1, hN1⟩ := eventually_atTop.1
    (htargetC.eventually (gt_mem_nhds (show L / c < 2 * (L / c) by have := div_pos hL hc; linarith)))
  refine ⟨M0 * (2 * (L / c)), mul_pos hM0 (mul_pos (by norm_num) (div_pos hL hc)),
    max N (max N0 (max N1 1)), fun n hn z => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := by omega
  have hb := hN n hnN z
  simp only [one_dvd, ↓reduceIte, Nat.cast_one, one_mul, hmean, mul_zero,
    sub_zero] at hb
  rw [PMF.toMeasure_apply_singleton μ 0 (measurableSet_singleton 0)] at hb
  change |A n * intWalkProb ν n z - Scalar.stableDensity 2 ((z : ℝ) / A n)| ≤ 1 at hb
  have hbound : A n * intWalkProb ν n z ≤ M0 := by
    have hupper := (abs_le.1 hb).2
    have hd : Scalar.stableDensity 2 ((z : ℝ) / A n) ≤ M :=
      (le_abs_self _).trans (hM _)
    dsimp [M0]
    linarith
  have hApos : 0 < A n := hN0 n (by omega)
  have hratioBound : Real.sqrt n / A n < 2 * (L / c) := hN1 n (by omega)
  have hpbound : intWalkProb ν n z ≤ M0 / A n := by
    rw [le_div_iff₀ hApos]
    rw [mul_comm]
    exact hbound
  calc
    intWalkProb ν n z ≤ M0 / A n := hpbound
    _ = (M0 * (Real.sqrt n / A n)) / Real.sqrt n := by
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 hn0).ne'
      field_simp
    _ ≤ (M0 * (2 * (L / c))) / Real.sqrt n := by
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      exact mul_le_mul_of_nonneg_left hratioBound.le hM0.le

private theorem good_numerator_bound {C : ℝ} (hC : 0 < C) {N n : ℕ}
    (hlocal : ∀ r : ℕ, N ≤ r → ∀ z : ℤ,
      intWalkProb (blockStep geometricTailCriticalOffspring {0}) r z ≤ C / Real.sqrt r)
    (hn : 2 * N ≤ n) (hn2 : 2 ≤ n) (k : ℕ) :
    let μ := geometricTailCriticalOffspring
    (LocallyFinite.bienaymeLaw μ.toMeasure).real
      (LocallyFinite.leafCountEvent n ∩ finiteTreeEvent fun t => t.maxDegree ∈ Set.Iic k) ≤
        (n : ℝ)⁻¹ * (C / Real.sqrt (n - n / 2 : ℕ)) *
          ((truncatedBlockStep μ k Set.univ).toReal) ^ (n / 2) := by
  dsimp only
  let μ := geometricTailCriticalOffspring
  let : IsProbabilityMeasure (blockStep μ {0}) := by
    have hμ0 : μ.toMeasure {0} ≠ 0 := by
      rw [PMF.toMeasure_apply_singleton μ 0 (measurableSet_singleton 0)]
      exact geometricTail_zero_ne_zero
    exact (BGW.StableTrees.LeafConditioning.GeneralAInf.BlockStable.blockStep_firstMoment
      isCritical_geometricTailCriticalOffspring hμ0).1
  let : IsFiniteMeasure (truncatedBlockStep μ k) :=
    isFiniteMeasure_of_le _ (truncatedBlockStep_le μ k)
  let m := n / 2
  let r := n - m
  have hmr : m + r = n := by dsimp [m, r]; omega
  have hr : N ≤ r := by dsimp [r]; omega
  have hB : ∀ w : ℤ, intWalk (blockStep μ {0}) r {w} ≤ ENNReal.ofReal (C / Real.sqrt r) := by
    intro w
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
      (div_nonneg hC.le (Real.sqrt_nonneg _))).2
    exact hlocal r hr w
  have hw := intWalk_good_split_singleton_le (truncatedBlockStep_le μ k) m r
    (ENNReal.ofReal (C / Real.sqrt r)) hB (-1)
  have hwlefttop : intWalk (truncatedBlockStep μ k) (m + r) {(-1 : ℤ)} ≠ ∞ :=
    ne_top_of_le_ne_top (measure_ne_top (intWalk (blockStep μ {0}) (m + r)) {(-1 : ℤ)})
      (intWalk_mono_aux (truncatedBlockStep_le μ k) (m + r) {(-1 : ℤ)})
  have hwrighttop : ENNReal.ofReal (C / Real.sqrt r) *
      (truncatedBlockStep μ k Set.univ) ^ m ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.pow_ne_top (measure_ne_top _ _))
  have hwreal := (ENNReal.toReal_le_toReal hwlefttop hwrighttop).mpr hw
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal
    (div_nonneg hC.le (Real.sqrt_nonneg _))] at hwreal
  change (intWalk (truncatedBlockStep μ k) (m + r) {-1}).toReal ≤ _ at hwreal
  rw [hmr] at hwreal
  have hn1 : 1 ≤ n := by omega
  obtain ⟨n0, rfl⟩ : ∃ n0, n = n0 + 1 := ⟨n - 1, by omega⟩
  have htree := goodLeafMeasure_eq_blockWalk μ n0 k
  have hreal := congrArg ENNReal.toReal htree
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast] at hreal
  change (LocallyFinite.bienaymeLaw μ.toMeasure).real
    (LocallyFinite.leafCountEvent (n0 + 1) ∩ finiteTreeEvent fun t => t.maxDegree ∈ Set.Iic k) ≤ _
  change ((LocallyFinite.bienaymeLaw μ.toMeasure)
    (LocallyFinite.leafCountEvent (n0 + 1) ∩ finiteTreeEvent fun t => t.maxDegree ∈ Set.Iic k)).toReal ≤
      ((n0 + 1 : ℕ) : ℝ)⁻¹ * (C / Real.sqrt r) *
        ((truncatedBlockStep μ k Set.univ).toReal) ^ m
  rw [hreal]
  have hn0 : 0 ≤ (((n0 + 1 : ℕ) : ℝ))⁻¹ := by positivity
  calc
    (((n0 + 1 : ℕ) : ℝ))⁻¹ * (intWalk (truncatedBlockStep μ k) (n0 + 1) {-1}).toReal ≤
        (((n0 + 1 : ℕ) : ℝ))⁻¹ * ((C / Real.sqrt r) *
          ((truncatedBlockStep μ k Set.univ).toReal) ^ m) :=
      mul_le_mul_of_nonneg_left hwreal hn0
    _ = _ := by ring

private theorem leaf_event_good_bad_partition (_μ : PMF ℕ) (n k : ℕ) (hk : 1 ≤ k) :
    ((LocallyFinite.leafCountEvent n ∩ finiteTreeEvent fun t => t.maxDegree ∈ Set.Iic (k - 1)) ∪
      (LocallyFinite.leafCountEvent n ∩ finiteTreeEvent fun t => t.maxDegree ∈ Set.Ici k)) =
      LocallyFinite.leafCountEvent n := by
  ext T
  constructor
  · rintro (h | h) <;> exact h.1
  · intro hT
    by_cases hb : T ∈ finiteTreeEvent (fun t => t.maxDegree ∈ Set.Ici k)
    · exact Or.inr ⟨hT, hb⟩
    · left
      refine ⟨hT, ?_⟩
      obtain ⟨t, rfl, hn⟩ := hT
      refine ⟨t, rfl, ?_⟩
      have hk' : ¬ k ≤ t.maxDegree := fun h => hb ⟨t, rfl, h⟩
      simp only [Set.mem_Iic]
      omega

private theorem bad_numerator_bound {C : ℝ} (hC : 0 < C) {N n : ℕ}
    (hlocal : ∀ r : ℕ, N ≤ r → ∀ z : ℤ,
      intWalkProb (blockStep geometricTailCriticalOffspring {0}) r z ≤ C / Real.sqrt r)
    (hn : N + 1 ≤ n) (hn2 : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k) :
    let μ := geometricTailCriticalOffspring
    (LocallyFinite.bienaymeLaw μ.toMeasure).real
      (LocallyFinite.leafCountEvent n ∩ finiteTreeEvent fun t => t.maxDegree ∈ Set.Ici k) ≤
        (C / Real.sqrt (n - 1 : ℕ)) * (badBlockStep μ (k - 1) Set.univ).toReal := by
  dsimp only
  let μ := geometricTailCriticalOffspring
  let ν := blockStep μ {0}
  let η := truncatedBlockStep μ (k - 1)
  let δ := badBlockStep μ (k - 1)
  let : IsProbabilityMeasure ν := by
    have hμ0 : μ.toMeasure {0} ≠ 0 := by
      rw [PMF.toMeasure_apply_singleton μ 0 (measurableSet_singleton 0)]
      exact geometricTail_zero_ne_zero
    exact (BGW.StableTrees.LeafConditioning.GeneralAInf.BlockStable.blockStep_firstMoment
      isCritical_geometricTailCriticalOffspring hμ0).1
  have hdecomp : ν = η + δ := blockStep_eq_truncated_add_bad μ (k - 1)
  let : IsFiniteMeasure δ := isFiniteMeasure_of_le ν (by rw [hdecomp]; exact Measure.le_add_left le_rfl)
  have hη : η ≤ ν := truncatedBlockStep_le μ (k - 1)
  have hn1 : 1 ≤ n := by omega
  have hB : ∀ w : ℤ, intWalk ν (n - 1) {w} ≤ ENNReal.ofReal (C / Real.sqrt (n - 1 : ℕ)) := by
    intro w
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
      (div_nonneg hC.le (Real.sqrt_nonneg _))).2
    exact hlocal (n - 1) (by omega) w
  have hw := intWalk_firstBad_singleton_le δ hdecomp hη hn1
    (ENNReal.ofReal (C / Real.sqrt (n - 1 : ℕ))) hB (-1)
  have hwlefttop : intWalk ν n {(-1 : ℤ)} ≠ ∞ := measure_ne_top _ _
  have hwrighttop : intWalk η n {(-1 : ℤ)} + (n : ℝ≥0∞) *
      (ENNReal.ofReal (C / Real.sqrt (n - 1 : ℕ)) * δ Set.univ) ≠ ∞ := by
    apply ENNReal.add_ne_top.mpr
    constructor
    · exact ne_top_of_le_ne_top (measure_ne_top (intWalk ν n) {(-1 : ℤ)})
        (intWalk_mono_aux hη n {(-1 : ℤ)})
    · exact ENNReal.mul_ne_top (by finiteness)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
  have hwreal := (ENNReal.toReal_le_toReal hwlefttop hwrighttop).mpr hw
  obtain ⟨n0, rfl⟩ : ∃ n0, n = n0 + 1 := ⟨n - 1, by omega⟩
  have hfull := leafCountMeasure_eq_blockWalk μ n0
  have hgood := goodLeafMeasure_eq_blockWalk μ n0 (k - 1)
  have hfullr := congrArg ENNReal.toReal hfull
  have hgoodr := congrArg ENNReal.toReal hgood
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast] at hfullr hgoodr
  have hpartition := leaf_event_good_bad_partition μ (n0 + 1) k hk
  have hdisj : Disjoint
      (LocallyFinite.leafCountEvent (n0 + 1) ∩
        finiteTreeEvent fun t => t.maxDegree ∈ Set.Iic (k - 1))
      (LocallyFinite.leafCountEvent (n0 + 1) ∩
        finiteTreeEvent fun t => t.maxDegree ∈ Set.Ici k) := by
    apply Set.disjoint_left.mpr
    rintro T ⟨hL, t, rfl, ht⟩ ⟨hL', t', ht', hbad⟩
    have heq : t = t' := PlaneTree.toLocallyFinite_injective ht'.symm
    subst t'
    simp only [Set.mem_Iic] at ht
    simp only [Set.mem_Ici] at hbad
    omega
  have hadd := measureReal_union (μ := LocallyFinite.bienaymeLaw μ.toMeasure) hdisj
    ((measurableSet_finiteTreeEvent _).inter (measurableSet_finiteTreeEvent _))
    (h₁ := measure_ne_top _ _) (h₂ := measure_ne_top _ _)
  rw [hpartition] at hadd
  change ((LocallyFinite.bienaymeLaw μ.toMeasure) (LocallyFinite.leafCountEvent (n0 + 1))).toReal =
    ((LocallyFinite.bienaymeLaw μ.toMeasure)
      (LocallyFinite.leafCountEvent (n0 + 1) ∩ finiteTreeEvent fun t => t.maxDegree ∈ Set.Iic (k - 1))).toReal +
    ((LocallyFinite.bienaymeLaw μ.toMeasure)
      (LocallyFinite.leafCountEvent (n0 + 1) ∩ finiteTreeEvent fun t => t.maxDegree ∈ Set.Ici k)).toReal at hadd
  rw [hfullr, hgoodr] at hadd
  have hηtop : intWalk η (n0 + 1) {(-1 : ℤ)} ≠ ∞ :=
    ne_top_of_le_ne_top (measure_ne_top (intWalk ν (n0 + 1)) {(-1 : ℤ)})
      (intWalk_mono_aux hη (n0 + 1) {(-1 : ℤ)})
  rw [ENNReal.toReal_add hηtop (by finiteness)] at hwreal
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (div_nonneg hC.le (Real.sqrt_nonneg _))] at hwreal
  change (intWalk ν (n0 + 1) {-1}).toReal ≤ (intWalk η (n0 + 1) {-1}).toReal +
    ((n0 + 1 : ℕ) : ℝ) * ((C / Real.sqrt (n0 : ℕ)) * (δ Set.univ).toReal) at hwreal
  have hnpos : (0 : ℝ) < ((n0 + 1 : ℕ) : ℝ) := by positivity
  rw [div_eq_mul_inv]
  have hmain : (((n0 + 1 : ℕ) : ℝ))⁻¹ * (intWalk ν (n0 + 1) {-1}).toReal ≤
      (((n0 + 1 : ℕ) : ℝ))⁻¹ * (intWalk η (n0 + 1) {-1}).toReal +
        (C / Real.sqrt (n0 : ℕ)) * (δ Set.univ).toReal := by
    calc
      ((((n0 + 1 : ℕ) : ℝ))⁻¹ * (intWalk ν (n0 + 1) {-1}).toReal) ≤
          (((n0 + 1 : ℕ) : ℝ))⁻¹ * ((intWalk η (n0 + 1) {-1}).toReal +
            ((n0 + 1 : ℕ) : ℝ) * ((C / Real.sqrt (n0 : ℕ)) * (δ Set.univ).toReal)) := by
        exact mul_le_mul_of_nonneg_left hwreal (by positivity)
      _ = _ := by field_simp
  change ((LocallyFinite.bienaymeLaw μ.toMeasure)
    (LocallyFinite.leafCountEvent (n0 + 1) ∩ finiteTreeEvent fun t => t.maxDegree ∈ Set.Ici k)).toReal ≤
      (C / Real.sqrt (n0 : ℕ)) * (δ Set.univ).toReal
  dsimp only [ν, η] at hwreal hmain
  linarith

private theorem upperTail_real_le_one (μ : PMF ℕ) (k : ℕ) :
    (upperTail μ k).toReal ≤ 1 := by
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).2
  exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ

private theorem zero_add_upperTail_real_le_one (μ : PMF ℕ) (k : ℕ) :
    (μ 0).toReal + (upperTail μ (k + 1)).toReal ≤ 1 := by
  have hdisj : Disjoint ({0} : Set ℕ) (Set.Ici (k + 1)) := by
    exact Set.disjoint_left.mpr fun j hj0 hjk => by simp at hj0; subst j; simp at hjk
  have hm := measure_mono (μ := μ.toMeasure)
    (show {0} ∪ Set.Ici (k + 1) ⊆ Set.univ from Set.subset_univ _)
  rw [measure_union hdisj MeasurableSet.of_discrete, measure_univ,
    PMF.toMeasure_apply_singleton μ 0 (measurableSet_singleton 0)] at hm
  have h := (ENNReal.toReal_le_toReal
    (ENNReal.add_ne_top.mpr ⟨μ.apply_ne_top 0, measure_ne_top _ _⟩) ENNReal.one_ne_top).2 hm
  rw [ENNReal.toReal_add (μ.apply_ne_top 0) (measure_ne_top _ _), ENNReal.toReal_one] at h
  exact h

private theorem goodBlockStep_real_mass_le_one_sub (k : ℕ) :
    let μ := geometricTailCriticalOffspring
    let q := (upperTail μ (k + 1)).toReal
    (truncatedBlockStep μ k Set.univ).toReal ≤ 1 - q := by
  dsimp only
  let μ := geometricTailCriticalOffspring
  let a := (μ 0).toReal
  let q := (upperTail μ (k + 1)).toReal
  have ha : 0 < a := ENNReal.toReal_pos geometricTail_zero_ne_zero (μ.apply_ne_top 0)
  have hq1 : q ≤ 1 := upperTail_real_le_one μ (k + 1)
  have haq1 : a + q ≤ 1 := zero_add_upperTail_real_le_one μ k
  rw [goodBlockStep_real_mass]
  change a / (a + q) ≤ 1 - q
  have hden : 0 < a + q := add_pos_of_pos_of_nonneg ha ENNReal.toReal_nonneg
  rw [div_le_iff₀ hden]
  have hp : 0 ≤ q * (1 - (a + q)) :=
    mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr haq1)
  nlinarith

private theorem badBlockStep_real_mass_le (k : ℕ) :
    let μ := geometricTailCriticalOffspring
    let a := (μ 0).toReal
    let q := (upperTail μ (k + 1)).toReal
    (badBlockStep μ k Set.univ).toReal ≤ q / a := by
  dsimp only
  let μ := geometricTailCriticalOffspring
  let a := (μ 0).toReal
  let q := (upperTail μ (k + 1)).toReal
  have ha : 0 < a := ENNReal.toReal_pos geometricTail_zero_ne_zero (μ.apply_ne_top 0)
  have hden : 0 < a + q := add_pos_of_pos_of_nonneg ha ENNReal.toReal_nonneg
  rw [badBlockStep_real_mass]
  change q / (a + q) ≤ q / a
  apply (div_le_div_iff₀ hden ha).2
  gcongr
  simp
  exact ENNReal.toReal_nonneg

private theorem exists_leafProb_sqrt_lower :
    ∃ d : ℝ, 0 < d ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      d / ((n : ℝ) * Real.sqrt n) ≤ leafProb geometricTailCriticalOffspring n := by
  let μ := geometricTailCriticalOffspring
  let D := 2 * Real.sqrt (Real.pi * Real.sqrt 2)
  have hD : 0 < D := by dsimp [D]; positivity
  have hden : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(3 / 2 : ℝ)) / D ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    exact div_ne_zero (Real.rpow_pos_of_pos hn0 _).ne' hD.ne'
  have hratio := (isEquivalent_iff_tendsto_one hden).1 Lemma1_5.main
  have hev := hratio.eventually (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨(2 * D)⁻¹, by positivity, max N 1, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hr := hN n hnN
  have hdpos : 0 < (n : ℝ) ^ (-(3 / 2 : ℝ)) / D := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    exact div_pos (Real.rpow_pos_of_pos hn0 _) hD
  have hleaf : (n : ℝ) ^ (-(3 / 2 : ℝ)) / D / 2 ≤ leafProb μ n := by
    change (1 / 2 : ℝ) < leafProb μ n / ((n : ℝ) ^ (-(3 / 2 : ℝ)) / D) at hr
    rw [lt_div_iff₀ hdpos] at hr
    convert hr.le using 1; ring
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpow : (n : ℝ) ^ (-(3 / 2 : ℝ)) = ((n : ℝ) * Real.sqrt n)⁻¹ := by
    rw [Real.rpow_neg hn0.le]
    congr 1
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hn0,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  change leafProb μ n ≥ _
  have heq : (2 * D)⁻¹ / ((n : ℝ) * Real.sqrt n) =
      (n : ℝ) ^ (-(3 / 2 : ℝ)) / D / 2 := by
    rw [hpow]
    field_simp
  rw [heq]
  exact hleaf

private theorem lower_conditional_tail_bound {C d : ℝ} (hC : 0 < C) (hd : 0 < d)
    {N Nd : ℕ}
    (hlocal : ∀ r : ℕ, N ≤ r → ∀ z : ℤ,
      intWalkProb (blockStep geometricTailCriticalOffspring {0}) r z ≤ C / Real.sqrt r)
    (hden : ∀ r : ℕ, Nd ≤ r →
      d / ((r : ℝ) * Real.sqrt r) ≤ leafProb geometricTailCriticalOffspring r)
    {n k : ℕ} (hnN : 2 * N ≤ n) (hnD : Nd ≤ n) (hn2 : 2 ≤ n) :
    let μ := geometricTailCriticalOffspring
    ((LocallyFinite.bienaymeLaw μ.toMeasure)[|LocallyFinite.leafCountEvent n]).real
      (finiteTreeEvent fun t => t.maxDegree ∈ Set.Iic k) ≤
        (2 * C / d) * Real.exp (-(1 / 3 : ℝ) * (n : ℝ) * (upperTail μ (k + 1)).toReal) := by
  dsimp only
  let μ := geometricTailCriticalOffspring
  let m := n / 2
  let r := n - m
  let q := (upperTail μ (k + 1)).toReal
  let g := (truncatedBlockStep μ k Set.univ).toReal
  have hnum := good_numerator_bound hC hlocal hnN hn2 k
  change (LocallyFinite.bienaymeLaw μ.toMeasure).real
    (LocallyFinite.leafCountEvent n ∩ finiteTreeEvent fun t => t.maxDegree ∈ Set.Iic k) ≤
      (n : ℝ)⁻¹ * (C / Real.sqrt r) * g ^ m at hnum
  have hleaf := hden n hnD
  change d / ((n : ℝ) * Real.sqrt n) ≤ leafProb μ n at hleaf
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hden0 : 0 < d / ((n : ℝ) * Real.sqrt n) := by positivity
  have hq : 0 ≤ q := ENNReal.toReal_nonneg
  have hg : 0 ≤ g := ENNReal.toReal_nonneg
  have hgle : g ≤ 1 - q := goodBlockStep_real_mass_le_one_sub k
  have hq1 : q ≤ 1 := upperTail_real_le_one μ (k + 1)
  have hpow : g ^ m ≤ (1 - q) ^ m := pow_le_pow_left₀ hg hgle m
  have hexp : (1 - q) ^ m ≤ Real.exp (-((m : ℝ) * q)) :=
    BGW.Probability.one_sub_pow_le_exp hq1 m
  have hnr_nat : n ≤ 2 * r := by dsimp [r, m]; omega
  have hnr : (n : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hnr_nat
  have hsqrt : Real.sqrt n ≤ 2 * Real.sqrt r := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).1
    rw [mul_pow, Real.sq_sqrt hn0.le, Real.sq_sqrt hr0.le]
    nlinarith
  have hsqrtdiv : Real.sqrt n / Real.sqrt r ≤ 2 := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 hr0)]
    exact hsqrt
  have hcond := cond_real_eq_div_aux (LocallyFinite.bienaymeLaw μ.toMeasure)
    (s := LocallyFinite.leafCountEvent n)
    (A := finiteTreeEvent fun t => t.maxDegree ∈ Set.Iic k) (measurableSet_finiteTreeEvent _)
  rw [hcond]
  change (LocallyFinite.bienaymeLaw μ.toMeasure).real
    (LocallyFinite.leafCountEvent n ∩ finiteTreeEvent fun t => t.maxDegree ∈ Set.Iic k) /
      leafProb μ n ≤ _
  calc
    (LocallyFinite.bienaymeLaw μ.toMeasure).real
        (LocallyFinite.leafCountEvent n ∩ finiteTreeEvent fun t => t.maxDegree ∈ Set.Iic k) /
        leafProb μ n ≤
        (LocallyFinite.bienaymeLaw μ.toMeasure).real
          (LocallyFinite.leafCountEvent n ∩ finiteTreeEvent fun t => t.maxDegree ∈ Set.Iic k) /
          (d / ((n : ℝ) * Real.sqrt n)) :=
      div_le_div_of_nonneg_left measureReal_nonneg hden0 hleaf
    _ ≤ ((n : ℝ)⁻¹ * (C / Real.sqrt r) * g ^ m) /
        (d / ((n : ℝ) * Real.sqrt n)) :=
      div_le_div_of_nonneg_right hnum (show 0 ≤ d / ((n : ℝ) * Real.sqrt n) from le_of_lt hden0)
    _ = (C / d) * (Real.sqrt n / Real.sqrt r) * g ^ m := by
      field_simp
    _ ≤ (C / d) * 2 * g ^ m := by
      gcongr
    _ = (2 * C / d) * g ^ m := by ring
    _ ≤ (2 * C / d) * Real.exp (-((m : ℝ) * q)) := by
      exact mul_le_mul_of_nonneg_left (hpow.trans hexp) (by positivity)
    _ ≤ (2 * C / d) * Real.exp (-(1 / 3 : ℝ) * (n : ℝ) * q) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have hm : (n : ℝ) / 3 ≤ m := by
        have hnat : n ≤ 3 * m := by dsimp [m]; omega
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
        calc
          (n : ℝ) ≤ 3 * m := by exact_mod_cast hnat
          _ = m * 3 := by ring
      nlinarith

private theorem upper_conditional_tail_bound {C d : ℝ} (hC : 0 < C) (hd : 0 < d)
    {N Nd : ℕ}
    (hlocal : ∀ r : ℕ, N ≤ r → ∀ z : ℤ,
      intWalkProb (blockStep geometricTailCriticalOffspring {0}) r z ≤ C / Real.sqrt r)
    (hden : ∀ r : ℕ, Nd ≤ r →
      d / ((r : ℝ) * Real.sqrt r) ≤ leafProb geometricTailCriticalOffspring r)
    {n k : ℕ} (hnN : N + 1 ≤ n) (hnD : Nd ≤ n) (hn2 : 2 ≤ n) (hk : 1 ≤ k) :
    let μ := geometricTailCriticalOffspring
    let a := (μ 0).toReal
    ((LocallyFinite.bienaymeLaw μ.toMeasure)[|LocallyFinite.leafCountEvent n]).real
      (finiteTreeEvent fun t => t.maxDegree ∈ Set.Ici k) ≤
        (2 * C / (d * a)) * (n : ℝ) * (upperTail μ k).toReal := by
  dsimp only
  let μ := geometricTailCriticalOffspring
  let a := (μ 0).toReal
  let q := (upperTail μ k).toReal
  let b := (badBlockStep μ (k - 1) Set.univ).toReal
  have ha : 0 < a := ENNReal.toReal_pos geometricTail_zero_ne_zero (μ.apply_ne_top 0)
  have hq : 0 ≤ q := ENNReal.toReal_nonneg
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  have hble : b ≤ q / a := by
    have h := badBlockStep_real_mass_le (k - 1)
    change b ≤ (upperTail μ (k - 1 + 1)).toReal / a at h
    rwa [Nat.sub_add_cancel hk] at h
  have hnum := bad_numerator_bound hC hlocal hnN hn2 hk
  change (LocallyFinite.bienaymeLaw μ.toMeasure).real
    (LocallyFinite.leafCountEvent n ∩ finiteTreeEvent fun t => t.maxDegree ∈ Set.Ici k) ≤
      (C / Real.sqrt (n - 1 : ℕ)) * b at hnum
  have hleaf := hden n hnD
  change d / ((n : ℝ) * Real.sqrt n) ≤ leafProb μ n at hleaf
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn10 : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hden0 : 0 < d / ((n : ℝ) * Real.sqrt n) := by positivity
  have hnr_nat : n ≤ 4 * (n - 1) := by omega
  have hnr : (n : ℝ) ≤ 4 * (n - 1 : ℕ) := by exact_mod_cast hnr_nat
  have hsqrt : Real.sqrt n ≤ 2 * Real.sqrt (n - 1 : ℕ) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).1
    rw [mul_pow, Real.sq_sqrt hn0.le, Real.sq_sqrt hn10.le]
    nlinarith
  have hsqrtdiv : Real.sqrt n / Real.sqrt (n - 1 : ℕ) ≤ 2 := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 hn10)]
    exact hsqrt
  have hcond := cond_real_eq_div_aux (LocallyFinite.bienaymeLaw μ.toMeasure)
    (s := LocallyFinite.leafCountEvent n)
    (A := finiteTreeEvent fun t => t.maxDegree ∈ Set.Ici k) (measurableSet_finiteTreeEvent _)
  rw [hcond]
  change (LocallyFinite.bienaymeLaw μ.toMeasure).real
    (LocallyFinite.leafCountEvent n ∩ finiteTreeEvent fun t => t.maxDegree ∈ Set.Ici k) /
      leafProb μ n ≤ _
  calc
    (LocallyFinite.bienaymeLaw μ.toMeasure).real
        (LocallyFinite.leafCountEvent n ∩ finiteTreeEvent fun t => t.maxDegree ∈ Set.Ici k) /
        leafProb μ n ≤
        (LocallyFinite.bienaymeLaw μ.toMeasure).real
          (LocallyFinite.leafCountEvent n ∩ finiteTreeEvent fun t => t.maxDegree ∈ Set.Ici k) /
          (d / ((n : ℝ) * Real.sqrt n)) :=
      div_le_div_of_nonneg_left measureReal_nonneg hden0 hleaf
    _ ≤ ((C / Real.sqrt (n - 1 : ℕ)) * b) / (d / ((n : ℝ) * Real.sqrt n)) :=
      div_le_div_of_nonneg_right hnum (show 0 ≤ d / ((n : ℝ) * Real.sqrt n) from le_of_lt hden0)
    _ = (C / d) * (Real.sqrt n / Real.sqrt (n - 1 : ℕ)) * (n : ℝ) * b := by
      field_simp
    _ ≤ (C / d) * 2 * (n : ℝ) * b := by
      gcongr
    _ = (2 * C / d) * (n : ℝ) * b := by ring
    _ ≤ (2 * C / d) * (n : ℝ) * (q / a) := by
      gcongr
    _ = (2 * C / (d * a)) * (n : ℝ) * q := by
      field_simp

private def centerLog (n : ℕ) : ℝ := Real.logb (2 + Real.sqrt 2) n

private def correctionLog (n : ℕ) : ℝ := Real.logb (2 + Real.sqrt 2) (centerLog n)

private def lowerWindow (c : ℝ) (n : ℕ) : ℝ := centerLog n - c * correctionLog n

private def upperWindow (c : ℝ) (n : ℕ) : ℝ := centerLog n + c * correctionLog n

private def lowerThreshold (c : ℝ) (n : ℕ) : ℕ := ⌈lowerWindow c n⌉₊ - 2

private def upperThreshold (c : ℝ) (n : ℕ) : ℕ := ⌈upperWindow c n - 1⌉₊

private theorem log_beta_pos : 0 < Real.log (2 + Real.sqrt 2) :=
  Real.log_pos one_lt_beta

private theorem tendsto_centerLog : Tendsto centerLog atTop atTop := by
  exact (Real.tendsto_logb_atTop one_lt_beta).comp tendsto_natCast_atTop_atTop

private theorem tendsto_correctionLog : Tendsto correctionLog atTop atTop := by
  exact (Real.tendsto_logb_atTop one_lt_beta).comp tendsto_centerLog

private theorem little_correction (c : ℝ) :
    (fun n => c * correctionLog n) =o[atTop] centerLog := by
  have h := Real.isLittleO_log_id_atTop.comp_tendsto tendsto_centerLog
  have h' := h.const_mul_left (c / Real.log (2 + Real.sqrt 2))
  have heq : (fun n => c * correctionLog n) =
      (fun n => (c / Real.log (2 + Real.sqrt 2)) * Real.log (centerLog n)) := by
    funext n
    simp only [correctionLog, Real.logb]
    ring
  rw [heq]
  simpa only [Function.comp_def, id_eq] using h'

private theorem tendsto_lowerWindow {c : ℝ} (_hc : 0 < c) :
    Tendsto (lowerWindow c) atTop atTop := by
  have hsmall := (little_correction c).bound (show 0 < (1 : ℝ) / 2 by norm_num)
  have hpos := tendsto_centerLog.eventually_gt_atTop 0
  have hbound : ∀ᶠ n in atTop, centerLog n / 2 ≤ lowerWindow c n := by
    filter_upwards [hsmall, hpos] with n hn hp
    have habs := hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp] at habs
    have habs' : |c * correctionLog n| ≤ centerLog n / 2 := by
      convert habs using 1; ring
    have htwo := (abs_le.mp habs').2
    dsimp [lowerWindow]
    linarith
  exact tendsto_atTop_mono' atTop hbound (tendsto_centerLog.atTop_div_const (by norm_num))

private theorem tendsto_upperWindow {c : ℝ} (_hc : 0 < c) :
    Tendsto (upperWindow c) atTop atTop := by
  have hsmall := (little_correction c).bound (show 0 < (1 : ℝ) / 2 by norm_num)
  have hpos := tendsto_centerLog.eventually_gt_atTop 0
  have hbound : ∀ᶠ n in atTop, centerLog n / 2 ≤ upperWindow c n := by
    filter_upwards [hsmall, hpos] with n hn hp
    have habs := hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp] at habs
    have habs' : |c * correctionLog n| ≤ centerLog n / 2 := by
      convert habs using 1; ring
    have htwo := (abs_le.mp habs').1
    dsimp [upperWindow]
    linarith
  exact tendsto_atTop_mono' atTop hbound (tendsto_centerLog.atTop_div_const (by norm_num))

private theorem eventually_thresholds_ge_two {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in atTop, 2 ≤ lowerThreshold c n ∧ 2 ≤ upperThreshold c n := by
  have hl := (tendsto_lowerWindow hc).eventually_ge_atTop 4
  have hu := (tendsto_upperWindow hc).eventually_ge_atTop 4
  filter_upwards [hl, hu] with n hln hun
  have hcl : 4 ≤ ⌈lowerWindow c n⌉₊ := by
    rw [← Nat.cast_le (α := ℝ)]
    exact hln.trans (Nat.le_ceil _)
  have hcu : 2 ≤ ⌈upperWindow c n - 1⌉₊ := by
    rw [← Nat.cast_le (α := ℝ)]
    exact (by linarith : (2 : ℝ) ≤ upperWindow c n - 1).trans (Nat.le_ceil _)
  exact ⟨by dsimp [lowerThreshold]; omega, hcu⟩

private theorem log_center_eq (n : ℕ) :
    Real.log n = Real.log (2 + Real.sqrt 2) * centerLog n := by
  simp only [centerLog, Real.logb]
  field_simp [log_beta_pos.ne']

private theorem tendsto_product_of_log_atTop {x : ℕ → ℝ}
    (hx : ∀ᶠ n in atTop, 0 < x n)
    (hlog : Tendsto (fun n => Real.log (x n)) atTop atTop) :
    Tendsto x atTop atTop := by
  have h := Real.tendsto_exp_atTop.comp hlog
  apply h.congr'
  filter_upwards [hx] with n hn
  exact Real.exp_log hn

private theorem tendsto_product_of_log_atBot {x : ℕ → ℝ}
    (hx : ∀ᶠ n in atTop, 0 < x n)
    (hlog : Tendsto (fun n => Real.log (x n)) atTop atBot) :
    Tendsto x atTop (𝓝 0) := by
  have h := Real.tendsto_exp_atBot.comp hlog
  apply h.congr'
  filter_upwards [hx] with n hn
  exact Real.exp_log hn

private theorem tendsto_lower_geometric_product {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (n : ℝ) * geometricTailCriticalParam ^ lowerThreshold c n)
      atTop atTop := by
  let r := geometricTailCriticalParam
  have hr : 0 < r := geometricTailCriticalParam_mem.1
  have hthreshold := eventually_thresholds_ge_two hc
  have hwindow := (tendsto_lowerWindow hc).eventually_ge_atTop 0
  have hlogbound : ∀ᶠ n in atTop, Real.log (2 + Real.sqrt 2) * (c * correctionLog n + 1) ≤
      Real.log ((n : ℝ) * r ^ lowerThreshold c n) := by
    filter_upwards [hthreshold, hwindow, eventually_ge_atTop 1] with n hkn hwn hn
    have hk2 := hkn.1
    have hc4 : 4 ≤ ⌈lowerWindow c n⌉₊ := by
      dsimp [lowerThreshold] at hk2
      omega
    have hkcast : (lowerThreshold c n : ℝ) = (⌈lowerWindow c n⌉₊ : ℝ) - 2 := by
      rw [lowerThreshold, Nat.cast_sub (by omega)]
      norm_num
    have hceil : (lowerThreshold c n : ℝ) < lowerWindow c n - 1 := by
      rw [hkcast]
      have h := Nat.ceil_lt_add_one hwn
      linarith
    rw [Real.log_mul (by exact_mod_cast (by omega : n ≠ 0)) (pow_ne_zero _ hr.ne'),
      Real.log_pow, log_criticalParam, log_center_eq]
    have hineq : c * correctionLog n + 1 ≤ centerLog n - (lowerThreshold c n : ℝ) := by
      dsimp [lowerWindow] at hceil ⊢
      linarith
    calc
      Real.log (2 + Real.sqrt 2) * (c * correctionLog n + 1)
          ≤ Real.log (2 + Real.sqrt 2) * (centerLog n - (lowerThreshold c n : ℝ)) :=
        mul_le_mul_of_nonneg_left hineq log_beta_pos.le
      _ = Real.log (2 + Real.sqrt 2) * centerLog n +
          (lowerThreshold c n : ℝ) * -Real.log (2 + Real.sqrt 2) := by ring
  have hcorr : Tendsto (fun n => c * correctionLog n + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 (tendsto_correctionLog.const_mul_atTop hc)
  have hbase : Tendsto (fun n => Real.log (2 + Real.sqrt 2) *
      (c * correctionLog n + 1)) atTop atTop := hcorr.const_mul_atTop log_beta_pos
  have hlog := tendsto_atTop_mono' atTop hlogbound hbase
  apply tendsto_product_of_log_atTop _ hlog
  filter_upwards [eventually_ge_atTop 1] with n hn
  positivity

private theorem tendsto_upper_geometric_product {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (n : ℝ) * geometricTailCriticalParam ^ (upperThreshold c n - 1))
      atTop (𝓝 0) := by
  let r := geometricTailCriticalParam
  have hr : 0 < r := geometricTailCriticalParam_mem.1
  have hthreshold := eventually_thresholds_ge_two hc
  have hwindow := (tendsto_upperWindow hc).eventually_ge_atTop 1
  have hlogbound : ∀ᶠ n : ℕ in atTop, Real.log ((n : ℝ) * r ^ (upperThreshold c n - 1)) ≤
      Real.log (2 + Real.sqrt 2) * (-c * correctionLog n + 2) := by
    filter_upwards [hthreshold, hwindow, eventually_ge_atTop 1] with n hkn hwn hn
    have hk2 := hkn.2
    have hkcast : ((upperThreshold c n - 1 : ℕ) : ℝ) = (upperThreshold c n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    have hnonneg : 0 ≤ upperWindow c n - 1 := by linarith
    have hceil : upperWindow c n - 2 ≤ ((upperThreshold c n - 1 : ℕ) : ℝ) := by
      rw [hkcast]
      have h := Nat.le_ceil (upperWindow c n - 1)
      dsimp [upperThreshold]
      linarith
    rw [Real.log_mul (by exact_mod_cast (by omega : n ≠ 0)) (pow_ne_zero _ hr.ne'),
      Real.log_pow, log_criticalParam, log_center_eq]
    have hineq : centerLog n - ((upperThreshold c n - 1 : ℕ) : ℝ) ≤
        -c * correctionLog n + 2 := by
      dsimp [upperWindow] at hceil ⊢
      linarith
    calc
      Real.log (2 + Real.sqrt 2) * centerLog n +
          ((upperThreshold c n - 1 : ℕ) : ℝ) * -Real.log (2 + Real.sqrt 2) =
          Real.log (2 + Real.sqrt 2) *
            (centerLog n - ((upperThreshold c n - 1 : ℕ) : ℝ)) := by ring
      _ ≤ Real.log (2 + Real.sqrt 2) * (-c * correctionLog n + 2) :=
        mul_le_mul_of_nonneg_left hineq log_beta_pos.le
  have hneg : Tendsto (fun n => -(c * correctionLog n)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_correctionLog.const_mul_atTop hc)
  have hcorr : Tendsto (fun n => -c * correctionLog n + 2) atTop atBot := by
    convert tendsto_atBot_add_const_right atTop 2 hneg using 1; ring_nf
  have hbase : Tendsto (fun n => Real.log (2 + Real.sqrt 2) *
      (-c * correctionLog n + 2)) atTop atBot := hcorr.const_mul_atBot log_beta_pos
  have hlog := tendsto_atBot_mono' atTop hlogbound hbase
  apply tendsto_product_of_log_atBot _ hlog
  filter_upwards [eventually_ge_atTop 1] with n hn
  positivity


private theorem tendsto_lower_treeTail_of_direct {c C₁ C₂ : ℝ} (hc : 0 < c)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (N : ℕ)
    (hb : ∀ n k : ℕ, N ≤ n → 1 ≤ k →
      ((LocallyFinite.bienaymeLaw geometricTailCriticalOffspring.toMeasure)[|
          LocallyFinite.leafCountEvent n]).real
          (finiteTreeEvent fun t => t.maxDegree ∈ Set.Iic k) ≤
        C₁ * Real.exp (-C₂ * (n : ℝ) *
          (upperTail geometricTailCriticalOffspring (k + 1)).toReal) ∧
      ((LocallyFinite.bienaymeLaw geometricTailCriticalOffspring.toMeasure)[|
          LocallyFinite.leafCountEvent n]).real
          (finiteTreeEvent fun t => t.maxDegree ∈ Set.Ici k) ≤
        C₁ * (n : ℝ) * (upperTail geometricTailCriticalOffspring k).toReal) :
    Tendsto (fun n : ℕ =>
      ((LocallyFinite.bienaymeLaw geometricTailCriticalOffspring.toMeasure)[|
          LocallyFinite.leafCountEvent n]).real
        (finiteTreeEvent fun t => t.maxDegree ∈ Set.Iic (lowerThreshold c n))) atTop (𝓝 0) := by
  have hx := (tendsto_lower_geometric_product hc).const_mul_atTop hC₂
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp hx
  have he' := he.const_mul C₁
  simp only [mul_zero] at he'
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ he'
  have hth := eventually_thresholds_ge_two hc
  filter_upwards [hth, eventually_ge_atTop N] with n hkn hnN
  have hk : 1 ≤ lowerThreshold c n := by omega
  have htail := geometricTail_upperTail_ge_atom hk
  have hbound := (hb n (lowerThreshold c n) hnN hk).1
  refine hbound.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₁.le)
  have hprod : C₂ * ((n : ℝ) * geometricTailCriticalParam ^ lowerThreshold c n) ≤
      C₂ * ((n : ℝ) * (upperTail geometricTailCriticalOffspring
        (lowerThreshold c n + 1)).toReal) := by
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg n)) hC₂.le
  calc
    -C₂ * (n : ℝ) * (upperTail geometricTailCriticalOffspring
        (lowerThreshold c n + 1)).toReal =
        -(C₂ * ((n : ℝ) * (upperTail geometricTailCriticalOffspring
          (lowerThreshold c n + 1)).toReal)) := by ring
    _ ≤ -(C₂ * ((n : ℝ) * geometricTailCriticalParam ^ lowerThreshold c n)) :=
      neg_le_neg hprod
    _ = -(fun x : ℕ => C₂ * ((x : ℝ) * geometricTailCriticalParam ^ lowerThreshold c x)) n := by ring

private theorem tendsto_upper_treeTail_of_direct {c C₁ C₂ : ℝ} (hc : 0 < c)
    (_hC₁ : 0 < C₁) (_hC₂ : 0 < C₂) (N : ℕ)
    (hb : ∀ n k : ℕ, N ≤ n → 1 ≤ k →
      ((LocallyFinite.bienaymeLaw geometricTailCriticalOffspring.toMeasure)[|
          LocallyFinite.leafCountEvent n]).real
          (finiteTreeEvent fun t => t.maxDegree ∈ Set.Iic k) ≤
        C₁ * Real.exp (-C₂ * (n : ℝ) *
          (upperTail geometricTailCriticalOffspring (k + 1)).toReal) ∧
      ((LocallyFinite.bienaymeLaw geometricTailCriticalOffspring.toMeasure)[|
          LocallyFinite.leafCountEvent n]).real
          (finiteTreeEvent fun t => t.maxDegree ∈ Set.Ici k) ≤
        C₁ * (n : ℝ) * (upperTail geometricTailCriticalOffspring k).toReal) :
    Tendsto (fun n : ℕ =>
      ((LocallyFinite.bienaymeLaw geometricTailCriticalOffspring.toMeasure)[|
          LocallyFinite.leafCountEvent n]).real
        (finiteTreeEvent fun t => t.maxDegree ∈ Set.Ici (upperThreshold c n))) atTop (𝓝 0) := by
  have hy := tendsto_upper_geometric_product hc
  have hy' := hy.const_mul (C₁ * (1 - geometricTailCriticalParam)⁻¹)
  simp only [mul_zero] at hy'
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ hy'
  have hth := eventually_thresholds_ge_two hc
  filter_upwards [hth, eventually_ge_atTop N] with n hkn hnN
  have hk : 1 ≤ upperThreshold c n := by omega
  have hk2 : 2 ≤ upperThreshold c n := hkn.2
  have hbound := (hb n (upperThreshold c n) hnN hk).2
  refine hbound.trans_eq ?_
  rw [geometricTail_upperTail_toReal hk2]
  ring

private theorem dissection_lower_le_treeTail {c : ℝ} {n : ℕ} (hn : 2 ≤ n) :
    (uniformDissectionPMF n).toOuterMeasure {D | (maxFaceDegree D : ℝ) < lowerWindow c n} ≤
      (LocallyFinite.bienaymeLaw geometricTailCriticalOffspring.toMeasure)[|
          LocallyFinite.leafCountEvent n]
        (finiteTreeEvent fun t => t.maxDegree ∈ Set.Iic (lowerThreshold c n)) := by
  have hsub : {D : PolygonDissection n | (maxFaceDegree D : ℝ) < lowerWindow c n} ⊆
      (fun D => (dualTree hn D).toLocallyFinite) ⁻¹'
        (finiteTreeEvent fun t => t.maxDegree ∈ Set.Iic (lowerThreshold c n)) := by
    intro D hD
    have heq := maxFaceDegree_eq_maxDegree_add_one hn D
    have hdceil : maxFaceDegree D < ⌈lowerWindow c n⌉₊ := by
      rw [← Nat.cast_lt (α := ℝ)]
      exact hD.trans_le (Nat.le_ceil _)
    refine ⟨dualTree hn D, rfl, ?_⟩
    change (dualTree hn D).maxDegree ≤ lowerThreshold c n
    dsimp [lowerThreshold]
    omega
  have hset : {D : PolygonDissection n | (maxFaceDegree D : ℝ) < lowerWindow c n} ⊆
      (fun D => (dualTree hn D).toLocallyFinite) ⁻¹'
        (PlaneTree.toLocallyFinite '' {t | t.maxDegree ∈ Set.Iic (lowerThreshold c n)}) := by
    simpa only [finiteTreeEvent_eq_image] using hsub
  rw [finiteTreeEvent_eq_image]
  calc
    (uniformDissectionPMF n).toOuterMeasure _ ≤
        ((uniformDissectionPMF n).map fun D => (dualTree hn D).toLocallyFinite).toMeasure _ := by
      rw [PMF.toMeasure_apply_eq_toOuterMeasure, PMF.toOuterMeasure_map_apply]
      exact measure_mono hset
    _ = _ := by
      change ((uniformDissectionPMF n).map fun D =>
        (dualLeafTree hn D).1.toLocallyFinite).toMeasure _ = _
      simpa only [geometricTailCriticalOffspring] using congrArg
        (fun M : Measure LocallyFinite.Tree => M
          (PlaneTree.toLocallyFinite '' {t | t.maxDegree ∈ Set.Iic (lowerThreshold c n)}))
        (map_uniformDissectionPMF_toMeasure_eq_cond_geometricTailOffspring
          geometricTailCriticalParam_mem hn)

private theorem dissection_upper_le_treeTail {c : ℝ} {n : ℕ} (hn : 2 ≤ n) :
    (uniformDissectionPMF n).toOuterMeasure {D | upperWindow c n < maxFaceDegree D} ≤
      (LocallyFinite.bienaymeLaw geometricTailCriticalOffspring.toMeasure)[|
          LocallyFinite.leafCountEvent n]
        (finiteTreeEvent fun t => t.maxDegree ∈ Set.Ici (upperThreshold c n)) := by
  have hsub : {D : PolygonDissection n | upperWindow c n < maxFaceDegree D} ⊆
      (fun D => (dualTree hn D).toLocallyFinite) ⁻¹'
        (finiteTreeEvent fun t => t.maxDegree ∈ Set.Ici (upperThreshold c n)) := by
    intro D hD
    have heq := maxFaceDegree_eq_maxDegree_add_one hn D
    refine ⟨dualTree hn D, rfl, ?_⟩
    change upperWindow c n < (maxFaceDegree D : ℝ) at hD
    change upperThreshold c n ≤ (dualTree hn D).maxDegree
    apply Nat.ceil_le.mpr
    rw [heq] at hD
    push_cast at hD
    exact (by linarith : upperWindow c n - 1 ≤ ((dualTree hn D).maxDegree : ℝ))
  have hset : {D : PolygonDissection n | upperWindow c n < maxFaceDegree D} ⊆
      (fun D => (dualTree hn D).toLocallyFinite) ⁻¹'
        (PlaneTree.toLocallyFinite '' {t | t.maxDegree ∈ Set.Ici (upperThreshold c n)}) := by
    simpa only [finiteTreeEvent_eq_image] using hsub
  rw [finiteTreeEvent_eq_image]
  calc
    (uniformDissectionPMF n).toOuterMeasure _ ≤
        ((uniformDissectionPMF n).map fun D => (dualTree hn D).toLocallyFinite).toMeasure _ := by
      rw [PMF.toMeasure_apply_eq_toOuterMeasure, PMF.toOuterMeasure_map_apply]
      exact measure_mono hset
    _ = _ := by
      change ((uniformDissectionPMF n).map fun D =>
        (dualLeafTree hn D).1.toLocallyFinite).toMeasure _ = _
      simpa only [geometricTailCriticalOffspring] using congrArg
        (fun M : Measure LocallyFinite.Tree => M
          (PlaneTree.toLocallyFinite '' {t | t.maxDegree ∈ Set.Ici (upperThreshold c n)}))
        (map_uniformDissectionPMF_toMeasure_eq_cond_geometricTailOffspring
          geometricTailCriticalParam_mem hn)

private theorem tendsto_dissection_lowerTail_of_direct {c C₁ C₂ : ℝ} (hc : 0 < c)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (N : ℕ)
    (hb : ∀ n k : ℕ, N ≤ n → 1 ≤ k →
      ((LocallyFinite.bienaymeLaw geometricTailCriticalOffspring.toMeasure)[|
          LocallyFinite.leafCountEvent n]).real
          (finiteTreeEvent fun t => t.maxDegree ∈ Set.Iic k) ≤
        C₁ * Real.exp (-C₂ * (n : ℝ) *
          (upperTail geometricTailCriticalOffspring (k + 1)).toReal) ∧
      ((LocallyFinite.bienaymeLaw geometricTailCriticalOffspring.toMeasure)[|
          LocallyFinite.leafCountEvent n]).real
          (finiteTreeEvent fun t => t.maxDegree ∈ Set.Ici k) ≤
        C₁ * (n : ℝ) * (upperTail geometricTailCriticalOffspring k).toReal) :
    Tendsto (fun n : ℕ => ((uniformDissectionPMF n).toOuterMeasure
      {D | (maxFaceDegree D : ℝ) < lowerWindow c n}).toReal) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) _
    (tendsto_lower_treeTail_of_direct hc hC₁ hC₂ N hb)
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact ENNReal.toReal_mono (measure_ne_top _ _) (dissection_lower_le_treeTail hn)

private theorem tendsto_dissection_upperTail_of_direct {c C₁ C₂ : ℝ} (hc : 0 < c)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (N : ℕ)
    (hb : ∀ n k : ℕ, N ≤ n → 1 ≤ k →
      ((LocallyFinite.bienaymeLaw geometricTailCriticalOffspring.toMeasure)[|
          LocallyFinite.leafCountEvent n]).real
          (finiteTreeEvent fun t => t.maxDegree ∈ Set.Iic k) ≤
        C₁ * Real.exp (-C₂ * (n : ℝ) *
          (upperTail geometricTailCriticalOffspring (k + 1)).toReal) ∧
      ((LocallyFinite.bienaymeLaw geometricTailCriticalOffspring.toMeasure)[|
          LocallyFinite.leafCountEvent n]).real
          (finiteTreeEvent fun t => t.maxDegree ∈ Set.Ici k) ≤
        C₁ * (n : ℝ) * (upperTail geometricTailCriticalOffspring k).toReal) :
    Tendsto (fun n : ℕ => ((uniformDissectionPMF n).toOuterMeasure
      {D | upperWindow c n < maxFaceDegree D}).toReal) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) _
    (tendsto_upper_treeTail_of_direct hc hC₁ hC₂ N hb)
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact ENNReal.toReal_mono (measure_ne_top _ _) (dissection_upper_le_treeTail hn)


private theorem exists_direct_leafMaxDegree_tail_bounds :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∃ N : ℕ, ∀ n k : ℕ, N ≤ n → 1 ≤ k →
      ((LocallyFinite.bienaymeLaw geometricTailCriticalOffspring.toMeasure)[|
          LocallyFinite.leafCountEvent n]).real
          (finiteTreeEvent fun t => t.maxDegree ∈ Set.Iic k) ≤
        C₁ * Real.exp (-C₂ * (n : ℝ) *
          (upperTail geometricTailCriticalOffspring (k + 1)).toReal) ∧
      ((LocallyFinite.bienaymeLaw geometricTailCriticalOffspring.toMeasure)[|
          LocallyFinite.leafCountEvent n]).real
          (finiteTreeEvent fun t => t.maxDegree ∈ Set.Ici k) ≤
        C₁ * (n : ℝ) * (upperTail geometricTailCriticalOffspring k).toReal := by
  obtain ⟨C, hC, N, hlocal⟩ := blockWalk_local_sqrt_bound
  obtain ⟨d, hd, Nd, hden⟩ := exists_leafProb_sqrt_lower
  let a := (geometricTailCriticalOffspring 0).toReal
  have ha : 0 < a := ENNReal.toReal_pos geometricTail_zero_ne_zero
    (geometricTailCriticalOffspring.apply_ne_top 0)
  let C₁ := max 1 (max (2 * C / d) (2 * C / (d * a)))
  let C₂ : ℝ := 1 / 3
  have hC₁ : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC₂ : 0 < C₂ := by norm_num [C₂]
  refine ⟨C₁, C₂, hC₁, hC₂, max (2 * N) (max (N + 1) (max Nd 2)),
    fun n k hn hk => ?_⟩
  have hnN : 2 * N ≤ n := le_trans (le_max_left _ _) hn
  have hnN1 : N + 1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hnD : Nd ≤ n := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  constructor
  · have hlow := lower_conditional_tail_bound hC hd hlocal hden hnN hnD hn2 (k := k)
    have hlowC : 2 * C / d ≤ C₁ :=
      (le_max_left _ _).trans (le_max_right _ _)
    apply hlow.trans
    gcongr
  · have hhigh := upper_conditional_tail_bound hC hd hlocal hden hnN1 hnD hn2 hk
    have hhighC : 2 * C / (d * a) ≤ C₁ :=
      (le_max_right _ _).trans (le_max_right _ _)
    apply hhigh.trans
    gcongr

/-- Proposition 3.5, conditionally on the two uniform maximum-degree tail bounds for the
leaf-conditioned tree. These are the exact remaining probabilistic inputs. -/
theorem main_of {c C₁ C₂ : ℝ} (hc : 0 < c) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (N : ℕ)
    (hb : ∀ n k : ℕ, N ≤ n → 1 ≤ k →
      ((LocallyFinite.bienaymeLaw geometricTailCriticalOffspring.toMeasure)[|
          LocallyFinite.leafCountEvent n]).real
          (finiteTreeEvent fun t => t.maxDegree ∈ Set.Iic k) ≤
        C₁ * Real.exp (-C₂ * (n : ℝ) *
          (upperTail geometricTailCriticalOffspring (k + 1)).toReal) ∧
      ((LocallyFinite.bienaymeLaw geometricTailCriticalOffspring.toMeasure)[|
          LocallyFinite.leafCountEvent n]).real
          (finiteTreeEvent fun t => t.maxDegree ∈ Set.Ici k) ≤
        C₁ * (n : ℝ) * (upperTail geometricTailCriticalOffspring k).toReal) :
    Tendsto (fun n : ℕ => ((uniformDissectionPMF n).toOuterMeasure
      {D | Real.logb (2 + Real.sqrt 2) n -
            c * Real.logb (2 + Real.sqrt 2) (Real.logb (2 + Real.sqrt 2) n) ≤ maxFaceDegree D ∧
          (maxFaceDegree D : ℝ) ≤ Real.logb (2 + Real.sqrt 2) n +
            c * Real.logb (2 + Real.sqrt 2) (Real.logb (2 + Real.sqrt 2) n)}).toReal)
      atTop (𝓝 1) := by
  let lo : (n : ℕ) → Set (PolygonDissection n) := fun n =>
    {D | (maxFaceDegree D : ℝ) < lowerWindow c n}
  let hi : (n : ℕ) → Set (PolygonDissection n) := fun n =>
    {D | upperWindow c n < maxFaceDegree D}
  let good : (n : ℕ) → Set (PolygonDissection n) := fun n =>
    {D | lowerWindow c n ≤ maxFaceDegree D ∧ (maxFaceDegree D : ℝ) ≤ upperWindow c n}
  have hlo := tendsto_dissection_lowerTail_of_direct hc hC₁ hC₂ N hb
  have hhi := tendsto_dissection_upperTail_of_direct hc hC₁ hC₂ N hb
  have hun : Tendsto (fun n : ℕ => ((uniformDissectionPMF n).toOuterMeasure
      (lo n ∪ hi n)).toReal) atTop (𝓝 0) := by
    have hsum := hlo.add hhi
    simp only [add_zero] at hsum
    apply squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) _ hsum
    filter_upwards [] with n
    let : MeasurableSpace (PolygonDissection n) := ⊤
    simp only [← PMF.toMeasure_apply_eq_toOuterMeasure]
    change (uniformDissectionPMF n).toMeasure.real (lo n ∪ hi n) ≤
      (uniformDissectionPMF n).toMeasure.real (lo n) +
        (uniformDissectionPMF n).toMeasure.real (hi n)
    exact measureReal_union_le _ _
  have hgood (n : ℕ) : good n = (lo n ∪ hi n)ᶜ := by
    ext D
    simp only [good, lo, hi, Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff,
      not_or, not_lt]
  have hlim : Tendsto (fun n : ℕ => (1 : ℝ) -
      ((uniformDissectionPMF n).toOuterMeasure (lo n ∪ hi n)).toReal)
      atTop (𝓝 ((1 : ℝ) - 0)) := tendsto_const_nhds.sub hun
  simp only [sub_zero] at hlim
  change Tendsto (fun n : ℕ => ((uniformDissectionPMF n).toOuterMeasure (good n)).toReal)
    atTop (𝓝 1)
  apply hlim.congr'
  filter_upwards [] with n
  let : MeasurableSpace (PolygonDissection n) := ⊤
  simp only [← PMF.toMeasure_apply_eq_toOuterMeasure]
  change (1 : ℝ) - (uniformDissectionPMF n).toMeasure.real (lo n ∪ hi n) =
    (uniformDissectionPMF n).toMeasure.real (good n)
  rw [hgood n, measureReal_compl (Set.to_countable _).measurableSet, probReal_univ]



theorem main {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => ((uniformDissectionPMF n).toOuterMeasure
      {D | Real.logb (2 + Real.sqrt 2) n -
            c * Real.logb (2 + Real.sqrt 2) (Real.logb (2 + Real.sqrt 2) n) ≤ maxFaceDegree D ∧
          (maxFaceDegree D : ℝ) ≤ Real.logb (2 + Real.sqrt 2) n +
            c * Real.logb (2 + Real.sqrt 2) (Real.logb (2 + Real.sqrt 2) n)}).toReal)
      atTop (𝓝 1) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, N, hb⟩ := exists_direct_leafMaxDegree_tail_bounds
  exact main_of hc hC₁ hC₂ N hb

end

end NoncrossingConfigurations.Proofs.Numbered.Proposition3_5
