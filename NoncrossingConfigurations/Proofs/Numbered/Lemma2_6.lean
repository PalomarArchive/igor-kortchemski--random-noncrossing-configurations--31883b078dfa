module

public import NoncrossingConfigurations.Defs
public import BGW.Tree.AttachedForestHeight

/-!
# Proof of Lemma 2.6

Helper declarations for the proof of Lemma 2.6. The statement itself is frozen in
`NoncrossingConfigurations.Statements` (`NoncrossingConfigurations.lemma_2_6`), whose proof refers to
the declarations of this module.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set Asymptotics ProbabilityTheory
open BGW BGW.Laminations BGW.Combinatorics.Dissection BGW.Combinatorics.NonCrossingTree
open BGW.StableTrees.LeafConditioning (toPlaneTree)
open BGW.LocallyFinite BGW.StableTrees BGW.Skorokhod
open scoped ENNReal NNReal BigOperators

namespace NoncrossingConfigurations.Proofs.Numbered.Lemma2_6

noncomputable section

attribute [local instance] planeTreeMeasurableSpace
attribute [local instance] noncrossingTreeMeasurableSpace
  noncrossingTreeDiscreteMeasurableSpace

/-- Copied from random-trees-lean, BGW/Laminations/RootModifiedResidualWalkAuxFirstMaximum.lean (private there). -/
private noncomputable def rootWeight_aux (μ₀ μ : Measure ℕ) (t : PlaneTree) : ℝ≥0∞ :=
  μ₀ {t.rootDegree} * (t.children.map (PlaneTree.weight (fun d => μ {d}))).prod

/-- Copied from random-trees-lean, BGW/Laminations/RootModifiedResidualWalkAuxFirstMaximum.lean (private there). -/
private theorem measure_eq_tsum_of_atoms_aux (ν : Measure Tree) (w : PlaneTree → ℝ≥0∞)
    (hatom : ∀ t : PlaneTree, ν {t.toLocallyFinite} = w t) (A : Set Tree)
    (hsub : A ⊆ {T | FiniteVertices T}) :
    ν A = ∑' t : PlaneTree, Set.indicator {t | t.toLocallyFinite ∈ A} w t := by
  let S : Set PlaneTree := {t | t.toLocallyFinite ∈ A}
  have hset : A = ⋃ t : S, {t.1.toLocallyFinite} := by
    ext T
    constructor
    · intro hT
      obtain ⟨t, rfl⟩ := (exists_toLocallyFinite_iff T).mpr (hsub hT)
      exact Set.mem_iUnion.mpr ⟨⟨t, hT⟩, rfl⟩
    · intro hT
      obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hT
      rw [Set.mem_singleton_iff] at ht
      rw [ht]
      exact t.2
  conv_lhs => rw [hset]
  rw [measure_iUnion]
  · rw [tsum_subtype S (fun t => ν {t.toLocallyFinite})]
    apply tsum_congr
    intro t
    by_cases ht : t.toLocallyFinite ∈ A
    · rw [Set.indicator_of_mem (show t ∈ S from ht),
        Set.indicator_of_mem (show t ∈ {t | t.toLocallyFinite ∈ A} from ht), hatom]
    · rw [Set.indicator_of_notMem (show t ∉ S from ht), Set.indicator_of_notMem
      (show t ∉ {t | t.toLocallyFinite ∈ A} from ht)]
  · intro s t hst
    exact Set.disjoint_singleton.mpr fun heq =>
      hst (Subtype.ext (PlaneTree.toLocallyFinite_injective heq))
  · intro t
    exact measurableSet_singleton _

/-- Copied from random-trees-lean, BGW/Laminations/SimplyGeneratedNoncrossingTree.lean (private there). -/
private theorem ordinary_real_aux (k : ℕ) :
    (uniformTreeOrdinaryOffspring k).toReal = (4 / 9 : ℝ) * (k + 1) * (1 / 3 : ℝ) ^ k := by
  rw [uniformTreeOrdinaryOffspring_apply, ENNReal.toReal_div, ENNReal.toReal_mul,
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_pow]
  simp only [ENNReal.toReal_ofNat, ENNReal.toReal_natCast, ENNReal.toReal_one]
  rw [pow_add, div_pow]
  ring

/-- Copied from random-trees-lean, BGW/Laminations/SimplyGeneratedNoncrossingTree.lean (private there). -/
private theorem ordinary_critical_aux : IsCritical uniformTreeOrdinaryOffspring := by
  have hr : ‖(1 / 3 : ℝ)‖ < 1 := by norm_num [Real.norm_eq_abs]
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hr
  have h2 := hasSum_sq_mul_geometric_of_norm_lt_one hr
  have hsum : HasSum (fun k : ℕ => (k : ℝ) * (uniformTreeOrdinaryOffspring k).toReal) 1 := by
    convert ((h2.add h1).mul_left (4 / 9 : ℝ)).congr_fun ?_ using 1
    · norm_num
    · intro k
      rw [ordinary_real_aux]
      ring
  have hh := ENNReal.tsum_toReal_eq (fun k : ℕ =>
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) (uniformTreeOrdinaryOffspring.apply_ne_top k))
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, hsum.tsum_eq] at hh
  unfold IsCritical
  by_contra hne
  rcases (ENNReal.toReal_eq_toReal_iff _ _).mp (hh.trans ENNReal.toReal_one.symm) with hm | hm
  · exact hne hm
  · simp at hm

/-- Copied from random-trees-lean, BGW/Laminations/SimplyGeneratedNoncrossingTree.lean (private there). -/
private theorem ordinary_one_ne_one_aux : uniformTreeOrdinaryOffspring 1 ≠ 1 := by
  intro h
  have hz := congrArg ENNReal.toReal h
  rw [ordinary_real_aux] at hz
  norm_num at hz

/-- Copied from random-trees-lean, BGW/Laminations/SimplyGeneratedNoncrossingTree.lean (private there). -/
private theorem ordinary_memLp_aux :
    MemLp (fun j : ℕ => (j : ℝ)) 2 uniformTreeOrdinaryOffspring.toMeasure := by
  apply (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).mpr
  have hr : ‖(1 / 3 : ℝ)‖ < 1 := by norm_num [Real.norm_eq_abs]
  have hs :
      Summable (fun k : ℕ => (uniformTreeOrdinaryOffspring k).toReal * ‖(k : ℝ) ^ 2‖) := by
    refine (((summable_pow_mul_geometric_of_norm_lt_one 3 hr).add
      (summable_pow_mul_geometric_of_norm_lt_one 2 hr)).mul_left (4 / 9 : ℝ)).congr ?_
    intro k
    rw [ordinary_real_aux, Real.norm_of_nonneg (sq_nonneg _)]
    ring
  have hi := integrable_sum_dirac (x := fun k : ℕ => k)
    uniformTreeOrdinaryOffspring.apply_ne_top hs
  rw [← Measure.sum_smul_dirac uniformTreeOrdinaryOffspring.toMeasure]
  simpa only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] using hi

/-- Copied from random-trees-lean, BGW/Laminations/SimplyGeneratedNoncrossingTree.lean (private there). -/
private theorem ordinary_aperiodic_aux : Attraction.Aperiodic uniformTreeOrdinaryOffspring := by
  apply (Attraction.aperiodic_iff_latticeSpan_eq_one ordinary_critical_aux ordinary_one_ne_one_aux).mpr
  apply Nat.dvd_one.mp
  apply Int.natCast_dvd_natCast.mp
  apply Scalar.latticeSpan_dvd_of_ne_zero ordinary_critical_aux ordinary_one_ne_one_aux (i := 1)
  intro he
  have hz := congrArg ENNReal.toReal he
  rw [ordinary_real_aux] at hz
  norm_num at hz

/-- Copied from random-trees-lean, BGW/Laminations/SimplyGeneratedNoncrossingTree.lean (private there). -/
private theorem root_mean_finite_positive_aux :
    offspringMean uniformTreeRootOffspring.toMeasure ≠ 0 ∧
      offspringMean uniformTreeRootOffspring.toMeasure ≠ ⊤ := by
  rw [offspringMean, lintegral_countable']
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  constructor
  · intro hzero
    have hle := ENNReal.le_tsum (f := fun k : ℕ =>
      (k : ℝ≥0∞) * uniformTreeRootOffspring k) 1
    rw [hzero, Nat.cast_one, one_mul, uniformTreeRootOffspring_apply] at hle
    norm_num at hle
  · have hterm (k : ℕ) : (k : ℝ≥0∞) * uniformTreeRootOffspring k =
        ENNReal.ofReal (2 * ((k : ℝ) * (1 / 3 : ℝ) ^ k)) := by
      by_cases hk : k = 0
      · subst k
        simp
      · rw [uniformTreeRootOffspring_apply, ite_eq_right hk]
        apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (by finiteness)
          (by finiteness)) ENNReal.ofReal_ne_top).mp
        rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal (by positivity)]
        simp only [ENNReal.toReal_natCast, ENNReal.toReal_ofNat, div_pow, one_pow]
        ring
    simp only [hterm]
    have hsum : Summable (fun k : ℕ => 2 * ((k : ℝ) * (1 / 3 : ℝ) ^ k)) := by
      simpa only [pow_one] using (summable_pow_mul_geometric_of_norm_lt_one 1
        (show ‖(1 / 3 : ℝ)‖ < 1 by norm_num [Real.norm_eq_abs])).mul_left (2 : ℝ)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum]
    exact ENNReal.ofReal_ne_top

/-- Copied from random-trees-lean, BGW/Laminations/SimplyGeneratedNoncrossingTree.lean (private there). -/
private theorem uniformTree_root_atom_le_aux (k : ℕ) :
    uniformTreeRootOffspring k ≤ 5 * uniformTreeOrdinaryOffspring k := by
  apply (ENNReal.toReal_le_toReal (uniformTreeRootOffspring.apply_ne_top k)
    (ENNReal.mul_ne_top (by finiteness) (uniformTreeOrdinaryOffspring.apply_ne_top _))).mp
  rw [ENNReal.toReal_mul, ordinary_real_aux, uniformTreeRootOffspring_apply]
  by_cases hk : k = 0
  · subst k
    norm_num
  · rw [ite_eq_right hk, ENNReal.toReal_div, ENNReal.toReal_pow]
    simp only [ENNReal.toReal_ofNat]
    have he : (2 : ℝ) / 3 ^ k = 2 * (1 / 3 : ℝ) ^ k := by
      simp only [div_eq_mul_inv, one_mul, inv_pow]
    rw [he]
    have h0 : 0 ≤ (1 / 3 : ℝ) ^ k := by positivity
    have h1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    norm_num [ENNReal.toReal_ofNat]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) h0]

/-- Copied from random-trees-lean, BGW/Laminations/SimplyGeneratedNoncrossingTree.lean (private there). -/
private theorem root_size_subset_le_aux (n : ℕ) (A : Set Tree) :
    rootModifiedLaw uniformTreeRootOffspring.toMeasure uniformTreeOrdinaryOffspring.toMeasure
        (sizeEvent n ∩ A) ≤
      5 * bienaymeLaw uniformTreeOrdinaryOffspring.toMeasure (sizeEvent n ∩ A) := by
  let ν := uniformTreeOrdinaryOffspring.toMeasure
  let R := sizeEvent n ∩ A
  have hS : ∀ T ∈ R, FiniteVertices T := fun _ hT => hT.1.1
  change rootModifiedLaw _ ν R ≤ 5 * bienaymeLaw ν R
  rw [← rootModifiedLaw_eq_bienaymeLaw ν,
    measure_eq_tsum_of_atoms_aux _ (rootWeight_aux _ ν) (rootModifiedLaw_toLocallyFinite _ ν) R hS,
    measure_eq_tsum_of_atoms_aux _ (rootWeight_aux ν ν) (rootModifiedLaw_toLocallyFinite ν ν) R hS,
    ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro t
  by_cases ht : t.toLocallyFinite ∈ R
  · simp only [Set.indicator_of_mem (show t ∈ {t | t.toLocallyFinite ∈ R} from ht),
      rootWeight_aux, ← mul_assoc]
    simp only [ν, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact mul_le_mul_left (uniformTree_root_atom_le_aux _) _
  · simp [Set.indicator_of_notMem (show t ∉ {t | t.toLocallyFinite ∈ R} from ht)]

/-- Copied from random-trees-lean, BGW/Laminations/SimplyGeneratedNoncrossingTree.lean (private there). -/
private theorem uniformTree_height_vanishes_aux {B : ℕ → ℝ}
    (h : StableDomain uniformTreeOrdinaryOffspring 2 B) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (rootModifiedPlaneTreeLaw uniformTreeRootOffspring.toMeasure
        uniformTreeOrdinaryOffspring n : Measure PlaneTree).real
        {t | ε ≤ (t.treeHeight : ℝ) / n} < δ := by
  let μ := uniformTreeOrdinaryOffspring
  let μ₀ := uniformTreeRootOffspring.toMeasure
  let Z (n : ℕ) := rootModifiedLaw μ₀ μ.toMeasure (sizeEvent n)
  let Z' (n : ℕ) := bienaymeLaw μ.toMeasure (sizeEvent n)
  let d := Scalar.stableDensity 2 0
  let a := (offspringMean μ₀).toReal * d
  let C := (d + 1) / (a / 2)
  have hd : 0 < d := Scalar.stableDensity_zero_pos h.alpha_mem
  obtain ⟨hm0, hmfin⟩ := root_mean_finite_positive_aux
  have ha : 0 < a := mul_pos (ENNReal.toReal_pos hm0 hmfin) hd
  have hC : 0 < C := by dsimp [C]; positivity
  have hroot := tendsto_rootModified_sizeNorm (μ₀ := μ₀) μ h ordinary_aperiodic_aux hm0 hmfin
  have hordinary := Attraction.sizeProb_asymp h ordinary_aperiodic_aux
  have hevent : ∀ᶠ n : ℕ in atTop, Z n ≠ 0 ∧ (Z' n).toReal / (Z n).toReal ≤ C := by
    filter_upwards [hroot.eventually (lt_mem_nhds (show a / 2 < a by linarith)),
      hordinary.eventually (gt_mem_nhds (show d < d + 1 by linarith)),
      eventually_ge_atTop 1] with n hn h'n hn1
    change a / 2 < (n : ℝ) * B n * (Z n).toReal at hn
    change (n : ℝ) * B n * (Z' n).toReal < d + 1 at h'n
    have hZ : Z n ≠ 0 := by
      intro hz
      rw [hz, ENNReal.toReal_zero, mul_zero] at hn
      linarith
    refine ⟨hZ, ?_⟩
    rw [← mul_div_mul_left _ _ (show (n : ℝ) * B n ≠ 0 from
      mul_ne_zero (by exact_mod_cast (show n ≠ 0 by omega)) (h.pos _ hn1).ne')]
    exact (div_le_div_of_nonneg_right h'n.le ((half_pos ha).le.trans hn.le)).trans
      (div_le_div_of_nonneg_left (by positivity) (half_pos ha) hn.le)
  obtain ⟨N, hN⟩ := Attraction.sizeProb_ne_zero_eventually h ordinary_aperiodic_aux
  have hadm (k : ℕ) : Admissible μ (k + N) := hN _ (by omega)
  obtain ⟨M, hM, hev⟩ := BGW.Looptrees.exactTree_normalized_height_tight h
    (tendsto_add_atTop_nat N) hadm (δ / (5 * C)) (by positivity)
  let S (n : ℕ) : Set Tree :=
    {T | M < B n * ((BGW.Looptrees.finiteTreeOrLeaf T).treeHeight : ℝ) / n}
  have htail : ∀ᶠ n : ℕ in atTop,
      (DiscreteForest.exactTreeLaw μ n : Measure Tree).real (S n) < δ / (5 * C) := by
    have hh : Tendsto (fun n : ℕ => n - N) atTop atTop := tendsto_sub_atTop_nat N
    filter_upwards [hh.eventually hev, eventually_ge_atTop N] with n hn hnN
    simpa only [Nat.sub_add_cancel hnN, S] using hn
  have hB := (Scalar.tendsto_atTop h).eventually_ge_atTop (M / ε + 1)
  filter_upwards [hevent, htail, hB, eventually_ge_atTop (max N 1)]
    with n hn ht hbn hnN
  obtain ⟨hnZ, hnC⟩ := hn
  have hAdm : Admissible μ n := hN _ ((le_max_left _ _).trans hnN)
  have hmass : 0 < (Z n).toReal := ENNReal.toReal_pos hnZ (measure_ne_top _ _)
  have hmass' : 0 < (Z' n).toReal := ENNReal.toReal_pos hAdm (measure_ne_top _ _)
  let R := {T : Tree | ε ≤ ((BGW.Looptrees.finiteTreeOrLeaf T).treeHeight : ℝ) / n}
  have hsub : R ⊆ S n := by
    intro T hT
    have hf : 0 < B n := h.pos _ ((le_max_right _ _).trans hnN)
    have hBε : M < B n * ε := by
      have htmp := (div_le_iff₀ hε).mp (show M / ε ≤ B n - 1 by linarith)
      nlinarith
    have hL := mul_le_mul_of_nonneg_left (show ε ≤
      ((BGW.Looptrees.finiteTreeOrLeaf T).treeHeight : ℝ) / n from hT) hf.le
    simpa [S, mul_div_assoc] using hBε.trans_le hL
  have hcomp : (rootModifiedCondSize μ₀ μ.toMeasure n).real (S n) ≤
      (5 * C) * (DiscreteForest.exactTreeLaw μ n : Measure Tree).real (S n) := by
    have hraw := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (by finiteness) (measure_ne_top _ _)) (root_size_subset_le_aux n (S n))
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hraw
    rw [DiscreteForest.exactTreeLaw_toMeasure μ n hAdm]
    change (rootModifiedCondSize μ₀ μ.toMeasure n (S n)).toReal ≤
      5 * C * ((bienaymeLaw μ.toMeasure)[|sizeEvent n] (S n)).toReal
    rw [rootModifiedCondSize, cond_apply (measurableSet_sizeEvent _)]
    simp only [cond_apply (measurableSet_sizeEvent _),
      ENNReal.toReal_mul, ENNReal.toReal_inv]
    change (Z n).toReal⁻¹ * (rootModifiedLaw μ₀ μ.toMeasure (sizeEvent n ∩ S n)).toReal ≤
      5 * C * ((Z' n).toReal⁻¹ * (bienaymeLaw μ.toMeasure (sizeEvent n ∩ S n)).toReal)
    have ha' := (div_le_iff₀ hmass).mp hnC
    rw [inv_mul_eq_div, div_le_iff₀ hmass]
    refine hraw.trans ?_
    let b := (bienaymeLaw μ.toMeasure (sizeEvent n ∩ S n)).toReal
    have hcoef : (Z' n).toReal⁻¹ * (Z' n).toReal = 1 := inv_mul_cancel₀ hmass'.ne'
    have hstep := mul_le_mul_of_nonneg_left ha'
      (show 0 ≤ (Z' n).toReal⁻¹ * b by positivity)
    have he : (Z' n).toReal⁻¹ * b * (Z' n).toReal = b := by
      rw [mul_right_comm, hcoef, one_mul]
    rw [he] at hstep
    calc
      5 * b ≤ 5 * ((Z' n).toReal⁻¹ * b * (C * (Z n).toReal)) :=
        mul_le_mul_of_nonneg_left hstep (by norm_num)
      _ = _ := by ring
  let _ := isProbabilityMeasure_rootModifiedCondSize μ₀ μ.toMeasure hnZ
  rw [show (rootModifiedPlaneTreeLaw μ₀ μ n : Measure PlaneTree) =
      (rootModifiedCondSize μ₀ μ.toMeasure n).map BGW.Looptrees.finiteTreeOrLeaf
      from coe_rootModifiedPlaneTreeLaw μ n hnZ, measureReal_def,
    Measure.map_apply BGW.Looptrees.measurable_finiteTreeOrLeaf MeasurableSet.of_discrete]
  exact ((measureReal_mono hsub).trans hcomp).trans_lt
    ((mul_lt_mul_of_pos_left ht (by positivity : 0 < 5 * C)).trans_eq
      (mul_div_cancel₀ _ (by positivity : 5 * C ≠ 0)))


/-- The number of distinct contour visits differs from half the contour time by at most the
height, up to boundary terms. -/
private theorem visitedCount_bounds_aux (τ : PlaneTree) (j : ℕ)
    (hj : j ≤ 2 * τ.size - 2) :
    j / 2 + 1 ≤ visitedCount τ j ∧ visitedCount τ j ≤ (j + τ.treeHeight) / 2 + 1 := by
  classical
  have hsize : 0 < τ.size := PlaneTree.size_pos τ
  have hV : τ.vertices.Nodup := PlaneTree.nodup_vertices τ
  have hVlength : τ.vertices.length = τ.size := PlaneTree.length_vertices τ
  have hC_len : j + 1 ≤ τ.vertexContour.length := by
    have hlen := PlaneTree.length_vertexContour_add_one τ
    omega
  have hsmall : j / 2 + 1 ≤ τ.vertices.length := by
    rw [hVlength]
    omega
  simp only [visitedCount, hj, ↓reduceIte, ← List.card_toFinset]
  constructor
  · calc
      j / 2 + 1 = (τ.vertices.take (j / 2 + 1)).toFinset.card := by
        rw [List.toFinset_card_of_nodup (hV.take), List.length_take,
          Nat.min_eq_left hsmall]
      _ ≤ (τ.vertexContour.take (j + 1)).toFinset.card := by
        apply Finset.card_le_card
        intro u hu
        rw [List.mem_toFinset] at hu ⊢
        have huV : u ∈ τ.vertices := List.mem_of_mem_take hu
        have hidx := (List.mem_take_iff_idxOf_lt huV).mp hu
        have huvertex : τ.IsVertex u := (PlaneTree.mem_vertices_iff τ u).mp huV
        have hbalance := PlaneTree.idxOf_vertexContour_add_length τ u huvertex
        have huC : u ∈ τ.vertexContour := (PlaneTree.mem_vertexContour_iff τ u).mpr huvertex
        exact (List.mem_take_iff_idxOf_lt huC).mpr (by omega)
  · calc
      (τ.vertexContour.take (j + 1)).toFinset.card ≤
          (τ.vertices.take ((j + τ.treeHeight) / 2 + 1)).toFinset.card := by
        apply Finset.card_le_card
        intro u hu
        rw [List.mem_toFinset] at hu ⊢
        have huC : u ∈ τ.vertexContour := List.mem_of_mem_take hu
        have hidx := (List.mem_take_iff_idxOf_lt huC).mp hu
        have huvertex : τ.IsVertex u := (PlaneTree.mem_vertexContour_iff τ u).mp huC
        have huV : u ∈ τ.vertices := (PlaneTree.mem_vertices_iff τ u).mpr huvertex
        have hbalance := PlaneTree.idxOf_vertexContour_add_length τ u huvertex
        have hheight := PlaneTree.vertex_length_le_treeHeight huvertex
        exact (List.mem_take_iff_idxOf_lt huV).mpr (by omega)
      _ ≤ (j + τ.treeHeight) / 2 + 1 := by
        rw [List.toFinset_card_of_nodup (hV.take), List.length_take]
        omega


/-- The clock inequalities remain valid at the first index after the contour. -/
private theorem visitedCount_scaled_bounds_aux (τ : PlaneTree) (N j : ℕ)
    (hsize : τ.size = N) (hj : j ≤ 2 * N + 1) :
    j ≤ 2 * visitedCount τ j + 1 ∧ 2 * visitedCount τ j ≤ j + τ.treeHeight + 2 := by
  by_cases hj' : j ≤ 2 * N - 2
  · have hpre : j ≤ 2 * τ.size - 2 := by omega
    obtain ⟨hlo, hhi⟩ := visitedCount_bounds_aux τ j hpre
    omega
  · have hpost : ¬j ≤ 2 * τ.size - 2 := by omega
    simp only [visitedCount, hpost, ↓reduceIte]
    omega

private theorem visitedCount_integer_error_aux (τ : PlaneTree) (N j : ℕ)
    (hsize : τ.size = N) (hj : j ≤ 2 * N + 1) :
    |2 * (visitedCount τ j : ℝ) - (j : ℝ)| ≤ (τ.treeHeight : ℝ) + 3 := by
  obtain ⟨hlo, hhi⟩ := visitedCount_scaled_bounds_aux τ N j hsize hj
  have hloR : (j : ℝ) ≤ 2 * (visitedCount τ j : ℝ) + 1 := by
    exact_mod_cast hlo
  have hhiR : 2 * (visitedCount τ j : ℝ) ≤ (j : ℝ) + τ.treeHeight + 2 := by
    exact_mod_cast hhi
  rw [abs_le]
  constructor
  · linarith [(Nat.cast_nonneg τ.treeHeight : (0 : ℝ) ≤ (τ.treeHeight : ℝ))]
  · linarith [(Nat.cast_nonneg τ.treeHeight : (0 : ℝ) ≤ (τ.treeHeight : ℝ))]

/-- Linear interpolation preserves the clock estimate, including at the endpoint. -/
private theorem visitedCountLin_bound_aux (τ : PlaneTree) {N : ℕ} (hN : 0 < N)
    (hsize : τ.size = N) (u : unitInterval) :
    |visitedCountLin τ (2 * (N : ℝ) * (u : ℝ)) / (N : ℝ) - (u : ℝ)| ≤
      ((τ.treeHeight : ℝ) + 3) / (2 * N) := by
  let s : ℝ := 2 * (N : ℝ) * (u : ℝ)
  let j : ℕ := ⌊s⌋₊
  let r : ℝ := s - (j : ℝ)
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hs0 : 0 ≤ s := by
    dsimp [s]
    exact mul_nonneg (by positivity) (unitInterval.nonneg u)
  have hsle : s ≤ 2 * (N : ℝ) := by
    dsimp [s]
    nlinarith [unitInterval.le_one u, unitInterval.nonneg u]
  have hjfloor : j ≤ 2 * N := by
    dsimp [j]
    apply Nat.floor_le_of_le
    exact_mod_cast hsle
  have hj : j ≤ 2 * N + 1 := by omega
  have hj1 : j + 1 ≤ 2 * N + 1 := by
    omega

  have hr0 : 0 ≤ r := Nat.zero_le_self_sub_floor hs0
  have hr1 : r ≤ 1 := (Nat.self_sub_floor_lt_one s).le
  have he0 := visitedCount_integer_error_aux τ N j hsize hj
  have he1 := visitedCount_integer_error_aux τ N (j + 1) hsize hj1
  change |visitedCountLin τ s / (N : ℝ) - (u : ℝ)| ≤
    ((τ.treeHeight : ℝ) + 3) / (2 * (N : ℝ))
  have hu : (u : ℝ) = s / (2 * (N : ℝ)) := by
    dsimp [s]
    field_simp [hNR.ne']
  rw [hu]
  have heq : visitedCountLin τ s / (N : ℝ) - s / (2 * (N : ℝ)) =
      ((1 - r) * (2 * (visitedCount τ j : ℝ) - (j : ℝ)) +
        r * (2 * (visitedCount τ (j + 1) : ℝ) - ((j + 1 : ℕ) : ℝ))) /
        (2 * (N : ℝ)) := by
    unfold visitedCountLin
    change ((1 - r) * (visitedCount τ j : ℝ) +
      r * (visitedCount τ (j + 1) : ℝ)) / (N : ℝ) - s / (2 * (N : ℝ)) = _
    push_cast
    field_simp [hNR.ne']; ring
  rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * N)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    |(1 - r) * (2 * (visitedCount τ j : ℝ) - (j : ℝ)) +
        r * (2 * (visitedCount τ (j + 1) : ℝ) - ((j + 1 : ℕ) : ℝ))| ≤
        |(1 - r) * (2 * (visitedCount τ j : ℝ) - (j : ℝ))| +
          |r * (2 * (visitedCount τ (j + 1) : ℝ) - ((j + 1 : ℕ) : ℝ))| := abs_add_le _ _
    _ = (1 - r) * |2 * (visitedCount τ j : ℝ) - (j : ℝ)| +
          r * |2 * (visitedCount τ (j + 1) : ℝ) - ((j + 1 : ℕ) : ℝ)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hr0, abs_of_nonneg (sub_nonneg.mpr hr1)]
    _ ≤ (1 - r) * ((τ.treeHeight : ℝ) + 3) + r * ((τ.treeHeight : ℝ) + 3) := by
      exact add_le_add (mul_le_mul_of_nonneg_left he0 (sub_nonneg.mpr hr1))
        (mul_le_mul_of_nonneg_left he1 hr0)
    _ = (τ.treeHeight : ℝ) + 3 := by ring


/-- Copied from random-trees-lean, BGW/Laminations/SimplyGeneratedNoncrossingTree.lean (private there). -/
private theorem uniform_plane_shape_aux (n : ℕ) (hn : 0 < n) :
    (uniformNoncrossingTreePMF n hn).toMeasure.map (shape hn) =
      (rootModifiedPlaneTreeLaw uniformTreeRootOffspring.toMeasure
        uniformTreeOrdinaryOffspring n : Measure PlaneTree) := by
  let P := (uniformNoncrossingTreePMF n hn).toMeasure
  let Q : Measure PlaneTree :=
    rootModifiedPlaneTreeLaw uniformTreeRootOffspring.toMeasure uniformTreeOrdinaryOffspring n
  let decode := BGW.Looptrees.finiteTreeOrLeaf
  have hdecode : Measurable decode := BGW.Looptrees.measurable_finiteTreeOrLeaf
  have he : (fun θ : NoncrossingTree n => decode ((shape hn θ).toLocallyFinite)) = shape hn :=
    funext fun θ => BGW.Looptrees.finiteTreeOrLeaf_toLocallyFinite (shape hn θ)
  have heq : P.map (shape hn) = (P.map (fun θ : NoncrossingTree n =>
      (shape hn θ).toLocallyFinite)).map decode := by
    rw [Measure.map_map hdecode measurable_from_top]
    exact congrArg (fun f => P.map f) he.symm
  rw [heq]
  change ((uniformNoncrossingTreePMF n hn).toMeasure.map _).map decode = Q
  rw [PMF.toMeasure_map _ _ measurable_from_top]
  by_cases h₂ : 2 ≤ n
  · have hcond := map_uniformNoncrossingTreePMF_shape h₂
    rw [hcond]
    have hpos : rootModifiedLaw uniformTreeRootOffspring.toMeasure
        uniformTreeOrdinaryOffspring.toMeasure (sizeEvent n) ≠ 0 := by
      intro hz
      rw [rootModifiedCondSize_eq_zero _ _ hz] at hcond
      have hmass := congrArg (fun M : Measure LocallyFinite.Tree => M univ) hcond
      simp at hmass
    exact (coe_rootModifiedPlaneTreeLaw _ _ hpos).symm
  · obtain rfl : n = 1 := by omega
    rw [map_uniformNoncrossingTreePMF_shape_one, Measure.map_dirac' hdecode]
    change Measure.dirac (BGW.Looptrees.finiteTreeOrLeaf PlaneTree.leaf.toLocallyFinite) = Q
    rw [BGW.Looptrees.finiteTreeOrLeaf_toLocallyFinite]
    symm
    apply rootModifiedPlaneTreeLaw_of_eq_zero
    rw [show (1 : ℕ) = 0 + 1 from rfl, rootModifiedLaw_sizeEvent_succ]
    apply ENNReal.tsum_eq_zero.mpr
    intro L
    cases L with
    | zero =>
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      simp [uniformTreeRootOffspring_apply]
    | succ L => simp [forestWeight_eq_zero_of_lt _ (Nat.succ_pos L)]

private theorem pmf_outer_le_one_aux {α : Type*} [MeasurableSpace α]
    (p : PMF α) (A : Set α) : p.toOuterMeasure A ≤ 1 := by
  calc
    p.toOuterMeasure A ≤ p.toMeasure A := p.toOuterMeasure_apply_le_toMeasure_apply A
    _ ≤ 1 := prob_le_one

theorem main {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (uniformNoncrossingTreePMF (n + 1) n.succ_pos).toOuterMeasure
      {θ | ε < ⨆ t : unitInterval,
        |visitedCountLin (shape n.succ_pos θ) (2 * ((n : ℝ) + 1) * t) / ((n : ℝ) + 1) - t|})
      atTop (𝓝 0) := by
  rw [← ENNReal.tendsto_toReal_zero_iff (fun n =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_outer_le_one_aux _ _))]
  apply Metric.tendsto_atTop.mpr
  intro δ hδ
  let B (n : ℕ) :=
    (Real.sqrt (∫ z : ℤ, (z : ℝ) ^ 2 ∂stepLaw uniformTreeOrdinaryOffspring) /
      Real.sqrt 2) * Real.sqrt n
  have hB : StableDomain uniformTreeOrdinaryOffspring 2 B :=
    Scalar.stableDomain_of_finiteVariance ordinary_critical_aux
      ordinary_one_ne_one_aux ordinary_memLp_aux
  let P (n : ℕ) : ProbabilityMeasure (NoncrossingTree (n + 1)) :=
    ⟨(uniformNoncrossingTreePMF (n + 1) (Nat.succ_pos n)).toMeasure, inferInstance⟩
  have hshape (n : ℕ) :
      (P n : Measure (NoncrossingTree (n + 1))).map (shape (Nat.succ_pos n)) =
        (rootModifiedPlaneTreeLaw uniformTreeRootOffspring.toMeasure
          uniformTreeOrdinaryOffspring (n + 1) : Measure PlaneTree) :=
    uniform_plane_shape_aux (n + 1) (Nat.succ_pos n)
  have hheight (η ρ : ℝ) (hη : 0 < η) (hρ : 0 < ρ) : ∀ᶠ n : ℕ in atTop,
      (P n : Measure (NoncrossingTree (n + 1))).real
        {θ | η ≤ ((shape (Nat.succ_pos n) θ).treeHeight : ℝ) / (n + 1 : ℕ)} < ρ := by
    filter_upwards [(tendsto_add_atTop_nat 1).eventually
      (uniformTree_height_vanishes_aux hB hη hρ)] with n hn
    rw [← hshape n, measureReal_def,
      Measure.map_apply measurable_from_top MeasurableSet.of_discrete] at hn
    exact hn
  apply eventually_atTop.1
  filter_upwards [hheight (ε / 2) (δ / 2) (by linarith) (by linarith),
    eventually_ge_atTop ⌈6 / ε⌉₊] with n hn hlarge
  let N : ℕ := n + 1
  let A : Set (NoncrossingTree (n + 1)) := {θ | ε < ⨆ t : unitInterval,
    |visitedCountLin (shape n.succ_pos θ) (2 * ((n : ℝ) + 1) * t) / ((n : ℝ) + 1) - t|}
  let Hε : Set (NoncrossingTree (n + 1)) :=
    {θ | ε / 2 ≤ ((shape n.succ_pos θ).treeHeight : ℝ) / (n + 1 : ℕ)}
  have hNR : (0 : ℝ) < N := by dsimp [N]; positivity
  have hNlarge : 6 / ε < (N : ℝ) := by
    have hceil : 6 / ε ≤ (⌈6 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have hnN : ⌈6 / ε⌉₊ < N := by dsimp [N]; omega
    exact hceil.trans_lt (by exact_mod_cast hnN)
  have hsub : A ⊆ Hε := by
    intro θ hbad
    have hbad' : ε < ⨆ t : unitInterval,
        |visitedCountLin (shape n.succ_pos θ) (2 * ((n : ℝ) + 1) * t) /
          ((n : ℝ) + 1) - t| := hbad
    change ε / 2 ≤ ((shape n.succ_pos θ).treeHeight : ℝ) / (n + 1 : ℕ)
    by_contra hheight
    have hHlt : ((shape n.succ_pos θ).treeHeight : ℝ) / (N : ℝ) < ε / 2 := by
      simpa only [N, Nat.cast_add, Nat.cast_one] using lt_of_not_ge hheight
    have hsize : (shape n.succ_pos θ).size = N := by
      simpa only [N] using size_shape n.succ_pos θ
    have hpoint (u : unitInterval) :
        |visitedCountLin (shape n.succ_pos θ) (2 * (N : ℝ) * (u : ℝ)) / (N : ℝ) - (u : ℝ)| ≤
          (((shape n.succ_pos θ).treeHeight : ℝ) + 3) / (2 * N) :=
      visitedCountLin_bound_aux _ n.succ_pos hsize u
    have hmul : ((shape n.succ_pos θ).treeHeight : ℝ) < (ε / 2) * N :=
      (div_lt_iff₀ hNR).mp hHlt
    have hsix : 6 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hNlarge
    have hbound : (((shape n.succ_pos θ).treeHeight : ℝ) + 3) / (2 * N) < ε / 2 := by
      apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * N)).mpr
      nlinarith
    have hsup : (⨆ t : unitInterval,
        |visitedCountLin (shape n.succ_pos θ) (2 * ((n : ℝ) + 1) * t) /
          ((n : ℝ) + 1) - t|) ≤ ε := by
      apply ciSup_le
      intro u
      have hpoint' := hpoint u
      simp only [N, Nat.cast_add, Nat.cast_one] at hpoint' hbound
      exact (hpoint'.trans_lt (hbound.trans (half_lt_self hε))).le
    exact (not_lt_of_ge hsup) hbad'
  change dist (((uniformNoncrossingTreePMF (n + 1) n.succ_pos).toOuterMeasure
    {θ | ε < ⨆ t : unitInterval,
      |visitedCountLin (shape n.succ_pos θ) (2 * ((n : ℝ) + 1) * t) /
        ((n : ℝ) + 1) - t|}).toReal) 0 < δ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  change ((uniformNoncrossingTreePMF (n + 1) n.succ_pos).toOuterMeasure A).toReal < δ
  calc
    ((uniformNoncrossingTreePMF (n + 1) n.succ_pos).toOuterMeasure A).toReal =
        (P n : Measure (NoncrossingTree (n + 1))).real A := by
      change _ = (uniformNoncrossingTreePMF (n + 1) n.succ_pos).toMeasure.real A
      rw [measureReal_def, PMF.toMeasure_apply_eq_toOuterMeasure_apply
        (uniformNoncrossingTreePMF (n + 1) n.succ_pos) MeasurableSet.of_discrete]
    _ ≤ (P n : Measure (NoncrossingTree (n + 1))).real Hε := measureReal_mono hsub
    _ < δ / 2 := hn
    _ < δ := by linarith

end

end NoncrossingConfigurations.Proofs.Numbered.Lemma2_6
