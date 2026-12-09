module

public import NoncrossingConfigurations.Proofs.Numbered.Lemma3_3

/-!
# Proof of Remark 3.8

Helper declarations for the proof of Remark 3.8. The statement itself is frozen in
`NoncrossingConfigurations.Statements` (`NoncrossingConfigurations.remark_3_8`), whose proof refers to
the declarations of this module.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set Asymptotics
open BGW BGW.Laminations BGW.Combinatorics.Dissection BGW.Combinatorics.NonCrossingTree
open BGW.StableTrees.LeafConditioning (toPlaneTree)
open scoped ENNReal NNReal

namespace NoncrossingConfigurations.Proofs.Numbered.Remark3_8

open BGW.StableTrees BGW.StableTrees.Attraction BGW.Probability.RandomWalk
open BGW.StableTrees.LeafConditioning
open NoncrossingConfigurations.Proofs.Numbered.Lemma3_3

noncomputable section

private noncomputable def forestProb (i n : ℕ) : ℝ :=
  (Measure.pi fun _ : Fin i => LocallyFinite.bienaymeLaw mu.toMeasure).real
    (NoncrossingConfigurations.forestLeafCountEvent i n)

private noncomputable def treeProb (n : ℕ) : ℝ :=
  (LocallyFinite.bienaymeLaw mu.toMeasure).real (LocallyFinite.leafCountEvent n)

private theorem treeProb_pos {n : ℕ} (hn : 1 ≤ n) : 0 < treeProb n := by
  change 0 < leafProb mu n
  apply (LeafMass.Arithmetic.leafProb_pos_iff_ne_zero mu n).2
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
  cases k with
  | zero =>
    have hmem : PlaneTree.leaf.toLocallyFinite ∈ LocallyFinite.leafCountEvent 1 := by
      exact ⟨PlaneTree.leaf, rfl, by simp [PlaneTree.degreeCount, PlaneTree.leaf, PlaneTree.degrees]⟩
    have hs : LocallyFinite.bienaymeLaw mu.toMeasure {PlaneTree.leaf.toLocallyFinite} ≤
        LocallyFinite.bienaymeLaw mu.toMeasure (LocallyFinite.leafCountEvent 1) :=
      measure_mono (Set.singleton_subset_iff.mpr hmem)
    have h0 : mu 0 ≠ 0 := by
      have hc : IsCritical mu := by
        simpa only [mu] using isCritical_geometricTailCriticalOffspring
      exact hc.apply_zero_ne_zero (by simp [mu, geometricTailCriticalOffspring])
    apply ne_of_gt
    apply lt_of_lt_of_le _ hs
    rw [LocallyFinite.bienaymeLaw_toLocallyFinite, PlaneTree.weight_leaf,
      PMF.toMeasure_apply_singleton mu 0 (measurableSet_singleton 0)]
    exact pos_iff_ne_zero.mpr h0
  | succ k =>
    change LeafAdmissible mu (k + 2)
    simpa only [mu, geometricTailCriticalOffspring] using
      leafAdmissible_geometricTailOffspring geometricTailCriticalParam_mem (by omega)

private theorem plane_degreeCount_zero_pos (t : PlaneTree) : 0 < t.degreeCount 0 := by
  induction t with
  | node ts ih =>
    cases ts with
    | nil => simp [PlaneTree.degreeCount]
    | cons s ss =>
      have hs := ih s (by simp)
      simp only [PlaneTree.degreeCount, PlaneTree.degrees_node, List.length_cons,
        List.count_cons, List.map_cons, List.flatten_cons, List.count_append] at hs ⊢
      omega

private theorem forestProb_eq_zero_of_lt {i n : ℕ} (h : n < i) : forestProb i n = 0 := by
  have he : NoncrossingConfigurations.forestLeafCountEvent i n = ∅ := by
    ext F
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨m, hm, hsum⟩
    have hmpos : ∀ a, 1 ≤ m a := by
      intro a
      obtain ⟨t, ht, htm⟩ := hm a
      rw [← htm]
      exact plane_degreeCount_zero_pos t
    have hin : i ≤ n := by
      calc
        i = ∑ _a : Fin i, 1 := by simp
        _ ≤ ∑ a, m a := Finset.sum_le_sum fun a _ => hmpos a
        _ = n := hsum
    omega
  unfold forestProb
  rw [he]
  simp

private theorem forestProb_eq (i n : ℕ) (hi : 1 ≤ i) (hn : 1 ≤ n) :
    forestProb i n = (i : ℝ) / n * intWalkProb (blockStep mu {0}) n (-(i : ℤ)) :=
  forest_real_eq_walk i n hi hn

private theorem treeProb_eq (n : ℕ) (hn : 1 ≤ n) :
    treeProb n = (1 : ℝ) / n * intWalkProb (blockStep mu {0}) n (-1) :=
  leaf_real_eq_walk n hn

private theorem exists_eventual_comparison :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, 1 ≤ i →
      forestProb i n ≤ C * i * treeProb n := by
  obtain ⟨M, hM0, hM⟩ := Scalar.exists_stableDensity_le (α := (2 : ℝ))
  obtain ⟨N, hN⟩ := leafWalk_lattice_bound (show 0 < (1 : ℝ) by norm_num)
  have hone : Tendsto (fun n : ℕ => (((1 : ℕ) : ℝ) / leafNorm n)) atTop (𝓝 0) := by
    simpa only [Nat.cast_one] using
      (tendsto_const_nhds.div_atTop (a := (1 : ℝ)) leafNorm_atTop)
  have ht := tendsto_leafWalkProb_div_norm (fun _ => 1) hone
  have hd : 0 < Scalar.stableDensity 2 0 :=
    Scalar.stableDensity_zero_pos (by norm_num : 1 < (2 : ℝ) ∧ (2 : ℝ) ≤ 2)
  let C : ℝ := 2 * (M + 1) / Scalar.stableDensity 2 0
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (max N 1), leafNorm_atTop.eventually_gt_atTop 0,
    ht.eventually (Ioi_mem_nhds (half_lt_self hd))] with n hn hb ht
  intro i hi
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hbound := hN n hnN i
  have hdens : Scalar.stableDensity 2 (-((i : ℝ) / leafNorm n)) ≤ M :=
    (le_abs_self _).trans (hM _)
  have hu : intWalkProb (blockStep mu {0}) n (-(i : ℤ)) ≤ (M + 1) / leafNorm n := by
    apply (le_div_iff₀ hb).2
    have hh := (le_abs_self (leafNorm n * intWalkProb (blockStep mu {0}) n (-(i : ℤ)) -
      Scalar.stableDensity 2 (-((i : ℝ) / leafNorm n)))).trans hbound
    nlinarith
  have hl : (Scalar.stableDensity 2 0 / 2) / leafNorm n ≤
      intWalkProb (blockStep mu {0}) n (-1) := by
    apply (div_le_iff₀ hb).2
    nlinarith
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hd0 : Scalar.stableDensity 2 0 ≠ 0 := hd.ne'
  calc
    forestProb i n = (i : ℝ) / n * intWalkProb (blockStep mu {0}) n (-(i : ℤ)) :=
      forestProb_eq i n hi hn1
    _ ≤ (i : ℝ) / n * ((M + 1) / leafNorm n) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = C * i * ((1 : ℝ) / n * ((Scalar.stableDensity 2 0 / 2) / leafNorm n)) := by
      dsimp [C]
      field_simp
    _ ≤ C * i * ((1 : ℝ) / n * intWalkProb (blockStep mu {0}) n (-1)) := by
      gcongr
    _ = C * i * treeProb n := by rw [treeProb_eq n hn1]

/-- Remark 3.8. -/
theorem main :
    ∃ C : ℝ, 0 < C ∧ ∀ i n : ℕ, 1 ≤ i → 1 ≤ n →
      (Measure.pi fun _ : Fin i => LocallyFinite.bienaymeLaw mu.toMeasure).real
          (forestLeafCountEvent i n) ≤
        C * i * (LocallyFinite.bienaymeLaw mu.toMeasure).real (LocallyFinite.leafCountEvent n) := by
  obtain ⟨C₀, hC₀, hev⟩ := exists_eventual_comparison
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  let T : Finset (ℕ × ℕ) := (Finset.range N).product (Finset.range N)
  let R : ℕ × ℕ → ℝ := fun p => forestProb p.2 p.1 / (p.2 * treeProb p.1)
  let S : Set ℝ := R '' (T : Set (ℕ × ℕ))
  have hS : S.Finite := T.finite_toSet.image R
  obtain ⟨D, hD⟩ := hS.bddAbove
  let C₁ : ℝ := max 1 D
  let C : ℝ := max C₀ C₁
  have hC₁ : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC : 0 < C := lt_of_lt_of_le hC₀ (le_max_left _ _)
  refine ⟨C, hC, fun i n hi hn => ?_⟩
  change forestProb i n ≤ C * i * treeProb n
  by_cases hnN : N ≤ n
  · exact (hN n hnN i hi).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (treeProb_pos hn).le)
  · have hnlt : n < N := Nat.lt_of_not_ge hnN
    by_cases hin : n < i
    · rw [forestProb_eq_zero_of_lt hin]
      exact mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg _)) (treeProb_pos hn).le
    · have hil : i ≤ n := by omega
      have hp : (n, i) ∈ T := by
        simpa [T] using And.intro hnlt (lt_of_le_of_lt hil hnlt)
      have hR : R (n, i) ≤ D := hD ⟨(n, i), hp, rfl⟩
      have hRC : forestProb i n / (i * treeProb n) ≤ C :=
        hR.trans ((le_max_right 1 D).trans (le_max_right C₀ C₁))
      have hp' : 0 < (i : ℝ) * treeProb n := mul_pos (by exact_mod_cast hi) (treeProb_pos hn)
      have hres := (div_le_iff₀ hp').1 hRC
      convert hres using 1
      all_goals ring

end

end NoncrossingConfigurations.Proofs.Numbered.Remark3_8

