module

public import NoncrossingConfigurations.Defs
public import BGW.Laminations.ConditionedLeafClock
public import BGW.Laminations.UniformDissection
public import BGW.StableTrees.LeafConditioning.LeafLimits.AmplitudePeriodic
public import BGW.StableTrees.LeafConditioning.LeafLimitsGeneral.CodingPeriodic
public import BGW.Tree.AttachedForestHeight

/-!
# Proof of Lemma 2.2

The contour leaf clock is compared with the depth-first leaf clock using the first-visit
formula. Normalized-height tightness transfers the library's leaf-clock estimate to contour
time.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set Asymptotics
open BGW BGW.Laminations BGW.Combinatorics.Dissection BGW.Combinatorics.NonCrossingTree
open BGW.StableTrees.LeafConditioning (toPlaneTree)
open BGW.StableTrees BGW.StableTrees.Attraction BGW.StableTrees.LeafConditioning
open BGW.Skorokhod
open scoped ENNReal NNReal

namespace NoncrossingConfigurations.Proofs.Numbered.Lemma2_2

noncomputable section

private def leafVertices (t : PlaneTree) (j : ℕ) : List (List ℕ) :=
  (t.vertices.take j).filter fun u => decide (IsLeafAddress t u)

private def contourLeaves (t : PlaneTree) (m : ℕ) : ℕ :=
  ((t.vertexContour.take (m + 1)).dedup.filter fun u => decide (IsLeafAddress t u)).length

private lemma length_le_of_nodup_subset {α : Type*} [DecidableEq α]
    {l₁ l₂ : List α} (h₁ : l₁.Nodup) (hsub : ∀ a ∈ l₁, a ∈ l₂) :
    l₁.length ≤ l₂.length := by
  have hfin : l₁.toFinset ⊆ l₂.toFinset := by
    intro a ha
    exact List.mem_toFinset.mpr (hsub a (List.mem_toFinset.mp ha))
  have hcard := Finset.card_le_card hfin
  rw [List.toFinset_card_of_nodup h₁] at hcard
  exact hcard.trans (List.toFinset_card_le l₂)

private lemma leafVertices_length (t : PlaneTree) (j : ℕ) :
    (leafVertices t j).length = excursionLeafCount t.increments j := by
  have hcount : (t.increments.take j).count (-1) = (t.degrees.take j).count 0 := by
    simp only [PlaneTree.increments, ← List.map_take]
    simpa using (List.count_map_of_injective (t.degrees.take j)
      (fun d : ℕ => (d : ℤ) - 1) (fun _ _ h => by dsimp at h; omega) 0)
  unfold leafVertices excursionLeafCount
  rw [← List.countP_eq_length_filter, hcount]
  rw [← List.count_map_of_injective (t.degrees.take j) some
    (fun _ _ h => Option.some.inj h) 0]
  have hmap := congrArg (fun l => l.take j) (PlaneTree.map_fringe?_vertices_rootDegree t)
  rw [List.map_take, ← hmap]
  rw [← List.map_take, List.count, List.countP_map]
  apply congrArg (fun p => List.countP p (t.vertices.take j))
  funext u
  cases h : t.fringe? u with
  | none => simp [IsLeafAddress, h]
  | some s => cases s with | node ts => cases ts <;> simp [IsLeafAddress, h, PlaneTree.rootDegree]

private lemma leafVertices_total (t : PlaneTree) :
    (leafVertices t t.size).length = t.degreeCount 0 := by
  rw [leafVertices_length]
  change (t.increments.take t.size).count (-1) = t.degreeCount 0
  rw [List.take_of_length_le (by simp), ← PlaneTree.wordDegreeCount_increments]
  rfl

private lemma leafVertices_clamp (t : PlaneTree) (j : ℕ) :
    leafVertices t (min t.size j) = leafVertices t j := by
  by_cases hj : j ≤ t.size
  · rw [min_eq_right hj]
  · have hs : t.size ≤ j := Nat.le_of_lt (Nat.lt_of_not_ge hj)
    rw [min_eq_left hs]
    unfold leafVertices
    have ht : t.vertices.take j = t.vertices := by
      apply List.take_of_length_le
      simpa only [PlaneTree.length_vertices] using hs
    have ht0 : t.vertices.take t.size = t.vertices := by simp
    rw [ht0]
    exact congrArg _ ht.symm

private lemma leafCountingFunction_eq_contourLeaves (t : PlaneTree) (s : ℝ) :
    leafCountingFunction t s = contourLeaves t ⌊s⌋₊ := by
  unfold leafCountingFunction contourLeaves
  split_ifs with hs
  · rfl
  · have hN : 1 ≤ t.size := t.size_pos
    have hcast : ((2 * t.size - 2 : ℕ) : ℝ) = 2 * (t.size : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hs' : 2 * (t.size : ℝ) - 2 < s := lt_of_not_ge hs
    have hfloor : 2 * t.size - 2 ≤ ⌊s⌋₊ := by
      exact Nat.le_floor (n := 2 * t.size - 2) (a := s) (by rw [hcast]; exact hs'.le)
    have htake : t.vertexContour.take (⌊s⌋₊ + 1) = t.vertexContour := by
      apply List.take_of_length_le
      have hlen := PlaneTree.length_vertexContour_add_one t
      omega
    rw [htake, ← leafVertices_total t]
    apply List.Perm.length_eq
    unfold leafVertices
    apply (List.perm_ext_iff_of_nodup
      (((PlaneTree.nodup_vertices t).take).filter _) ((List.nodup_dedup _).filter _)).mpr
    intro u
    simp only [List.mem_filter, List.mem_dedup]
    have htakeV : t.vertices.take t.size = t.vertices := by simp
    rw [htakeV]
    exact and_congr_left fun hu =>
      (PlaneTree.mem_vertices_iff t u).trans (PlaneTree.mem_vertexContour_iff t u).symm


private lemma increments_count_neg_one (t : PlaneTree) :
    t.increments.count (-1) = t.degreeCount 0 := by
  change wordDegreeCount t.increments 0 = t.degreeCount 0
  exact PlaneTree.wordDegreeCount_increments t 0

private lemma clock_error_at_prefix (t : PlaneTree) (n j : ℕ)
    (hn : t.degreeCount 0 = n) (hj : j ≤ t.size) :
    |(excursionLeafCount t.increments j : ℝ) / (n + 1) - (j : ℝ) / t.size| ≤
      leafClockError t.increments := by
  have hN : (0 : ℝ) < t.size := by exact_mod_cast t.size_pos
  let u : unitInterval := ⟨(j : ℝ) / t.size,
    div_nonneg (Nat.cast_nonneg _) hN.le,
    (div_le_one hN).mpr (by exact_mod_cast hj)⟩
  have hclock := abs_excursionLeafTime_sub_le_leafClockError t.increments u
  have hmul : (t.increments.length : ℝ) * (u : ℝ) = j := by
    rw [PlaneTree.length_increments]
    dsimp [u]
    field_simp
  have hcount := increments_count_neg_one t
  rw [coe_excursionLeafTime, hmul, Nat.floor_natCast, hcount, hn] at hclock
  exact hclock

private lemma lower_index_approx (N m : ℕ) (x : unitInterval)
    (hN : 0 < N) (hm : m = ⌊2 * (N : ℝ) * (x : ℝ)⌋₊) :
    |(((m + 1) / 2 : ℕ) : ℝ) / N - (x : ℝ)| ≤ 1 / N := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hdiv : m ≤ 2 * ((m + 1) / 2) ∧ 2 * ((m + 1) / 2) ≤ m + 1 := by omega
  have hfloor_le : (m : ℝ) ≤ 2 * N * (x : ℝ) := by
    rw [hm]
    exact Nat.floor_le (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) x.property.1)
  have hfloor_lt : 2 * (N : ℝ) * (x : ℝ) < m + 1 := by
    rw [hm]
    exact_mod_cast Nat.lt_floor_add_one (2 * (N : ℝ) * (x : ℝ))
  have hdivR : (m : ℝ) ≤ 2 * (((m + 1) / 2 : ℕ) : ℝ) ∧
      2 * (((m + 1) / 2 : ℕ) : ℝ) ≤ m + 1 := by exact_mod_cast hdiv
  have hlow : (x : ℝ) - 1 / N ≤ (((m + 1) / 2 : ℕ) : ℝ) / N := by
    rw [show (x : ℝ) - 1 / N = ((x : ℝ) * N - 1) / N by field_simp]
    exact (div_le_div_iff_of_pos_right hNR).mpr (by nlinarith)
  have hupp : (((m + 1) / 2 : ℕ) : ℝ) / N ≤ (x : ℝ) + 1 / N := by
    rw [show (x : ℝ) + 1 / N = ((x : ℝ) * N + 1) / N by field_simp]
    exact (div_le_div_iff_of_pos_right hNR).mpr (by nlinarith)
  rw [abs_le]
  constructor <;> linarith

private lemma upper_index_approx (N m H : ℕ) (x : unitInterval)
    (hN : 0 < N) (hm : m = ⌊2 * (N : ℝ) * (x : ℝ)⌋₊) :
    |((min N ((m + H) / 2 + 1) : ℕ) : ℝ) / N - (x : ℝ)| ≤
      (H : ℝ) / (2 * N) + 2 / N := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  let r := (m + H) / 2 + 1
  have hdiv : m + H ≤ 2 * r ∧ 2 * r ≤ m + H + 2 := by dsimp [r]; omega
  have hfloor_le : (m : ℝ) ≤ 2 * N * (x : ℝ) := by
    rw [hm]
    exact Nat.floor_le (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) x.property.1)
  have hfloor_lt : 2 * (N : ℝ) * (x : ℝ) < m + 1 := by
    rw [hm]
    exact_mod_cast Nat.lt_floor_add_one (2 * (N : ℝ) * (x : ℝ))
  have hdivR : (m : ℝ) + H ≤ 2 * (r : ℝ) ∧ 2 * (r : ℝ) ≤ m + H + 2 := by
    exact_mod_cast hdiv
  have hrlow : (x : ℝ) + (H : ℝ) / (2 * N) - 1 / N ≤ (r : ℝ) / N := by
    rw [show (x : ℝ) + (H : ℝ) / (2 * N) - 1 / N =
      ((x : ℝ) * N + (H : ℝ) / 2 - 1) / N by field_simp]
    apply (div_le_div_iff_of_pos_right hNR).mpr
    nlinarith
  have hrupp : (r : ℝ) / N ≤ (x : ℝ) + (H : ℝ) / (2 * N) + 2 / N := by
    rw [show (x : ℝ) + (H : ℝ) / (2 * N) + 2 / N =
      ((x : ℝ) * N + (H : ℝ) / 2 + 2) / N by field_simp]
    apply (div_le_div_iff_of_pos_right hNR).mpr
    nlinarith
  have hH : 0 ≤ (H : ℝ) / (2 * N) := by positivity
  have hInv : 0 ≤ 1 / (N : ℝ) := by positivity
  have he : 0 ≤ (H : ℝ) / (2 * N) + 2 / N := by positivity
  have htwo : (2 : ℝ) / N = 2 * (1 / N) := by ring
  rw [htwo] at he hrupp ⊢
  by_cases hr : r ≤ N
  · rw [min_eq_right hr]
    rw [abs_le]
    constructor <;> linarith
  · have hNr : N ≤ r := Nat.le_of_lt (Nat.lt_of_not_ge hr)
    rw [min_eq_left hNr]
    have hNrR : (N : ℝ) ≤ r := by exact_mod_cast hNr
    have hx1 : (x : ℝ) ≤ 1 := x.property.2
    rw [abs_le]
    constructor
    · have hone : (N : ℝ) / N = 1 := div_self (ne_of_gt hNR)
      rw [hone]
      linarith
    · have hdiv : (N : ℝ) / N ≤ (r : ℝ) / N :=
        (div_le_div_iff_of_pos_right hNR).mpr hNrR
      have hone : (N : ℝ) / N = 1 := div_self (ne_of_gt hNR)
      rw [hone] at hdiv ⊢
      linarith

private lemma contourLeaves_lower_bound (t : PlaneTree) (m : ℕ) :
    (leafVertices t ((m + 1) / 2)).length ≤ contourLeaves t m := by
  apply length_le_of_nodup_subset (((PlaneTree.nodup_vertices t).take).filter _)
  intro u hu
  simp only [List.mem_filter, decide_eq_true_eq] at hu ⊢
  obtain ⟨huTake, huleaf⟩ := hu
  refine ⟨List.mem_dedup.mpr ?_, huleaf⟩
  have huV := List.mem_of_mem_take huTake
  have huVertex := (PlaneTree.mem_vertices_iff t u).mp huV
  have hidxV : t.vertices.idxOf u < (m + 1) / 2 :=
    (List.mem_take_iff_idxOf_lt huV).mp huTake
  have hbal := PlaneTree.idxOf_vertexContour_add_length t u huVertex
  have hidxC : t.vertexContour.idxOf u < m + 1 := by omega
  exact (List.mem_take_iff_idxOf_lt
    ((PlaneTree.mem_vertexContour_iff t u).mpr huVertex)).mpr hidxC

private lemma contourLeaves_upper_bound (t : PlaneTree) (m : ℕ) :
    contourLeaves t m ≤ (leafVertices t ((m + t.treeHeight) / 2 + 1)).length := by
  apply length_le_of_nodup_subset ((List.nodup_dedup _).filter _)
  intro u hu
  simp only [List.mem_filter, List.mem_dedup, decide_eq_true_eq] at hu
  obtain ⟨huTake, huleaf⟩ := hu
  have huC := List.mem_of_mem_take huTake
  have huVertex := (PlaneTree.mem_vertexContour_iff t u).mp huC
  have hidxC : t.vertexContour.idxOf u < m + 1 :=
    (List.mem_take_iff_idxOf_lt huC).mp huTake
  have hbal := PlaneTree.idxOf_vertexContour_add_length t u huVertex
  have hheight := PlaneTree.vertex_length_le_treeHeight huVertex
  have huV := (PlaneTree.mem_vertices_iff t u).mpr huVertex
  have hidxV : t.vertices.idxOf u < (m + t.treeHeight) / 2 + 1 := by omega
  simp only [leafVertices, List.mem_filter, decide_eq_true_eq]
  exact ⟨(List.mem_take_iff_idxOf_lt huV).mpr hidxV, huleaf⟩

private lemma contour_leaf_error_pointwise (t : PlaneTree) (n : ℕ)
    (hn : t.degreeCount 0 = n) (hnpos : 0 < n) (x : unitInterval) :
    |(leafCountingFunction t (2 * (t.size : ℝ) * (x : ℝ)) : ℝ) / n - (x : ℝ)| ≤
      leafClockError t.increments + (t.treeHeight : ℝ) / (2 * t.size) +
        2 / (t.size : ℝ) + 1 / ((n : ℝ) + 1) := by
  have htwo : (2 : ℝ) / (t.size : ℝ) = 2 * (1 / (t.size : ℝ)) := by ring
  rw [htwo]
  let m := ⌊2 * (t.size : ℝ) * (x : ℝ)⌋₊
  let l := (m + 1) / 2
  let r0 := (m + t.treeHeight) / 2 + 1
  let r := min t.size r0
  have hN : 0 < t.size := t.size_pos
  have hNR : (0 : ℝ) < t.size := by exact_mod_cast hN
  have hm : m = ⌊2 * (t.size : ℝ) * (x : ℝ)⌋₊ := rfl
  have hmreal : (m : ℝ) ≤ 2 * (t.size : ℝ) * (x : ℝ) := by
    rw [hm]
    exact Nat.floor_le (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) x.property.1)
  have hmle : m ≤ 2 * t.size := by
    have hmleR : (m : ℝ) ≤ 2 * (t.size : ℝ) :=
      hmreal.trans (by nlinarith [x.property.2, hNR])
    exact_mod_cast hmleR
  have hlle : l ≤ t.size := by dsimp [l]; omega
  have hrle : r ≤ t.size := min_le_left _ _
  have hlo := contourLeaves_lower_bound t m
  have hupp := contourLeaves_upper_bound t m
  rw [leafVertices_length] at hlo
  rw [← leafVertices_clamp t r0, leafVertices_length] at hupp
  change contourLeaves t m ≤ excursionLeafCount t.increments r at hupp
  change excursionLeafCount t.increments l ≤ contourLeaves t m at hlo
  have hcl := clock_error_at_prefix t n l hn hlle
  have hcr := clock_error_at_prefix t n r hn hrle
  have hil := lower_index_approx t.size m x hN hm
  have hir := upper_index_approx t.size m t.treeHeight x hN hm
  change |(l : ℝ) / t.size - (x : ℝ)| ≤ 1 / (t.size : ℝ) at hil
  change |(r : ℝ) / t.size - (x : ℝ)| ≤
    (t.treeHeight : ℝ) / (2 * t.size) + 2 / (t.size : ℝ) at hir
  rw [htwo] at hir
  rw [leafCountingFunction_eq_contourLeaves]
  have hloDiv : (excursionLeafCount t.increments l : ℝ) / (n + 1) ≤
      (contourLeaves t m : ℝ) / (n + 1) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hlo) (by positivity)
  have huppDiv : (contourLeaves t m : ℝ) / (n + 1) ≤
      (excursionLeafCount t.increments r : ℝ) / (n + 1) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hupp) (by positivity)
  have hH : 0 ≤ (t.treeHeight : ℝ) / (2 * (t.size : ℝ)) := by positivity
  have hInv : 0 ≤ 1 / (t.size : ℝ) := by positivity
  have hden : |(contourLeaves t m : ℝ) / (n + 1) - (x : ℝ)| ≤
      leafClockError t.increments + (t.treeHeight : ℝ) / (2 * t.size) +
        2 * (1 / (t.size : ℝ)) := by
    rw [abs_le]
    rw [abs_le] at hcl hcr hil hir
    constructor <;> linarith
  have hcount_le (j : ℕ) : excursionLeafCount t.increments j ≤ n := by
    change (t.increments.take j).count (-1) ≤ n
    rw [← hn, ← increments_count_neg_one]
    exact (List.take_sublist j t.increments).count_le (-1)
  have hLnNat : contourLeaves t m ≤ n := hupp.trans (hcount_le r)
  have hLn : (contourLeaves t m : ℝ) ≤ n := by exact_mod_cast hLnNat
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hn1R : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hdiffId : (contourLeaves t m : ℝ) / n - (contourLeaves t m : ℝ) / (n + 1) =
      (contourLeaves t m : ℝ) / (n * ((n : ℝ) + 1)) := by
    field_simp
    ring
  have hdiff_le : (contourLeaves t m : ℝ) / n - (contourLeaves t m : ℝ) / (n + 1) ≤
      1 / ((n : ℝ) + 1) := by
    rw [hdiffId]
    calc
      (contourLeaves t m : ℝ) / (n * ((n : ℝ) + 1)) ≤
          (n : ℝ) / (n * ((n : ℝ) + 1)) := by gcongr
      _ = 1 / ((n : ℝ) + 1) := by field_simp
  have hdiff_nonneg : 0 ≤ (contourLeaves t m : ℝ) / n -
      (contourLeaves t m : ℝ) / (n + 1) := by rw [hdiffId]; positivity
  calc
    |(contourLeaves t m : ℝ) / n - (x : ℝ)| =
        |((contourLeaves t m : ℝ) / (n + 1) - (x : ℝ)) +
          ((contourLeaves t m : ℝ) / n - (contourLeaves t m : ℝ) / (n + 1))| := by
      congr 1
      ring
    _ ≤ |(contourLeaves t m : ℝ) / (n + 1) - (x : ℝ)| +
        |(contourLeaves t m : ℝ) / n - (contourLeaves t m : ℝ) / (n + 1)| :=
      abs_add_le _ _
    _ ≤ (leafClockError t.increments + (t.treeHeight : ℝ) / (2 * t.size) +
          2 * (1 / (t.size : ℝ))) + 1 / ((n : ℝ) + 1) := by
      exact add_le_add hden ((abs_of_nonneg hdiff_nonneg).symm ▸ hdiff_le)



-- Copied from random-trees-lean,
-- BGW/StableTrees/LeafConditioning/LeafLimits/Amplitude.lean (private there).
private theorem treeHeight_eq_height_max' (t : PlaneTree) :
    ∃ i : Fin t.size, t.height i = t.treeHeight := by
  let _ : Nonempty (Fin t.size) := ⟨⟨0, t.size_pos⟩⟩
  obtain ⟨i, hi⟩ := Finite.exists_max t.height
  refine ⟨i, le_antisymm (Finset.le_sup (Finset.mem_univ i)) ?_⟩
  exact Finset.sup_le fun j _ => hi j

-- Copied from random-trees-lean,
-- BGW/StableTrees/LeafConditioning/LeafLimits/Amplitude.lean (private there).
private theorem normalized_treeHeight_le_norm' (t : PlaneTree) (B : ℕ → ℝ) :
    B t.size * (t.treeHeight : ℝ) / (t.size : ℝ) ≤
      ‖rescaledHeight t.size (B t.size / t.size) t.toLocallyFinite‖ := by
  obtain ⟨i, hi⟩ := treeHeight_eq_height_max' t
  have hn : (0 : ℝ) < t.size := by exact_mod_cast t.size_pos
  let x : Set.Icc (0 : ℝ) 1 := ⟨(i : ℝ) / (t.size : ℝ),
    div_nonneg (Nat.cast_nonneg _) hn.le,
    (div_le_one hn).mpr (by exact_mod_cast i.isLt.le)⟩
  have heval : rescaledHeight t.size (B t.size / t.size) t.toLocallyFinite x =
      B t.size * (t.height i : ℝ) / (t.size : ℝ) := by
    change B t.size / t.size * TailPair.treeHeightLin t.toLocallyFinite
      ((t.size : ℝ) * (x : ℝ)) = _
    rw [TailPair.treeHeightLin, dite_eq_left t.finiteVertices_toLocallyFinite]
    change B t.size / t.size *
      (PlaneTree.equivFiniteVertices.symm (PlaneTree.equivFiniteVertices t)).heightLin _ = _
    rw [Equiv.symm_apply_apply]
    dsimp [x]
    rw [show (t.size : ℝ) * ((i : ℝ) / (t.size : ℝ)) = (i : ℝ) by
      field_simp [hn.ne']]
    rw [PlaneTree.heightLin_natCast, PlaneTree.heightSeq_of_lt _ i.isLt]
    ring
  rw [← hi, ← heval]
  calc
    _ ≤ |rescaledHeight t.size (B t.size / t.size) t.toLocallyFinite x| := le_abs_self _
    _ = ‖rescaledHeight t.size (B t.size / t.size) t.toLocallyFinite x‖ :=
      (Real.norm_eq_abs _).symm
    _ ≤ _ := ContinuousMap.norm_coe_le_norm _ _

-- Copied from random-trees-lean,
-- BGW/StableTrees/LeafConditioning/LeafLimits/Amplitude.lean (private there).
private theorem leaf_normalized_height_tight' {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    {q : ℕ → ℕ} (hq : ∀ k, LeafAdmissible μ (q k))
    (hcoding : Tendsto (fun k => (leafTreeLaw μ (q k)).map (codingTriple B)) atTop
      (𝓝 (excTripleLaw θ))) :
    ∀ ε > 0, ∃ M > 0, ∀ k,
      (leafTreeLaw μ (q k) : Measure LocallyFinite.Tree).real
        {τ | M < B (treeSize τ) * ((toPlaneTree τ).treeHeight : ℝ) / treeSize τ} < ε := by
  intro ε hε
  let H := fun τ => rescaledHeight (treeSize τ) (B (treeSize τ) / treeSize τ) τ
  have hH : Measurable H := measurable_rescaledHeight_treeSize (fun n => B n / n)
  let P := fun k => (leafTreeLaw μ (q k)).map H
  let Q := (excTripleLaw θ).map (fun p => p.2.2)
  have hlim : Tendsto P atTop (𝓝 Q) := by
    have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      hcoding (continuous_snd.comp continuous_snd)
    apply ht.congr'
    exact Eventually.of_forall fun k => by
      apply ProbabilityMeasure.toMeasure_injective
      exact Measure.map_map (measurable_snd.comp measurable_snd) (measurable_codingTriple B)
  have hcompact : IsCompact (insert Q (range P)) := hlim.isCompact_insert_range
  have htight := isTightMeasureSet_of_isCompact_closure
    (S := insert Q (range P)) (by rw [hcompact.isClosed.closure_eq]; exact hcompact)
  obtain ⟨K, hK, hp⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight
    (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (half_pos hε))
  obtain ⟨C, hC⟩ := hK.bddAbove_image continuous_norm.continuousOn
  let M := max C 0 + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hCM : C < M := by dsimp [M]; linarith [le_max_left C 0]
  refine ⟨M, hM, fun k => ?_⟩
  have hsub : {τ | M < B (treeSize τ) * ((toPlaneTree τ).treeHeight : ℝ) / treeSize τ}
      ≤ᵐ[(leafTreeLaw μ (q k) : Measure LocallyFinite.Tree)]
      {τ | H τ ∉ K} := by
    filter_upwards [ae_leafTreeLaw_finite_le_treeSize (hq k)] with τ hτ hbad
    intro hmem
    obtain ⟨t, rfl⟩ := (LocallyFinite.exists_toLocallyFinite_iff τ).mpr hτ.1
    rw [toPlaneTree_toLocallyFinite, treeSize_toLocallyFinite] at hbad
    have hle := normalized_treeHeight_le_norm' t B
    have hknorm := hC ⟨H t.toLocallyFinite, hmem, rfl⟩
    change ‖rescaledHeight (treeSize t.toLocallyFinite)
      (B (treeSize t.toLocallyFinite) / treeSize t.toLocallyFinite) t.toLocallyFinite‖ ≤ C
      at hknorm
    rw [treeSize_toLocallyFinite] at hknorm
    exact (not_lt_of_ge (hle.trans (hknorm.trans hCM.le))) hbad
  have hpK := hp (P k).toMeasure
    ⟨P k, mem_insert_of_mem _ (mem_range_self k), rfl⟩
  change (P k).toMeasure Kᶜ ≤ _ at hpK
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply
    hH hK.measurableSet.compl] at hpK
  have hpKreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpK
  rw [ENNReal.toReal_ofReal (half_pos hε).le] at hpKreal
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans_lt
    (hpKreal.trans_lt (half_lt_self hε))

private lemma height_div_size_vanishes {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (leafTreeLaw mu (n + 2) : Measure LocallyFinite.Tree).real
      {τ | ε < ((toPlaneTree τ).treeHeight : ℝ) / (toPlaneTree τ).size}) atTop (𝓝 0) := by
  let q : ℕ → ℕ := fun n => n + 2
  let B : ℕ → ℝ := norming (stepLaw mu) 2
  have hqtop : Tendsto q atTop atTop := tendsto_add_atTop_nat 2
  have hadm (n : ℕ) : LeafAdmissible mu (q n) :=
    leafAdmissible_geometricTailOffspring geometricTailCriticalParam_mem (by dsimp [q]; omega)
  have hSD : StableDomain mu 2 B :=
    stableDomain_norming_finiteVariance isCritical_geometricTailCriticalOffspring
      (by
        have h1 : mu 1 = 0 := by
          rw [mu, geometricTailCriticalOffspring, geometricTailOffspring_one]
        rw [h1]
        exact zero_ne_one)
      memLp_geometricTailCriticalOffspring
  have hcoding := tendsto_leafCodingTriple hSD.critical hSD.nondegenerate
    isRealStableAttracted_geometricTailCriticalOffspring hqtop hadm
  have htight := leaf_normalized_height_tight' hadm hcoding
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨M, hM, htail⟩ := htight (η / 2) (half_pos hη)
  have hBtop := (Survival.tendsto_B_atTop hSD).comp hqtop
  filter_upwards [hBtop.eventually_gt_atTop (M / ε)] with n hscale
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hsub :
      {τ : LocallyFinite.Tree | ε < ((toPlaneTree τ).treeHeight : ℝ) / (toPlaneTree τ).size}
        ≤ᵐ[(leafTreeLaw mu (q n) : Measure LocallyFinite.Tree)]
      {τ | M < B (treeSize τ) * ((toPlaneTree τ).treeHeight : ℝ) / treeSize τ} := by
    filter_upwards [ae_leafTreeLaw_finite_le_treeSize (hadm n)] with τ hτ
    intro hbad
    by_contra hYbad
    have hYgood : B (treeSize τ) * ((toPlaneTree τ).treeHeight : ℝ) / treeSize τ ≤ M :=
      le_of_not_gt hYbad
    obtain ⟨t, rfl⟩ := (LocallyFinite.exists_toLocallyFinite_iff τ).mpr hτ.1
    rw [toPlaneTree_toLocallyFinite] at hbad hYgood
    rw [treeSize_toLocallyFinite] at hYgood
    have hqsize : q n ≤ t.size := by simpa only [treeSize_toLocallyFinite] using hτ.2
    have hBqpos : 0 < B (q n) := hSD.pos (q n) (by dsimp [q]; omega)
    have hBpos : 0 < B t.size := hSD.pos t.size (by dsimp [q] at hqsize; omega)
    have hBqle : B (q n) ≤ B t.size := hSD.monotone hqsize
    have hid : (t.treeHeight : ℝ) / t.size =
        (B t.size * (t.treeHeight : ℝ) / t.size) / B t.size := by
      field_simp
    have hbound : (t.treeHeight : ℝ) / t.size ≤ M / B t.size := by
      rw [hid]
      exact div_le_div_of_nonneg_right hYgood hBpos.le
    have hnorm : M / B t.size ≤ M / B (q n) := by
      apply (div_le_div_iff₀ hBpos hBqpos).mpr
      exact mul_le_mul_of_nonneg_left hBqle hM.le
    have hsmall : M / B (q n) < ε := by
      apply (div_lt_iff₀ hBqpos).mpr
      have hmul := (div_lt_iff₀ hε).mp hscale
      change M < B (q n) * ε at hmul
      nlinarith
    exact (not_lt_of_ge ((hbound.trans hnorm).trans hsmall.le)) hbad
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans_lt
    ((htail n).trans (half_lt_self hη))


private lemma shifted_main {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (leafTreeLaw mu (n + 2) : Measure LocallyFinite.Tree).real
      {τ | ε < ⨆ x : unitInterval,
        |(leafCountingFunction (toPlaneTree τ) (2 * ((toPlaneTree τ).size : ℝ) * x) : ℝ) /
          (n + 2) - x|}) atTop (𝓝 0) := by
  let q : ℕ → ℕ := fun n => n + 2
  let B : ℕ → ℝ := norming (stepLaw mu) 2
  have hqtop : Tendsto q atTop atTop := tendsto_add_atTop_nat 2
  have hadm (n : ℕ) : LeafAdmissible mu (q n) :=
    leafAdmissible_geometricTailOffspring geometricTailCriticalParam_mem (by dsimp [q]; omega)
  have hSD : StableDomain mu 2 B :=
    stableDomain_norming_finiteVariance isCritical_geometricTailCriticalOffspring
      (by
        have h1 : mu 1 = 0 := by
          rw [mu, geometricTailCriticalOffspring, geometricTailOffspring_one]
        rw [h1]
        exact zero_ne_one)
      memLp_geometricTailCriticalOffspring
  have hclock := tendsto_leafClockError_cond_leafCount ⟨B, hSD⟩ hqtop hadm
    (ε := ε / 4) (by positivity)
  have hheight := height_div_size_vanishes hε
  have hqlarge : ∀ᶠ n in atTop, 12 / ε < (q n : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hqtop).eventually_gt_atTop _
  have hsub : ∀ᶠ n in atTop,
      {τ : LocallyFinite.Tree | ε < ⨆ x : unitInterval,
        |(leafCountingFunction (toPlaneTree τ) (2 * ((toPlaneTree τ).size : ℝ) * x) : ℝ) /
          q n - x|}
        ≤ᵐ[(leafTreeLaw mu (q n) : Measure LocallyFinite.Tree)]
      {τ | ε / 4 < leafClockError (toPlaneTree τ).increments} ∪
        {τ | ε < ((toPlaneTree τ).treeHeight : ℝ) / (toPlaneTree τ).size} := by
    filter_upwards [hqlarge] with n hlarge
    have hmem : ∀ᵐ τ ∂(leafTreeLaw mu (q n) : Measure LocallyFinite.Tree),
        τ ∈ LocallyFinite.leafCountEvent (q n) := by
      rw [coe_leafTreeLaw (hadm n)]
      exact ProbabilityTheory.ae_cond_mem (Vervaat.Discrete.measurableSet_leafCountEvent (q n))
    filter_upwards [hmem] with τ hτ
    intro hbad
    by_cases hC : ε / 4 < leafClockError (toPlaneTree τ).increments
    · exact Or.inl hC
    · apply Or.inr
      show ε < ((toPlaneTree τ).treeHeight : ℝ) / (toPlaneTree τ).size
      by_contra hHbad
      have hE : leafClockError (toPlaneTree τ).increments ≤ ε / 4 := le_of_not_gt hC
      have hH : ((toPlaneTree τ).treeHeight : ℝ) / (toPlaneTree τ).size ≤ ε :=
        le_of_not_gt hHbad
      change ∃ t : PlaneTree, t.toLocallyFinite = τ ∧ t.degreeCount 0 = q n at hτ
      obtain ⟨t, rfl, hdeg⟩ := hτ
      rw [toPlaneTree_toLocallyFinite] at hbad hE hH
      have hqsize : q n ≤ t.size := by
        have hle := t.degreeCount_le_size 0
        rw [hdeg] at hle
        exact hle
      have hqposNat : 0 < q n := by dsimp [q]; omega
      have hqR : (0 : ℝ) < q n := by exact_mod_cast hqposNat
      have hNR : (0 : ℝ) < t.size := by exact_mod_cast t.size_pos
      have hhalf : (t.treeHeight : ℝ) / (2 * t.size) ≤ ε / 2 := by
        apply (div_le_iff₀ (mul_pos (by norm_num) hNR)).mpr
        have hHN := (div_le_iff₀ hNR).mp hH
        nlinarith
      have htwo : (2 : ℝ) / (t.size : ℝ) ≤ 2 / (q n : ℝ) := by
        apply (div_le_div_iff₀ hNR hqR).mpr
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hqsize) (by norm_num)
      have hone : 1 / ((q n : ℝ) + 1) ≤ 1 / (q n : ℝ) := by
        apply (div_le_div_iff₀ (by positivity) hqR).mpr
        nlinarith
      have hthree : 3 / (q n : ℝ) < ε / 4 := by
        apply (div_lt_iff₀ hqR).mpr
        have hmul := (div_lt_iff₀ hε).mp hlarge
        nlinarith
      have hsmall : 2 / (t.size : ℝ) + 1 / ((q n : ℝ) + 1) < ε / 4 := by
        have hle : 2 / (t.size : ℝ) + 1 / ((q n : ℝ) + 1) ≤ 3 / (q n : ℝ) := by
          have hid : 3 / (q n : ℝ) = 2 / (q n : ℝ) + 1 / (q n : ℝ) := by ring
          rw [hid]
          exact add_le_add htwo hone
        exact hle.trans_lt hthree
      have hpoint (x : unitInterval) :
          |(leafCountingFunction t (2 * (t.size : ℝ) * (x : ℝ)) : ℝ) / q n - (x : ℝ)| < ε := by
        apply (contour_leaf_error_pointwise t (q n) hdeg (by dsimp [q]; omega) x).trans_lt
        linarith
      have hsup : (⨆ x : unitInterval,
          |(leafCountingFunction t (2 * (t.size : ℝ) * (x : ℝ)) : ℝ) / q n - (x : ℝ)|) ≤ ε :=
        ciSup_le fun x => (hpoint x).le
      exact (not_lt_of_ge hsup) hbad
  have hsum := hclock.add hheight
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
  · exact Eventually.of_forall fun _ => measureReal_nonneg
  · filter_upwards [hsub] with n hn
    simpa only [q, Nat.cast_add, Nat.cast_ofNat, Measure.real] using
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hn)).trans
        (measureReal_union_le _ _)

theorem main {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      ProbabilityTheory.cond (LocallyFinite.bienaymeLaw mu.toMeasure)
        (LocallyFinite.leafCountEvent n)
        {τ | ε < ⨆ t : unitInterval,
          |(leafCountingFunction (toPlaneTree τ) (2 * ((toPlaneTree τ).size : ℝ) * t) : ℝ) / n -
            t|}) atTop (𝓝 0) := by
  have hadm (n : ℕ) : LeafAdmissible mu (n + 2) :=
    leafAdmissible_geometricTailOffspring geometricTailCriticalParam_mem (by omega)
  have hshift := ENNReal.tendsto_ofReal (shifted_main hε)
  simp only [ENNReal.ofReal_zero, coe_leafTreeLaw (hadm _), Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top _ _)] at hshift
  apply (tendsto_add_atTop_iff_nat 2).1
  simpa only [Nat.cast_add, Nat.cast_ofNat,
    BGW.StableTrees.LeafConditioning.leafCountEvent] using hshift


end

end NoncrossingConfigurations.Proofs.Numbered.Lemma2_2

