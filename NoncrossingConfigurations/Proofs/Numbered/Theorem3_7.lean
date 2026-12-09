module

public import NoncrossingConfigurations.Proofs.Numbered.Remark3_8
public import NoncrossingConfigurations.Proofs.Numbered.Proposition1_4Offspring
public import NoncrossingConfigurations.Proofs.Numbered.Lemma1_5
public import BGW.Combinatorics.Dissection.DualTreeAux13
public import BGW.Combinatorics.Dissection.DualTreeAux15
public import BGW.StableTrees.LeafConditioning.SpineLocalLimit
public import BGW.StableTrees.LeafConditioning.ForestLaw.Transport
public import BGW.StableTrees.LeafConditioning.Conditioning.Basics
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Proof of Theorem 3.7

The proof uses the first-child spine of the dual tree.  Rotation reduces the maximal vertex
degree to the root degree, and the side forests along the spine give the geometric tail bound.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set Asymptotics
open BGW BGW.Laminations BGW.Combinatorics.Dissection BGW.Combinatorics.NonCrossingTree
open BGW.StableTrees.LeafConditioning (toPlaneTree)
open scoped ENNReal NNReal BGW.LocallyFinite

namespace NoncrossingConfigurations.Proofs.Numbered.Theorem3_7

noncomputable section

private def leftSpineLength : BGW.PlaneTree → ℕ :=
  BGW.PlaneTree.fold fun rs => match rs with
    | [] => 0
    | r :: _ => r + 1

@[simp] private theorem leftSpineLength_leaf :
    leftSpineLength BGW.PlaneTree.leaf = 0 := by
  simp [leftSpineLength, BGW.PlaneTree.leaf]

@[simp] private theorem leftSpineLength_node_cons (s : BGW.PlaneTree)
    (ss : BGW.PlaneForest) :
    leftSpineLength (BGW.PlaneTree.node (s :: ss)) = leftSpineLength s + 1 := by
  simp [leftSpineLength]

-- Copied from random-trees-lean, BGW/StableTrees/LeafConditioning/SpineLocalLimit.lean
-- (private there).
private theorem degreeCount_zero_node_list (ts : BGW.PlaneForest) :
    (BGW.PlaneTree.node ts).degreeCount 0 = (if ts.length = 0 then 1 else 0) +
      (ts.map fun t => t.degreeCount 0).sum := by
  have hc (us : BGW.PlaneForest) : List.count 0 (List.map BGW.PlaneTree.degrees us).flatten =
      (us.map fun t => List.count 0 t.degrees).sum := by
    induction us with
    | nil => simp
    | cons u us ih => simp [List.count_append, ih]
  simp only [BGW.PlaneTree.degreeCount, BGW.PlaneTree.degrees_node, List.count_cons, hc]
  by_cases hlen : ts.length = 0
  · have hts : ts = [] := List.length_eq_zero_iff.mp hlen
    subst ts
    simp
  · simp [hlen]

private def spineTree : (j : ℕ) → (Fin j → BGW.PlaneForest) → BGW.PlaneTree
  | 0, _ => BGW.PlaneTree.leaf
  | j + 1, f => BGW.PlaneTree.node (spineTree j (Fin.tail f) :: f 0)

@[simp] private theorem spineTree_zero (f : Fin 0 → BGW.PlaneForest) :
    spineTree 0 f = BGW.PlaneTree.leaf := rfl

@[simp] private theorem spineTree_succ {j : ℕ} (f : Fin (j + 1) → BGW.PlaneForest) :
    spineTree (j + 1) f = BGW.PlaneTree.node (spineTree j (Fin.tail f) :: f 0) := rfl

private theorem leftSpineLength_spineTree {j : ℕ} (f : Fin j → BGW.PlaneForest) :
    leftSpineLength (spineTree j f) = j := by
  induction j with
  | zero => simp
  | succ j ih => simp [ih]

private theorem spineTree_injective {j : ℕ} :
    Function.Injective (spineTree j) := by
  induction j with
  | zero =>
      intro f g _
      funext i
      exact Fin.elim0 i
  | succ j ih =>
      intro f g h
      have hc := congrArg BGW.PlaneTree.children h
      simp only [spineTree_succ, BGW.PlaneTree.children_node, List.cons.injEq] at hc
      have ht := ih hc.1
      funext i
      refine Fin.cases ?_ ?_ i
      · exact hc.2
      · intro a
        exact congrFun ht a

private theorem spineTree_surjective {j : ℕ} (t : BGW.PlaneTree)
    (ht : leftSpineLength t = j) : ∃ f, spineTree j f = t := by
  induction j generalizing t with
  | zero =>
      cases t with
      | node ts =>
          cases ts with
          | nil => exact ⟨fun i => Fin.elim0 i, rfl⟩
          | cons s ss =>
              rw [leftSpineLength_node_cons] at ht
              omega
  | succ j ih =>
      cases t with
      | node ts =>
          cases ts with
          | nil =>
              change leftSpineLength BGW.PlaneTree.leaf = j + 1 at ht
              simp at ht
          | cons s ss =>
              have hs : leftSpineLength s = j := by
                rw [leftSpineLength_node_cons] at ht
                omega
              obtain ⟨f, hf⟩ := ih s hs
              exact ⟨Fin.cons ss f, by simp [hf, Fin.tail_cons]⟩

private def spineTreeEquiv (j : ℕ) :
    (Fin j → BGW.PlaneForest) ≃ {t : BGW.PlaneTree // leftSpineLength t = j} :=
  Equiv.ofBijective (fun f => ⟨spineTree j f, leftSpineLength_spineTree f⟩)
    ⟨fun f g h => spineTree_injective (congrArg Subtype.val h),
      fun t => by
        obtain ⟨f, hf⟩ := spineTree_surjective t.1 t.2
        exact ⟨f, Subtype.ext hf⟩⟩

section ForestConvolution

open BGW.StableTrees.LeafConditioning

-- Copied from random-trees-lean, BGW/StableTrees/LeafConditioning/SpineLocalLimit.lean
-- (private there), with the declarations renamed.
private noncomputable def forestMassW (w : ℕ → ℝ≥0∞) (j n : ℕ) : ℝ≥0∞ :=
  ∑' ts : PlaneForest, if ts.length = j ∧ forestLeafCount ts = n then
    (ts.map (PlaneTree.weight w)).prod else 0

private theorem forestMassW_zero (w : ℕ → ℝ≥0∞) (r : ℕ) :
    forestMassW w 0 r = if r = 0 then 1 else 0 := by
  classical
  unfold forestMassW
  by_cases hr : r = 0
  · subst r
    rw [tsum_eq_single []]
    · simp [forestLeafCount]
    · intro ts hts
      simp only [ite_eq_right_iff]
      intro h
      exact absurd (List.length_eq_zero_iff.mp h.1) hts
  · rw [ite_eq_right hr]
    apply ENNReal.tsum_eq_zero.mpr
    intro ts
    by_cases hts : ts = []
    · simp [hts, forestLeafCount, Ne.symm hr]
    · have hlen : ts.length ≠ 0 := fun h => hts (List.length_eq_zero_iff.mp h)
      simp [hlen]

private theorem forestMassW_append (w : ℕ → ℝ≥0∞) (a b r : ℕ) :
    forestMassW w (a + b) r = ∑' mn : ℕ × ℕ,
      if mn.1 + mn.2 = r then forestMassW w a mn.1 *
        forestMassW w b mn.2 else 0 := by
  classical
  let W : PlaneForest → ℝ≥0∞ := fun ts => (ts.map (PlaneTree.weight w)).prod
  let e : ({us : PlaneForest // us.length = a} × {vs : PlaneForest // vs.length = b}) ≃
      {ts : PlaneForest // ts.length = a + b} :=
    { toFun := fun z => ⟨z.1.1 ++ z.2.1, by simp [z.1.2, z.2.2]⟩
      invFun := fun ts =>
        (⟨ts.1.take a, by simp [List.length_take, ts.2]⟩,
          ⟨ts.1.drop a, by simp [ts.2]⟩)
      left_inv := by
        rintro ⟨⟨us, hu⟩, ⟨vs, hv⟩⟩
        simp [hu]
      right_inv := by
        intro ts
        exact Subtype.ext (List.take_append_drop a ts.1) }
  have hW (us vs : PlaneForest) : W (us ++ vs) = W us * W vs := by
    simp [W, List.map_append]
  let Q : PlaneForest × PlaneForest → ℝ≥0∞ := fun z =>
    if z.1.length = a ∧ z.2.length = b ∧ forestLeafCount z.1 + forestLeafCount z.2 = r
    then W z.1 * W z.2 else 0
  let g : PlaneForest × PlaneForest → ℕ × ℕ := fun z =>
    (forestLeafCount z.1, forestLeafCount z.2)
  calc
    forestMassW w (a + b) r = ∑' ts : PlaneForest,
        Set.indicator {ts : PlaneForest | ts.length = a + b}
          (fun ts => if forestLeafCount ts = r then W ts else 0) ts := by
      unfold forestMassW
      apply tsum_congr
      intro ts
      by_cases ht : ts.length = a + b <;> simp [Set.indicator, ht, W]
    _ = ∑' ts : {ts : PlaneForest // ts.length = a + b},
        if forestLeafCount ts.1 = r then W ts.1 else 0 :=
      (@tsum_subtype ℝ≥0∞ PlaneForest _ _ {ts : PlaneForest | ts.length = a + b}
        (fun ts => if forestLeafCount ts = r then W ts else 0)).symm
    _ = ∑' z : {us : PlaneForest // us.length = a} × {vs : PlaneForest // vs.length = b},
        if forestLeafCount (z.1.1 ++ z.2.1) = r then W (z.1.1 ++ z.2.1) else 0 := by
      exact (e.tsum_eq (fun ts => if forestLeafCount ts.1 = r then W ts.1 else 0)).symm
    _ = ∑' us : {us : PlaneForest // us.length = a},
        ∑' vs : {vs : PlaneForest // vs.length = b},
          if forestLeafCount (us.1 ++ vs.1) = r then W (us.1 ++ vs.1) else 0 :=
      @ENNReal.tsum_prod {us : PlaneForest // us.length = a}
        {vs : PlaneForest // vs.length = b}
        (fun us vs => if forestLeafCount (us.1 ++ vs.1) = r then W (us.1 ++ vs.1) else 0)
    _ = ∑' us : PlaneForest, Set.indicator {us : PlaneForest | us.length = a}
        (fun us => ∑' vs : {vs : PlaneForest // vs.length = b},
          if forestLeafCount (us ++ vs.1) = r then W (us ++ vs.1) else 0) us :=
      (@tsum_subtype ℝ≥0∞ PlaneForest _ _ {us : PlaneForest | us.length = a}
        (fun us => ∑' vs : {vs : PlaneForest // vs.length = b},
          if forestLeafCount (us ++ vs.1) = r then W (us ++ vs.1) else 0))
    _ = ∑' us : PlaneForest, ∑' vs : PlaneForest, Q (us, vs) := by
      apply tsum_congr
      intro us
      by_cases hu : us.length = a
      · simp only [Set.indicator, hu, Set.mem_ofPred_eq, ite_true]
        calc
          _ = ∑' vs : PlaneForest, Set.indicator {vs : PlaneForest | vs.length = b}
              (fun vs => if forestLeafCount (us ++ vs) = r then W (us ++ vs) else 0) vs :=
            @tsum_subtype ℝ≥0∞ PlaneForest _ _ {vs : PlaneForest | vs.length = b}
              (fun vs => if forestLeafCount (us ++ vs) = r then W (us ++ vs) else 0)
          _ = _ := by
            apply tsum_congr
            intro vs
            by_cases hv : vs.length = b <;>
              simp [Q, Set.indicator, hu, hv, forestLeafCount, List.map_append, hW]
      · simp only [Set.indicator, hu, Set.mem_ofPred_eq, ite_false]
        symm
        apply ENNReal.tsum_eq_zero.mpr
        intro vs
        simp [Q, hu]
    _ = ∑' z : PlaneForest × PlaneForest, Q z := ENNReal.tsum_prod.symm
    _ = ∑' mn : ℕ × ℕ, ∑' z : g ⁻¹' {mn}, Q z.1 :=
      (ENNReal.tsum_fiberwise Q g).symm
    _ = ∑' mn : ℕ × ℕ, if mn.1 + mn.2 = r then
        forestMassW w a mn.1 * forestMassW w b mn.2 else 0 := by
      apply tsum_congr
      rintro ⟨m, n⟩
      by_cases hmn : m + n = r
      · rw [tsum_subtype, @ENNReal.tsum_prod PlaneForest PlaneForest
          (fun us vs => Set.indicator (g ⁻¹' {(m, n)}) Q (us, vs))]
        simp only [hmn, ite_true]
        unfold forestMassW
        rw [← @ENNReal.tsum_mul_right PlaneForest
          (∑' vs : PlaneForest, if vs.length = b ∧ forestLeafCount vs = n then W vs else 0)
          (fun us => if us.length = a ∧ forestLeafCount us = m then W us else 0)]
        apply tsum_congr
        intro us
        rw [← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro vs
        by_cases hu : forestLeafCount us = m <;>
          by_cases hv : forestLeafCount vs = n <;>
            by_cases hua : us.length = a <;>
              by_cases hvb : vs.length = b <;>
                simp [Q, g, Set.indicator, hu, hv, hua, hvb, hmn]
      · simp only [hmn, ite_false]
        apply ENNReal.tsum_eq_zero.mpr
        intro z
        simp only [Q, ite_eq_right_iff]
        intro hz
        exfalso
        apply hmn
        have hzsum : forestLeafCount z.1.1 + forestLeafCount z.1.2 = m + n := by
          simpa [g] using congrArg (fun q : ℕ × ℕ => q.1 + q.2) z.2
        exact hzsum.symm.trans hz.2.2

private theorem forestMassW_vec (w : ℕ → ℝ≥0∞) {q : ℕ}
    (j : Fin q → ℕ) (r : ℕ) :
    (∑' f : Fin q → ℕ, if ∑ i, f i = r then ∏ i, forestMassW w (j i) (f i) else 0) =
      forestMassW w (∑ i, j i) r := by
  classical
  induction q generalizing r with
  | zero =>
      simp only [Fin.sum_univ_zero, forestMassW_zero]
      by_cases hr : r = 0
      · simp [hr]
      · simp [hr, Ne.symm hr]
  | succ q ih =>
      let e := Fin.consEquiv (fun _ : Fin (q + 1) => ℕ)
      rw [← e.tsum_eq]
      simp only [Fin.sum_univ_succ, Fin.prod_univ_succ]
      change (∑' z : ℕ × (Fin q → ℕ), if z.1 + ∑ i, z.2 i = r then
        forestMassW w (j 0) z.1 * ∏ i : Fin q,
          forestMassW w (j i.succ) (z.2 i) else 0) = _
      rw [@ENNReal.tsum_prod ℕ (Fin q → ℕ) (fun m f =>
        if m + ∑ i, f i = r then forestMassW w (j 0) m *
          ∏ i : Fin q, forestMassW w (j i.succ) (f i) else 0)]
      calc
        _ = ∑' m : ℕ, ∑' n : ℕ, if m + n = r then
            forestMassW w (j 0) m *
              forestMassW w (∑ i : Fin q, j i.succ) n else 0 := by
          apply tsum_congr
          intro m
          let H : (Fin q → ℕ) → ℝ≥0∞ := fun f =>
            if m + ∑ i, f i = r then forestMassW w (j 0) m *
              ∏ i : Fin q, forestMassW w (j i.succ) (f i) else 0
          change (∑' f, H f) = ∑' n : ℕ, if m + n = r then
            forestMassW w (j 0) m * forestMassW w (∑ i : Fin q, j i.succ) n else 0
          calc
            _ = ∑' n : ℕ, ∑' f : (fun f : Fin q → ℕ => ∑ i, f i) ⁻¹' {n}, H f.1 :=
              (ENNReal.tsum_fiberwise H (fun f : Fin q → ℕ => ∑ i, f i)).symm
            _ = ∑' n : ℕ, if m + n = r then forestMassW w (j 0) m *
                (∑' f : Fin q → ℕ, if ∑ i, f i = n then
                  ∏ i : Fin q, forestMassW w (j i.succ) (f i) else 0) else 0 := by
              apply tsum_congr
              intro n
              rw [tsum_subtype]
              by_cases hmn : m + n = r
              · simp only [hmn, ite_true]
                rw [← ENNReal.tsum_mul_left]
                apply tsum_congr
                intro f
                by_cases hf : ∑ i, f i = n <;> simp [H, Set.indicator, hf, hmn]
              · simp only [hmn, ite_false]
                apply ENNReal.tsum_eq_zero.mpr
                intro f
                by_cases hf : ∑ i, f i = n <;> simp [H, Set.indicator, hf, hmn]
            _ = ∑' n : ℕ, if m + n = r then forestMassW w (j 0) m *
                forestMassW w (∑ i : Fin q, j i.succ) n else 0 := by
              apply tsum_congr
              intro n
              rw [ih (fun i => j i.succ) n]
        _ = forestMassW w (j 0 + ∑ i : Fin q, j i.succ) r :=
          (@ENNReal.tsum_prod ℕ ℕ (fun m n => if m + n = r then
            forestMassW w (j 0) m *
              forestMassW w (∑ i : Fin q, j i.succ) n else 0)).symm.trans
            (forestMassW_append w (j 0) (∑ i : Fin q, j i.succ) r).symm


end ForestConvolution

section ForestLawWeight

open BGW.StableTrees.LeafConditioning

-- Copied from random-trees-lean, BGW/StableTrees/LeafConditioning/SpineLocalLimit.lean
-- (private there).
private theorem psi_eq_forestMassW (μ : PMF ℕ) (j n : ℕ) :
    psi μ n j = forestMassW (fun d => μ d) j n := by
  classical
  have hm (p : ℕ) : MeasurableSet (forestEvent j p n) := by
    let lift : (Fin j → PlaneTree) → (Fin j → LocallyFinite.Tree) :=
      fun ts i => (ts i).toLocallyFinite
    have he : forestEvent j p n = lift ''
        {ts | (∑ i, (ts i).size = p) ∧ (∑ i, (ts i).degreeCount 0 = n)} := by
      ext F
      constructor
      · rintro ⟨ts, hp, hn, rfl⟩
        exact ⟨ts, ⟨hp, hn⟩, rfl⟩
      · rintro ⟨ts, ⟨hp, hn⟩, rfl⟩
        exact ⟨ts, hp, hn, rfl⟩
    rw [he]
    exact ((Set.to_countable _).image _).measurableSet
  have hdisj : Pairwise (Function.onFun Disjoint fun p => forestEvent j p n) := by
    intro p q hpq
    apply Set.disjoint_left.mpr
    intro F hp hq
    obtain ⟨ts, hps, -, hF⟩ := hp
    obtain ⟨us, hqs, -, hG⟩ := hq
    have htu : ts = us := by
      funext i
      exact PlaneTree.toLocallyFinite_injective (congrFun (hF.symm.trans hG) i)
    subst us
    exact hpq (hps.symm.trans hqs)
  unfold psi BGW.StableTrees.LeafConditioning.forestLeafCountEvent
  rw [measure_iUnion hdisj hm]
  simp_rw [BGW.StableTrees.LeafConditioning.ForestLaw.Transport.pi_bienaymeLaw_forestEvent]
  simp only [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)]
  unfold forestLeafWeight forestMassW
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro ts
  by_cases hlen : ts.length = j
  · by_cases hleaf : forestLeafCount ts = n
    · simp [hlen, hleaf]
    · simp [hlen, hleaf]
  · simp [hlen]


end ForestLawWeight

-- Copied from random-trees-lean, NoncrossingConfigurations/Proofs/Numbered/Lemma3_3.lean
-- (private there).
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

private theorem leafNormalizer_eq_treeLaw (n : ℕ) :
    BGW.LocallyFinite.leafOnlyNormalizer mu n =
      LocallyFinite.bienaymeLaw mu.toMeasure (LocallyFinite.leafCountEvent n) := by
  rw [LocallyFinite.bienaymeLaw_leafCountEvent mu Proposition1_4Offspring.main.2.2.2.2.1 n]

private theorem treeLaw_eq_forestMass (n : ℕ) :
    LocallyFinite.bienaymeLaw mu.toMeasure (LocallyFinite.leafCountEvent n) =
      forestMassW mu 1 n := by
  change LocallyFinite.bienaymeLaw mu.toMeasure
    (BGW.StableTrees.LeafConditioning.leafCountEvent n) = _
  rw [← BGW.StableTrees.LeafConditioning.Conditioning.Basics.psi_one]
  exact psi_eq_forestMassW mu 1 n

private theorem forestMass_bound {C : ℝ}
    (hC : ∀ i n : ℕ, 1 ≤ i → 1 ≤ n →
      (Measure.pi fun _ : Fin i => LocallyFinite.bienaymeLaw mu.toMeasure).real
          (NoncrossingConfigurations.forestLeafCountEvent i n) ≤
        C * i * (LocallyFinite.bienaymeLaw mu.toMeasure).real
          (LocallyFinite.leafCountEvent n)) {i n : ℕ} (hi : 1 ≤ i) (hn : 1 ≤ n) :
    (forestMassW mu i n).toReal ≤ C * i * (forestMassW mu 1 n).toReal := by
  rw [← psi_eq_forestMassW, ← psi_eq_forestMassW,
    BGW.StableTrees.LeafConditioning.Conditioning.Basics.psi_one]
  unfold BGW.StableTrees.LeafConditioning.psi
  rw [← forest_leaf_event_eq]
  exact hC i n hi hn

private def forestWeight (f : BGW.PlaneForest) : ℝ≥0∞ :=
  (f.map (BGW.PlaneTree.weight mu)).prod

private theorem spineTree_weight {j : ℕ} (f : Fin j → BGW.PlaneForest) :
    BGW.PlaneTree.weight mu (spineTree j f) =
      mu 0 * ∏ a, (mu ((f a).length + 1) * forestWeight (f a)) := by
  induction j with
  | zero => simp [BGW.PlaneTree.weight_leaf]
  | succ j ih =>
      rw [spineTree_succ, BGW.PlaneTree.weight_node]
      simp only [List.length_cons, List.map_cons, List.prod_cons, ih]
      rw [Fin.prod_univ_succ]
      simp only [forestWeight]
      simp only [Fin.tail]
      ac_rfl

private theorem spineTree_degreeCount_zero {j : ℕ} (f : Fin j → BGW.PlaneForest) :
    (spineTree j f).degreeCount 0 = 1 + ∑ a, BGW.StableTrees.LeafConditioning.forestLeafCount (f a) := by
  induction j with
  | zero =>
      change (BGW.PlaneTree.node []).degreeCount 0 = _
      simp [degreeCount_zero_node_list]
  | succ j ih =>
      rw [spineTree_succ, degreeCount_zero_node_list]
      simp only [List.length_cons, Nat.succ_ne_zero, ↓reduceIte, List.map_cons,
        List.sum_cons, ih]
      simp [BGW.StableTrees.LeafConditioning.forestLeafCount, Fin.sum_univ_succ,
        Nat.add_comm, Nat.add_left_comm, Fin.tail]

section DependentForests

open BGW.PlaneTree BGW.StableTrees.LeafConditioning

-- Copied from random-trees-lean, BGW/Spine/GenerationSizeBias.lean and
-- BGW/Spine/LeafCountCut.lean (private there), with declarations renamed.
private theorem sum_pi_fin_prod_aux (g : ℕ) (D : Fin g → Type)
    (w : ∀ i, D i → ℝ≥0∞) :
    (∑' x : ∀ i, D i, ∏ i, w i (x i)) = ∏ i, ∑' y : D i, w i y := by
  induction g with
  | zero => simp
  | succ g ih =>
    calc
      _ = ∑' p : D 0 × (∀ i : Fin g, D i.succ),
          w 0 ((Fin.consEquiv D) p 0) *
            ∏ i : Fin g, w i.succ ((Fin.consEquiv D) p i.succ) :=
        by simpa only [Fin.prod_univ_succ] using
          ((Fin.consEquiv D).tsum_eq (fun x => ∏ i, w i (x i))).symm
      _ = ∑' p : D 0 × (∀ i : Fin g, D i.succ),
          w 0 p.1 * ∏ i : Fin g, w i.succ (p.2 i) := by
        apply tsum_congr
        intro p
        simp [Fin.consEquiv]
      _ = ∑' x : D 0, ∑' y : ∀ i : Fin g, D i.succ,
          w 0 x * ∏ i : Fin g, w i.succ (y i) :=
        @ENNReal.tsum_prod (D 0) (∀ i : Fin g, D i.succ)
          (fun x y => w 0 x * ∏ i : Fin g, w i.succ (y i))
      _ = ∑' x : D 0, w 0 x * ∏ i : Fin g, ∑' z : D i.succ, w i.succ z := by
        apply tsum_congr
        intro x
        rw [ENNReal.tsum_mul_left]
        exact congrArg (w 0 x * ·)
          (ih (fun i : Fin g => D i.succ) (fun i => w i.succ))
      _ = _ := by rw [ENNReal.tsum_mul_right, Fin.prod_univ_succ]
private theorem sum_family_size (g Q : ℕ) (D : Fin g → Type)
    (s : ∀ i, D i → ℕ) (w : ∀ i, D i → ℝ≥0∞) :
    (∑' x : ∀ i, D i, if ∑ i, s i (x i) = Q then ∏ i, w i (x i) else 0) =
      ∑' q : Fin g → ℕ, if ∑ i, q i = Q then
        ∏ i, (∑' x : D i, if s i x = q i then w i x else 0) else 0 := by classical
  symm
  calc
    _ = ∑' q : Fin g → ℕ, ∑' x : ∀ i, D i,
        if (∑ i, q i = Q) ∧ (∀ i, s i (x i) = q i) then ∏ i, w i (x i) else 0 := by
      apply tsum_congr
      intro q
      by_cases hq : ∑ i, q i = Q
      · simp only [hq, true_and, ite_true]
        rw [← sum_pi_fin_prod_aux]
        apply tsum_congr
        intro x
        by_cases hx : ∀ i, s i (x i) = q i
        · simp [hx]
        · rw [ite_eq_right hx]
          push Not at hx
          obtain ⟨i, hi⟩ := hx
          exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
      · simp [hq]
    _ = ∑' x : ∀ i, D i, ∑' q : Fin g → ℕ,
        if (∑ i, q i = Q) ∧ (∀ i, s i (x i) = q i) then ∏ i, w i (x i) else 0 :=
      ENNReal.tsum_comm
    _ = _ := by
      apply tsum_congr
      intro x
      rw [tsum_eq_single (fun i => s i (x i))]
      · simp
      · intro q hq
        rw [ite_eq_right]
        rintro ⟨-, hx⟩
        exact hq (funext fun i => (hx i).symm)
private def treeVecEquiv (d : ℕ) :
    (Fin d → PlaneTree) ≃ {ts : PlaneForest // ts.length = d} where
  toFun f := ⟨List.ofFn f, List.length_ofFn⟩
  invFun ts i := ts.1[i.val]'(by simpa only [ts.2] using i.isLt)
  left_inv f := by
    funext i
    simp only [List.getElem_ofFn]
  right_inv ts := by
    apply Subtype.ext
    apply List.ext_getElem
    · simp only [List.length_ofFn, ts.2]
    · intro n hn hn'
      simp only [List.getElem_ofFn]
private theorem sum_treeVector_leaf (μ : PMF ℕ) (d q : ℕ) :
    (∑' ts : Fin d → PlaneTree,
      if ∑ i, (ts i).degreeCount 0 = q then ∏ i, weight μ (ts i) else 0) =
        forestMassW (fun k => μ k) d q := by
  classical
  let F : {ts : PlaneForest // ts.length = d} → ℝ≥0∞ := fun ts =>
    if forestLeafCount ts.1 = q then (ts.1.map (weight μ)).prod else 0
  let A : Set PlaneForest := {ts | ts.length = d}
  unfold forestMassW
  calc
    (∑' ts : Fin d → PlaneTree,
        if ∑ i, (ts i).degreeCount 0 = q then ∏ i, weight μ (ts i) else 0) =
      ∑' ts : Fin d → PlaneTree, F (treeVecEquiv d ts) := by
      apply tsum_congr
      intro ts
      simp only [F, treeVecEquiv, Equiv.coe_fn_mk, forestLeafCount, List.map_ofFn,
        Function.comp_apply, List.sum_ofFn, List.prod_ofFn]
    _ = ∑' ts : {ts : PlaneForest // ts.length = d}, F ts :=
      (treeVecEquiv d).tsum_eq F
    _ = ∑' ts : PlaneForest, A.indicator
        (fun ts => if forestLeafCount ts = q then (ts.map (weight μ)).prod else 0) ts :=
      (@tsum_subtype ℝ≥0∞ PlaneForest _ _ A
        (fun ts => if forestLeafCount ts = q then (ts.map (weight μ)).prod else 0))
    _ = ∑' ts : PlaneForest,
        if ts.length = d ∧ forestLeafCount ts = q then (ts.map (weight μ)).prod else 0 := by
      apply tsum_congr
      intro ts
      by_cases hd : ts.length = d <;> simp [A, Set.indicator, hd]

private theorem sum_offSpine_leaf (μ : PMF ℕ) (g q : ℕ) (d : Fin g → ℕ) :
    (∑' off : ∀ i, Fin (d i) → PlaneTree,
      if ∑ i, ∑ j : Fin (d i), (off i j).degreeCount 0 = q then
        ∏ i, ∏ j : Fin (d i), weight μ (off i j) else 0) =
      forestMassW (fun k => μ k) (∑ i, d i) q := by
  rw [sum_family_size g q (fun i => Fin (d i) → PlaneTree)
    (fun i off => ∑ j : Fin (d i), (off j).degreeCount 0)
    (fun i off => ∏ j : Fin (d i), weight μ (off j))]
  simp_rw [sum_treeVector_leaf]
  exact forestMassW_vec (fun k => μ k) d q


end DependentForests

private def sideDataMap (j : ℕ)
    (z : Σ d : Fin j → ℕ, ∀ a, Fin (d a) → BGW.PlaneTree) :
    Fin j → BGW.PlaneForest := fun a => List.ofFn (z.2 a)

private def sideDataEquiv (j : ℕ) :
    (Σ d : Fin j → ℕ, ∀ a, Fin (d a) → BGW.PlaneTree) ≃
      (Fin j → BGW.PlaneForest) := by
  apply Equiv.ofBijective (sideDataMap j)
  constructor
  · rintro ⟨d, off⟩ ⟨e, off'⟩ h
    have hd : d = e := by
      funext a
      have ha := congrFun h a
      exact (List.length_ofFn).symm.trans ((congrArg List.length ha).trans List.length_ofFn)
    subst e
    have ho : off = off' := by
      funext a i
      have ha := congrArg (fun l : BGW.PlaneForest => l[i.val]?) (congrFun h a)
      simp only [sideDataMap] at ha
      simpa using ha
    subst off'
    rfl
  · intro f
    refine ⟨⟨fun a => (f a).length,
      fun a i => (f a)[i.val]'(by simp)⟩, ?_⟩
    funext a
    simp [sideDataMap]

@[simp] private theorem sideDataEquiv_apply {j : ℕ}
    (z : Σ d : Fin j → ℕ, ∀ a, Fin (d a) → BGW.PlaneTree) :
    sideDataEquiv j z = sideDataMap j z := rfl

private noncomputable def rawSpineMass (j n : ℕ) : ℝ≥0∞ :=
  ∑' t : BGW.PlaneTree, if leftSpineLength t = j ∧ t.degreeCount 0 = n then
    BGW.PlaneTree.weight mu t else 0

private theorem rawSpineMass_eq_tuples (j n : ℕ) :
    rawSpineMass j n = mu 0 * ∑' f : Fin j → BGW.PlaneForest,
      if 1 + ∑ a, BGW.StableTrees.LeafConditioning.forestLeafCount (f a) = n then
        ∏ a, (mu ((f a).length + 1) * forestWeight (f a)) else 0 := by
  classical
  calc
    rawSpineMass j n = ∑' t : BGW.PlaneTree,
        Set.indicator {t : BGW.PlaneTree | leftSpineLength t = j}
          (fun t => if t.degreeCount 0 = n then BGW.PlaneTree.weight mu t else 0) t := by
      unfold rawSpineMass
      apply tsum_congr
      intro t
      by_cases ht : leftSpineLength t = j <;> simp [Set.indicator, ht]
    _ = ∑' t : {t : BGW.PlaneTree // leftSpineLength t = j},
        if t.1.degreeCount 0 = n then BGW.PlaneTree.weight mu t.1 else 0 :=
      (@tsum_subtype ℝ≥0∞ BGW.PlaneTree _ _ {t : BGW.PlaneTree | leftSpineLength t = j}
        (fun t => if t.degreeCount 0 = n then BGW.PlaneTree.weight mu t else 0)).symm
    _ = ∑' f : Fin j → BGW.PlaneForest,
        if (spineTree j f).degreeCount 0 = n then
          BGW.PlaneTree.weight mu (spineTree j f) else 0 := by
      exact ((spineTreeEquiv j).tsum_eq (fun t =>
        if t.1.degreeCount 0 = n then BGW.PlaneTree.weight mu t.1 else 0)).symm
    _ = _ := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro f
      rw [spineTree_degreeCount_zero, spineTree_weight]
      by_cases ht : 1 + ∑ a, BGW.StableTrees.LeafConditioning.forestLeafCount (f a) = n <;>
        simp [ht]

private theorem rawSpineMass_eq_sideData {j n : ℕ} (hn : 1 ≤ n) :
    rawSpineMass j n = mu 0 * ∑' d : Fin j → ℕ,
      (∏ a, mu (d a + 1)) * forestMassW mu (∑ a, d a) (n - 1) := by
  classical
  rw [rawSpineMass_eq_tuples, ← (sideDataEquiv j).tsum_eq, ENNReal.tsum_sigma']
  apply congrArg (mu 0 * ·)
  apply tsum_congr
  intro d
  rw [← sum_offSpine_leaf mu j (n - 1) d]
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro off
  simp only [sideDataEquiv_apply, sideDataMap, List.length_ofFn,
    BGW.StableTrees.LeafConditioning.forestLeafCount, List.map_ofFn, List.sum_ofFn,
    Function.comp_apply, forestWeight, List.prod_ofFn, Finset.prod_mul_distrib]
  have hn' : 1 + (n - 1) = n := by omega
  by_cases h : 1 + ∑ a, ∑ i : Fin (d a), (off a i).degreeCount 0 = n
  · have h' : ∑ a, ∑ i : Fin (d a), (off a i).degreeCount 0 = n - 1 := by omega
    simp [h', hn']
  · have h' : ∑ a, ∑ i : Fin (d a), (off a i).degreeCount 0 ≠ n - 1 := by omega
    simp [h, h']

private noncomputable def branchTotal : ℝ≥0∞ := ∑' k : ℕ, mu (k + 1)
private noncomputable def branchFirst : ℝ≥0∞ := ∑' k : ℕ, (k : ℝ≥0∞) * mu (k + 1)

private theorem branchTotal_ne_top : branchTotal ≠ ∞ := by
  have h := tsum_eq_zero_add' (f := fun k => mu k) ENNReal.summable
  rw [PMF.tsum_coe] at h
  change 1 = mu 0 + branchTotal at h
  intro htop
  rw [htop, add_top] at h
  exact ENNReal.one_ne_top h

private theorem branchTotal_add_mu_zero : branchTotal + mu 0 = 1 := by
  have h := tsum_eq_zero_add' (f := fun k => mu k) ENNReal.summable
  rw [PMF.tsum_coe] at h
  change 1 = mu 0 + branchTotal at h
  rw [add_comm, ← h]

private theorem branchFirst_add_total : branchFirst + branchTotal = 1 := by
  have h := (BGW.StableTrees.isCritical_iff_offspringMean_eq_one mu).mp
    Proposition1_4Offspring.main.2.2.1
  rw [LocallyFinite.offspringMean_toMeasure] at h
  rw [tsum_eq_zero_add' ENNReal.summable] at h
  simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_add, Nat.cast_one, add_mul,
    one_mul] at h
  rw [ENNReal.tsum_add] at h
  exact h

private theorem branchFirst_eq : branchFirst = mu 0 := by
  apply WithTop.add_right_cancel branchTotal_ne_top
  calc
    branchFirst + branchTotal = 1 := branchFirst_add_total
    _ = branchTotal + mu 0 := branchTotal_add_mu_zero.symm
    _ = mu 0 + branchTotal := add_comm _ _

private theorem branchTotal_toReal : branchTotal.toReal = Real.sqrt 2 - 1 := by
  have hsqrt : 0 < 2 - Real.sqrt 2 := by
    have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have h := congrArg ENNReal.toReal branchTotal_add_mu_zero
  rw [ENNReal.toReal_add branchTotal_ne_top (mu.apply_ne_top 0),
    Proposition1_4Offspring.main.2.2.2.1, ENNReal.toReal_one,
    ENNReal.toReal_ofReal hsqrt.le] at h
  linarith

private noncomputable def pathProductSum (j : ℕ) : ℝ≥0∞ :=
  ∑' d : Fin j → ℕ, ∏ a, mu (d a + 1)

private theorem pathProductSum_eq (j : ℕ) : pathProductSum j = branchTotal ^ j := by
  unfold pathProductSum branchTotal
  rw [sum_pi_fin_prod_aux j (fun _ : Fin j => ℕ) (fun _ k => mu (k + 1))]
  simp

private noncomputable def pathWeightedSum (j : ℕ) : ℝ≥0∞ :=
  ∑' d : Fin j → ℕ, (∑ a, d a : ℕ) * ∏ a, mu (d a + 1)

private theorem pathWeightedSum_succ (j : ℕ) :
    pathWeightedSum (j + 1) = branchFirst * pathProductSum j + branchTotal * pathWeightedSum j := by
  let e := Fin.consEquiv (fun _ : Fin (j + 1) => ℕ)
  unfold pathWeightedSum
  rw [← e.tsum_eq, ENNReal.tsum_prod']
  simp only [e, Fin.consEquiv, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.cons_zero,
    Fin.cons_succ, Fin.prod_univ_succ, Nat.cast_add]
  rw [show (∑' (a : ℕ) (d : Fin j → ℕ), ((a : ℝ≥0∞) + (∑ i, d i : ℕ)) *
      (mu (a + 1) * ∏ i, mu (d i + 1))) =
    ∑' (a : ℕ) (d : Fin j → ℕ),
      ((a : ℝ≥0∞) * mu (a + 1) * ∏ i, mu (d i + 1) +
        mu (a + 1) * ((∑ i, d i : ℕ) * ∏ i, mu (d i + 1))) by
    apply tsum_congr
    intro a
    apply tsum_congr
    intro d
    push_cast
    rw [add_mul]
    ac_rfl]
  simp_rw [ENNReal.tsum_add]
  simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  rfl

private theorem pathWeightedSum_eq (j : ℕ) :
    pathWeightedSum j = (j : ℝ≥0∞) * branchFirst * branchTotal ^ (j - 1) := by
  induction j with
  | zero => simp [pathWeightedSum]
  | succ j ih =>
      rw [pathWeightedSum_succ, ih, pathProductSum_eq, branchFirst_eq]
      cases j with
      | zero => simp
      | succ j =>
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
          ring

private noncomputable def leftPairs (t : BGW.PlaneTree) : Finset (ℕ × ℕ) :=
  (BGW.Combinatorics.Dissection.Internal.leafPairs t).filter fun p => p.1 = 0 ∧ 1 < p.2

open BGW.Combinatorics.Dissection.Internal
open BGW.PlaneTree

private theorem mem_leftPairs_of_node_cons {t : BGW.PlaneTree}
    (s : BGW.PlaneTree) (ss : BGW.PlaneForest) (ht : BGW.Combinatorics.Dissection.Internal.UnaryFree t)
    (hts : node (s :: ss) = t) (p : ℕ × ℕ) :
    p ∈ leftPairs t ↔ p = (0, BGW.Combinatorics.Dissection.Internal.leafNumber t) ∨
      p ∈ leftPairs s := by
  subst t
  have hs0 : (node (s :: ss)).children[0]? = some s := by simp
  have hlt : BGW.Combinatorics.Dissection.Internal.leafNumber s <
      BGW.Combinatorics.Dissection.Internal.leafNumber (node (s :: ss)) := by
    exact BGW.Combinatorics.Dissection.Internal.leafNumber_child_lt ht hs0
  have hroot : 1 < BGW.Combinatorics.Dissection.Internal.leafNumber (node (s :: ss)) := by
    have := BGW.Combinatorics.Dissection.Internal.leafNumber_pos s
    omega
  constructor
  · intro hp
    obtain ⟨hp, hp0, hp1⟩ := Finset.mem_filter.mp hp
    obtain ⟨a, r, ha, hp2⟩ := (mem_leafPairs _ _).mp hp
    cases a with
    | nil =>
        have hr : r = node (s :: ss) := (congrArg Prod.snd (Option.some.inj ha)).symm
        subst r
        rw [hp0, Nat.zero_add] at hp2
        exact Or.inl (Prod.ext hp0 hp2)
    | cons i a =>
        simp only [locate, BGW.PlaneTree.children_node,
        BGW.Combinatorics.Dissection.Internal.precedingLeaves, zero_add] at ha
        obtain ⟨q, hq, ha⟩ := Option.bind_eq_some_iff.mp ha
        have hi : i = 0 := by
          by_contra hi
          have hb := BGW.Combinatorics.Dissection.Internal.child_interval_before hs0
            (show 0 < i by omega)
          simp only [BGW.Combinatorics.Dissection.Internal.precedingLeaves, List.take_zero,
            List.map_nil, List.sum_nil, zero_add, BGW.PlaneTree.children_node] at hb
          have hh := (locate_bounds ha).1
          have hsleaf := BGW.Combinatorics.Dissection.Internal.leafNumber_pos s
          rw [hp0] at hh
          omega
        subst i
        have hqs : q = s := by
          have hq' : (some s : Option BGW.PlaneTree) = some q := by simpa using hq
          exact (Option.some.inj hq').symm
        subst q
        exact Or.inr (Finset.mem_filter.mpr
          ⟨(mem_leafPairs s p).mpr ⟨a, r, by simpa using ha, hp2⟩, hp0, hp1⟩)
  · intro hp
    rcases hp with rfl | hp
    · exact Finset.mem_filter.mpr ⟨root_mem_leafPairs _, rfl, hroot⟩
    · obtain ⟨hp, hp0, hp1⟩ := Finset.mem_filter.mp hp
      obtain ⟨a, r, ha, hp2⟩ := (mem_leafPairs s p).mp hp
      apply Finset.mem_filter.mpr
      refine ⟨(mem_leafPairs _ _).mpr ⟨0 :: a, r, ?_, hp2⟩, hp0, hp1⟩
      simp only [locate, BGW.PlaneTree.children_node, List.getElem?_cons_zero,
        BGW.Combinatorics.Dissection.Internal.precedingLeaves, List.take_zero,
        List.map_nil, List.sum_nil, zero_add, Option.bind_some]
      simpa using ha

private theorem leftPairs_card {t : BGW.PlaneTree} (ht : BGW.Combinatorics.Dissection.Internal.UnaryFree t) :
    (leftPairs t).card = leftSpineLength t := by
  induction t with
  | node ts ih =>
      cases ts with
      | nil =>
          have hzero : leftPairs (node []) = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro p hp
            obtain ⟨hp, hp0, hp1⟩ := Finset.mem_filter.mp hp
            obtain ⟨a, r, ha, hp2⟩ := (mem_leafPairs _ _).mp hp
            cases a with
            | nil =>
                have hr : r = node [] := (congrArg Prod.snd (Option.some.inj ha)).symm
                subst r
                have hp2' : p.2 = 1 := by
                  simpa [hp0, BGW.Combinatorics.Dissection.Internal.leafNumber,
                    BGW.PlaneTree.degrees, BGW.PlaneTree.fold_node] using hp2
                omega
            | cons i a => simp [locate] at ha
          simp [hzero]
          change 0 = leftSpineLength BGW.PlaneTree.leaf
          simp
      | cons s ss =>
          have hsuf : BGW.Combinatorics.Dissection.Internal.UnaryFree s :=
            BGW.Combinatorics.Dissection.Internal.unaryFree_child ht (by simp)
          have hs0 : (node (s :: ss)).children[0]? = some s := by simp
          have hlt : BGW.Combinatorics.Dissection.Internal.leafNumber s <
              BGW.Combinatorics.Dissection.Internal.leafNumber (node (s :: ss)) :=
            BGW.Combinatorics.Dissection.Internal.leafNumber_child_lt ht hs0
          have hset : leftPairs (node (s :: ss)) =
              insert (0, BGW.Combinatorics.Dissection.Internal.leafNumber (node (s :: ss)))
                (leftPairs s) := by
            ext p
            simp only [Finset.mem_insert]
            exact mem_leftPairs_of_node_cons s ss ht rfl p
          rw [hset, Finset.card_insert_of_notMem, leftSpineLength_node_cons, ih s (by simp) hsuf]
          intro hm
          have hp2 := (mem_leafPairs _ _).mp (Finset.mem_filter.mp hm).1
          obtain ⟨a, r, ha, hr⟩ := hp2
          have hb := (locate_bounds ha).2
          simp only [zero_add] at hb hr
          omega

-- Copied from random-trees-lean, BGW/Combinatorics/Dissection/DualTreeAux12.lean
-- (private there).
private theorem leafPair_bounds_own {t : BGW.PlaneTree} {p : ℕ × ℕ}
    (h : p ∈ leafPairs t) : p.1 < p.2 ∧ p.2 ≤ leafNumber t := by
  obtain ⟨a, r, ha, hp⟩ := (mem_leafPairs _ _).mp h
  have hpos := leafNumber_pos r
  have hb := locate_bounds ha
  omega

private def rightSpineLength : BGW.PlaneTree → ℕ :=
  BGW.PlaneTree.fold fun rs => match rs.getLast? with
    | none => 0
    | some r => r + 1

@[simp] private theorem rightSpineLength_leaf : rightSpineLength leaf = 0 := by
  simp [rightSpineLength, leaf]

@[simp] private theorem rightSpineLength_node_snoc (ss : BGW.PlaneForest) (s : BGW.PlaneTree) :
    rightSpineLength (node (ss ++ [s])) = rightSpineLength s + 1 := by
  simp [rightSpineLength]

private noncomputable def rightPairs (t : BGW.PlaneTree) : Finset (ℕ × ℕ) :=
  (leafPairs t).filter fun p => p.2 = leafNumber t ∧ p.1 + 1 < p.2

private theorem zero_mem_leafChord {n : ℕ} {p : ℕ × ℕ} (hp : p.1 < p.2) (hpn : p.2 ≤ n) :
    (0 : Fin (n + 1)) ∈ leafChord n p ↔ p.2 = n := by
  rw [leafChord, Sym2.mem_iff]
  have hcut (k : ℕ) (hk : k ≤ n) : (0 : Fin (n + 1)) = cutVertex (cutIndex n k) ↔ k = n := by
    constructor
    · intro h
      have he : cutIndex n k = Fin.last n := by
        apply cutVertex_injective n
        simpa [cutVertex] using h.symm
      have hv := congrArg Fin.val he
      simpa [val_cutIndex hk] using hv
    · rintro rfl
      have he : cutIndex k k = Fin.last k := Fin.ext (by simp [cutIndex])
      rw [he]
      simp [cutVertex]
  constructor
  · rintro (h | h)
    · have hp1n : p.1 = n := (hcut p.1 (by omega)).mp h
      omega
    · exact (hcut p.2 hpn).mp h
  · intro hp
    exact Or.inr ((hcut p.2 hpn).mpr hp)

private theorem leafNumber_node_snoc (ss : BGW.PlaneForest) (s : BGW.PlaneTree) :
    leafNumber (node (ss ++ [s])) = (ss.map leafNumber).sum + leafNumber s := by
  rw [leafNumber_eq_sum_children (t := node (ss ++ [s])) (by
    simp [BGW.PlaneTree.rootDegree])]
  simp only [BGW.PlaneTree.children_node, List.map_append, List.map_singleton,
    List.sum_append, List.sum_singleton]

private theorem locate_add_start (t : BGW.PlaneTree) (l d : ℕ) (a : List ℕ) :
    locate t (l + d) a = (locate t l a).map (fun z => (z.1 + d, z.2)) := by
  induction a generalizing t l d with
  | nil => simp [locate]
  | cons i a ih =>
      simp only [locate]
      cases h : t.children[i]? with
      | none => simp
      | some s =>
          simp only [Option.bind_some]
          rw [show l + d + precedingLeaves t i = l + precedingLeaves t i + d by omega,
            ih]

private def shiftPair (d : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (p.1 + d, p.2 + d)

private theorem shiftPair_injective (d : ℕ) : Function.Injective (shiftPair d) := by
  rintro ⟨a, b⟩ ⟨c, e⟩ h
  simp only [shiftPair, Prod.mk.injEq] at h
  exact Prod.ext (by omega) (by omega)

private theorem mem_rightPairs_of_node_snoc {t : BGW.PlaneTree}
    (ss : BGW.PlaneForest) (s : BGW.PlaneTree)
    (ht : BGW.Combinatorics.Dissection.Internal.UnaryFree t)
    (hts : node (ss ++ [s]) = t) (p : ℕ × ℕ) :
    p ∈ rightPairs t ↔ p = (0, leafNumber t) ∨
      p ∈ (rightPairs s).image (shiftPair ((ss.map leafNumber).sum)) := by
  subst t
  let d := (ss.map leafNumber).sum
  have hsl : (node (ss ++ [s])).children[ss.length]? = some s := by simp
  have hlt : leafNumber s < leafNumber (node (ss ++ [s])) := leafNumber_child_lt ht hsl
  have hroot : 1 < leafNumber (node (ss ++ [s])) := by
    have := leafNumber_pos s
    omega
  have hN : leafNumber (node (ss ++ [s])) = d + leafNumber s := leafNumber_node_snoc ss s
  constructor
  · intro hp
    obtain ⟨hp, hpN, hp1⟩ := Finset.mem_filter.mp hp
    obtain ⟨a, r, ha, hp2⟩ := (mem_leafPairs _ _).mp hp
    cases a with
    | nil =>
        have hp0 : p.1 = 0 := (congrArg Prod.fst (Option.some.inj ha)).symm
        have hr : r = node (ss ++ [s]) := (congrArg Prod.snd (Option.some.inj ha)).symm
        subst r
        rw [hp0, Nat.zero_add] at hp2
        exact Or.inl (Prod.ext hp0 hp2)
    | cons i a =>
        simp only [locate, BGW.PlaneTree.children_node] at ha
        obtain ⟨q, hq, ha⟩ := Option.bind_eq_some_iff.mp ha
        have hil : i < (ss ++ [s]).length := (List.getElem?_eq_some_iff.mp hq).1
        have hi : i = ss.length := by
          by_contra hi
          have hi' : i < ss.length := by
            simp only [List.length_append, List.length_singleton] at hil
            omega
          have hnxt : i + 1 < (ss ++ [s]).length := by
            simp only [List.length_append, List.length_singleton]
            omega
          let z : BGW.PlaneTree := (ss ++ [s])[i + 1]'(by exact hnxt)
          have hz : (node (ss ++ [s])).children[i + 1]? = some z := by
            apply List.getElem?_eq_some_iff.mpr
            exact ⟨by simpa using hnxt, by simp [z, BGW.PlaneTree.children_node]⟩
          have hzi := BGW.Combinatorics.Dissection.Internal.child_right_le hz
          have hq' : (node (ss ++ [s])).children[i]? = some q := by simpa using hq
          have hsucc := BGW.Combinatorics.Dissection.Internal.precedingLeaves_succ hq'
          have hloc := (locate_bounds ha).2
          have hzpos := leafNumber_pos z
          rw [hpN] at hp2
          omega
        subst i
        have hqs : q = s := by
          have hq' : (some s : Option BGW.PlaneTree) = some q := by simpa using hq
          exact (Option.some.inj hq').symm
        subst q
        rw [show precedingLeaves (node (ss ++ [s])) ss.length = d by
          simp [precedingLeaves, d]] at ha
        have ha' : locate s d a = (locate s 0 a).map (fun z => (z.1 + d, z.2)) := by
          simpa using (locate_add_start s 0 d a)
        rw [Nat.zero_add, ha'] at ha
        obtain ⟨z, hz, hzp⟩ := Option.map_eq_some_iff.mp ha
        apply Or.inr
        have hz' : locate s 0 a = some z := by simpa using hz
        have hz1 : p.1 = z.1 + d ∧ r = z.2 := by
          have hzp' := Prod.mk.inj hzp
          exact ⟨hzp'.1.symm, hzp'.2.symm⟩
        have hz2 : p.2 = z.1 + d + leafNumber r := by
          rw [hp2, hz1.1]
        have hzP : (z.1, z.1 + leafNumber r) ∈ rightPairs s := by
          apply Finset.mem_filter.mpr
          refine ⟨(mem_leafPairs s _).mpr ⟨a, r, by simpa [hz1.2] using hz', rfl⟩, ?_, by omega⟩
          rw [hN] at hpN
          omega
        refine Finset.mem_image.mpr ⟨(z.1, z.1 + leafNumber r), hzP, ?_⟩
        apply Prod.ext
        · exact hz1.1.symm
        · change z.1 + leafNumber r + d = p.2
          omega
  · intro hp
    rcases hp with rfl | hp
    · exact Finset.mem_filter.mpr ⟨root_mem_leafPairs _, rfl, hroot⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hzP, hzN, hz1⟩ := Finset.mem_filter.mp hz
      obtain ⟨a, r, ha, hz2⟩ := (mem_leafPairs s z).mp hzP
      apply Finset.mem_filter.mpr
      refine ⟨(mem_leafPairs _ _).mpr ⟨ss.length :: a, r, ?_, ?_⟩, ?_, ?_⟩
      · simp only [locate, BGW.PlaneTree.children_node]
        rw [show (ss ++ [s])[ss.length]? = some s from by simp]
        simp only [Option.bind_some]
        rw [show precedingLeaves (node (ss ++ [s])) ss.length = d by
          simp [precedingLeaves, d]]
        have ha' : locate s d a = (locate s 0 a).map (fun z => (z.1 + d, z.2)) := by
          simpa using (locate_add_start s 0 d a)
        rw [Nat.zero_add, ha', ha]
        rfl
      · dsimp [shiftPair]
        omega
      · simp [shiftPair, leafNumber_node_snoc, hzN, Nat.add_comm]
      · change z.1 + (ss.map leafNumber).sum + 1 < z.2 + (ss.map leafNumber).sum
        omega

private theorem rightPairs_card {t : BGW.PlaneTree}
    (ht : BGW.Combinatorics.Dissection.Internal.UnaryFree t) :
    (rightPairs t).card = rightSpineLength t := by
  induction t with
  | node ts ih =>
      cases ts using List.reverseRecOn with
      | nil =>
          have hzero : rightPairs (node []) = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro p hp
            obtain ⟨hp, hpN, hp1⟩ := Finset.mem_filter.mp hp
            obtain ⟨a, r, ha, hp2⟩ := (mem_leafPairs _ _).mp hp
            cases a with
            | nil =>
                have hr : r = node [] := (congrArg Prod.snd (Option.some.inj ha)).symm
                subst r
                have hp2' : p.2 = p.1 + 1 := by
                  simpa [leafNumber, BGW.PlaneTree.degrees, BGW.PlaneTree.fold_node] using hp2
                omega
            | cons i a => simp [locate] at ha
          simp [hzero]
          change 0 = rightSpineLength leaf
          simp
      | append_singleton ss s =>
          have hsuf : BGW.Combinatorics.Dissection.Internal.UnaryFree s :=
            BGW.Combinatorics.Dissection.Internal.unaryFree_child ht (by simp)
          let d := (ss.map leafNumber).sum
          have hss : ss ≠ [] := by
            intro h
            subst ss
            have hone := BGW.Combinatorics.Dissection.Internal.rootDegree_ne_one _ ht
            simp [BGW.PlaneTree.rootDegree] at hone
          have hd : 0 < d := by
            cases ss with
            | nil => exact (hss rfl).elim
            | cons u us =>
                have hu := leafNumber_pos u
                simp [d]
                omega
          have hset : rightPairs (node (ss ++ [s])) =
              insert (0, leafNumber (node (ss ++ [s])))
                ((rightPairs s).image (shiftPair d)) := by
            ext p
            simp only [Finset.mem_insert]
            exact mem_rightPairs_of_node_snoc ss s ht rfl p
          rw [hset, Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (shiftPair_injective d),
            rightSpineLength_node_snoc, ih s (by simp) hsuf]
          intro hm
          obtain ⟨z, hz, hzp⟩ := Finset.mem_image.mp hm
          have hfst := congrArg Prod.fst hzp
          simp only [shiftPair] at hfst
          omega

private theorem root_diagonals_fromLeafIntervals {n : ℕ} {t : BGW.PlaneTree}
    (hn : leafNumber t = n) :
    (fromLeafIntervals t hn).diagonals.filter (fun e => (0 : Fin (n + 1)) ∈ e) =
      ((rightPairs t).erase (0, n)).image (leafChord n) := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨he, hzero⟩ := Finset.mem_filter.mp he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hp, hpwide, hroot⟩ := Finset.mem_filter.mp hp
    have hp2N : p.2 = n := (zero_mem_leafChord (leafPair_bounds_own hp).1 ((leafPair_bounds_own hp).2.trans_eq hn)).mp hzero
    apply Finset.mem_image.mpr
    refine ⟨p, Finset.mem_erase.mpr ⟨hroot, ?_⟩, rfl⟩
    exact Finset.mem_filter.mpr ⟨hp, by simpa [hn] using hp2N, by omega⟩
  · intro he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hroot, hp⟩ := Finset.mem_erase.mp hp
    obtain ⟨hpP, hpN, hp1⟩ := Finset.mem_filter.mp hp
    have hb := leafPair_bounds_own hpP
    apply Finset.mem_filter.mpr
    refine ⟨?_, (zero_mem_leafChord hb.1 (hb.2.trans_eq hn)).mpr (by simpa [hn] using hpN)⟩
    apply Finset.mem_image.mpr
    exact ⟨p, Finset.mem_filter.mpr ⟨hpP, by omega, hroot⟩, rfl⟩

private theorem leafChord_inj_on_rightPairs {n : ℕ} {t : BGW.PlaneTree}
    (hn : leafNumber t = n) {p q : ℕ × ℕ}
    (hp : p ∈ rightPairs t) (hq : q ∈ rightPairs t) (he : leafChord n p = leafChord n q) :
    p = q := by
  obtain ⟨hpP, hpN, hp1⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqP, hqN, hq1⟩ := Finset.mem_filter.mp hq
  have hbP := leafPair_bounds_own hpP
  have hbQ := leafPair_bounds_own hqP
  rw [leafChord, leafChord, Sym2.eq_iff] at he
  rcases he with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · apply Prod.ext
    · have hc := cutVertex_injective n h0
      have hv0 := congrArg Fin.val hc
      rw [val_cutIndex (show p.1 ≤ n by omega), val_cutIndex (show q.1 ≤ n by omega)] at hv0
      exact hv0
    · exact hpN.trans hqN.symm
  · have hc := cutVertex_injective n h1
    have hv1 := congrArg Fin.val hc
    rw [val_cutIndex (hbP.2.trans_eq hn), val_cutIndex (show q.1 ≤ n by omega)] at hv1
    omega

private theorem leafNumber_one_lt_of_rightSpineLength_ne_zero {t : BGW.PlaneTree}
    (ht : BGW.Combinatorics.Dissection.Internal.UnaryFree t) (h : rightSpineLength t ≠ 0) :
    1 < leafNumber t := by
  cases t with
  | node ts =>
      cases ts using List.reverseRecOn with
      | nil =>
          change rightSpineLength leaf ≠ 0 at h
          simp at h
      | append_singleton ss s =>
          have hsl : (node (ss ++ [s])).children[ss.length]? = some s := by simp
          have hlt := leafNumber_child_lt ht hsl
          have hpos := leafNumber_pos s
          omega

private theorem rootVertexDegree_fromLeafIntervals {n : ℕ} {t : BGW.PlaneTree}
    (hn : leafNumber t = n) (ht : BGW.Combinatorics.Dissection.Internal.UnaryFree t) :
    rootVertexDegree (fromLeafIntervals t hn) = rightSpineLength t - 1 := by
  classical
  unfold rootVertexDegree vertexDiagonalDegree
  rw [root_diagonals_fromLeafIntervals hn, Finset.card_image_of_injOn]
  · by_cases hroot : 1 < leafNumber t
    · have hm : (0, n) ∈ rightPairs t := by
        apply Finset.mem_filter.mpr
        exact ⟨by simpa [hn] using root_mem_leafPairs t, by simp [hn], by simpa [hn] using hroot⟩
      rw [Finset.card_erase_of_mem hm, rightPairs_card ht]
    · have hlen : rightSpineLength t = 0 := by
        by_contra h
        exact hroot (leafNumber_one_lt_of_rightSpineLength_ne_zero ht h)
      have hm : (0, n) ∉ rightPairs t := by
        intro hm
        obtain ⟨-, -, hw⟩ := Finset.mem_filter.mp hm
        rw [← hn] at hw
        omega
      rw [Finset.erase_eq_of_notMem hm, rightPairs_card ht, hlen]
  · intro p hp q hq he
    exact leafChord_inj_on_rightPairs hn (Finset.mem_of_mem_erase hp)
      (Finset.mem_of_mem_erase hq) he

private theorem leftSpineLength_mirror (t : BGW.PlaneTree) :
    leftSpineLength t.mirror = rightSpineLength t := by
  induction t with
  | node ts ih =>
      rw [mirror_node]
      unfold leftSpineLength rightSpineLength
      simp only [BGW.PlaneTree.fold_node, List.map_reverse]
      rw [List.map_map]
      unfold leftSpineLength rightSpineLength at ih
      simp only [Function.comp_def]
      rw [List.map_congr_left (fun s hs => ih s hs)]
      cases h : List.map rightSpineLength ts using List.reverseRecOn <;>
        unfold rightSpineLength at h <;> rw [h] <;> simp

private noncomputable def rawRightSpineMass (j n : ℕ) : ℝ≥0∞ :=
  ∑' t : BGW.PlaneTree, if rightSpineLength t = j ∧ t.degreeCount 0 = n then
    BGW.PlaneTree.weight mu t else 0

private theorem rawRightSpineMass_eq (j n : ℕ) : rawRightSpineMass j n = rawSpineMass j n := by
  let e : BGW.PlaneTree ≃ BGW.PlaneTree :=
    Function.Involutive.toPerm BGW.PlaneTree.mirror BGW.PlaneTree.mirror_mirror
  unfold rawRightSpineMass rawSpineMass
  rw [← e.tsum_eq]
  apply tsum_congr
  intro t
  rw [Function.Involutive.coe_toPerm mirror_mirror]
  have hsp : rightSpineLength t.mirror = leftSpineLength t := by
    rw [← leftSpineLength_mirror, BGW.PlaneTree.mirror_mirror]
  simp only [hsp, BGW.PlaneTree.degreeCount_mirror, BGW.PlaneTree.weight_mirror]

private theorem weight_eq_zero_of_degreeCount_one {t : BGW.PlaneTree}
    (ht : t.degreeCount 1 ≠ 0) : BGW.PlaneTree.weight mu t = 0 := by
  apply (BGW.PlaneTree.weight_eq_zero_iff mu t).mpr
  exact ⟨1, List.count_pos_iff.mp (Nat.pos_of_ne_zero ht),
    Proposition1_4Offspring.main.2.2.2.2.1⟩

private theorem rawRightSpineMass_eq_leafOnly (j n : ℕ) :
    rawRightSpineMass j n = ∑' t : LocallyFinite.LeafOnlyTree n,
      if rightSpineLength t.1 = j then LocallyFinite.leafOnlyWeight mu t else 0 := by
  classical
  calc
    rawRightSpineMass j n = ∑' t : BGW.PlaneTree,
        Set.indicator {t : BGW.PlaneTree | t.degreeCount 0 = n}
          (fun t => if rightSpineLength t = j then BGW.PlaneTree.weight mu t else 0) t := by
      unfold rawRightSpineMass
      apply tsum_congr
      intro t
      by_cases ht : t.degreeCount 0 = n <;> simp [Set.indicator, ht]
    _ = ∑' t : {t : BGW.PlaneTree // t.degreeCount 0 = n},
        if rightSpineLength t.1 = j then BGW.PlaneTree.weight mu t.1 else 0 :=
      (@tsum_subtype ℝ≥0∞ BGW.PlaneTree _ _ {t : BGW.PlaneTree | t.degreeCount 0 = n}
        (fun t => if rightSpineLength t = j then BGW.PlaneTree.weight mu t else 0)).symm
    _ = ∑' t : {t : BGW.PlaneTree // t.degreeCount 0 = n},
        Set.indicator {t : {t : BGW.PlaneTree // t.degreeCount 0 = n} | t.1.degreeCount 1 = 0}
          (fun t => if rightSpineLength t.1 = j then BGW.PlaneTree.weight mu t.1 else 0) t := by
      apply tsum_congr
      intro t
      by_cases ht : t.1.degreeCount 1 = 0
      · simp [Set.indicator, ht]
      · simp [Set.indicator, ht, weight_eq_zero_of_degreeCount_one (t := t.1) ht]
    _ = ∑' t : {t : {t : BGW.PlaneTree // t.degreeCount 0 = n} // t.1.degreeCount 1 = 0},
        if rightSpineLength t.1.1 = j then BGW.PlaneTree.weight mu t.1.1 else 0 :=
      (@tsum_subtype ℝ≥0∞ {t : BGW.PlaneTree // t.degreeCount 0 = n} _ _
        {t : {t : BGW.PlaneTree // t.degreeCount 0 = n} | t.1.degreeCount 1 = 0}
        (fun t => if rightSpineLength t.1 = j then BGW.PlaneTree.weight mu t.1 else 0)).symm
    _ = _ := by
      let e := Equiv.subtypeSubtypeEquivSubtypeInter
        (fun t : BGW.PlaneTree => t.degreeCount 0 = n)
        (fun t : BGW.PlaneTree => t.degreeCount 1 = 0)
      exact e.tsum_eq (fun t : LocallyFinite.LeafOnlyTree n =>
        if rightSpineLength t.1 = j then LocallyFinite.leafOnlyWeight mu t else 0)

private theorem ofReal_toReal_forestMass (i n : ℕ) :
    ENNReal.ofReal (forestMassW mu i n).toReal = forestMassW mu i n := by
  rw [ENNReal.ofReal_toReal]
  rw [← psi_eq_forestMassW]
  exact BGW.StableTrees.LeafConditioning.psi_ne_top mu n i

private theorem ofReal_toReal_leafNormalizer (n : ℕ) :
    ENNReal.ofReal (LocallyFinite.leafOnlyNormalizer mu n).toReal =
      LocallyFinite.leafOnlyNormalizer mu n := by
  apply ENNReal.ofReal_toReal
  exact LocallyFinite.leafOnlyNormalizer_ne_top mu n

private theorem rawRightSpineMass_le {j n : ℕ} (hj : 1 ≤ j) (hn : 2 ≤ n)
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hforest : ∀ i m : ℕ, 1 ≤ i → 1 ≤ m →
      (forestMassW mu i m).toReal ≤ C * i * (forestMassW mu 1 m).toReal)
    (hratio : (forestMassW mu 1 (n - 1)).toReal ≤
      R * (LocallyFinite.leafOnlyNormalizer mu n).toReal) :
    rawRightSpineMass j n ≤
      mu 0 * (ENNReal.ofReal (C * R) * LocallyFinite.leafOnlyNormalizer mu n * pathWeightedSum j) := by
  classical
  have hrat : forestMassW mu 1 (n - 1) ≤
      ENNReal.ofReal R * LocallyFinite.leafOnlyNormalizer mu n := by
    have h := ENNReal.ofReal_le_ofReal hratio
    simpa only [ENNReal.ofReal_mul hR.le, ofReal_toReal_forestMass,
      ofReal_toReal_leafNormalizer] using h
  have hterm (d : Fin j → ℕ) :
      (∏ a, mu (d a + 1)) * forestMassW mu (∑ a, d a) (n - 1) ≤
        (ENNReal.ofReal (C * R) * LocallyFinite.leafOnlyNormalizer mu n) *
          ((∑ a, d a : ℕ) * ∏ a, mu (d a + 1)) := by
    by_cases hd : ∀ a, 1 ≤ d a
    · let a0 : Fin j := ⟨0, hj⟩
      have hi : 1 ≤ ∑ a, d a := by
        have hle := Finset.single_le_sum (f := d) (fun a _ => Nat.zero_le (d a))
          (Finset.mem_univ a0)
        have hda := hd a0
        omega
      have hf := hforest (∑ a, d a) (n - 1) hi (by omega)
      have hf' : forestMassW mu (∑ a, d a) (n - 1) ≤
          (ENNReal.ofReal C * (∑ a, d a : ℕ)) *
            (ENNReal.ofReal R * LocallyFinite.leafOnlyNormalizer mu n) := by
        have hh := hf.trans (mul_le_mul_of_nonneg_left hratio (by positivity))
        have he := ENNReal.ofReal_le_ofReal hh
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ C * (↑(∑ a, d a) : ℝ))] at he
        rw [ENNReal.ofReal_mul hR.le] at he
        simpa only [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_natCast,
          ofReal_toReal_forestMass, ofReal_toReal_leafNormalizer] using he
      rw [show ENNReal.ofReal (C * R) = ENNReal.ofReal C * ENNReal.ofReal R by
        exact ENNReal.ofReal_mul hC.le]
      calc
        (∏ a, mu (d a + 1)) * forestMassW mu (∑ a, d a) (n - 1) ≤
            (∏ a, mu (d a + 1)) *
              ((ENNReal.ofReal C * (∑ a, d a : ℕ)) *
                (ENNReal.ofReal R * LocallyFinite.leafOnlyNormalizer mu n)) :=
          by gcongr
        _ = _ := by ac_rfl
    · push Not at hd
      obtain ⟨a, ha⟩ := hd
      have hzero : d a = 0 := by omega
      have hp : (∏ a, mu (d a + 1)) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ a)
        simpa [hzero] using Proposition1_4Offspring.main.2.2.2.2.1
      simp [hp]
  rw [rawRightSpineMass_eq, rawSpineMass_eq_sideData (by omega : 1 ≤ n)]
  gcongr
  calc
    (∑' d : Fin j → ℕ, (∏ a, mu (d a + 1)) * forestMassW mu (∑ a, d a) (n - 1)) ≤
        ∑' d : Fin j → ℕ, (ENNReal.ofReal (C * R) *
          LocallyFinite.leafOnlyNormalizer mu n) *
          ((∑ a, d a : ℕ) * ∏ a, mu (d a + 1)) :=
      ENNReal.tsum_le_tsum hterm
    _ = (ENNReal.ofReal (C * R) * LocallyFinite.leafOnlyNormalizer mu n) *
        pathWeightedSum j := by
      rw [ENNReal.tsum_mul_left]
      rfl

private theorem mem_image_iff_of_inj {α β : Type*} [DecidableEq β]
    (s : Finset α) {f : α → β} (hf : Function.Injective f) (x : α) :
    f x ∈ s.image f ↔ x ∈ s := by
  constructor
  · intro h
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
    exact hf he ▸ hy
  · exact Finset.mem_image_of_mem f

private theorem rotateDissection_ext {n : ℕ} {D E : PolygonDissection n}
    (h : D.diagonals = E.diagonals) : D = E := by
  cases D
  cases E
  exact congrArg id (PolygonDissection.ext h)

private def rotationIndex {n : ℕ} (k : Fin (n + 1)) : Fin (n + 1) ≃ Fin (n + 1) where
  toFun j := j - k
  invFun j := j + k
  left_inv j := sub_add_cancel j k
  right_inv j := add_sub_cancel_right j k

private theorem rotation_offset {n : ℕ} (k u v : Fin (n + 1)) :
    (u - k) - (v - k) = u - v := by abel

private theorem rotation_boundarySide {n : ℕ} (k i : Fin (n + 1)) :
    Sym2.map (rotationIndex k) (boundarySide i) = boundarySide (i - k) := by
  change s(i - k, (i + 1) - k) = s(i - k, (i - k) + 1)
  congr 1
  abel

private theorem isBoundary_rotation {n : ℕ} (k : Fin (n + 1)) (a : Sym2 (Fin (n + 1))) :
    IsBoundary (Sym2.map (rotationIndex k) a) ↔ IsBoundary a := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i + k, (Sym2.map.injective (rotationIndex k).injective) ?_⟩
    rw [hi, rotation_boundarySide, add_sub_cancel_right]
  · rintro ⟨i, rfl⟩
    exact ⟨i - k, rotation_boundarySide k i⟩

private theorem cyclicBetween_rotation {n : ℕ} (k a b c : Fin (n + 1)) :
    CyclicBetween (a - k) (b - k) (c - k) ↔ CyclicBetween a b c := by
  simp only [CyclicBetween, rotation_offset]

private theorem cross_rotation {n : ℕ} (k : Fin (n + 1)) (e f : Sym2 (Fin (n + 1))) :
    Cross (Sym2.map (rotationIndex k) e) (Sym2.map (rotationIndex k) f) ↔ Cross e f := by
  constructor
  · rintro ⟨a, b, c, d, he, hf, hab, hcd⟩
    have hmap := Sym2.map.injective (rotationIndex k).injective
    refine ⟨a + k, b + k, c + k, d + k, hmap ?_, hmap ?_, ?_, ?_⟩
    · change Sym2.map (rotationIndex k) e = s(a + k - k, c + k - k)
      simpa only [add_sub_cancel_right] using he
    · change Sym2.map (rotationIndex k) f = s(b + k - k, d + k - k)
      simpa only [add_sub_cancel_right] using hf
    · apply (cyclicBetween_rotation k _ _ _).1
      simpa only [add_sub_cancel_right] using hab
    · apply (cyclicBetween_rotation k _ _ _).1
      simpa only [add_sub_cancel_right] using hcd
  · rintro ⟨a, b, c, d, rfl, rfl, hab, hcd⟩
    exact ⟨a - k, b - k, c - k, d - k, rfl, rfl, (cyclicBetween_rotation k _ _ _).2 hab,
      (cyclicBetween_rotation k _ _ _).2 hcd⟩

/-- Rotate raw [CurienHaasKortchemski2015] diagonal labels by `-k` modulo the polygon size.
    Private helper. -/
private def rotateDiagonals {n : ℕ} (D : PolygonDissection n) (k : Fin (n + 1)) :
    Finset (Sym2 (Fin (n + 1))) :=
  D.diagonals.image (Sym2.map fun u => u - k)

/-- Polygon rotation preserves diagonal validity. -/
private theorem isDiagonal_rotateDiagonals {n : ℕ} (D : PolygonDissection n)
    (k : Fin (n + 1)) (e : Sym2 (Fin (n + 1))) (he : e ∈ rotateDiagonals D k) :
    IsDiagonal e := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
  have hd := D.isDiagonal a ha
  exact ⟨fun h => hd.1 ((Sym2.isDiag_map (rotationIndex k).injective).1 h),
    fun h => hd.2 ((isBoundary_rotation k a).1 h)⟩

/-- Polygon rotation preserves noncrossing. -/
private theorem noncrossing_rotateDiagonals {n : ℕ} (D : PolygonDissection n)
    (k : Fin (n + 1)) (e f : Sym2 (Fin (n + 1)))
    (he : e ∈ rotateDiagonals D k) (hf : f ∈ rotateDiagonals D k) :
    ¬Cross e f := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hf
  exact fun h => D.noncrossing a ha b hb ((cross_rotation k a b).1 h)

/-- Rotate a clockwise [CurienHaasKortchemski2015] dissection by `-k` modulo `n+1`. Private body
    helper. -/
private def rotateDissection {n : ℕ} (D : PolygonDissection n) (k : Fin (n + 1)) :
    PolygonDissection n :=
  { diagonals := rotateDiagonals D k
    isDiagonal := isDiagonal_rotateDiagonals D k
    noncrossing := fun e he f hf => noncrossing_rotateDiagonals D k e f he hf }

private theorem mem_diagonals_rotate {n : ℕ} (D : PolygonDissection n)
    (k : Fin (n + 1)) (a : Sym2 (Fin (n + 1))) :
    Sym2.map (rotationIndex k) a ∈ (rotateDissection D k).diagonals ↔
      a ∈ D.diagonals := by
  change Sym2.map (rotationIndex k) a ∈ D.diagonals.image
    (Sym2.map (rotationIndex k)) ↔ _
  exact mem_image_iff_of_inj _ (Sym2.map.injective (rotationIndex k).injective) a

private theorem rotateDissection_zero {n : ℕ} (D : PolygonDissection n) : rotateDissection D 0 = D := by
  apply rotateDissection_ext
  change D.diagonals.image (Sym2.map (fun u : Fin (n + 1) => u - 0)) = D.diagonals
  simp

private theorem rotateDissection_rotate {n : ℕ} (D : PolygonDissection n) (k l : Fin (n + 1)) :
    rotateDissection (rotateDissection D k) l = rotateDissection D (k + l) := by
  apply rotateDissection_ext
  change (D.diagonals.image (Sym2.map (fun u => u - k))).image
    (Sym2.map (fun u => u - l)) = D.diagonals.image (Sym2.map (fun u => u - (k + l)))
  rw [Finset.image_image]
  congr 1
  funext e
  induction e using Sym2.ind with
  | h a b => simp only [Function.comp_def, Sym2.map_mk, sub_sub]

private def rotateDissectionEquiv {n : ℕ} (k : Fin (n + 1)) : PolygonDissection n ≃ PolygonDissection n where
  toFun D := rotateDissection D k
  invFun D := rotateDissection D (-k)
  left_inv D := by
    change rotateDissection (rotateDissection D k) (-k) = D
    rw [rotateDissection_rotate, add_neg_cancel, rotateDissection_zero]
  right_inv D := by
    change rotateDissection (rotateDissection D (-k)) k = D
    rw [rotateDissection_rotate, neg_add_cancel, rotateDissection_zero]

private theorem vertexDiagonalDegree_rotateDissection {n : ℕ} (D : PolygonDissection n)
    (k v : Fin (n + 1)) :
    vertexDiagonalDegree (rotateDissection D k) (v - k) = vertexDiagonalDegree D v := by
  classical
  symm
  unfold vertexDiagonalDegree
  apply Finset.card_bij (fun a _ => Sym2.map (rotationIndex k) a)
  · intro a ha
    obtain ⟨ha, hv⟩ := Finset.mem_filter.mp ha
    apply Finset.mem_filter.mpr
    exact ⟨(mem_diagonals_rotate D k a).mpr ha, by
      induction a using Sym2.ind with
      | h x y =>
          simp only [rotationIndex, Sym2.map_mk, Equiv.coe_fn_mk, Sym2.mem_iff] at hv ⊢
          rcases hv with rfl | rfl <;> simp⟩
  · intro a _ b _ hab
    exact Sym2.map.injective (rotationIndex k).injective hab
  · intro b hb
    obtain ⟨hb, hv⟩ := Finset.mem_filter.mp hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    refine ⟨a, Finset.mem_filter.mpr ⟨ha, ?_⟩, rfl⟩
    induction a using Sym2.ind with
    | h x y =>
        simp only [Sym2.map_mk, Sym2.mem_iff] at hv ⊢
        rcases hv with h | h
        · exact Or.inl (by
            have hh := congrArg (fun z : Fin (n + 1) => z + k) h
            simpa using hh)
        · exact Or.inr (by
            have hh := congrArg (fun z : Fin (n + 1) => z + k) h
            simpa using hh)

private theorem pmf_map_equiv_apply_own {α β : Type*} (p : PMF α) (e : α ≃ β) (x : β) :
    (p.map e) x = p (e.symm x) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (e.symm x)]
  · rw [e.apply_symm_apply, ite_eq_left rfl]
  · intro a ha
    have hne : x ≠ e a := fun h => ha (e.symm_apply_eq.mpr h).symm
    rw [ite_eq_right hne]
private theorem map_uniformDissectionPMF_rotateDissection {n : ℕ} (k : Fin (n + 1)) :
    (uniformDissectionPMF n).map (rotateDissectionEquiv k) = uniformDissectionPMF n := by
  apply PMF.ext
  intro E
  rw [pmf_map_equiv_apply_own, uniformDissectionPMF_apply, uniformDissectionPMF_apply]

private theorem leafOnlySpine_prob_le {j n : ℕ} (hj : 1 ≤ j) (hn : 2 ≤ n)
    (hT : 0 < LocallyFinite.leafOnlyNormalizer mu n)
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hforest : ∀ i m : ℕ, 1 ≤ i → 1 ≤ m →
      (forestMassW mu i m).toReal ≤ C * i * (forestMassW mu 1 m).toReal)
    (hratio : (forestMassW mu 1 (n - 1)).toReal ≤
      R * (LocallyFinite.leafOnlyNormalizer mu n).toReal) :
    (LocallyFinite.leafOnlyPMF mu n hT).toOuterMeasure {t | rightSpineLength t.1 = j} ≤
      ENNReal.ofReal (C * R) * mu 0 ^ 2 * (j : ℝ≥0∞) * branchTotal ^ (j - 1) := by
  classical
  have hevent : (LocallyFinite.leafOnlyPMF mu n hT).toOuterMeasure
      {t | rightSpineLength t.1 = j} = rawRightSpineMass j n /
        LocallyFinite.leafOnlyNormalizer mu n := by
    rw [PMF.toOuterMeasure_apply_fintype, rawRightSpineMass_eq_leafOnly]
    rw [tsum_fintype, ENNReal.div_eq_inv_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    by_cases hj' : rightSpineLength t.1 = j
    · simp [Set.indicator, hj', LocallyFinite.leafOnlyPMF_apply, ENNReal.div_eq_inv_mul]
    · simp [Set.indicator, hj']
  rw [hevent]
  have hb := rawRightSpineMass_le hj hn hC hR hforest hratio
  rw [pathWeightedSum_eq, branchFirst_eq] at hb
  calc
    rawRightSpineMass j n / LocallyFinite.leafOnlyNormalizer mu n ≤
        (mu 0 * (ENNReal.ofReal (C * R) * LocallyFinite.leafOnlyNormalizer mu n *
          ((j : ℝ≥0∞) * mu 0 * branchTotal ^ (j - 1)))) /
            LocallyFinite.leafOnlyNormalizer mu n :=
      ENNReal.div_le_div_right hb _
    _ = ENNReal.ofReal (C * R) * mu 0 ^ 2 * (j : ℝ≥0∞) * branchTotal ^ (j - 1) := by
      rw [ENNReal.div_eq_inv_mul]
      rw [show (LocallyFinite.leafOnlyNormalizer mu n) ⁻¹ *
          (mu 0 * (ENNReal.ofReal (C * R) * LocallyFinite.leafOnlyNormalizer mu n *
            ((j : ℝ≥0∞) * mu 0 * branchTotal ^ (j - 1)))) =
        (LocallyFinite.leafOnlyNormalizer mu n) ⁻¹ *
          (LocallyFinite.leafOnlyNormalizer mu n *
            (ENNReal.ofReal (C * R) * mu 0 ^ 2 * (j : ℝ≥0∞) * branchTotal ^ (j - 1))) by
        simp only [pow_two]
        ac_rfl]
      rw [ENNReal.inv_mul_cancel_left (ne_of_gt hT)
        (LocallyFinite.leafOnlyNormalizer_ne_top mu n)]

private def tailIndexEquiv (K : ℕ) : Set.Ici K ≃ ℕ where
  toFun j := j.1 - K
  invFun m := ⟨K + m, Nat.le_add_right K m⟩
  left_inv j := by apply Subtype.ext; exact Nat.add_sub_of_le j.2
  right_inv m := by simp

private theorem leafOnlySpine_tail_le {K n : ℕ} (hK : 1 ≤ K) (hn : 2 ≤ n)
    (hT : 0 < LocallyFinite.leafOnlyNormalizer mu n)
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hforest : ∀ i m : ℕ, 1 ≤ i → 1 ≤ m →
      (forestMassW mu i m).toReal ≤ C * i * (forestMassW mu 1 m).toReal)
    (hratio : (forestMassW mu 1 (n - 1)).toReal ≤
      R * (LocallyFinite.leafOnlyNormalizer mu n).toReal) :
    (LocallyFinite.leafOnlyPMF mu n hT).toOuterMeasure {t | K ≤ rightSpineLength t.1} ≤
      ENNReal.ofReal (C * R) * mu 0 ^ 2 *
        ∑' j : Set.Ici K, (j.1 : ℝ≥0∞) * branchTotal ^ (j.1 - 1) := by
  classical
  have hset : (LocallyFinite.leafOnlyPMF mu n hT).toOuterMeasure
      {t | K ≤ rightSpineLength t.1} = ∑' j : Set.Ici K,
        (LocallyFinite.leafOnlyPMF mu n hT).toOuterMeasure {t | rightSpineLength t.1 = j.1} := by
    rw [PMF.toOuterMeasure_apply]
    simp_rw [PMF.toOuterMeasure_apply]
    rw [ENNReal.tsum_comm]
    apply tsum_congr
    intro t
    by_cases ht : K ≤ rightSpineLength t.1
    · have hleft : {t | K ≤ rightSpineLength t.1}.indicator
          (LocallyFinite.leafOnlyPMF mu n hT) t = (LocallyFinite.leafOnlyPMF mu n hT) t := by
        simp [Set.indicator, ht]
      rw [tsum_eq_single ⟨rightSpineLength t.1, ht⟩]
      · have hright : {t_1 : LocallyFinite.LeafOnlyTree n | rightSpineLength t_1.1 = (⟨rightSpineLength t.1, ht⟩ : Set.Ici K)}.indicator
            (LocallyFinite.leafOnlyPMF mu n hT) t = (LocallyFinite.leafOnlyPMF mu n hT) t := by
          simp [Set.indicator]
        rw [hleft, hright]
      · intro j hj
        have hzero : {t_1 : LocallyFinite.LeafOnlyTree n | rightSpineLength t_1.1 = j.1}.indicator
            (LocallyFinite.leafOnlyPMF mu n hT) t = 0 := by
          apply Set.indicator_of_notMem
          intro heq
          apply hj
          apply Subtype.ext
          exact heq.symm
        exact hzero
    · have hleft : {t | K ≤ rightSpineLength t.1}.indicator
          (LocallyFinite.leafOnlyPMF mu n hT) t = 0 := by
        simp [Set.indicator, ht]
      rw [hleft]
      symm
      apply ENNReal.tsum_eq_zero.mpr
      intro j
      have hzero : {t_1 : LocallyFinite.LeafOnlyTree n | rightSpineLength t_1.1 = j.1}.indicator
          (LocallyFinite.leafOnlyPMF mu n hT) t = 0 := by
        apply Set.indicator_of_notMem
        intro heq
        exact ht (heq.symm ▸ j.2)
      exact hzero
  rw [hset]
  calc
    (∑' j : Set.Ici K, (LocallyFinite.leafOnlyPMF mu n hT).toOuterMeasure
        {t | rightSpineLength t.1 = j.1}) ≤
      ∑' j : Set.Ici K, ENNReal.ofReal (C * R) * mu 0 ^ 2 * (j.1 : ℝ≥0∞) *
        branchTotal ^ (j.1 - 1) := by
      apply ENNReal.tsum_le_tsum
      intro j
      have hj : K ≤ j.1 := j.2
      exact leafOnlySpine_prob_le (by omega : 1 ≤ j.1) hn hT hC hR hforest hratio
    _ = ENNReal.ofReal (C * R) * mu 0 ^ 2 *
        ∑' j : Set.Ici K, (j.1 : ℝ≥0∞) * branchTotal ^ (j.1 - 1) := by
      rw [← ENNReal.tsum_mul_left]
      ac_rfl

private noncomputable def realSpineTail (q : ℝ) (K : ℕ) : ℝ :=
  ∑' j : Set.Ici K, (j.1 : ℝ) * q ^ (j.1 - 1)

private theorem realSpineTail_eq {q : ℝ} (hq : 0 < q) (hq1 : q < 1) {K : ℕ} (hK : 1 ≤ K) :
    realSpineTail q K = (K / (1 - q) + q / (1 - q) ^ 2) * q ^ (K - 1) := by
  have hs0 := summable_geometric_of_lt_one hq.le hq1
  have hs1 := (hasSum_coe_mul_geometric_of_norm_lt_one
    (by rw [Real.norm_eq_abs, abs_of_pos hq]; exact hq1)).summable
  have hsum := (hs0.hasSum.mul_left (K : ℝ)).add hs1.hasSum
  have hshift : ∑' m : ℕ, ((K + m : ℕ) : ℝ) * q ^ (K + m - 1) =
      ((K : ℝ) * ∑' m : ℕ, q ^ m + ∑' m : ℕ, (m : ℝ) * q ^ m) * q ^ (K - 1) := by
    rw [← hsum.tsum_eq]
    rw [← _root_.tsum_mul_right]
    apply tsum_congr
    intro m
    rw [show K + m - 1 = K - 1 + m by omega, pow_add]
    push_cast
    ring
  unfold realSpineTail
  calc
    (∑' j : Set.Ici K, (j.1 : ℝ) * q ^ (j.1 - 1)) =
        ∑' m : ℕ, ((K + m : ℕ) : ℝ) * q ^ (K + m - 1) := by
      exact ((tailIndexEquiv K).symm.tsum_eq
        (fun j : Set.Ici K => (j.1 : ℝ) * q ^ (j.1 - 1))).symm
    _ = ((K : ℝ) * ∑' m : ℕ, q ^ m + ∑' m : ℕ, (m : ℝ) * q ^ m) * q ^ (K - 1) := hshift
    _ = _ := by
      rw [tsum_geometric_of_lt_one hq.le hq1,
        tsum_coe_mul_geometric_of_norm_lt_one (by rw [Real.norm_eq_abs, abs_of_pos hq]; exact hq1),
        div_eq_mul_inv]
      ring

-- Copied from random-trees-lean, BGW/Combinatorics/Dissection/DualTree.lean (private there).
private theorem dualTree_eq_spanTree_own {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n) :
    dualTree hn D = BGW.Combinatorics.Dissection.Internal.spanTree
      (BGW.Combinatorics.Dissection.Internal.top hn D) := by
  obtain ⟨label, hr, ha, hro, hco⟩ := isFaceSuccessorDual_dualTree hn D
  obtain ⟨he, hg, ho⟩ := ordered_span_label hn label hr ha hro hco
  exact eq_spanTree_of_ordered_label hn _ he hg ho

private theorem equivLeafTree_symm_apply {n : ℕ} (hn : 2 ≤ n)
    (t : LocallyFinite.LeafOnlyTree n) :
    (equivLeafTree hn).symm t = fromLeafIntervals t.1 t.2.1 := by
  apply (bijective_dualLeafTree hn).injective
  rw [dualLeafTree_equivLeafTree_symm]
  apply Subtype.ext
  exact ((dualTree_eq_spanTree_own hn _).trans (spanTree_fromLeafIntervals hn t.2.1 t.2.2).symm).symm

private theorem map_uniformDissection_leafOnly {n : ℕ} (hn : 2 ≤ n)
    (hT : 0 < LocallyFinite.leafOnlyNormalizer mu n) :
    (uniformDissectionPMF n).map (equivLeafTree hn) = LocallyFinite.leafOnlyPMF mu n hT := by
  obtain ⟨hc, hmu⟩ := Proposition1_4Offspring.main.2.1
  simp only [hmu] at hT ⊢
  rw [← dissectionPMF_geometricTailOffspring_eq_uniform hc hn,
    map_dissectionPMF_dualLeafTree]

private theorem rootDegree_dualTree {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n) :
    rootVertexDegree D = rightSpineLength ((equivLeafTree hn D).1) - 1 := by
  conv_lhs => rw [← (equivLeafTree hn).symm_apply_apply D, equivLeafTree_symm_apply]
  have hleaves := (equivLeafTree hn D).2.1
  change leafNumber ↑(equivLeafTree hn D) = n at hleaves
  exact rootVertexDegree_fromLeafIntervals hleaves (equivLeafTree hn D).2.2

private theorem ofReal_realSpineTail {q : ℝ} (hq : 0 < q) (hq1 : q < 1) {K : ℕ}
    (hK : 1 ≤ K) : ENNReal.ofReal (realSpineTail q K) =
      ∑' j : Set.Ici K, (j.1 : ℝ≥0∞) * (ENNReal.ofReal q) ^ (j.1 - 1) := by
  have hs0 := summable_geometric_of_lt_one hq.le hq1
  have hs1 := (hasSum_coe_mul_geometric_of_norm_lt_one
    (by rw [Real.norm_eq_abs, abs_of_pos hq]; exact hq1)).summable
  let g : ℕ → ℝ := fun m => q ^ (K - 1) * ((K : ℝ) * q ^ m + (m : ℝ) * q ^ m)
  have hsum := ((hs0.hasSum.mul_left (K : ℝ)).add hs1.hasSum).mul_left (q ^ (K - 1))
  have hs : Summable g := hsum.summable
  have hidx : realSpineTail q K = ∑' m : ℕ, ((K + m : ℕ) : ℝ) * q ^ (K + m - 1) :=
    ((tailIndexEquiv K).symm.tsum_eq
      (fun j : Set.Ici K => (j.1 : ℝ) * q ^ (j.1 - 1))).symm
  have hfun : (fun m : ℕ => ((K + m : ℕ) : ℝ) * q ^ (K + m - 1)) = g := by
    funext m
    dsimp [g]
    rw [show K + m - 1 = K - 1 + m by omega, pow_add]
    push_cast
    ring
  rw [hidx, hfun, ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hs]
  let e := tailIndexEquiv K
  let F : ℕ → ℝ≥0∞ := fun m => ((K + m : ℕ) : ℝ≥0∞) * (ENNReal.ofReal q) ^ (K + m - 1)
  let G := fun j : Set.Ici K => (j.1 : ℝ≥0∞) * (ENNReal.ofReal q) ^ (j.1 - 1)
  calc
    (∑' m : ℕ, ENNReal.ofReal (g m)) = ∑' m : ℕ, F m := by
      apply tsum_congr
      intro m
      dsimp [g, F, tailIndexEquiv]
      have hr : q ^ (K - 1) * ((K : ℝ) * q ^ m + (m : ℝ) * q ^ m) =
          ((K + m : ℕ) : ℝ) * q ^ (K + m - 1) := by
        rw [show K + m - 1 = K - 1 + m by omega, pow_add]
        push_cast
        ring
      rw [hr]
      simpa only [ENNReal.ofReal_natCast, ENNReal.ofReal_pow hq.le] using
        (ENNReal.ofReal_mul (p := ((K + m : ℕ) : ℝ)) (q := q ^ (K + m - 1))
          (Nat.cast_nonneg (K + m)))
    _ = ∑' m : ℕ, G (e.symm m) := by rfl
    _ = ∑' j : Set.Ici K, G j := e.symm.tsum_eq G
    _ = _ := rfl

private theorem leafOnlySpine_tail_toReal_le {K n : ℕ} (hK : 1 ≤ K) (hn : 2 ≤ n)
    (hT : 0 < LocallyFinite.leafOnlyNormalizer mu n)
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hforest : ∀ i m : ℕ, 1 ≤ i → 1 ≤ m →
      (forestMassW mu i m).toReal ≤ C * i * (forestMassW mu 1 m).toReal)
    (hratio : (forestMassW mu 1 (n - 1)).toReal ≤
      R * (LocallyFinite.leafOnlyNormalizer mu n).toReal) :
    ((LocallyFinite.leafOnlyPMF mu n hT).toOuterMeasure
      {t | K ≤ rightSpineLength t.1}).toReal ≤
      C * R * (mu 0).toReal ^ 2 * realSpineTail branchTotal.toReal K := by
  let q : ℝ := branchTotal.toReal
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hq : 0 < q := by
    dsimp [q]
    rw [branchTotal_toReal]
    nlinarith
  have hq1 : q < 1 := by
    dsimp [q]
    rw [branchTotal_toReal]
    nlinarith [Real.one_lt_sqrt_two]
  have hoftop : ENNReal.ofReal q = branchTotal := by
    dsimp [q]
    exact ENNReal.ofReal_toReal branchTotal_ne_top
  have hb := leafOnlySpine_tail_le hK hn hT hC hR hforest hratio
  rw [← hoftop] at hb
  have htop : (ENNReal.ofReal (C * R) * mu 0 ^ 2 *
      ∑' j : Set.Ici K, (j.1 : ℝ≥0∞) * (ENNReal.ofReal q) ^ (j.1 - 1)) ≠ ∞ := by
    rw [← ofReal_realSpineTail hq hq1 hK]
    exact ENNReal.mul_ne_top (by
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.pow_ne_top (mu.apply_ne_top 0))) ENNReal.ofReal_ne_top
  have hh := ENNReal.toReal_mono htop hb
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (mul_pos hC hR).le] at hh
  dsimp [q] at hh
  have ht : (∑' j : Set.Ici K, (j.1 : ℝ≥0∞) * (ENNReal.ofReal q) ^ (j.1 - 1)).toReal =
      realSpineTail branchTotal.toReal K := by
    unfold realSpineTail
    rw [ENNReal.tsum_toReal_eq (fun j => by finiteness)]
    apply tsum_congr
    intro j
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hq.le]
  calc
    _ ≤ C * R * (mu 0).toReal ^ 2 * (∑' j : Set.Ici K,
        (j.1 : ℝ≥0∞) * (ENNReal.ofReal q) ^ (j.1 - 1)).toReal := hh
    _ = C * R * (mu 0).toReal ^ 2 * realSpineTail branchTotal.toReal K := by rw [ht]

private theorem uniform_vertex_event_eq_root {n : ℕ} (u : ℝ) (v : Fin (n + 1)) :
    (uniformDissectionPMF n).toOuterMeasure {D | u ≤ vertexDiagonalDegree D v} =
      (uniformDissectionPMF n).toOuterMeasure {D | u ≤ rootVertexDegree D} := by
  have hmap := map_uniformDissectionPMF_rotateDissection v
  have hpre : {D | u ≤ vertexDiagonalDegree D v} =
      (rotateDissectionEquiv v) ⁻¹' {D | u ≤ rootVertexDegree D} := by
    ext D
    rw [Set.mem_preimage]
    have hd := vertexDiagonalDegree_rotateDissection D v v
    have hd' : vertexDiagonalDegree (rotateDissection D v) 0 = vertexDiagonalDegree D v := by
      simpa [rootVertexDegree] using hd
    change (u ≤ vertexDiagonalDegree D v) ↔
      (u ≤ rootVertexDegree (rotateDissection D v))
    rw [rootVertexDegree, hd']
  calc
    (uniformDissectionPMF n).toOuterMeasure {D | u ≤ vertexDiagonalDegree D v} =
        ((uniformDissectionPMF n).map (rotateDissectionEquiv v)).toOuterMeasure
          {D | u ≤ rootVertexDegree D} := by
      rw [PMF.toOuterMeasure_map_apply, hpre]
    _ = (uniformDissectionPMF n).toOuterMeasure {D | u ≤ rootVertexDegree D} := by
      exact congrArg (fun p : PMF (PolygonDissection n) => p.toOuterMeasure {D | u ≤ rootVertexDegree D}) hmap

private theorem maxVertexDegree_toReal_le {n : ℕ} (hn : 2 ≤ n) (u : ℝ)
    (hT : 0 < LocallyFinite.leafOnlyNormalizer mu n)
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hforest : ∀ i m : ℕ, 1 ≤ i → 1 ≤ m →
      (forestMassW mu i m).toReal ≤ C * i * (forestMassW mu 1 m).toReal)
    (hratio : (forestMassW mu 1 (n - 1)).toReal ≤
      R * (LocallyFinite.leafOnlyNormalizer mu n).toReal)
    (hu : 1 ≤ ⌈u⌉₊) :
    ((uniformDissectionPMF n).toOuterMeasure {D | u ≤ maxVertexDegree D}).toReal ≤
      (n + 1 : ℝ) * (C * R * (mu 0).toReal ^ 2 * realSpineTail branchTotal.toReal (⌈u⌉₊ + 1)) := by
  classical
  have hroot_set : {D | u ≤ rootVertexDegree D} =
      (equivLeafTree hn) ⁻¹' {t | ⌈u⌉₊ + 1 ≤ rightSpineLength t.1} := by
    ext D
    have hd := rootDegree_dualTree hn D
    change (u ≤ (rootVertexDegree D : ℝ)) ↔
      (⌈u⌉₊ + 1 ≤ rightSpineLength ((equivLeafTree hn D).1))
    rw [hd]
    constructor
    · intro h
      have hnat : ⌈u⌉₊ ≤ rightSpineLength ((equivLeafTree hn D).1) - 1 :=
        Nat.ceil_le.mpr h
      omega
    · intro h
      have hnat : ⌈u⌉₊ ≤ rightSpineLength ((equivLeafTree hn D).1) - 1 := by omega
      have hm : (⌈u⌉₊ : ℝ) ≤ (rightSpineLength ((equivLeafTree hn D).1) - 1 : ℕ) := by
        exact_mod_cast hnat
      exact (Nat.le_ceil u).trans hm
  have hset : {D | u ≤ maxVertexDegree D} =
      ⋃ v : Fin (n + 1), {D | u ≤ vertexDiagonalDegree D v} := by
    ext D
    simp only [maxVertexDegree, Set.mem_iUnion]
    constructor
    · intro h
      obtain ⟨v, hv, hmax⟩ := Finset.exists_mem_eq_sup Finset.univ
        (by simp : (Finset.univ : Finset (Fin (n + 1))).Nonempty)
        (vertexDiagonalDegree D)
      exact ⟨v, by simpa [hmax] using h⟩
    · rintro ⟨v, hv⟩
      have hv' : u ≤ vertexDiagonalDegree D v := by simpa only [Set.mem_ofPred_eq] using hv
      have hs : (vertexDiagonalDegree D v : ℝ) ≤ maxVertexDegree D := by
        exact_mod_cast Finset.le_sup (s := Finset.univ) (f := vertexDiagonalDegree D) (Finset.mem_univ v)
      exact hv'.trans hs
  have hb : (uniformDissectionPMF n).toOuterMeasure {D | u ≤ maxVertexDegree D} ≤
      (n + 1) * (uniformDissectionPMF n).toOuterMeasure {D | u ≤ rootVertexDegree D} := by
    rw [hset]
    calc
      (uniformDissectionPMF n).toOuterMeasure (⋃ v : Fin (n + 1),
          {D | u ≤ vertexDiagonalDegree D v}) ≤ ∑' v : Fin (n + 1),
        (uniformDissectionPMF n).toOuterMeasure {D | u ≤ vertexDiagonalDegree D v} :=
        measure_iUnion_le _
      _ = ∑' _v : Fin (n + 1), (uniformDissectionPMF n).toOuterMeasure {D | u ≤ rootVertexDegree D} := by
        apply tsum_congr
        exact uniform_vertex_event_eq_root u
      _ = (n + 1) * (uniformDissectionPMF n).toOuterMeasure {D | u ≤ rootVertexDegree D} := by
        rw [tsum_fintype]
        simp [nsmul_eq_mul]
  have hcap : (uniformDissectionPMF n).toOuterMeasure {D | u ≤ rootVertexDegree D} ≤ 1 := by
    calc
      (uniformDissectionPMF n).toOuterMeasure {D | u ≤ rootVertexDegree D} ≤
          (uniformDissectionPMF n).toOuterMeasure Set.univ :=
        (uniformDissectionPMF n).toOuterMeasure.mono
          (Set.subset_univ {D | u ≤ rootVertexDegree D})
      _ = 1 := by simp only [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe]
  have hpfin : (uniformDissectionPMF n).toOuterMeasure {D | u ≤ rootVertexDegree D} ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top hcap
  have hh := ENNReal.toReal_mono
    (b := (↑n + 1) * (uniformDissectionPMF n).toOuterMeasure {D | u ≤ rootVertexDegree D})
    (by
      have hfin : (↑n + 1) ≠ ∞ := by norm_num
      exact ENNReal.mul_ne_top hfin hpfin) hb
  have hb := leafOnlySpine_tail_toReal_le (by omega : 1 ≤ ⌈u⌉₊ + 1)
    hn hT hC hR hforest hratio
  rw [← map_uniformDissection_leafOnly hn hT, PMF.toOuterMeasure_map_apply] at hb
  rw [← hroot_set] at hb
  calc
    _ ≤ ((n + 1 : ℝ≥0∞) *
        (uniformDissectionPMF n).toOuterMeasure {D | u ≤ rootVertexDegree D}).toReal := hh
    _ = (n + 1 : ℝ) *
        ((uniformDissectionPMF n).toOuterMeasure {D | u ≤ rootVertexDegree D}).toReal := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by simp)]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

private theorem leafNormalizer_pos (n : ℕ) (hn : 1 ≤ n) :
    0 < LocallyFinite.leafOnlyNormalizer mu n := by
  by_cases hn1 : n = 1
  · subst n
    apply (LocallyFinite.leafOnlyNormalizer_pos_iff mu 1).mpr
    refine ⟨⟨leaf, by simp [leaf, BGW.PlaneTree.degreeCount]⟩, ?_⟩
    rw [LocallyFinite.leafOnlyWeight_def, BGW.PlaneTree.weight_leaf,
      Proposition1_4Offspring.main.2.2.2.1]
    apply ne_of_gt
    apply ENNReal.ofReal_pos.mpr
    have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  · obtain ⟨hc, hmu⟩ := Proposition1_4Offspring.main.2.1
    rw [hmu]
    exact leafOnlyNormalizer_geometricTailOffspring_pos hc (by omega)

private theorem bounded_pred_of_tendsto {p : ℕ → ℝ} (hp : ∀ n, 1 ≤ n → 0 < p n)
    (h : Tendsto (fun n => p (n - 1) / p n) atTop (𝓝 1)) :
    ∃ R : ℝ, 0 < R ∧ ∀ n, 2 ≤ n → p (n - 1) ≤ R * p n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually
    (Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num)))
  let N₀ := max N 2
  let T : Finset ℝ := (Finset.range N₀).image fun n => p (n - 1) / p n
  obtain ⟨D, hD⟩ := T.bddAbove
  let R := max 2 D
  have hRp : 0 < R := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨R, hRp, fun n hn => (div_le_iff₀ (hp n (by omega))).mp ?_⟩
  by_cases hnN : N₀ ≤ n
  · exact (le_of_lt (hN n (le_trans (le_max_left _ _) hnN))).trans (le_max_left _ _)
  · have hnlt : n < N₀ := lt_of_not_ge hnN
    have hmem : p (n - 1) / p n ∈ T := by
      apply Finset.mem_image.mpr
      exact ⟨n, Finset.mem_range.mpr hnlt, rfl⟩
    exact (hD hmem).trans (le_max_right _ _)

private theorem tree_leafProb_pos (n : ℕ) (hn : 1 ≤ n) :
    0 < (LocallyFinite.bienaymeLaw mu.toMeasure).real (LocallyFinite.leafCountEvent n) := by
  change 0 < (LocallyFinite.bienaymeLaw mu.toMeasure
    (LocallyFinite.leafCountEvent n)).toReal
  rw [← leafNormalizer_eq_treeLaw]
  exact ENNReal.toReal_pos (leafNormalizer_pos n hn).ne'
    (LocallyFinite.leafOnlyNormalizer_ne_top mu n)

private theorem exists_tree_ratio_bound :
    ∃ R : ℝ, 0 < R ∧ ∀ n, 2 ≤ n →
      (LocallyFinite.bienaymeLaw mu.toMeasure).real (LocallyFinite.leafCountEvent (n - 1)) ≤
        R * (LocallyFinite.bienaymeLaw mu.toMeasure).real (LocallyFinite.leafCountEvent n) := by
  let p : ℕ → ℝ := fun n => (LocallyFinite.bienaymeLaw mu.toMeasure).real
    (LocallyFinite.leafCountEvent n)
  let A : ℕ → ℝ := fun n => (n : ℝ) ^ (-(3 / 2 : ℝ)) /
    (2 * Real.sqrt (Real.pi * Real.sqrt 2))
  let D : ℝ := 2 * Real.sqrt (Real.pi * Real.sqrt 2)
  have hD : 0 < D := by dsimp [D]; positivity
  have hp : ∀ n, 1 ≤ n → 0 < p n := tree_leafProb_pos
  have hA : ∀ᶠ n : ℕ in atTop, A n ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
    exact div_ne_zero (Real.rpow_pos_of_pos hn0 _).ne' hD.ne'
  have hpA : Tendsto (fun n => p n / A n) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one hA).mp Lemma1_5.main
  have hpA_pred : Tendsto (fun n => p (n - 1) / A (n - 1)) atTop (𝓝 1) := by
    apply (tendsto_add_atTop_iff_nat 1).1
    simpa using hpA
  have hx : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    apply (tendsto_add_atTop_iff_nat 1).1
    simpa using tendsto_natCast_div_add_atTop (1 : ℝ)
  have hxpow := (Real.continuousAt_rpow_const 1 (-(3 / 2 : ℝ))
    (Or.inl one_ne_zero)).tendsto.comp hx
  change Tendsto (fun n : ℕ => (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (-(3 / 2 : ℝ))) atTop
    (𝓝 (1 ^ (-(3 / 2 : ℝ)))) at hxpow
  have hxp : Tendsto (fun n => (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (-(3 / 2 : ℝ))) atTop
      (𝓝 1) := by simpa using hxpow
  have hmodel : Tendsto (fun n => A (n - 1) / A n) atTop (𝓝 1) := by
    apply hxp.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hnR' : (n : ℝ) ≠ 0 := ne_of_gt hnR
    dsimp [A]
    rw [Real.div_rpow (Nat.cast_nonneg (n - 1)) (Nat.cast_nonneg n)]
    have hp1 := Real.rpow_pos_of_pos hnR (-(3 / 2 : ℝ))
    field_simp [hD.ne', hp1.ne']
  have hpA_inv : Tendsto (fun n => A n / p n) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using hpA.inv₀ one_ne_zero
  have hpratio : Tendsto (fun n => p (n - 1) / p n) atTop (𝓝 1) := by
    have hh := (hpA_pred.mul hmodel).mul hpA_inv
    have hh' : Tendsto (fun n => p (n - 1) / A (n - 1) * (A (n - 1) / A n) *
        (A n / p n)) atTop (𝓝 1) := by simpa using hh
    apply hh'.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hpn : p n ≠ 0 := (hp n (by omega)).ne'
    have hAn : A n ≠ 0 := by
      have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      exact div_ne_zero (Real.rpow_pos_of_pos hnR _).ne' hD.ne'
    have hAp : A (n - 1) ≠ 0 := by
      have hppos : 0 < p (n - 1) := hp (n - 1) (by omega)
      have hle : 1 ≤ n - 1 := by omega
      have hnR : 0 < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hle
      exact div_ne_zero (Real.rpow_pos_of_pos hnR _).ne' hD.ne'
    field_simp [hpn, hAn, hAp]
  obtain ⟨R, hR, hbound⟩ := bounded_pred_of_tendsto hp hpratio
  exact ⟨R, hR, hbound⟩

private theorem threshold_bound_tendsto {b q A c : ℝ} (hb : 1 < b)
    (hq : q = b⁻¹) (hA : 0 < A) (hc : 0 < c) :
    Tendsto (fun n : ℕ => (n + 1 : ℝ) * (A * realSpineTail q
      (⌈Real.logb b n + (1 + c) * Real.logb b (Real.logb b n)⌉₊ + 1))) atTop (𝓝 0) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hq0 : 0 < q := by rw [hq]; positivity
  have hq1 : q < 1 := by rw [hq]; exact inv_lt_one_of_one_lt₀ hb
  let L : ℕ → ℝ := fun n => Real.logb b n
  let E : ℝ := (3 + c) / (1 - q) + q / (1 - q) ^ 2
  have hE : 0 < E := by dsimp [E]; positivity
  have hL : Tendsto L atTop atTop :=
    (Real.tendsto_logb_atTop hb).comp tendsto_natCast_atTop_atTop
  have hlog : ∀ᶠ x : ℝ in atTop, Real.logb b x ≤ x := by
    filter_upwards [Real.isLittleO_logb_id_atTop.eventuallyLE,
      eventually_ge_atTop (0 : ℝ)] with x hx hx0
    change |Real.logb b x| ≤ |x| at hx
    calc
      Real.logb b x ≤ |Real.logb b x| := le_abs_self _
      _ ≤ |x| := hx
      _ = x := abs_of_nonneg hx0
  have hmain : Tendsto (fun n => 2 * A * E * (L n) ^ (-c)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop hc).comp hL
    simpa using h.const_mul (2 * A * E)
  refine squeeze_zero' (f := fun n : ℕ => (n + 1 : ℝ) * (A * realSpineTail q
      (⌈Real.logb b n + (1 + c) * Real.logb b (Real.logb b n)⌉₊ + 1)))
    (Filter.Eventually.of_forall (fun n => ?_)) ?_ hmain
  · have ht : 0 ≤ realSpineTail q
        (⌈Real.logb b n + (1 + c) * Real.logb b (Real.logb b n)⌉₊ + 1) := by
      unfold realSpineTail
      exact tsum_nonneg fun _ => by positivity
    positivity
  · filter_upwards [eventually_ge_atTop 2, hL.eventually (eventually_ge_atTop 2),
      hL.eventually hlog] with n hn hLn hlogn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hL0 : 0 < L n := by linarith
    set u : ℝ := Real.logb b n + (1 + c) * Real.logb b (Real.logb b n)
    set K : ℕ := ⌈u⌉₊ + 1
    have hLu : L n = Real.logb b n := rfl
    have hlogn' : Real.logb b (Real.logb b n) ≤ L n := by
      change Real.logb b (L n) ≤ L n at hlogn
      rw [hLu]
      exact hlogn
    have hu : u ≤ (2 + c) * L n := by
      dsimp [u]
      rw [← hLu] at hlogn' ⊢
      calc
        L n + (1 + c) * Real.logb b (L n) ≤ L n + (1 + c) * L n := by
          gcongr
        _ = (2 + c) * L n := by ring
    have hlognonneg : 0 ≤ Real.logb b (Real.logb b n) := by
      rw [← hLu]
      exact Real.logb_nonneg hb (by linarith)
    have hu0 : 0 ≤ u := by
      dsimp [u]
      rw [← hLu]
      positivity
    have hK : (K : ℝ) ≤ (3 + c) * L n := by
      have hceil := (Nat.ceil_lt_add_one hu0).le
      dsimp [K]
      push_cast
      nlinarith
    have hpow : q ^ (⌈u⌉₊) ≤ q ^ u := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le (Nat.le_ceil u)
    have hbpow : b ^ u = (n : ℝ) * (L n) ^ (1 + c) := by
      dsimp [u]
      rw [← hLu, Real.rpow_add hb0,
        Real.rpow_logb hb0 hb.ne' hn0, mul_comm (1 + c) (Real.logb b (L n)),
        Real.rpow_mul hb0.le, Real.rpow_logb hb0 hb.ne' hL0]
    have hqpow : q ^ u = ((n : ℝ) * (L n) ^ (1 + c))⁻¹ := by
      calc
        q ^ u = b ^ (-u) := by
          rw [hq, ← Real.rpow_neg_one b, ← Real.rpow_mul hb0.le]
          congr 1
          ring
        _ = (b ^ u)⁻¹ := Real.rpow_neg hb0.le u
        _ = _ := by rw [hbpow]
    have hcancel : L n * ((L n) ^ (1 + c))⁻¹ = (L n) ^ (-c) := by
      nth_rewrite 1 [← Real.rpow_one (L n)]
      rw [← Real.rpow_neg hL0.le, ← Real.rpow_add hL0]
      congr 1
      ring
    rw [realSpineTail_eq hq0 hq1 (by omega : 1 ≤ K)]
    have hcoeff : (K : ℝ) / (1 - q) + q / (1 - q) ^ 2 ≤ E * L n := by
      calc
        (K : ℝ) / (1 - q) + q / (1 - q) ^ 2 ≤
            ((3 + c) * L n) / (1 - q) + (q / (1 - q) ^ 2) * L n := by
          apply add_le_add
          · exact div_le_div_of_nonneg_right hK (sub_pos.mpr hq1).le
          · calc
              q / (1 - q) ^ 2 = (q / (1 - q) ^ 2) * 1 := (mul_one _).symm
              _ ≤ (q / (1 - q) ^ 2) * L n :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = E * L n := by dsimp [E]; ring
    calc
      (n + 1 : ℝ) * (A * (((K : ℝ) / (1 - q) + q / (1 - q) ^ 2) * q ^ (K - 1))) ≤
          (n + 1 : ℝ) * (A * ((E * L n) * q ^ u)) := by
        have hKpow : q ^ (K - 1) = q ^ (⌈u⌉₊) := by simp [K]
        rw [hKpow]
        gcongr
      _ = A * E * (((n : ℝ) + 1) / n) * (L n) ^ (-c) := by
        rw [hqpow]
        field_simp [hn0.ne', (Real.rpow_pos_of_pos hL0 (1 + c)).ne']
        rw [← Real.rpow_add hL0]
        convert (Real.rpow_one (L n)).symm using 1; ring
      _ ≤ 2 * A * E * (L n) ^ (-c) := by
        have hratio : ((n : ℝ) + 1) / n ≤ 2 := by
          rw [div_le_iff₀ hn0]
          have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        have hm : A * E * (((n : ℝ) + 1) / n) ≤ A * E * 2 :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
        exact (mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hL0.le (-c))).trans_eq (by ring)


theorem main {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => ((uniformDissectionPMF n).toOuterMeasure
      {D | Real.logb (Real.sqrt 2 + 1) n +
          (1 + c) * Real.logb (Real.sqrt 2 + 1) (Real.logb (Real.sqrt 2 + 1) n) ≤
        maxVertexDegree D}).toReal) atTop (𝓝 0) := by
  obtain ⟨C, hC, hforest⟩ := Remark3_8.main
  obtain ⟨R, hR, hratio⟩ := exists_tree_ratio_bound
  have hforest' : ∀ i n : ℕ, 1 ≤ i → 1 ≤ n →
      (forestMassW mu i n).toReal ≤ C * i * (forestMassW mu 1 n).toReal :=
    fun _ _ hi hn => forestMass_bound hforest hi hn
  have hratio' : ∀ n : ℕ, 2 ≤ n → (forestMassW mu 1 (n - 1)).toReal ≤
      R * (LocallyFinite.leafOnlyNormalizer mu n).toReal := by
    intro n hn
    rw [← treeLaw_eq_forestMass, leafNormalizer_eq_treeLaw]
    exact hratio n hn
  let A : ℝ := C * R * (mu 0).toReal ^ 2
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hm : 0 < 2 - Real.sqrt 2 := by nlinarith [Real.one_lt_sqrt_two]
  have hA : 0 < A := by
    dsimp [A]
    rw [Proposition1_4Offspring.main.2.2.2.1, ENNReal.toReal_ofReal hm.le]
    positivity
  have hb : 1 < Real.sqrt 2 + 1 := by nlinarith [Real.one_lt_sqrt_two]
  have hq : branchTotal.toReal = (Real.sqrt 2 + 1)⁻¹ := by
    rw [branchTotal_toReal]
    apply eq_inv_of_mul_eq_one_right
    nlinarith
  have hlim := threshold_bound_tendsto hb hq hA hc
  refine squeeze_zero' (Filter.Eventually.of_forall (fun n => ENNReal.toReal_nonneg)) ?_ hlim
  have hL : Tendsto (fun n : ℕ => Real.logb (Real.sqrt 2 + 1) n) atTop atTop :=
    (Real.tendsto_logb_atTop hb).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,
    hL.eventually (eventually_ge_atTop 2)] with n hn hLn
  have hlognonneg : 0 ≤ Real.logb (Real.sqrt 2 + 1)
      (Real.logb (Real.sqrt 2 + 1) n) :=
    Real.logb_nonneg hb (by linarith)
  have hu : (1 : ℝ) ≤ Real.logb (Real.sqrt 2 + 1) n +
      (1 + c) * Real.logb (Real.sqrt 2 + 1) (Real.logb (Real.sqrt 2 + 1) n) := by
    have hlogpos : 0 ≤ Real.logb (Real.sqrt 2 + 1) n := by linarith
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + c) hlognonneg]
  have huc : 1 ≤ ⌈Real.logb (Real.sqrt 2 + 1) n +
      (1 + c) * Real.logb (Real.sqrt 2 + 1) (Real.logb (Real.sqrt 2 + 1) n)⌉₊ := by
    have := hu.trans (Nat.le_ceil (Real.logb (Real.sqrt 2 + 1) n +
      (1 + c) * Real.logb (Real.sqrt 2 + 1) (Real.logb (Real.sqrt 2 + 1) n)))
    exact_mod_cast this
  exact maxVertexDegree_toReal_le hn _ (leafNormalizer_pos n (by omega))
    hC hR hforest' (hratio' n hn) huc

end

end NoncrossingConfigurations.Proofs.Numbered.Theorem3_7
