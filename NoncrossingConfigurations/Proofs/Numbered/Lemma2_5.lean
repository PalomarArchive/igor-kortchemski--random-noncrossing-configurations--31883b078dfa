module

public import NoncrossingConfigurations.Proofs.Numbered.Definition1_7Shape
public import Mathlib.Data.List.GetD
public import Mathlib.Data.List.Sort

/-!
# Proof of Lemma 2.5

Helper declarations for the proof of Lemma 2.5. The statement itself is frozen in
`NoncrossingConfigurations.Statements` (`NoncrossingConfigurations.lemma_2_5`), whose proof refers to
the declarations of this module.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set Asymptotics
open BGW BGW.Laminations BGW.Combinatorics.Dissection BGW.Combinatorics.NonCrossingTree
open BGW.StableTrees.LeafConditioning (toPlaneTree)
open scoped ENNReal NNReal

namespace NoncrossingConfigurations.Proofs.Numbered.Lemma2_5

noncomputable section

private theorem getElem?_vertexAddress_aux {n : ℕ} (D : DecoratedPlaneTree n) (i : Fin n) :
    D.1.1.vertices[i.1]? = some (vertexAddress D i) := by
  have hi : i.1 < D.1.1.vertices.length := by
    rw [PlaneTree.length_vertices, D.1.2]
    exact i.2
  rw [List.getElem?_eq_getElem, vertexAddress, List.getD_eq_getElem _ _ hi]

private theorem fringe_vertexAddress_aux {n : ℕ} (D : DecoratedPlaneTree n) (i : Fin n) :
    ∃ s : PlaneTree, D.1.1.fringe? (vertexAddress D i) = some s := by
  apply (PlaneTree.mem_vertices_iff D.1.1 (vertexAddress D i)).mp
  exact List.mem_of_getElem? (getElem?_vertexAddress_aux D i)

/-- Copied from random-trees-lean, BGW/Tree/GraphRecoveryAux.lean (private there). -/
private theorem degree_at_fringe_aux {t s : PlaneTree} {i : ℕ} {u : List ℕ}
    (hi : t.vertices[i]? = some u) (hs : t.fringe? u = some s) :
    t.degrees.getD i 0 = s.rootDegree := by
  have he := congrArg (fun l : List (Option ℕ) => l[i]?)
    (PlaneTree.map_fringe?_vertices_rootDegree t)
  simp only [List.getElem?_map, hi, Option.map_some, hs] at he
  have hl : i < t.degrees.length := by
    simpa using (List.getElem?_eq_some_iff.mp hi).1
  rw [List.getD_eq_getElem _ _ hl]
  rw [List.getElem?_eq_getElem hl, Option.map_some] at he
  exact (Option.some.inj (Option.some.inj he)).symm

/-- Copied from random-trees-lean, BGW/Tree/AttachedForestHeight.lean (private there). -/
private theorem pairwise_vertices_aux (t : PlaneTree) : t.vertices.Pairwise (· < ·) := by
  induction t with
  | node ts ih =>
    rw [PlaneTree.vertices_node, List.pairwise_cons]
    constructor
    · intro u hu
      obtain ⟨b, hb, hu⟩ := List.mem_flatten.mp hu
      obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hb
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      exact List.Lex.nil
    · rw [List.pairwise_flatten]
      constructor
      · intro b hb
        obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hb
        rw [List.pairwise_map]
        exact (ih _ (List.getElem_mem hi)).imp fun h => List.Lex.cons h
      · rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        simp only [List.length_mapIdx, List.getElem_mapIdx] at hi hj ⊢
        intro a ha b hb
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
        exact List.Lex.rel hij

private theorem vertex_lt_of_index_lt_aux {t : PlaneTree} {i j : ℕ} {u v : List ℕ}
    (hi : t.vertices[i]? = some u) (hj : t.vertices[j]? = some v) (hij : i < j) : u < v := by
  have hi' := (List.getElem?_eq_some_iff.mp hi).1
  have hj' := (List.getElem?_eq_some_iff.mp hj).1
  have h := List.pairwise_iff_getElem.mp (pairwise_vertices_aux t) i j hi' hj' hij
  have hu : t.vertices[i]'hi' = u := Option.some.inj
    ((List.getElem?_eq_getElem hi').symm.trans hi)
  have hv : t.vertices[j]'hj' = v := Option.some.inj
    ((List.getElem?_eq_getElem hj').symm.trans hj)
  simpa only [hu, hv] using h

private theorem vertex_le_vertex_of_index_le_aux {t : PlaneTree} {i j : ℕ} {u v : List ℕ}
    (hi : t.vertices[i]? = some u) (hj : t.vertices[j]? = some v) (hij : i ≤ j) : u ≤ v := by
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_of_eq (Option.some.inj (hi.symm.trans hj))
  · exact (vertex_lt_of_index_lt_aux hi hj hlt).le

/-- Copied from random-trees-lean, BGW/Tree/GraphRecoveryAux.lean (private there). -/
private theorem lt_iff_lt_filter_length_aux {α : Type*} [LinearOrder α] (q : α)
    {xs : List α} (hs : xs.SortedLT) {i : ℕ} {x : α} (hi : xs[i]? = some x) :
    x < q ↔ i < (xs.filter fun v => decide (v < q)).length := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    have hp := List.pairwise_cons.mp hs.pairwise
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst x
      by_cases h : a < q
      · simp [h]
      · have he : xs.filter (fun v => decide (v < q)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro v hv
          simp [show ¬ v < q from not_lt_of_ge ((le_of_not_gt h).trans (hp.1 v hv).le)]
        simp [h, he]
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      by_cases h : a < q
      · simpa [h] using ih hp.2.sortedLT hi
      · have he : xs.filter (fun v => decide (v < q)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro v hv
          simp [show ¬ v < q from not_lt_of_ge ((le_of_not_gt h).trans (hp.1 v hv).le)]
        have hx := hp.1 x (List.mem_of_getElem? hi)
        simp [h, he, show ¬ x < q by exact not_lt_of_ge ((le_of_not_gt h).trans hx.le)]

/-- Copied from random-trees-lean, BGW/Tree/GraphRecoveryAux.lean (private there). -/
private theorem eq_filter_length_of_tests_aux {α : Type*} [LinearOrder α]
    {xs : List α} {q : α} (hs : xs.SortedLT) {k : ℕ} (hk : k ≤ xs.length)
    (htest : ∀ i x, xs[i]? = some x → (i < k ↔ x < q)) :
    k = (xs.filter fun v => decide (v < q)).length := by
  have hl := List.length_filter_le (fun v => decide (v < q)) xs
  by_contra he
  have hlt : min k (xs.filter (fun v => decide (v < q))).length < xs.length := by omega
  have hg := List.getElem?_eq_getElem hlt
  have ht := (htest _ _ hg).trans (lt_iff_lt_filter_length_aux q hs hg)
  omega

private theorem getElem_lt_of_index_lt_aux {α : Type*} [LinearOrder α]
    {xs : List α} (hs : xs.SortedLT) {i j : ℕ} {x y : α}
    (hi : xs[i]? = some x) (hj : xs[j]? = some y) (hij : i < j) : x < y := by
  have hi' := (List.getElem?_eq_some_iff.mp hi).1
  have hj' := (List.getElem?_eq_some_iff.mp hj).1
  have h := List.pairwise_iff_getElem.mp hs.pairwise i j hi' hj' hij
  have hx : xs[i]'hi' = x := Option.some.inj ((List.getElem?_eq_getElem hi').symm.trans hi)
  have hy : xs[j]'hj' = y := Option.some.inj ((List.getElem?_eq_getElem hj').symm.trans hj)
  simpa only [hx, hy] using h

private theorem getElem_le_of_index_le_aux {α : Type*} [LinearOrder α]
    {xs : List α} (hs : xs.SortedLT) {i j : ℕ} {x y : α}
    (hi : xs[i]? = some x) (hj : xs[j]? = some y) (hij : i ≤ j) : x ≤ y := by
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_of_eq (Option.some.inj (hi.symm.trans hj))
  · exact (getElem_lt_of_index_lt_aux hs hi hj hlt).le

private theorem filter_length_of_getElem_aux {α : Type*} [LinearOrder α]
    {xs : List α} {q : α} (hs : xs.SortedLT) {k : ℕ} (hk : xs[k]? = some q) :
    (xs.filter fun v => decide (v < q)).length = k := by
  apply Eq.symm
  apply eq_filter_length_of_tests_aux hs (List.getElem?_eq_some_iff.mp hk).1.le
  intro i x hi
  constructor
  · intro hik
    exact getElem_lt_of_index_lt_aux hs hi hk hik
  · intro hxq
    by_contra! hki
    exact (not_lt_of_ge (getElem_le_of_index_le_aux hs hk hi hki)) hxq

/-- A list vertex is lexicographically smaller than the first child marker beyond its degree. -/
private theorem isVertex_lt_singleton_rootDegree {s : PlaneTree} {w : List ℕ}
    (hw : s.IsVertex w) : w < [s.rootDegree] := by
  cases w with
  | nil => exact List.Lex.nil
  | cons q w =>
    have hv : s.IsVertex [q] := by
      obtain ⟨r, hr⟩ := (show [q] <+: q :: w from ⟨w, rfl⟩)
      exact PlaneTree.IsVertex.prefix (hr ▸ hw)
    exact List.Lex.rel ((PlaneTree.isVertex_singleton_iff s q).mp hv)

private theorem lt_append_singleton (u : List ℕ) (k : ℕ) : u < u ++ [k] := by
  induction u with
  | nil => exact List.Lex.nil
  | cons a u ih => exact List.Lex.cons ih

private theorem prefix_of_le_of_lt_append_singleton {u v : List ℕ} (k : ℕ)
    (huv : u ≤ v) (hv : v < u ++ [k]) : u <+: v := by
  induction u generalizing v with
  | nil => exact ⟨v, rfl⟩
  | cons a u ih =>
    cases v with
    | nil => exact ((not_le_of_gt (List.Lex.nil : [] < a :: u)) huv).elim
    | cons b w =>
      rw [List.cons_append] at hv
      rcases huv.eq_or_lt with he | hlt
      · cases he
        exact List.prefix_rfl
      · cases hlt with
        | rel hab =>
          cases hv with
          | rel hba => omega
          | cons h => exact (lt_irrefl a hab).elim
        | cons htail =>
          cases hv with
          | rel h => exact (lt_irrefl a h).elim
          | cons h =>
            obtain ⟨r, hr⟩ := ih (le_of_lt htail) h
            exact ⟨r, by simp [hr]⟩

private theorem count_vertices_lt_fringe_sentinel {t s : PlaneTree} {u : List ℕ} {i : ℕ}
    (hi : t.vertices[i]? = some u) (hs : t.fringe? u = some s) :
    (t.vertices.filter fun v => decide (v < u ++ [s.rootDegree])).length = i + s.size := by
  classical
  symm
  have hlen : i + s.size ≤ t.vertices.length := by
    simpa only [PlaneTree.length_vertices] using PlaneTree.fringe_end_le_size hi hs
  have ht : ∀ j x, t.vertices[j]? = some x →
      (j < i + s.size ↔ x < u ++ [s.rootDegree]) := by
    intro j x hj
    have hx : t.IsVertex x := (PlaneTree.mem_vertices_iff t x).mp (List.mem_of_getElem? hj)
    constructor
    · intro hjq
      by_cases hji : j < i
      · exact (vertex_lt_of_index_lt_aux hj hi hji).trans (lt_append_singleton u s.rootDegree)
      · have hprefix : u <+: x := (PlaneTree.isPrefix_iff_dfs_in_fringe hi hj hs).mpr
          ⟨Nat.le_of_not_gt hji, hjq⟩
        obtain ⟨w, rfl⟩ := hprefix
        have hw : s.IsVertex w := by
          obtain ⟨r, hr, hw⟩ := (PlaneTree.isVertex_append_iff t u w).mp hx
          rw [hs] at hr
          cases Option.some.inj hr
          exact hw
        change List.Lex (· < ·) (u ++ w) (u ++ [s.rootDegree])
        exact List.Lex.append_left (· < ·) (isVertex_lt_singleton_rootDegree hw) u
    · intro hxlast
      by_cases hji : j < i
      · have hipos : i < i + s.size := by have := PlaneTree.size_pos s; omega
        omega
      · have hux : u ≤ x := vertex_le_vertex_of_index_le_aux hi hj (Nat.le_of_not_gt hji)
        have hprefix := prefix_of_le_of_lt_append_singleton s.rootDegree hux hxlast
        exact ((PlaneTree.isPrefix_iff_dfs_in_fringe hi hj hs).mp hprefix).2
  have hf := eq_filter_length_of_tests_aux (pairwise_vertices_aux t).sortedLT hlen ht
  exact hf.trans (congrArg List.length (by
    apply List.filter_congr
    intro v _
    simp only [decide_eq_decide]))

/-- Copied from random-trees-lean, BGW/Laminations/TreeDissection.lean (private there). -/
private theorem getElem?_vertices_child_aux (s : PlaneTree) {q : ℕ} (hq : q < s.rootDegree) :
    s.vertices[1 + ((s.children.take q).map PlaneTree.size).sum]? = some [q] := by
  cases s with
  | node ts =>
    induction ts generalizing q with
    | nil => simp at hq
    | cons c cs ih =>
      cases q with
      | zero =>
        cases c with
        | node rs => simp [PlaneTree.vertices_node]
      | succ q =>
        have hq' : q < cs.length := by simpa using hq
        specialize ih (by simpa only [PlaneTree.rootDegree, PlaneTree.children_node] using hq')
        simp only [PlaneTree.rootDegree, PlaneTree.children_node, List.length_cons,
          Nat.add_lt_add_iff_right] at hq
        simp only [PlaneTree.children_node, List.take_succ_cons, List.map_cons, List.sum_cons,
          PlaneTree.vertices_node, List.mapIdx_cons, List.flatten_cons]
        rw [show c.size + ((cs.take q).map PlaneTree.size).sum =
          (c.vertices.map (fun u => 0 :: u)).length +
            ((cs.take q).map PlaneTree.size).sum by simp]
        rw [show 1 + ((c.vertices.map (fun u => 0 :: u)).length +
            ((cs.take q).map PlaneTree.size).sum) =
          (c.vertices.map (fun u => 0 :: u)).length +
            (((cs.take q).map PlaneTree.size).sum + 1) by
              simp only [List.length_map, PlaneTree.length_vertices]
              omega]
        rw [show (c.vertices.map (fun u => 0 :: u)).length +
            (((cs.take q).map PlaneTree.size).sum + 1) =
          ((c.vertices.map (fun u => 0 :: u)).length +
            ((cs.take q).map PlaneTree.size).sum) + 1 by omega]
        rw [List.getElem?_cons_succ]
        rw [List.getElem?_append_right (by simp)]
        have hblocks :
            (cs.mapIdx (fun i t => t.vertices.map (fun u => (i + 1) :: u))) =
            (cs.mapIdx (fun i t => t.vertices.map (fun u => i :: u))).map
              (List.map (List.modifyHead (· + 1))) := by
          apply List.ext_getElem (by simp)
          intro b hb₁ hb₂
          simp only [List.getElem_mapIdx, List.getElem_map, List.map_map, Function.comp_def]
          apply List.map_congr_left
          intro a ha
          cases a <;> rfl
        have hshift :
            (cs.mapIdx (fun i t => t.vertices.map (fun u => (i + 1) :: u))).flatten =
            ((cs.mapIdx (fun i t => t.vertices.map (fun u => i :: u))).flatten).map
              (List.modifyHead (· + 1)) := by
          rw [List.map_flatten, ← hblocks]
        simp only [Nat.add_sub_cancel_left]
        rw [hshift, List.getElem?_map]
        have ih' : (cs.mapIdx (fun i t => t.vertices.map (fun u => i :: u))).flatten[
            ((cs.take q).map PlaneTree.size).sum]? = some [q] := by
          simp only [PlaneTree.children_node] at ih
          rw [show 1 + ((cs.take q).map PlaneTree.size).sum =
            ((cs.take q).map PlaneTree.size).sum + 1 by omega] at ih
          simpa only [PlaneTree.vertices_node, PlaneTree.children_node,
            List.getElem?_cons_succ] using ih
        rw [ih']
        rfl

private theorem getElem?_vertices_fringe_child_aux {t s : PlaneTree} {u : List ℕ} {i q : ℕ}
    (hi : t.vertices[i]? = some u) (hs : t.fringe? u = some s) (hq : q < s.rootDegree) :
    t.vertices[i + (1 + ((s.children.take q).map PlaneTree.size).sum)]? = some (u ++ [q]) := by
  have hp := PlaneTree.vertices_fringe_prefix hi hs
  have hlocal := getElem?_vertices_child_aux s hq
  have hmap : (s.vertices.map (fun v => u ++ v))[1 +
      ((s.children.take q).map PlaneTree.size).sum]? = some (u ++ [q]) := by
    rw [List.getElem?_map, hlocal]
    rfl
  obtain ⟨rest, hrest⟩ := hp
  have hbound : 1 + ((s.children.take q).map PlaneTree.size).sum < s.vertices.length :=
    (List.getElem?_eq_some_iff.mp hlocal).1
  have hglobal : (t.vertices.drop i)[1 +
      ((s.children.take q).map PlaneTree.size).sum]? = some (u ++ [q]) := by
    rw [← hrest, List.getElem?_append_left (by simpa using hbound)]
    exact hmap
  rw [List.getElem?_drop] at hglobal
  exact hglobal

/-- Copied from random-trees-lean, BGW/Combinatorics/NonCrossingTree/Basic.lean (private there). -/
private theorem foldedBefore_concat_aux {n : ℕ} (D : DecoratedPlaneTree n) (u : List ℕ) (a : ℕ) :
    foldedBefore D (u ++ [a]) = foldedBefore D u +
      if 2 ≤ u.length + 1 ∧ a + 1 ≤ leftCornerAtAddress D u then 1 else 0 := by
  by_cases h1 : 1 ≤ u.length
  · by_cases h2 : a < leftCornerAtAddress D u
    · simp [foldedBefore, List.inits_append, h1, h2]
    · have h2' : ¬a + 1 ≤ leftCornerAtAddress D u := by omega
      simp [foldedBefore, List.inits_append, h1, h2, h2']
  · have h1' : ¬2 ≤ u.length + 1 := by omega
    simp [foldedBefore, List.inits_append, h1']

private theorem foldedBefore_add_one_le_max {n : ℕ} (D : DecoratedPlaneTree n) (u : List ℕ) :
    foldedBefore D u + 1 ≤ max 1 u.length := by
  induction u using List.reverseRecOn with
  | nil => simp [foldedBefore]
  | append_singleton u a ih =>
    rw [foldedBefore_concat_aux]
    have hmax : max 1 u.length ≤ max 1 (u.length + 1) := by omega
    have hlen : (u ++ [a]).length = u.length + 1 := by simp
    rw [hlen]
    split <;> omega

/-- Copied from random-trees-lean, BGW/Combinatorics/NonCrossingTree/BasicAux.lean (private there). -/
private theorem address_length_le_index_aux {t : PlaneTree} {u : List ℕ} {i : ℕ}
    (hu : t.vertices[i]? = some u) : u.length ≤ i := by
  classical
  rw [PlaneTree.length_eq_card_recordMin_of_getElem?_vertices hu]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range i)

private theorem foldedBefore_le_length_aux {n : ℕ} (D : DecoratedPlaneTree n) (u : List ℕ) :
    foldedBefore D u ≤ u.length := by
  induction u using List.reverseRecOn with
  | nil => simp [foldedBefore]
  | append_singleton u a ih =>
    rw [foldedBefore_concat_aux]
    split <;> simp at * <;> omega

private theorem foldedBefore_le_index_aux {n : ℕ} (D : DecoratedPlaneTree n) (i : Fin n) :
    foldedBefore D (vertexAddress D i) ≤ i.1 :=
  (foldedBefore_le_length_aux D _).trans
    (address_length_le_index_aux (getElem?_vertexAddress_aux D i))

private theorem vertexAddress_root_aux {n : ℕ} (hn : 0 < n) (D : DecoratedPlaneTree n) :
    vertexAddress D ⟨0, hn⟩ = [] := by
  have h := getElem?_vertexAddress_aux D ⟨0, hn⟩
  have hr : D.1.1.vertices[0]? = some [] := by
    cases D.1.1 with
    | node ts => simp [PlaneTree.vertices_node]
  exact Option.some.inj (h.symm.trans hr)

private theorem leftSubtreeSize_root_aux {n : ℕ} (hn : 0 < n) (D : DecoratedPlaneTree n) :
    leftSubtreeSize D ⟨0, hn⟩ = 0 := by
  rw [leftSubtreeSize, vertexAddress_root_aux, D.2.2.2 hn]
  simp

/-- The corrected bound of Lemma 2.5. -/
theorem main {n : ℕ} (hn : 3 ≤ n) (θ : NoncrossingTree n) (τ : PlaneTree)
    (ψ : Fin n → Fin n) (hψ : IsShapeLabelling θ τ ψ) (i : Fin n) (u : List ℕ)
    (hu : τ.vertices[(i : ℕ)]? = some u) :
    ∃ i₀ ≤ ((τ.fringe? u).map PlaneTree.rootDegree).getD 0,
      |((ψ i : ℕ) : ℤ) - ((τ.vertices.filter fun v => decide (v < u ++ [i₀])).length : ℤ)| ≤
        ((max 1 u.length : ℕ) : ℤ) := by
  classical
  have hn0 : 0 < n := by omega
  obtain ⟨hτ, hclock⟩ := Definition1_7Shape.isShapeLabelling_unique hn0 θ hψ
  subst τ
  let D := noncrossingTreeEquiv_decoratedPlaneTree hn0 θ
  have hshape : shape hn0 θ = D.1.1 := rfl
  rw [hshape] at hu ⊢
  have haddr : vertexAddress D i = u := by
    have hg := getElem?_vertexAddress_aux D i
    exact Option.some.inj (hg.symm.trans hu)
  subst u
  obtain ⟨s, hs⟩ := fringe_vertexAddress_aux D i
  let k := D.2.1 i
  have hk : k ≤ s.rootDegree := by
    have hk0 := D.2.2.1 i
    rw [degree_at_fringe_aux (getElem?_vertexAddress_aux D i) hs] at hk0
    exact hk0
  have hdegree : ((D.1.1.fringe? (vertexAddress D i)).map
      PlaneTree.rootDegree).getD 0 = s.rootDegree := by simp [hs]
  have hL : leftSubtreeSize D i = ((s.children.take k).map PlaneTree.size).sum := by
    simp only [leftSubtreeSize, hs, Option.getD_some, D, k]
  have hcount : (D.1.1.vertices.filter fun v =>
      decide (v < vertexAddress D i ++ [k])).length = i.1 + 1 + leftSubtreeSize D i := by
    by_cases hlt : k < s.rootDegree
    · have hc := getElem?_vertices_fringe_child_aux
        (getElem?_vertexAddress_aux D i) hs hlt
      have hlen := filter_length_of_getElem_aux (pairwise_vertices_aux D.1.1).sortedLT hc
      change _ = i.1 + (1 + ((s.children.take k).map PlaneTree.size).sum) at hlen
      calc
        _ = i.1 + (1 + ((s.children.take k).map PlaneTree.size).sum) := by
          apply (congrArg List.length (by
            apply List.filter_congr
            intro v _
            simp only [decide_eq_decide])).trans hlen
        _ = _ := by rw [hL]; omega
    · have hkeq : k = s.rootDegree := by omega
      have hc := count_vertices_lt_fringe_sentinel (getElem?_vertexAddress_aux D i) hs
      have hsize : (s.children.map PlaneTree.size).sum + 1 = s.size := by
        rw [← PlaneTree.node_children s, PlaneTree.size_node]
        simp
        omega
      rw [hkeq, hc, hL]
      rw [hkeq, List.take_of_length_le (by simp [PlaneTree.rootDegree])]
      omega
  refine ⟨k, ?_, ?_⟩
  · rw [hdegree]
    exact hk
  · rw [hclock i]
    by_cases hi0 : i.1 = 0
    · have hi : i = ⟨0, hn0⟩ := Fin.ext hi0
      subst i
      have hleft := leftSubtreeSize_root_aux hn0 D
      have hclock0 : (vertexClock hn0 D ⟨0, hn0⟩).1 = 0 := by simp [vertexClock_val]
      have hcount0 : (D.1.1.vertices.filter fun v =>
          decide (v < vertexAddress D ⟨0, hn0⟩ ++ [k])).length = 1 := by
        simpa [hleft] using hcount
      rw [hclock0, hcount0]
      simp [vertexAddress_root_aux]
    · have hψval : (vertexClock hn0 D i).1 =
          i.1 - foldedBefore D (vertexAddress D i) + leftSubtreeSize D i := by
        simp [vertexClock_val, hi0]
      have hfoldi := foldedBefore_le_index_aux D i
      have hfold := foldedBefore_add_one_le_max D (vertexAddress D i)
      rw [hψval, hcount]
      have hz : ((i.1 - foldedBefore D (vertexAddress D i) + leftSubtreeSize D i : ℕ) : ℤ) -
          ((i.1 + 1 + leftSubtreeSize D i : ℕ) : ℤ) =
          -((foldedBefore D (vertexAddress D i) + 1 : ℕ) : ℤ) := by
        simp only [Nat.cast_add]
        rw [Int.natCast_sub hfoldi]
        push_cast
        omega
      rw [hz]
      simp only [abs_neg, abs_of_nonneg (by omega : (0 : ℤ) ≤
        ((foldedBefore D (vertexAddress D i) + 1 : ℕ) : ℤ))]
      exact_mod_cast hfold

end
end NoncrossingConfigurations.Proofs.Numbered.Lemma2_5
