module

public import NoncrossingConfigurations.Defs
public import Mathlib.Data.List.GetD

/-!
# Proof of the shape of a non-crossing tree (after Definition 1.7)

Helper declarations for the proof of the shape of a non-crossing tree (after Definition 1.7). The statement itself is frozen in
`NoncrossingConfigurations.Statements` (`NoncrossingConfigurations.definition_1_7_shape`), whose proof refers to
the declarations of this module.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set Asymptotics
open BGW BGW.Laminations BGW.Combinatorics.Dissection BGW.Combinatorics.NonCrossingTree
open BGW.StableTrees.LeafConditioning (toPlaneTree)
open scoped ENNReal NNReal

namespace NoncrossingConfigurations.Proofs.Numbered.Definition1_7Shape

noncomputable section

/-- Copied from random-trees-lean, BGW/Combinatorics/NonCrossingTree/Basic.lean (private there). -/
private theorem getElem?_vertexAddress_aux {n : ℕ} (D : DecoratedPlaneTree n) (i : Fin n) :
    D.1.1.vertices[i.1]? = some (vertexAddress D i) := by
  have hi : i.1 < D.1.1.vertices.length := by
    rw [PlaneTree.length_vertices, D.1.2]
    exact i.2
  rw [List.getElem?_eq_getElem, vertexAddress, List.getD_eq_getElem _ _ hi]

/-- Copied from random-trees-lean, BGW/Combinatorics/NonCrossingTree/BasicAux.lean (private there). -/
private theorem address_ne_nil_of_index_ne_zero_aux {t : PlaneTree} {u : List ℕ} {i : ℕ}
    (hu : t.vertices[i]? = some u) (hi : i ≠ 0) : u ≠ [] := by
  intro hu0
  have hroot : t.vertices[0]? = some [] := by
    cases t with
    | node ts => simp [PlaneTree.vertices_node]
  subst u
  have hi0 : i = 0 := (PlaneTree.nodup_vertices t).eq_of_getElem?_eq
    (List.getElem?_eq_some_iff.mp hu).1 (hu.trans hroot.symm)
  exact hi hi0

private theorem vertexAddress_root_aux {n : ℕ} (hn : 0 < n) (D : DecoratedPlaneTree n) :
    vertexAddress D ⟨0, hn⟩ = [] := by
  have h := getElem?_vertexAddress_aux D ⟨0, hn⟩
  have hr : D.1.1.vertices[0]? = some [] := by
    cases D.1.1 with
    | node ts => simp [PlaneTree.vertices_node]
  exact Option.some.inj (h.symm.trans hr)

private theorem vertexAddress_injective_aux {n : ℕ} (D : DecoratedPlaneTree n) :
    Function.Injective (vertexAddress D) := by
  intro i j h
  apply Fin.ext
  have hi := getElem?_vertexAddress_aux D i
  rw [h] at hi
  exact (PlaneTree.nodup_vertices D.1.1).eq_of_getElem?_eq
    (List.getElem?_eq_some_iff.mp hi).1 (hi.trans (getElem?_vertexAddress_aux D j).symm)

/-- Copied from random-trees-lean, BGW/Combinatorics/NonCrossingTree/Basic.lean (private there). -/
private theorem vertexAddress_parentIndex_aux {n : ℕ} (D : DecoratedPlaneTree n)
    (i : {i : Fin n // i.1 ≠ 0}) :
    vertexAddress D (parentIndex D i) = (vertexAddress D i.1).dropLast := by
  have hu : D.1.1.IsVertex (vertexAddress D i.1) :=
    (PlaneTree.mem_vertices_iff D.1.1 _).mp
      (List.mem_of_getElem? (getElem?_vertexAddress_aux D i.1))
  have hp : D.1.1.IsVertex (vertexAddress D i.1).dropLast := by
    obtain ⟨r, hr⟩ := List.dropLast_prefix (vertexAddress D i.1)
    exact PlaneTree.IsVertex.prefix (hr ▸ hu)
  have hmem := (PlaneTree.mem_vertices_iff D.1.1 _).mpr hp
  have hget := getElem?_vertexAddress_aux D (parentIndex D i)
  rw [parentIndex_val, List.getElem?_idxOf hmem] at hget
  exact (Option.some.inj hget).symm

private theorem parent_address_append_aux {n : ℕ} (D : DecoratedPlaneTree n)
    (i : {i : Fin n // i.1 ≠ 0}) :
    ∃ a, vertexAddress D i.1 = vertexAddress D (parentIndex D i) ++ [a] := by
  have h := address_ne_nil_of_index_ne_zero_aux (getElem?_vertexAddress_aux D i.1) i.2
  exact ⟨_, by rw [vertexAddress_parentIndex_aux, List.dropLast_concat_getLast h]⟩

private theorem vertexClock_surjective_aux {n : ℕ} (hn : 0 < n)
    (D : DecoratedPlaneTree n) : Function.Surjective (vertexClock hn D) := by
  by_cases hn1 : n = 1
  · subst n
    intro v
    exact ⟨⟨0, hn⟩, Subsingleton.elim _ _⟩
  · have hn2 : 2 ≤ n := by omega
    let θ := leftCornerInverse hn D
    have hθ : leftCornerInverse hn D = θ := rfl
    have : Nontrivial (Fin n) :=
      ⟨⟨⟨0, hn⟩, ⟨1, by omega⟩, fun h => Nat.zero_ne_one (congrArg Fin.val h)⟩⟩
    intro v
    obtain ⟨w, hw⟩ := θ.isTree.connected.preconnected.exists_adj_of_nontrivial v
    rw [← hθ] at hw
    change (chordGraph (leftCornerEdges hn D)).Adj v w at hw
    rw [chordGraph, SimpleGraph.fromEdgeSet_adj] at hw
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hw.1
    rcases Sym2.eq_iff.mp hi with hi | hi
    · exact ⟨i.1, hi.1⟩
    · exact ⟨parentIndex D i, hi.2⟩

private theorem vertexClock_bijective_aux {n : ℕ} (hn : 0 < n)
    (D : DecoratedPlaneTree n) : Function.Bijective (vertexClock hn D) :=
  ⟨Finite.injective_iff_surjective.mpr (vertexClock_surjective_aux hn D),
    vertexClock_surjective_aux hn D⟩

private theorem isShapeLabelling_canonical {n : ℕ} (hn : 0 < n) (θ : NoncrossingTree n) :
    IsShapeLabelling θ (shape hn θ)
      (vertexClock hn (noncrossingTreeEquiv_decoratedPlaneTree hn θ)) := by
  let D := noncrossingTreeEquiv_decoratedPlaneTree hn θ
  have hθ : leftCornerInverse hn D = θ := leftCornerInverse_noncrossingTreeEquiv hn θ
  have hget (i : Fin n) : (shape hn θ).vertices[i.1]? = some (vertexAddress D i) :=
    getElem?_vertexAddress_aux D i
  have haddr {i : Fin n} {u : List ℕ}
      (hi : (shape hn θ).vertices[i.1]? = some u) : vertexAddress D i = u :=
    Option.some.inj ((hget i).symm.trans hi)
  refine ⟨size_shape hn θ, vertexClock_bijective_aux hn D, ?_, ?_, ?_⟩
  · intro i hi
    have hi0 : i = ⟨0, hn⟩ := Fin.ext hi
    subst i
    simp [vertexClock_val]
  · have hθedges : θ.edges = leftCornerEdges hn D := congrArg NoncrossingTree.edges hθ.symm
    intro a b
    rw [hθedges]
    constructor
    · intro hab
      obtain ⟨j, -, hab⟩ := Finset.mem_image.mp hab
      obtain ⟨k, hk⟩ := parent_address_append_aux D j
      refine ⟨parentIndex D j, j.1, vertexAddress D (parentIndex D j), k,
        hget _, (hget _).trans (congrArg some hk), ?_⟩
      change s(a, b) = s(vertexClock hn D (parentIndex D j), vertexClock hn D j.1)
      exact hab.symm.trans Sym2.eq_swap
    · rintro ⟨p, j, u, k, hp, hj, hs⟩
      change s(a, b) = s(vertexClock hn D p, vertexClock hn D j) at hs
      rw [hs]
      have hvp : vertexAddress D p = u := haddr hp
      have hvj : vertexAddress D j = u ++ [k] := haddr hj
      have hjn : j.1 ≠ 0 := by
        intro hj0
        have hj0' : j = ⟨0, hn⟩ := Fin.ext hj0
        rw [hj0', vertexAddress_root_aux] at hvj
        simp at hvj
      let j' : {j : Fin n // j.1 ≠ 0} := ⟨j, hjn⟩
      have hparent : parentIndex D j' = p := by
        apply vertexAddress_injective_aux D
        rw [vertexAddress_parentIndex_aux]
        change (vertexAddress D j).dropLast = vertexAddress D p
        rw [hvj, hvp, List.dropLast_concat]
      refine Finset.mem_image.mpr ⟨j', Finset.mem_univ _, ?_⟩
      rw [hparent]
      exact Sym2.eq_swap
  · intro i p j j' u k k' hi hp hj hj' hkk'
    have hui : vertexAddress D i = u := haddr hi
    have hvj : vertexAddress D j = u ++ [k] := haddr hj
    have hvj' : vertexAddress D j' = u ++ [k'] := haddr hj'
    rcases hp with hp | hp
    · rcases hp with ⟨hu, hpi⟩
      have hui0 : vertexAddress D i = [] := hui.trans hu
      have hp0 : p = ⟨0, hn⟩ := by
        apply Fin.ext
        by_contra hp0
        have hne := address_ne_nil_of_index_ne_zero_aux (hget p) hp0
        exact hne (hpi ▸ hui0)
      have hclock0 : vertexClock hn D p = ⟨0, hn⟩ := by
        rw [hp0]
        apply Fin.ext
        simp [vertexClock_val]
      rw [hu, List.nil_append] at hvj hvj'
      have hroot := (shape_geometric hn θ).2.1 j j' k k'
        (by simpa [D] using hvj) (by simpa [D] using hvj') hkk'
      change ((vertexClock hn D j).1 + n - (vertexClock hn D p).1) % n <
        ((vertexClock hn D j').1 + n - (vertexClock hn D p).1) % n
      rw [hclock0]
      simpa only [Fin.val_zero, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (vertexClock hn D j).2,
        Nat.mod_eq_of_lt (vertexClock hn D j').2, Fin.lt_def] using hroot
    · rcases hp with ⟨hu, hp⟩
      have hin : i.1 ≠ 0 := by
        intro hi0
        have hi0' : i = ⟨0, hn⟩ := Fin.ext hi0
        rw [hi0', vertexAddress_root_aux] at hui
        exact hu hui.symm
      let i' : {i : Fin n // i.1 ≠ 0} := ⟨i, hin⟩
      have hvp : vertexAddress D p = u.dropLast := haddr hp
      have hparent : parentIndex D i' = p := by
        apply vertexAddress_injective_aux D
        rw [vertexAddress_parentIndex_aux]
        change (vertexAddress D i).dropLast = vertexAddress D p
        rw [hui, hvp]
      have hgeo := (shape_geometric hn θ).2.2 i' j j' k k'
        (by simpa [D, i', hui] using hvj) (by simpa [D, i', hui] using hvj') hkk'
      rw [hparent] at hgeo
      have hsub (a b : Fin n) : (a.1 + n - b.1) % n = (a - b).1 := by
        rw [Fin.val_sub]
        congr 1; omega
      rw [hsub, hsub]
      exact hgeo.2

private noncomputable def labelAt {n : ℕ} (hn : 0 < n) (t : PlaneTree)
    (ht : t.size = n) (ψ : Fin n → Fin n) (u : List ℕ) : Fin n := by
  classical
  exact if hu : t.IsVertex u then
    ψ ⟨t.vertices.idxOf u, by
      rw [← ht, ← PlaneTree.length_vertices]
      exact List.idxOf_lt_length_of_mem ((PlaneTree.mem_vertices_iff t u).mpr hu)⟩
  else ⟨0, hn⟩

private theorem labelAt_spec {n : ℕ} (hn : 0 < n) {t : PlaneTree}
    (ht : t.size = n) (ψ : Fin n → Fin n) {u : List ℕ} (hu : t.IsVertex u) :
    ∃ i : Fin n, t.vertices[i.1]? = some u ∧ ψ i = labelAt hn t ht ψ u := by
  classical
  have hmem : u ∈ t.vertices := (PlaneTree.mem_vertices_iff t u).mpr hu
  have hlt : t.vertices.idxOf u < n := by
    rw [← ht, ← PlaneTree.length_vertices]
    exact List.idxOf_lt_length_of_mem hmem
  let i : Fin n := ⟨t.vertices.idxOf u, hlt⟩
  refine ⟨i, List.getElem?_idxOf hmem, ?_⟩
  simp [labelAt, hu, i]

private theorem labelAt_eq_of_getElem {n : ℕ} (hn : 0 < n) {t : PlaneTree}
    (ht : t.size = n) (ψ : Fin n → Fin n) {i : Fin n} {u : List ℕ}
    (hi : t.vertices[i.1]? = some u) : ψ i = labelAt hn t ht ψ u := by
  classical
  have hu : t.IsVertex u := (PlaneTree.mem_vertices_iff t u).mp (List.mem_of_getElem? hi)
  obtain ⟨j, hj, hψ⟩ := labelAt_spec hn ht ψ hu
  have hij : j = i := by
    apply Fin.ext
    exact (PlaneTree.nodup_vertices t).eq_of_getElem?_eq
      (List.getElem?_eq_some_iff.mp hj).1 (hj.trans hi.symm)
  rw [← hψ, hij]

private theorem labelAt_inj {n : ℕ} (hn : 0 < n) {t : PlaneTree}
    (ht : t.size = n) {ψ : Fin n → Fin n} (hψ : Function.Injective ψ)
    {u v : List ℕ} (hu : t.IsVertex u) (hv : t.IsVertex v)
    (h : labelAt hn t ht ψ u = labelAt hn t ht ψ v) : u = v := by
  obtain ⟨i, hi, hψi⟩ := labelAt_spec hn ht ψ hu
  obtain ⟨j, hj, hψj⟩ := labelAt_spec hn ht ψ hv
  have hij : i = j := hψ (hψi.trans (h.trans hψj.symm))
  subst j
  exact Option.some.inj (hi.symm.trans hj)

private theorem root_isVertex (t : PlaneTree) : t.IsVertex [] := ⟨t, rfl⟩

private theorem root_getElem (t : PlaneTree) : t.vertices[0]? = some [] := by
  cases t with
  | node ts => simp [PlaneTree.vertices_node]

private theorem labelAt_root {n : ℕ} (hn : 0 < n) {t : PlaneTree}
    (ht : t.size = n) (ψ : Fin n → Fin n) (hψ : ∀ i : Fin n, (i : ℕ) = 0 → (ψ i : ℕ) = 0) :
    labelAt hn t ht ψ [] = ⟨0, hn⟩ := by
  classical
  have h := labelAt_eq_of_getElem hn ht ψ (i := ⟨0, hn⟩) (root_getElem t)
  rw [← h]
  exact Fin.ext (hψ _ rfl)

private noncomputable def childLabels {n : ℕ} (hn : 0 < n) (t : PlaneTree)
    (ht : t.size = n) (ψ : Fin n → Fin n) (u : List ℕ) : List (Fin n) :=
  (((t.fringe? u).getD PlaneTree.leaf).children.mapIdx fun k _ =>
    labelAt hn t ht ψ (u ++ [k]))

private theorem childLabels_of_fringe {n : ℕ} (hn : 0 < n) {t : PlaneTree}
    (ht : t.size = n) (ψ : Fin n → Fin n) {u : List ℕ} {ts : List PlaneTree}
    (hu : t.fringe? u = some (PlaneTree.node ts)) :
    childLabels hn t ht ψ u = ts.mapIdx fun k _ => labelAt hn t ht ψ (u ++ [k]) := by
  classical
  simp [childLabels, hu]

private theorem childLabels_getElem {n : ℕ} (hn : 0 < n) {t : PlaneTree}
    (ht : t.size = n) (ψ : Fin n → Fin n) {u : List ℕ} {ts : List PlaneTree}
    (hu : t.fringe? u = some (PlaneTree.node ts)) {k : ℕ} (hk : k < ts.length) :
    (childLabels hn t ht ψ u)[k]? = some (labelAt hn t ht ψ (u ++ [k])) := by
  classical
  rw [childLabels_of_fringe hn ht ψ hu, List.getElem?_mapIdx]
  simp [hk]

private theorem childLabels_pairwise {n : ℕ} (hn : 0 < n) {θ : NoncrossingTree n} {t : PlaneTree}
    {ψ : Fin n → Fin n} (hψ : IsShapeLabelling θ t ψ) {u : List ℕ}
    (hu : t.IsVertex u) :
    (childLabels hn t hψ.1 ψ u).Pairwise fun x y =>
      (x.1 + n - (labelAt hn t hψ.1 ψ u.dropLast).1) % n <
        (y.1 + n - (labelAt hn t hψ.1 ψ u.dropLast).1) % n := by
  classical
  have hu0 := hu
  obtain ⟨s, hs⟩ := hu0
  let ts := s.children
  have hts : t.fringe? u = some (PlaneTree.node ts) := by
    simpa only [ts, PlaneTree.node_children] using hs
  obtain ⟨i, hi, hψi⟩ := labelAt_spec hn hψ.1 ψ hu
  have hup : t.IsVertex u.dropLast := by
    obtain ⟨r, hr⟩ := List.dropLast_prefix u
    exact PlaneTree.IsVertex.prefix (hr ▸ hu)
  obtain ⟨p, hp, hψp⟩ := labelAt_spec hn hψ.1 ψ hup
  have hparent : ((u = [] ∧ p = i) ∨ (u ≠ [] ∧ t.vertices[p.1]? = some u.dropLast)) := by
    by_cases hu0 : u = []
    · subst u
      exact Or.inl ⟨rfl, (hψ.2.1.1 (hψi.trans hψp.symm)).symm⟩
    · exact Or.inr ⟨hu0, hp⟩
  rw [childLabels_of_fringe hn hψ.1 ψ hts, List.pairwise_iff_getElem]
  intro k k' hk hk' hkk'
  simp only [List.length_mapIdx, List.getElem_mapIdx] at hk hk' ⊢
  obtain ⟨j, hj, hψj⟩ := labelAt_spec hn hψ.1 ψ
    ((PlaneTree.isVertex_append_singleton_iff hts k).mpr (by simpa using hk))
  obtain ⟨j', hj', hψj'⟩ := labelAt_spec hn hψ.1 ψ
    ((PlaneTree.isVertex_append_singleton_iff hts k').mpr (by simpa using hk'))
  rw [← hψj, ← hψj', ← hψp]
  exact hψ.2.2.2.2 i p j j' u k k' hi hparent hj hj' hkk'

private theorem child_ne_dropLast (u : List ℕ) (k : ℕ) : u ++ [k] ≠ u.dropLast := by
  intro h
  have hl := congrArg List.length h
  simp only [List.length_append, List.length_singleton, List.length_dropLast] at hl
  by_cases hu : u = []
  · subst u
    simp at hl
  · have hpos : 0 < u.length := List.length_pos_iff_ne_nil.mpr hu
    omega

private theorem mem_childLabels_iff {n : ℕ} (hn : 0 < n) {θ : NoncrossingTree n}
    {t : PlaneTree} {ψ : Fin n → Fin n} (hψ : IsShapeLabelling θ t ψ) {u : List ℕ}
    (hu : t.IsVertex u) (x : Fin n) :
    x ∈ childLabels hn t hψ.1 ψ u ↔
      s(labelAt hn t hψ.1 ψ u, x) ∈ θ.edges ∧
        x ≠ labelAt hn t hψ.1 ψ u.dropLast := by
  classical
  have hu0 := hu
  obtain ⟨s, hs⟩ := hu0
  let ts := s.children
  have hts : t.fringe? u = some (PlaneTree.node ts) := by
    simpa only [ts, PlaneTree.node_children] using hs
  have hup : t.IsVertex u.dropLast := by
    obtain ⟨r, hr⟩ := List.dropLast_prefix u
    exact PlaneTree.IsVertex.prefix (hr ▸ hu)
  constructor
  · intro hx
    rw [childLabels_of_fringe hn hψ.1 ψ hts] at hx
    obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.mp hx
    have hc : t.IsVertex (u ++ [k]) :=
      (PlaneTree.isVertex_append_singleton_iff hts k).mpr (by simpa using hk)
    obtain ⟨i, hi, hψi⟩ := labelAt_spec hn hψ.1 ψ hu
    obtain ⟨j, hj, hψj⟩ := labelAt_spec hn hψ.1 ψ hc
    constructor
    · apply (hψ.2.2.2.1 _ _).mpr
      exact ⟨i, j, u, k, hi, hj, by rw [hψi, hψj]⟩
    · intro he
      have heq : u ++ [k] = u.dropLast := labelAt_inj hn hψ.1 hψ.2.1.1 hc hup he
      exact child_ne_dropLast u k heq
  · rintro ⟨hedge, hne⟩
    obtain ⟨i, hi, hψi⟩ := labelAt_spec hn hψ.1 ψ hu
    obtain ⟨p, hp, hψp⟩ := labelAt_spec hn hψ.1 ψ hup
    obtain ⟨i', j', v, k, hi', hj', hpair⟩ := (hψ.2.2.2.1 _ _).mp hedge
    have hv : t.IsVertex v := (PlaneTree.mem_vertices_iff t v).mp (List.mem_of_getElem? hi')
    have hc : t.IsVertex (v ++ [k]) :=
      (PlaneTree.mem_vertices_iff t (v ++ [k])).mp (List.mem_of_getElem? hj')
    have hvi : ψ i' = labelAt hn t hψ.1 ψ v := labelAt_eq_of_getElem hn hψ.1 ψ hi'
    have hvj : ψ j' = labelAt hn t hψ.1 ψ (v ++ [k]) :=
      labelAt_eq_of_getElem hn hψ.1 ψ hj'
    rw [← hψi] at hpair
    rcases Sym2.eq_iff.mp hpair with h | h
    · have huv : u = v := labelAt_inj hn hψ.1 hψ.2.1.1 hu hv (hψi.symm.trans (h.1.trans hvi))
      subst v
      have hk : k < ts.length := by
        have := (PlaneTree.isVertex_append_singleton_iff hts k).mp hc
        simpa using this
      have hm := List.mem_of_getElem? (childLabels_getElem hn hψ.1 ψ hts hk)
      rw [h.2, hvj]
      exact hm
    · have huc : u = v ++ [k] := labelAt_inj hn hψ.1 hψ.2.1.1 hu hc (hψi.symm.trans (h.1.trans hvj))
      have hvp : v = u.dropLast := by rw [huc, List.dropLast_concat]
      exfalso
      apply hne
      calc
        x = ψ i' := h.2
        _ = labelAt hn t hψ.1 ψ v := hvi
        _ = labelAt hn t hψ.1 ψ u.dropLast := by rw [hvp]

private theorem childLabels_eq_of_agree {n : ℕ} (hn : 0 < n) {θ : NoncrossingTree n}
    {t s : PlaneTree} {ψ φ : Fin n → Fin n}
    (hψ : IsShapeLabelling θ t ψ) (hφ : IsShapeLabelling θ s φ) {u : List ℕ}
    (hu : t.IsVertex u) (hu' : s.IsVertex u)
    (he : labelAt hn t hψ.1 ψ u = labelAt hn s hφ.1 φ u)
    (hep : labelAt hn t hψ.1 ψ u.dropLast = labelAt hn s hφ.1 φ u.dropLast) :
    childLabels hn t hψ.1 ψ u = childLabels hn s hφ.1 φ u := by
  classical
  apply List.Pairwise.eq_of_mem_iff (childLabels_pairwise hn hψ hu)
  · simpa only [← hep] using childLabels_pairwise hn hφ hu'
  · intro x
    rw [mem_childLabels_iff hn hψ hu x, mem_childLabels_iff hn hφ hu' x, he, hep]

private theorem labelling_agree {n : ℕ} (hn : 0 < n) {θ : NoncrossingTree n}
    {t s : PlaneTree} {ψ φ : Fin n → Fin n}
    (hψ : IsShapeLabelling θ t ψ) (hφ : IsShapeLabelling θ s φ) :
    ∀ u, t.IsVertex u → s.IsVertex u ∧
      labelAt hn t hψ.1 ψ u = labelAt hn s hφ.1 φ u := by
  intro u
  induction hlen : u.length using Nat.strong_induction_on generalizing u with
  | h d ih =>
    intro hu
    cases u using List.reverseRecOn with
    | nil =>
        exact ⟨root_isVertex s,
          (labelAt_root hn hψ.1 ψ hψ.2.2.1).trans
            (labelAt_root hn hφ.1 φ hφ.2.2.1).symm⟩
    | append_singleton v k =>
        have hu0 := hu
        have hv : t.IsVertex v := by
          obtain ⟨r, hr⟩ := List.prefix_append v [k]
          exact PlaneTree.IsVertex.prefix (hr ▸ hu)
        have hltv : v.length < d := by
          rw [← hlen]
          simp
        have hag := ih v.length hltv v rfl hv
        have hvd : t.IsVertex v.dropLast := by
          obtain ⟨r, hr⟩ := List.dropLast_prefix v
          exact PlaneTree.IsVertex.prefix (hr ▸ hv)
        have href : labelAt hn t hψ.1 ψ v.dropLast = labelAt hn s hφ.1 φ v.dropLast := by
          by_cases hv0 : v = []
          · subst v
            exact hag.2
          · have hlt : v.dropLast.length < d := by
              rw [← hlen, List.length_dropLast]
              simp only [List.length_append, List.length_singleton]
              have : 0 < v.length := List.length_pos_iff_ne_nil.mpr hv0
              omega
            exact (ih v.dropLast.length hlt v.dropLast rfl hvd).2
        have hlist := childLabels_eq_of_agree hn hψ hφ hv hag.1 hag.2 href
        obtain ⟨st, hst⟩ := hv
        let ts := st.children
        have hts : t.fringe? v = some (PlaneTree.node ts) := by
          simpa only [ts, PlaneTree.node_children] using hst
        obtain ⟨ss, hss⟩ := hag.1
        let us := ss.children
        have hus : s.fringe? v = some (PlaneTree.node us) := by
          simpa only [us, PlaneTree.node_children] using hss
        have hkt : k < ts.length := by
          have := (PlaneTree.isVertex_append_singleton_iff hts k).mp hu0
          simpa using this
        have hks : k < us.length := by
          have hl := congrArg List.length hlist
          rw [childLabels_of_fringe hn hψ.1 ψ hts,
            childLabels_of_fringe hn hφ.1 φ hus] at hl
          simp only [List.length_mapIdx] at hl
          omega
        have hvk : s.IsVertex (v ++ [k]) :=
          (PlaneTree.isVertex_append_singleton_iff hus k).mpr (by simpa using hks)
        refine ⟨hvk, ?_⟩
        have hgt := childLabels_getElem hn hψ.1 ψ hts hkt
        have hgs := childLabels_getElem hn hφ.1 φ hus hks
        rw [hlist] at hgt
        exact Option.some.inj (hgt.symm.trans hgs)

/-- Copied from random-trees-lean, BGW/Combinatorics/NonCrossingTree/RecoveryAux.lean (private there). -/
private theorem orderedShape_ext_aux {t s : PlaneTree}
    (h : ∀ a, t.IsVertex a ↔ s.IsVertex a) : t = s := by
  induction t generalizing s with
  | node ts ih =>
    have hlen : ts.length = s.children.length := by
      have hdeg (i : ℕ) : i < ts.length ↔ i < s.children.length := by
        simpa [PlaneTree.rootDegree] using h [i]
      have h₁ := (hdeg ts.length).not.mp (Nat.lt_irrefl _)
      have h₂ := (hdeg s.children.length).not.mpr (Nat.lt_irrefl _)
      omega
    apply PlaneTree.ext
    rw [PlaneTree.children_node]
    apply List.ext_getElem hlen
    intro i hi hj
    apply ih _ (List.getElem_mem hi)
    intro a
    simpa [PlaneTree.IsVertex, List.getElem?_eq_getElem, hi, hj] using h (i :: a)

private theorem isShapeLabelling_unique_aux {n : ℕ} (hn : 0 < n) {θ : NoncrossingTree n}
    {t s : PlaneTree} {ψ φ : Fin n → Fin n}
    (hψ : IsShapeLabelling θ t ψ) (hφ : IsShapeLabelling θ s φ) :
    t = s ∧ ∀ i, ψ i = φ i := by
  have hag := labelling_agree hn hψ hφ
  have hgs := labelling_agree hn hφ hψ
  have hts : t = s := orderedShape_ext_aux fun a => ⟨fun ha => (hag a ha).1, fun ha => (hgs a ha).1⟩
  subst s
  refine ⟨rfl, fun i => ?_⟩
  let u := t.vertices.getD i.1 []
  have hi : t.vertices[i.1]? = some u := by
    have hlt : i.1 < t.vertices.length := by
      rw [PlaneTree.length_vertices, hψ.1]
      exact i.2
    simp only [u, List.getD_eq_getElem _ _ hlt]
    exact List.getElem?_eq_getElem hlt
  have hu : t.IsVertex u := (PlaneTree.mem_vertices_iff t u).mp (List.mem_of_getElem? hi)
  have h₁ := labelAt_eq_of_getElem hn hψ.1 ψ hi
  have h₂ := labelAt_eq_of_getElem hn hφ.1 φ hi
  exact h₁.trans ((hag u hu).2.trans h₂.symm)

/-- A shape labelling of an embedded tree is the canonical vertex-clock labelling. -/
theorem isShapeLabelling_unique {n : ℕ} (hn : 0 < n) (θ : NoncrossingTree n)
    {τ : PlaneTree} {ψ : Fin n → Fin n} (hψ : IsShapeLabelling θ τ ψ) :
    τ = shape hn θ ∧
      ∀ i, ψ i = vertexClock hn (noncrossingTreeEquiv_decoratedPlaneTree hn θ) i :=
  isShapeLabelling_unique_aux hn hψ (isShapeLabelling_canonical hn θ)

/-- The statement of Definition 1.7, with existence witnessed by the vertex clock. -/
theorem main {n : ℕ} (hn : 0 < n) (θ : NoncrossingTree n) :
    (∃ ψ, IsShapeLabelling θ (shape hn θ) ψ) ∧
      ∀ τ ψ, IsShapeLabelling θ τ ψ → τ = shape hn θ := by
  refine ⟨⟨_, isShapeLabelling_canonical hn θ⟩, ?_⟩
  intro τ ψ hψ
  exact (isShapeLabelling_unique hn θ hψ).1

end
end NoncrossingConfigurations.Proofs.Numbered.Definition1_7Shape
