module

public import NoncrossingConfigurations.Defs
public import NoncrossingConfigurations.Proofs.Numbered.Definition1_1Dissection

/-!
# Proof of Definition 1.7

Helper declarations for the proof of Definition 1.7. The statement itself is frozen in
`NoncrossingConfigurations.Statements` (`NoncrossingConfigurations.definition_1_7`), whose proof refers to
the declarations of this module. Empty until the proof.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set Asymptotics
open BGW BGW.Laminations BGW.Combinatorics.Dissection BGW.Combinatorics.NonCrossingTree
open BGW.StableTrees.LeafConditioning (toPlaneTree)
open scoped ENNReal NNReal

namespace NoncrossingConfigurations.Proofs.Numbered.Definition1_7

open NoncrossingConfigurations.Proofs.Numbered.Definition1_1Dissection

noncomputable section

private abbrev OrderedPair (m : ℕ) := {p : ℕ × ℕ // p.1 < p.2 ∧ p.2 < m}

private noncomputable def treeChord {n : ℕ} (p : OrderedPair n) : Sym2 (Fin n) :=
  s((⟨p.1.1, p.2.1.trans p.2.2⟩ : Fin n), (⟨p.1.2, p.2.2⟩ : Fin n))

private theorem treeChord_injective {n : ℕ} : Function.Injective (treeChord (n := n)) := by
  intro p q h
  apply Subtype.ext
  rw [treeChord, treeChord, Sym2.eq_iff] at h
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Prod.ext (congrArg Fin.val h₁) (congrArg Fin.val h₂)
  · have hv₁ := congrArg Fin.val h₁
    have hv₂ := congrArg Fin.val h₂
    dsimp at hv₁ hv₂
    have hp := p.2.1
    have hq := q.2.1
    omega

private theorem treeChord_not_isDiag {n : ℕ} (p : OrderedPair n) : ¬(treeChord p).IsDiag := by
  rw [treeChord, Sym2.mk_isDiag_iff]
  intro h
  have hv := congrArg Fin.val h
  dsimp at hv
  exact p.2.1.ne hv

private theorem orderedNatPair_treeChord {n : ℕ} (p : OrderedPair n) :
    orderedNatPair (treeChord p) = p.1 := by
  have hq : (orderedNatPair (treeChord p)).1 < (orderedNatPair (treeChord p)).2 ∧
      (orderedNatPair (treeChord p)).2 < n := by
    refine ⟨lt_of_le_of_ne (orderedFinPair_le (treeChord p)) ?_, 
      (orderedFinPair (treeChord p)).2.isLt⟩
    have h₁ : (orderedFinPair (treeChord p)).1 ≠ (orderedFinPair (treeChord p)).2 := by
      intro he
      apply treeChord_not_isDiag p
      have hm := mk_orderedFinPair (treeChord p)
      rw [← hm]
      exact Sym2.mk_isDiag_iff.mpr he
    intro heq
    apply h₁
    apply Fin.ext
    exact heq
  let q : OrderedPair n := ⟨orderedNatPair (treeChord p), hq⟩
  have h : treeChord q = treeChord p := by
    dsimp [q, treeChord]
    exact mk_orderedNatPair (treeChord p)
  have hpq := treeChord_injective h
  exact congrArg Subtype.val hpq

private theorem ordered_reflectPair {m : ℕ} {p : ℕ × ℕ} (hp : p.1 < p.2 ∧ p.2 < m) :
    (reflectPair m p).1 < (reflectPair m p).2 ∧ (reflectPair m p).2 < m := by
  rcases hp with ⟨hab, hbm⟩
  by_cases ha : p.1 = 0
  · rw [reflectPair, ite_eq_left ha]
    have hr : reflectVertex m p.2 = m - p.2 := by
      exact Definition1_1Dissection.reflectVertex_of_pos (by omega) hbm
    simp only [hr]
    have hm : 0 < m := by omega
    omega
  · rw [reflectPair, ite_eq_right ha]
    have hr₁ : reflectVertex m p.1 = m - p.1 := by
      exact Definition1_1Dissection.reflectVertex_of_pos (by omega) (by omega)
    have hr₂ : reflectVertex m p.2 = m - p.2 := by
      exact Definition1_1Dissection.reflectVertex_of_pos (by omega) hbm
    simp only [hr₁, hr₂]
    omega

private theorem ordered_reflectPair_involutive {m : ℕ} {p : ℕ × ℕ}
    (hp : p.1 < p.2 ∧ p.2 < m) : reflectPair m (reflectPair m p) = p := by
  rcases p with ⟨a, b⟩
  dsimp at hp ⊢
  by_cases ha : a = 0
  · subst a
    have hb : reflectVertex m b ≠ 0 := by
      rw [Definition1_1Dissection.reflectVertex_of_pos (by omega) hp.2]
      omega
    simp [reflectPair, Definition1_1Dissection.reflectVertex_involutive hp.2]
  · have hb : reflectVertex m b ≠ 0 := by
      rw [Definition1_1Dissection.reflectVertex_of_pos (by omega) hp.2]
      omega
    simp [reflectPair, ha, hb, Definition1_1Dissection.reflectVertex_involutive hp.2,
      Definition1_1Dissection.reflectVertex_involutive (hp.1.trans hp.2)]

private theorem segment_reflect_ordered {m : ℕ} {p : ℕ × ℕ}
    (hp : p.1 < p.2 ∧ p.2 < m) :
    segment ℝ (polygonVertex m (reflectPair m p).1) (polygonVertex m (reflectPair m p).2) =
      segment ℝ (circlePoint ((p.1 : ℝ) / m)) (circlePoint ((p.2 : ℝ) / m)) := by
  by_cases ha : p.1 = 0
  · rw [reflectPair, ite_eq_left ha, Definition1_1Dissection.polygonVertex_reflect hp.2]
    simp [ha, polygonVertex, circlePoint]
  · rw [reflectPair, ite_eq_right ha, Definition1_1Dissection.polygonVertex_reflect hp.2,
      Definition1_1Dissection.polygonVertex_reflect (hp.1.trans hp.2), segment_symm]

private theorem pair_reflect_ordered {m : ℕ} {p : ℕ × ℕ} (hp : p.1 < p.2 ∧ p.2 < m) :
    ({polygonVertex m (reflectPair m p).1, polygonVertex m (reflectPair m p).2} : Set ℂ) =
      {circlePoint ((p.1 : ℝ) / m), circlePoint ((p.2 : ℝ) / m)} := by
  by_cases ha : p.1 = 0
  · rw [reflectPair, ite_eq_left ha, Definition1_1Dissection.polygonVertex_reflect hp.2]
    congr 1
    simp [ha, polygonVertex, circlePoint]
  · rw [reflectPair, ite_eq_right ha, Definition1_1Dissection.polygonVertex_reflect hp.2,
      Definition1_1Dissection.polygonVertex_reflect (hp.1.trans hp.2), Set.pair_comm]

private theorem segment_circle_reflect_ordered {m : ℕ} {p : ℕ × ℕ}
    (hp : p.1 < p.2 ∧ p.2 < m) :
    segment ℝ (circlePoint (((reflectPair m p).1 : ℝ) / m))
        (circlePoint (((reflectPair m p).2 : ℝ) / m)) =
      segment ℝ (polygonVertex m p.1) (polygonVertex m p.2) := by
  by_cases ha : p.1 = 0
  · rw [reflectPair, ite_eq_left ha]
    simp only [Nat.cast_zero]
    have hz : circlePoint ((0 : ℝ) / m) = polygonVertex m p.1 := by simp [ha, polygonVertex, circlePoint]
    rw [hz, Definition1_1Dissection.circlePoint_reflect hp.2]
  · rw [reflectPair, ite_eq_right ha, Definition1_1Dissection.circlePoint_reflect hp.2,
      Definition1_1Dissection.circlePoint_reflect (hp.1.trans hp.2), segment_symm]

private theorem pair_circle_reflect_ordered {m : ℕ} {p : ℕ × ℕ} (hp : p.1 < p.2 ∧ p.2 < m) :
    ({circlePoint (((reflectPair m p).1 : ℝ) / m),
      circlePoint (((reflectPair m p).2 : ℝ) / m)} : Set ℂ) =
      {polygonVertex m p.1, polygonVertex m p.2} := by
  by_cases ha : p.1 = 0
  · rw [reflectPair, ite_eq_left ha, Definition1_1Dissection.circlePoint_reflect hp.2]
    congr 1
    simp [ha, polygonVertex, circlePoint]
  · rw [reflectPair, ite_eq_right ha, Definition1_1Dissection.circlePoint_reflect hp.2,
      Definition1_1Dissection.circlePoint_reflect (hp.1.trans hp.2), Set.pair_comm]

private def negFin {N : ℕ} : Fin (N + 1) ≃ Fin (N + 1) where
  toFun := Neg.neg
  invFun := Neg.neg
  left_inv := neg_neg
  right_inv := neg_neg

private theorem neg_fin_eq_reflect {N : ℕ} (i : Fin (N + 1)) :
    -i = (⟨reflectVertex (N + 1) i.val, Nat.mod_lt _ (by omega)⟩ : Fin (N + 1)) := by
  apply Fin.ext
  exact (Definition1_1Dissection.reflectVertex_eq_neg i).symm

private theorem neg_reflect_fin_eq {N : ℕ} (i : Fin (N + 1)) :
    -(⟨reflectVertex (N + 1) i.val, Nat.mod_lt _ (by omega)⟩ : Fin (N + 1)) = i := by
  apply Fin.ext
  change reflectVertex (N + 1) (reflectVertex (N + 1) i.val) = i.val
  exact Definition1_1Dissection.reflectVertex_involutive i.isLt

private def reflectedChords {N : ℕ} (E : Finset (ℕ × ℕ))
    (hE : ∀ p ∈ E, p.1 < p.2 ∧ p.2 < N + 1) : Finset (Sym2 (Fin (N + 1))) :=
  E.attach.image fun p => treeChord ⟨reflectPair (N + 1) p.1,
    ordered_reflectPair (hE p.1 p.2)⟩

private theorem map_neg_reflectedChord {N : ℕ} {E : Finset (ℕ × ℕ)}
    {hE : ∀ p ∈ E, p.1 < p.2 ∧ p.2 < N + 1} {p : ℕ × ℕ} (hp : p ∈ E) :
    (treeChord ⟨reflectPair (N + 1) p, ordered_reflectPair (hE p hp)⟩ : Sym2 (Fin (N + 1))).map
        Neg.neg = treeChord ⟨p, hE p hp⟩ := by
  by_cases ha : p.1 = 0
  · simp only [treeChord, Sym2.map_mk, reflectPair, ha, ite_eq_left, Sym2.eq_iff]
    left
    constructor
    · apply Fin.ext
      simp
    · apply Fin.ext
      change reflectVertex (N + 1) (reflectVertex (N + 1) p.2) = p.2
      exact Definition1_1Dissection.reflectVertex_involutive (hE p hp).2
  · simp only [treeChord, Sym2.map_mk, reflectPair, ha, Sym2.eq_iff]
    right
    constructor
    · apply Fin.ext
      simp only [ite_false]
      change reflectVertex (N + 1) (reflectVertex (N + 1) p.2) = p.2
      exact Definition1_1Dissection.reflectVertex_involutive (hE p hp).2
    · apply Fin.ext
      simp only [ite_false]
      change reflectVertex (N + 1) (reflectVertex (N + 1) p.1) = p.1
      exact Definition1_1Dissection.reflectVertex_involutive ((hE p hp).1.trans (hE p hp).2)

private theorem map_neg_neg {N : ℕ} (e : Sym2 (Fin (N + 1))) :
    (e.map Neg.neg).map Neg.neg = e := by
  induction e using Sym2.ind with
  | _ a b => simp [Sym2.map_mk]

private theorem adj_source_iff {m : ℕ} {E : Finset (ℕ × ℕ)}
    (hE : ∀ p ∈ E, p.1 < p.2 ∧ p.2 < m) (a b : Fin m) :
    (SimpleGraph.fromRel fun x y : Fin m => ((x : ℕ), (y : ℕ)) ∈ E).Adj a b ↔
      ∃ p, ∃ hp : p ∈ E, treeChord ⟨p, hE p hp⟩ = s(a, b) := by
  constructor
  · rw [SimpleGraph.fromRel_adj]
    rintro ⟨hab, h | h⟩
    · exact ⟨(a.val, b.val), h, rfl⟩
    · exact ⟨(b.val, a.val), h, Sym2.eq_swap⟩
  · rintro ⟨p, hp, he⟩
    rw [SimpleGraph.fromRel_adj]
    have hdiag := treeChord_not_isDiag ⟨p, hE p hp⟩
    rw [he] at hdiag
    have hab : a ≠ b := fun h => hdiag (Sym2.mk_isDiag_iff.mpr h)
    refine ⟨hab, ?_⟩
    rw [treeChord, Sym2.eq_iff] at he
    rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left
      have ha' := congrArg Fin.val ha
      have hb' := congrArg Fin.val hb
      simpa only [← ha', ← hb'] using hp
    · right
      have ha' := congrArg Fin.val ha
      have hb' := congrArg Fin.val hb
      simpa only [← hb', ← ha'] using hp

private theorem reflected_adj_iff {N : ℕ} {E : Finset (ℕ × ℕ)}
    (hE : ∀ p ∈ E, p.1 < p.2 ∧ p.2 < N + 1) (a b : Fin (N + 1)) :
    (chordGraph (reflectedChords E hE)).Adj a b ↔
      (SimpleGraph.fromRel fun x y : Fin (N + 1) => ((x : ℕ), (y : ℕ)) ∈ E).Adj (-a) (-b) := by
  constructor
  · rw [chordGraph, SimpleGraph.fromEdgeSet_adj]
    rintro ⟨he, hab⟩ 
    obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp he
    apply (adj_source_iff hE (-a) (-b)).mpr
    refine ⟨t.1, t.2, ?_⟩
    have hmap := congrArg (Sym2.map Neg.neg) heq
    rw [map_neg_reflectedChord t.2] at hmap
    exact hmap
  · intro h
    obtain ⟨p, hp, heq⟩ := (adj_source_iff hE (-a) (-b)).mp h
    rw [chordGraph, SimpleGraph.fromEdgeSet_adj]
    refine ⟨?_, ?_⟩
    · apply Finset.mem_image.mpr
      refine ⟨⟨p, hp⟩, Finset.mem_attach _ _, ?_⟩
      have hm : (treeChord ⟨reflectPair (N + 1) p, ordered_reflectPair (hE p hp)⟩ :
          Sym2 (Fin (N + 1))).map Neg.neg = s(-a, -b) := (map_neg_reflectedChord hp).trans heq
      have hmap := congrArg (Sym2.map Neg.neg) hm
      rw [map_neg_neg] at hmap
      rw [Sym2.map_mk] at hmap
      simpa only [neg_neg] using hmap
    · exact fun hab => h.ne (by rw [hab])

private theorem canonical_adj_iff {n : ℕ} (θ : NoncrossingTree n) (a b : Fin n) :
    (chordGraph θ.edges).Adj a b ↔
      (SimpleGraph.fromRel fun x y : Fin n =>
        ((x : ℕ), (y : ℕ)) ∈ θ.edges.image orderedNatPair).Adj a b := by
  have hE : ∀ p ∈ θ.edges.image orderedNatPair, p.1 < p.2 ∧ p.2 < n := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
    have hne : (orderedFinPair e).1 ≠ (orderedFinPair e).2 := by
      intro h
      apply θ.noLoops e he
      rw [← mk_orderedFinPair e, Sym2.mk_isDiag_iff]
      exact h
    have hne' : (orderedNatPair e).1 ≠ (orderedNatPair e).2 := by
      intro hn
      apply hne
      apply Fin.ext
      exact hn
    exact ⟨lt_of_le_of_ne (orderedFinPair_le e) hne', (orderedFinPair e).2.isLt⟩
  rw [adj_source_iff hE]
  constructor
  · rw [chordGraph, SimpleGraph.fromEdgeSet_adj]
    rintro ⟨he, hab⟩
    refine ⟨orderedNatPair s(a, b), Finset.mem_image.mpr ⟨s(a, b), he, rfl⟩, ?_⟩
    exact mk_orderedNatPair s(a, b)
  · rintro ⟨p, hp, he⟩
    obtain ⟨e, he', rfl⟩ := Finset.mem_image.mp hp
    rw [chordGraph, SimpleGraph.fromEdgeSet_adj]
    refine ⟨?_, ?_⟩
    · have hse : e = s(a, b) := (mk_orderedNatPair e).symm.trans he
      rwa [← hse]
    · have hh := (adj_source_iff hE a b).mpr ⟨orderedNatPair e, hp, he⟩
      exact hh.ne

private theorem source_reflected_adj_iff {N : ℕ} {E : Finset (ℕ × ℕ)}
    (hE : ∀ p ∈ E, p.1 < p.2 ∧ p.2 < N + 1)
    (a b : Fin (N + 1)) :
    (SimpleGraph.fromRel fun x y : Fin (N + 1) =>
      ((x : ℕ), (y : ℕ)) ∈ reflectPairs (N + 1) E).Adj a b ↔
      (SimpleGraph.fromRel fun x y : Fin (N + 1) => ((x : ℕ), (y : ℕ)) ∈ E).Adj (-a) (-b) := by
  have hR : ∀ q ∈ reflectPairs (N + 1) E, q.1 < q.2 ∧ q.2 < N + 1 := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact ordered_reflectPair (hE p hp)
  rw [adj_source_iff hR, adj_source_iff hE]
  constructor
  · rintro ⟨q, hq, he⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    refine ⟨p, hp, ?_⟩
    have hmap := congrArg (Sym2.map Neg.neg) he
    rw [map_neg_reflectedChord hp] at hmap
    exact hmap
  · rintro ⟨p, hp, he⟩
    refine ⟨reflectPair (N + 1) p, Finset.mem_image.mpr ⟨p, hp, rfl⟩, ?_⟩
    have hm : (treeChord ⟨reflectPair (N + 1) p, ordered_reflectPair (hE p hp)⟩ :
        Sym2 (Fin (N + 1))).map Neg.neg = s(-a, -b) := (map_neg_reflectedChord hp).trans he
    have hmap := congrArg (Sym2.map Neg.neg) hm
    rw [map_neg_neg] at hmap
    rw [Sym2.map_mk] at hmap
    simpa only [neg_neg] using hmap

private theorem isTree_reflected {N : ℕ} {E : Finset (ℕ × ℕ)}
    {hE : ∀ p ∈ E, p.1 < p.2 ∧ p.2 < N + 1}
    (hG : (SimpleGraph.fromRel fun x y : Fin (N + 1) => ((x : ℕ), (y : ℕ)) ∈ E).IsTree) :
    (chordGraph (reflectedChords E hE)).IsTree := by
  have hgraph : chordGraph (reflectedChords E hE) =
      (SimpleGraph.fromRel fun x y : Fin (N + 1) => ((x : ℕ), (y : ℕ)) ∈ E).comap negFin := by
    ext a b
    exact reflected_adj_iff hE a b
  rw [hgraph]
  exact (SimpleGraph.Iso.comap negFin
    (SimpleGraph.fromRel fun x y : Fin (N + 1) => ((x : ℕ), (y : ℕ)) ∈ E)).isTree_iff.mpr hG

private theorem isTree_source_reflected {N : ℕ} {E : Finset (ℕ × ℕ)}
    {hE : ∀ p ∈ E, p.1 < p.2 ∧ p.2 < N + 1}
    (hG : (SimpleGraph.fromRel fun x y : Fin (N + 1) => ((x : ℕ), (y : ℕ)) ∈ E).IsTree) :
    (SimpleGraph.fromRel fun x y : Fin (N + 1) =>
      ((x : ℕ), (y : ℕ)) ∈ reflectPairs (N + 1) E).IsTree := by
  have hgraph : (SimpleGraph.fromRel fun x y : Fin (N + 1) =>
      ((x : ℕ), (y : ℕ)) ∈ reflectPairs (N + 1) E) =
      (SimpleGraph.fromRel fun x y : Fin (N + 1) => ((x : ℕ), (y : ℕ)) ∈ E).comap negFin := by
    ext a b
    exact source_reflected_adj_iff hE a b
  rw [hgraph]
  exact (SimpleGraph.Iso.comap negFin
    (SimpleGraph.fromRel fun x y : Fin (N + 1) => ((x : ℕ), (y : ℕ)) ∈ E)).isTree_iff.mpr hG

private theorem ordered_edges {n : ℕ} (θ : NoncrossingTree n) :
    ∀ p ∈ θ.edges.image orderedNatPair, p.1 < p.2 ∧ p.2 < n := by
  intro p hp
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
  have hne : (orderedFinPair e).1 ≠ (orderedFinPair e).2 := by
    intro h
    apply θ.noLoops e he
    rw [← mk_orderedFinPair e, Sym2.mk_isDiag_iff]
    exact h
  have hne' : (orderedNatPair e).1 ≠ (orderedNatPair e).2 := by
    intro hn
    apply hne
    apply Fin.ext
    exact hn
  exact ⟨lt_of_le_of_ne (orderedFinPair_le e) hne', (orderedFinPair e).2.isLt⟩

private theorem canonical_isTree {n : ℕ} (θ : NoncrossingTree n) :
    (SimpleGraph.fromRel fun x y : Fin n =>
      ((x : ℕ), (y : ℕ)) ∈ θ.edges.image orderedNatPair).IsTree := by
  have hgraph : chordGraph θ.edges = SimpleGraph.fromRel (fun x y : Fin n =>
      ((x : ℕ), (y : ℕ)) ∈ θ.edges.image orderedNatPair) := by
    ext a b
    exact canonical_adj_iff θ a b
  rw [← hgraph]
  exact θ.isTree

private theorem isPolygonNoncrossingTree_toPlane {N : ℕ} (hn : 3 ≤ N + 1)
    (θ : NoncrossingTree (N + 1)) :
    IsPolygonNoncrossingTree (N + 1) (toPlane (noncrossingTreeCompacts θ)) := by
  classical
  let S : Finset (ℕ × ℕ) := θ.edges.image orderedNatPair
  let T : Finset (ℕ × ℕ) := reflectPairs (N + 1) S
  have hS : ∀ p ∈ S, p.1 < p.2 ∧ p.2 < N + 1 := ordered_edges θ
  have hT : ∀ p ∈ T, p.1 < p.2 ∧ p.2 < N + 1 := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact ordered_reflectPair (hS p hp)
  have hSc : (SimpleGraph.fromRel fun x y : Fin (N + 1) => ((x : ℕ), (y : ℕ)) ∈ S).IsTree :=
    canonical_isTree θ
  refine ⟨T, hT, isTree_source_reflected (hE := hS) hSc, ?_, ?_⟩
  · intro q hq q' hq' hne
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hq'
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hp'
    let a := (orderedFinPair e).1
    let b := (orderedFinPair e).2
    let c := (orderedFinPair e').1
    let d := (orderedFinPair e').2
    have hnee : e ≠ e' := by rintro rfl; exact hne rfl
    have hab : a ≠ b := by
      intro h
      apply θ.noLoops e he
      rw [← mk_orderedFinPair e, Sym2.mk_isDiag_iff]
      exact h
    have hcd : c ≠ d := by
      intro h
      apply θ.noLoops e' he'
      rw [← mk_orderedFinPair e', Sym2.mk_isDiag_iff]
      exact h
    have hsym : s(a, b) ≠ s(c, d) := by
      rw [mk_orderedFinPair e, mk_orderedFinPair e']
      exact hnee
    have hcw := segment_inter_subset_clock_of_not_cross hab hcd hsym
      (by
        rw [mk_orderedFinPair e, mk_orderedFinPair e']
        intro hcc
        exact θ.noncrossing e he e' he' (chordCross_iff_cross.mpr hcc))
    rw [segment_reflect_ordered (ordered_edges θ _ hp),
      segment_reflect_ordered (ordered_edges θ _ hp'), pair_reflect_ordered (ordered_edges θ _ hp),
      pair_reflect_ordered (ordered_edges θ _ hp')]
    simpa only [a, b, c, d, orderedNatPair, Nat.cast_add, Nat.cast_one] using hcw
  · rw [toPlane_noncrossingTreeCompacts_eq_union hn]
    ext z
    constructor
    · simp only [Set.mem_iUnion]
      rintro ⟨i, j, hij, hz⟩
      let a := (orderedFinPair s(i, j)).1
      let b := (orderedFinPair s(i, j)).2
      have hpair : (orderedNatPair s(i, j)).1 < (orderedNatPair s(i, j)).2 ∧
          (orderedNatPair s(i, j)).2 < N + 1 := by
        have hne : (orderedFinPair s(i, j)).1 ≠ (orderedFinPair s(i, j)).2 := by
          intro h
          apply θ.noLoops s(i, j) hij
          rw [← mk_orderedFinPair s(i, j), Sym2.mk_isDiag_iff]
          exact h
        have hne' : (orderedNatPair s(i, j)).1 ≠ (orderedNatPair s(i, j)).2 := by
          intro hn'
          apply hne
          apply Fin.ext
          exact hn'
        exact ⟨lt_of_le_of_ne (orderedFinPair_le s(i, j)) hne', (orderedFinPair s(i, j)).2.isLt⟩
      have hs := segment_reflect_ordered hpair
      have hsymm := mk_orderedFinPair s(i, j)
      have heq : segment ℝ (circlePoint ((i : ℝ) / (N + 1))) (circlePoint ((j : ℝ) / (N + 1))) =
          segment ℝ (circlePoint ((a : ℝ) / (N + 1))) (circlePoint ((b : ℝ) / (N + 1))) := by
        rw [Sym2.eq_iff] at hsymm
        rcases hsymm with ⟨hai, hbj⟩ | ⟨hai, hbj⟩
        · change a = i at hai
          change b = j at hbj
          rw [hai, hbj]
        · change a = j at hai
          change b = i at hbj
          rw [hai, hbj]
          exact segment_symm ℝ _ _
      refine ⟨reflectPair (N + 1) (orderedNatPair s(i, j)), ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨orderedNatPair s(i, j),
          Finset.mem_image.mpr ⟨s(i, j), hij, rfl⟩, rfl⟩
      · rw [hs]
        have hden : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by norm_num
        rw [← hden] at heq
        rw [heq] at hz
        simpa only [a, b, orderedNatPair, Nat.cast_add, Nat.cast_one] using hz
    · intro hz
      simp only [Set.mem_iUnion] at hz ⊢
      obtain ⟨q, hq, hz⟩ := hz
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
      let a := (orderedFinPair e).1
      let b := (orderedFinPair e).2
      have hmk := mk_orderedFinPair e
      refine ⟨a, b, ?_, ?_⟩
      · rw [hmk]
        exact he
      · have hp' : (orderedNatPair e).1 < (orderedNatPair e).2 ∧
          (orderedNatPair e).2 < N + 1 := by
          exact ordered_edges θ (orderedNatPair e) (Finset.mem_image.mpr ⟨e, he, rfl⟩)
        rw [segment_reflect_ordered hp'] at hz
        simpa only [a, b, orderedNatPair, Nat.cast_add, Nat.cast_one] using hz

private theorem toPlane_noncrossingTreeCompacts_original {N : ℕ} (hn : 3 ≤ N + 1)
    (θ : NoncrossingTree (N + 1)) :
    toPlane (noncrossingTreeCompacts θ) =
      ⋃ p ∈ reflectPairs (N + 1) (θ.edges.image orderedNatPair),
        segment ℝ (polygonVertex (N + 1) p.1) (polygonVertex (N + 1) p.2) := by
  classical
  rw [toPlane_noncrossingTreeCompacts_eq_union hn]
  ext z
  constructor
  · simp only [Set.mem_iUnion]
    rintro ⟨i, j, hij, hz⟩
    let a := (orderedFinPair s(i, j)).1
    let b := (orderedFinPair s(i, j)).2
    have hs := segment_reflect_ordered (ordered_edges θ _ (Finset.mem_image.mpr ⟨s(i, j), hij, rfl⟩))
    have hsymm := mk_orderedFinPair s(i, j)
    have heq : segment ℝ (circlePoint ((i : ℝ) / (N + 1))) (circlePoint ((j : ℝ) / (N + 1))) =
        segment ℝ (circlePoint ((a : ℝ) / (N + 1))) (circlePoint ((b : ℝ) / (N + 1))) := by
      rw [Sym2.eq_iff] at hsymm
      rcases hsymm with ⟨hai, hbj⟩ | ⟨hai, hbj⟩
      · change a = i at hai
        change b = j at hbj
        rw [hai, hbj]
      · change a = j at hai
        change b = i at hbj
        rw [hai, hbj]
        exact segment_symm ℝ _ _
    refine ⟨reflectPair (N + 1) (orderedNatPair s(i, j)), ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨orderedNatPair s(i, j),
        Finset.mem_image.mpr ⟨s(i, j), hij, rfl⟩, rfl⟩
    · rw [hs]
      have hden : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by norm_num
      rw [← hden] at heq
      rw [heq] at hz
      simpa only [a, b, orderedNatPair, Nat.cast_add, Nat.cast_one] using hz
  · intro hz
    simp only [Set.mem_iUnion] at hz ⊢
    obtain ⟨q, hq, hz⟩ := hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
    let a := (orderedFinPair e).1
    let b := (orderedFinPair e).2
    have hmk := mk_orderedFinPair e
    refine ⟨a, b, ?_, ?_⟩
    · rw [hmk]
      exact he
    · rw [segment_reflect_ordered (ordered_edges θ _ hp)] at hz
      simpa only [a, b, orderedNatPair, Nat.cast_add, Nat.cast_one] using hz

private theorem exists_noncrossingTree_toPlane_eq {N : ℕ} (hn : 3 ≤ N + 1) {K : Set ℂ}
    (hK : IsPolygonNoncrossingTree (N + 1) K) :
    ∃ θ : NoncrossingTree (N + 1), toPlane (noncrossingTreeCompacts θ) = K := by
  classical
  obtain ⟨E, hE, htree, hnc, hKeq⟩ := hK
  let θ : NoncrossingTree (N + 1) :=
    { edges := reflectedChords E hE
      noLoops := by
        intro e he
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
        exact treeChord_not_isDiag _
      isTree := isTree_reflected htree
      noncrossing := by
        intro e he f hf hcf
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hf
        by_cases hqp : q = p
        · subst p
          exact (cross_irrefl _) (chordCross_iff_cross.mp hcf)
        let Q := (⟨reflectPair (N + 1) q.1, ordered_reflectPair (hE q.1 q.2)⟩ : OrderedPair (N + 1))
        let P := (⟨reflectPair (N + 1) p.1, ordered_reflectPair (hE p.1 p.2)⟩ : OrderedPair (N + 1))
        have hqne := treeChord_not_isDiag Q
        have hpne := treeChord_not_isDiag P
        have hab : (⟨Q.1.1, Q.2.1.trans Q.2.2⟩ : Fin (N + 1)) ≠ ⟨Q.1.2, Q.2.2⟩ := by
          intro h
          apply hqne
          rw [treeChord, Sym2.mk_isDiag_iff]
          exact h
        have hcd : (⟨P.1.1, P.2.1.trans P.2.2⟩ : Fin (N + 1)) ≠ ⟨P.1.2, P.2.2⟩ := by
          intro h
          apply hpne
          rw [treeChord, Sym2.mk_isDiag_iff]
          exact h
        apply not_nonCrossingPair_of_cross (chordCross_iff_cross.mp hcf)
        apply nonCrossingPair_clock_of_segment_inter_subset hab hcd
        have hg := hnc q.1 q.2 p.1 p.2 (fun h => hqp (Subtype.ext h))
        change segment ℝ (circlePoint (((reflectPair (N + 1) q.1).1 : ℝ) / (N + 1)))
            (circlePoint (((reflectPair (N + 1) q.1).2 : ℝ) / (N + 1))) ∩
          segment ℝ (circlePoint (((reflectPair (N + 1) p.1).1 : ℝ) / (N + 1)))
            (circlePoint (((reflectPair (N + 1) p.1).2 : ℝ) / (N + 1))) ⊆
          ({circlePoint (((reflectPair (N + 1) q.1).1 : ℝ) / (N + 1)),
            circlePoint (((reflectPair (N + 1) q.1).2 : ℝ) / (N + 1))} : Set ℂ) ∩
          {circlePoint (((reflectPair (N + 1) p.1).1 : ℝ) / (N + 1)),
            circlePoint (((reflectPair (N + 1) p.1).2 : ℝ) / (N + 1))}
        have hden : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by norm_num
        rw [← hden]
        rw [segment_circle_reflect_ordered (hE q.1 q.2),
          segment_circle_reflect_ordered (hE p.1 p.2), pair_circle_reflect_ordered (hE q.1 q.2),
          pair_circle_reflect_ordered (hE p.1 p.2)]
        simpa only [Nat.cast_add, Nat.cast_one] using hg }
  have hdiagset : reflectPairs (N + 1) (θ.edges.image orderedNatPair) = E := by
    ext x
    constructor
    · intro hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
      rw [orderedNatPair_treeChord]
      rw [ordered_reflectPair_involutive (hE t.1 t.2)]
      exact t.2
    · intro hx
      apply Finset.mem_image.mpr
      let q : OrderedPair (N + 1) := ⟨reflectPair (N + 1) x,
        ordered_reflectPair (hE x hx)⟩
      refine ⟨reflectPair (N + 1) x, ?_, ordered_reflectPair_involutive (hE x hx)⟩
      apply Finset.mem_image.mpr
      refine ⟨treeChord q, ?_, orderedNatPair_treeChord q⟩
      apply Finset.mem_image.mpr
      exact ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩
  refine ⟨θ, ?_⟩
  rw [toPlane_noncrossingTreeCompacts_original hn, hdiagset, hKeq]

theorem main {n : ℕ} (hn : 3 ≤ n) :
    (∀ θ : NoncrossingTree n, toPlane (noncrossingTreeCompacts θ) =
      ⋃ (a : Fin n) (b : Fin n) (_ : s(a, b) ∈ θ.edges),
        segment ℝ (circlePoint ((a : ℝ) / n)) (circlePoint ((b : ℝ) / n))) ∧
    Function.Injective (fun θ : NoncrossingTree n => toPlane (noncrossingTreeCompacts θ)) ∧
      Set.range (fun θ : NoncrossingTree n => toPlane (noncrossingTreeCompacts θ)) =
        {K | IsPolygonNoncrossingTree n K} := by
  cases n with
  | zero => omega
  | succ N =>
    refine ⟨fun θ => toPlane_noncrossingTreeCompacts_eq_union hn θ, ?_, ?_⟩
    · intro θ φ h
      exact noncrossingTreeCompacts_injective (toPlane_injective h)
    · ext K
      constructor
      · rintro ⟨θ, rfl⟩
        exact isPolygonNoncrossingTree_toPlane hn θ
      · intro hK
        obtain ⟨θ, hθ⟩ := exists_noncrossingTree_toPlane_eq hn hK
        exact ⟨θ, hθ⟩

end

end NoncrossingConfigurations.Proofs.Numbered.Definition1_7

