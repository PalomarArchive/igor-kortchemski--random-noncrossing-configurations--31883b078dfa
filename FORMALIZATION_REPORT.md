# Formalization report

Lean 4 formalization of *Random non-crossing plane configurations: A conditioned Galton-Watson tree approach* by Nicolas Curien and Igor Kortchemski.

## Purpose and scope

This report records the coverage of the mathematical results of the paper and the substantive differences between the written and the formal arguments. Results are cited by their numbers in the paper (arXiv numbering) and, where they have one, by their labels.

- **Paper and version:** N. Curien and I. Kortchemski, *Random non-crossing plane configurations: A conditioned Galton-Watson tree approach*, arXiv:1201.3354v1. SHA-256 of the files read: e-print as downloaded `81f61b32a2e267cb8c4f5af998204bc128f822eecd1c9e501373cce0ae641d39`; PDF `c0fd0b59107fd73d13b14cfd250f5174c7907ccacce7d321cf9ec50c120ff8c0`. The statements were read from the main source file `dissections_final_2.tex` of the e-print (its own hash was not recorded separately).
- **Publication status:** published, Random Structures Algorithms 45(2), 236–260 (2014), DOI 10.1002/rsa.20481. The arXiv version v1 is the reference and its numbering is used throughout; the published version differs (see "Versions and numbering").
- **Declared formalization scope:** every numbered result of arXiv:1201.3354v1, with Conjecture 3.9 stated only: 24 numbered environments in all, namely Definitions 1.1, 1.3, 1.7; Propositions 1.2, 1.4, 2.3, 3.4, 3.5, 3.6; Lemmas 1.5, 2.2, 2.5, 2.6, 3.3; Corollary 1.6; Theorems 1.8, 2.1, 2.7, 3.1, 3.7; Remarks 2.4, 3.2, 3.8; Conjecture 3.9. This includes the results the paper cites from the literature but numbers (Lemma 1.5 from [K:leaves], Lemma 2.2, Theorem 1.8 from [MP02]). Conjecture 3.9 is **stated only** in this formalization, as the proposition `conjecture_3_9 : Prop`, and not proved here; it has since been proved by Rivera-Lopez and Rizzolo (arXiv:2204.01687, Theorem 1). Outside the scope: the unnumbered claims of the Introduction and of the discussion of other configurations (non-crossing graphs, partitions, pair-partitions; the law of the longest diagonal; the refinement of the lower bound of [BPS08]; the heuristic remarks after Conjecture 3.9) and the displayed formulas that are not part of a numbered statement. The unnumbered definitions that the numbered statements need (the shape `S(𝒞)` after Definition 1.7, the offspring laws `μ^{(c)}` and `μ` before Proposition 1.4, the Brownian triangulation of formula (defbl), the Kesten tree of Section 3.1) are formalized as supporting statements.
- **Lean repository and revision:** `igor-kortchemski/random-noncrossing-configurations`, checked at its commit `b437a25` (see Verification and assumptions); no release tag yet. Library and namespace: `NoncrossingConfigurations`.
- **Lean/Mathlib versions:** Lean 4.35.0; Mathlib at tag v4.35.0 (`56a005855ea17e0b0958f73ec801ae140b0a1679`).
- **Dependency:** random-trees-lean v1.0.1, pinned to commit `3fe0ebb65a83f140bcdc288df6a00d659476cba3` (`https://github.com/igor-kortchemski/random-trees-lean.git`, package `bgw`). It already contains much of the theory this paper uses (dissections and their dual trees, leaf-conditioned Galton–Watson trees, the Brownian triangulation); see D8.

All 29 theorems of `Statements.lean` are proved, with no `sorry` and no axiom other than the three standard ones. They cover the 23 numbered environments other than Conjecture 3.9: one theorem each, except Definition 1.1, Definition 1.7, Proposition 1.4, Theorem 2.7 (two each) and Theorem 2.1 (three, with formula (defbl)), as listed below. No main result is unproved.

## Versions and numbering

The formalized version is arXiv:1201.3354v1; the published version (Random Structures Algorithms 45(2), 236–260 (2014)) differs from it. The journal numbers the Introduction as Section 1 and does not number Definition 1.3, so the numbers change; the table below gives the correspondence (for instance arXiv Proposition 1.4 is journal Proposition 2.3); the journal adds Theorem 3.8 (convergence of uniform non-crossing graphs and partitions), outside the scope of this formalization. This report uses the arXiv numbering throughout.

| arXiv v1 | Journal | arXiv v1 | Journal |
| --- | --- | --- | --- |
| Definition 1.1 | Definition 2.1 | Lemma 2.6 | Lemma 3.6 |
| Proposition 1.2 | Proposition 2.2 | Theorem 2.7 | Theorem 3.7 |
| Definition 1.3 | unnumbered (recalled before Section 2.2) | Theorem 3.1 | Theorem 4.1 |
| Proposition 1.4 | Proposition 2.3 | Remark 3.2 | Remark 4.2 |
| Lemma 1.5 | Lemma 2.4 | Lemma 3.3 | Lemma 4.3 |
| Corollary 1.6 | Corollary 2.5 | Proposition 3.4 | Proposition 4.4 |
| Definition 1.7 | Definition 2.6 | Proposition 3.5 | Proposition 4.5 |
| Theorem 1.8 | Theorem 2.7 | Proposition 3.6 | Proposition 4.6 |
| Theorem 2.1 | Theorem 3.1 | Theorem 3.7 | Theorem 4.7 |
| Lemma 2.2 | Lemma 3.2 | Remark 3.8 | no numbered counterpart |
| Proposition 2.3 | Proposition 3.3 | Conjecture 3.9 | Conjecture 4.8 |
| Remark 2.4 | Remark 3.4 | (none) | Theorem 3.8 (out of scope) |
| Lemma 2.5 | Lemma 3.5 | | |

Corrected statements (D1–D5) in the journal: Proposition 3.5 is already corrected there (journal Proposition 4.5 states the limit 1). The other four errors persist in the journal: Proposition 1.2 (journal Proposition 2.2, "finite or infinite" plane trees), Lemma 2.5 (journal Lemma 3.5, bound `|u|`), Theorem 2.7 (i) (journal Theorem 3.7 (i), with the printed constant, the factor `ν_𝒜(2)` and no lattice factor `d`; the proof still notes `ν_𝒜(2) = c_𝒜`) and Remark 3.2 (journal Remark 4.2, no criticality).

## Result correspondence

Declarations are in the namespace `NoncrossingConfigurations` (statements in `Statements.lean`, supporting definitions in `Defs.lean`). **Status** is `Complete` for every row except Conjecture 3.9. **Comparator** says whether the statement is among the 11 compared with Comparator (see Verification). **Route**: *Library* = the paper's statement is obtained from `random-trees-lean` after a bridge to the paper's formulation; *Local* = built here from library infrastructure, following the written idea; *New* = argued here by a route that differs from the paper (see D7); *Corrected* = the statement was corrected before formalization (D1–D5).

| ID | Paper item (label) | Lean declaration(s) | Comparator | Route | Notes |
| --- | --- | --- | --- | --- | --- |
| 1.1 | Definition: dissections, faces, degrees | `definition_1_1_dissection`, `definition_1_1_faces` | no | New | The combinatorial dissections realise bijectively the geometric dissections of `P_{n+1}`; faces (next-dart orbits) correspond bijectively to the components of the complement inside the polygon, with `faceDegree` the number of surrounding sides |
| 1.2 | Proposition (`prop:bijection`): `φ` bijection `𝐃_n → 𝐓^{(ℓ)}_n` | `proposition_1_2` | no | Library, Corrected | D1; also asserts that `φ` is well defined (unique dual tree); child order D6 |
| 1.3 | Definition: Galton–Watson law | `definition_1_3` | no | Library | Branching property, uniqueness among all probability measures on trees, finiteness when the mean is at most 1 |
| 1.4 | Proposition (`prop:unif`): law of `𝒯_n` | `proposition_1_4_offspring` (values of `μ^{(c)}`, `μ` critical), `proposition_1_4` | no | Library | Every `c ∈ (0, 1/2)`, `n ≥ 2`; independence of `c` follows |
| 1.5 | Lemma (`estimee`): `P_μ(λ = n) ~ n^{-3/2}/(2√(π√2))` | `lemma_1_5` | yes | Library | The paper's [K:leaves, Theorem 3.1], proved here (D8) |
| 1.6 | Corollary (`prop:comptage`): asymptotics of `#𝐃_{n-1}` | `corollary_1_6` | yes | Local | Exact counting identity, then Lemma 1.5 |
| 1.7 | Definition: non-crossing trees; shape `S(𝒞)` | `definition_1_7`, `definition_1_7_shape` | shape: as the pin of a definition hole | New | The realisation is a bijection onto the non-crossing trees of `P_n`; `S(𝒞)` is characterised by `IsShapeLabelling` (root at the vertex 1, edges, clockwise child order) |
| 1.8 | Theorem (`thm:MarckertPanholzer`) | `theorem_1_8` | no | Library | The paper's [MP02], proved here (D8); D6 for `ν_∅`, `ν` |
| 2.1 | Theorem (`thm:brownianlimit`) (i), (ii); formula (defbl) | `theorem_2_1_i`, `theorem_2_1_ii`, `theorem_2_1_limit` | (i), (ii): yes | Library | `theorem_2_1_limit` identifies the limit with `⋃_{s~t}[e^{-2iπs}, e^{-2iπt}]`; D6 for the indexing of (ii) |
| 2.2 | Lemma (`lem:repartitionleaves`) | `lemma_2_2` | no | Local | Contour-time form as in the paper, from the library's Łukasiewicz-time leaf clock; the paper's [K:leaves, Corollary 3.3] |
| 2.3 | Proposition (`prop:intersections`) | `proposition_2_3` | yes | New | D6 (`I^{α,β}` counts points); D7 for the route |
| 2.4 | Remark: functional version of Proposition 2.3 | `remark_2_4` | no | New | Skorokhod form, D6; D7 for the route |
| 2.5 | Lemma (`lemnc`) | `lemma_2_5` | no | Local, Corrected | D2 |
| 2.6 | Lemma: `𝒵_{𝒯_n}(2nt)/n → t` | `lemma_2_6` | no | Local | Indexed by `n+1`, D6 |
| 2.7 | Theorem (`prop:gen`) (i), (ii) | `theorem_2_7_i`, `theorem_2_7_ii` | yes, yes | Library, Corrected | D3 |
| 3.1 | Theorem (`thm:cvlocale`) | `theorem_3_1` | no | Library | Setwise, D6. Not in the Challenge: the Kesten law is the library's `Spine.treeLaw`, whose definition reaches private library declarations |
| 3.2 | Remark: Theorem 3.1 for other finite-variance laws | `remark_3_2` | no | Library, Corrected | D4 |
| 3.3 | Lemma (`ui`) | `lemma_3_3` | no | Local | The proof takes `ε = 1/4` (the paper's proof gives every `ε < 1/9`) |
| 3.4 | Proposition: law of the root-face degree | `proposition_3_4` | yes | Local | Includes that the limit is a probability distribution |
| 3.5 | Proposition (`thm:facedegrees`): maximal face degree | `proposition_3_5` | yes | New, Corrected | D5; D7 for the route |
| 3.6 | Proposition (`prop:somme2geom`): degree of the vertex 1 | `proposition_3_6` | yes | Local | Adds that `G` is a probability law and that the limit is the law of two independent copies |
| 3.7 | Theorem (`thm:vertexdegrees`) | `theorem_3_7` | yes | New | D7 |
| 3.8 | Remark: uniform bound `P_{μ,i}(λ = n) ≤ C i P_μ(λ = n)` | `remark_3_8` | no | Local | Forest identity and a uniform local limit theorem |
| 3.9 | Conjecture: concentration of `Δ^{(n)}` | `conjecture_3_9` (a `Prop`) | — | — | **Stated only in this formalization (not proved here); proved by Rivera-Lopez and Rizzolo (arXiv:2204.01687, Theorem 1)** |

The Comparator statements are, with Lemma 1.5: Corollary 1.6, Theorems 2.1 (i) and (ii), Proposition 2.3, Theorems 2.7 (i) and (ii), Propositions 3.4, 3.5, 3.6 and Theorem 3.7 (11 in all). The other numbered results are proved in the repository and mapped here.

## Substantive differences

### Corrected statements

Each of D1–D5 is a statement the author approved in corrected form before the proofs began; the Lean statement is the corrected one. Each was found by comparing the printed statement with the argument that proves it, and checked independently. They are all classified **error in the paper**, with manuscript action: corrigendum.

#### D1 — Proposition 1.2: finite trees

- **Paper:** `𝓣^{(ℓ)}_n` is the set of plane trees with `n` leaves and no vertex with exactly one child, among trees that may be infinite.
- **Formalization:** the trees are finite (`PlaneTree`): `φ` is a bijection from `𝐃_n` onto the finite plane trees with `n` leaves and no vertex with exactly one child.
- **Reason:** as printed the target contains infinite trees with `n` leaves and no vertex with one child (a leaf attached next to an infinite complete binary tree has one leaf), which are not in the image of `φ`, so `φ` is not onto.
- **Mathematical effect:** correction of the codomain; the bijection and all later uses are unchanged.

#### D2 — Lemma 2.5: the bound `max(1, |u|)`

- **Paper:** `|a − #{v ∈ τ : v ≺ u i_0}| ≤ |u|`.
- **Formalization:** `≤ max(1, |u|)`.
- **Reason:** for `u` the root, `a = 0` and `#{v ≺ u i_0} ≥ 1` for every `i_0` (the root precedes its children), so the left side is at least 1 while `|u| = 0`. The application only needs an error `O(|u|)`, so the correction does not affect Theorem 2.1 (ii).

#### D3 — Theorem 2.7: constant, span, and admissible sizes

- **Paper:** (i) `#𝐃^{(𝒜)}_{n-1} ~ √(ν_𝒜(2)⁴ ν_𝒜(0)³/(2πσ_𝒜²)) · n^{-3/2}/(ν_𝒜(2)ν_𝒜(0))^n`; (ii) convergence to the Brownian triangulation, with the range of `n` restricted to `𝐃^{(𝒜)}_n ≠ ∅`.
- **Formalization:** (i) with `d = gcd{a − 2 : a ∈ 𝒜}` and `H` the additive semigroup generated by the `a − 2`, along `n → ∞` with `n − 2 ∈ H` (equivalently `𝐃^{(𝒜)}_{n-1} ≠ ∅`): `#𝐃^{(𝒜)}_{n-1} ~ d · c_𝒜² p_𝒜^{3/2} n^{-3/2} (c_𝒜 p_𝒜)^{-n} / √(2πσ_𝒜²)`, with `p_𝒜 = ν_𝒜(0)`. It also asserts that `c_𝒜 ∈ (0,1)` is unique and that `ν_𝒜` is a probability distribution with finite positive variance. (ii) Convergence in distribution for the Hausdorff metric, along the `n` with `𝐃^{(𝒜)}_n ≠ ∅` (no aperiodicity assumption).
- **Reason:** the paper's constant uses `ν_𝒜(2) = c_𝒜`, true only when `3 ∈ 𝒜`; for `𝒜 = {4}` one has `ν_𝒜(2) = 0`, so the printed expression has a zero denominator and is undefined, whereas `#𝐃^{(𝒜)}_{n-1} > 0` for all even `n`. When the leaf counts live on a lattice, the local limit theorem carries the span `d`. The paper's formula is the case `3 ∈ 𝒜`, `d = 1` (so the cases `𝒜 = {3}` and `𝒜 = {3, 4, …}` are as printed). In (ii) the paper restricts to admissible sizes but leaves the mode of convergence implicit; this is an imprecision, not an error.
- **Classification:** (i) error in the paper (wrong constant, missing hypothesis); (ii) imprecision.

#### D4 — Remark 3.2: criticality

- **Paper:** Theorem 3.1 holds for "any finite variance offspring distribution `ν` such that `P_ν(λ = n) > 0` for `n` large".
- **Formalization:** `ν` is critical, with finite variance and `P_ν(λ = n) > 0` for `n` large (the condition `ν(1) ≠ 1` follows).
- **Reason:** the limit `𝒯_∞` of Section 3.1 is the critical Galton–Watson tree conditioned to survive, defined for critical offspring laws only; criticality was missing from the hypotheses.

#### D5 — Proposition 3.5: the limit is 1

- **Paper:** for every `c > 0`, `P(log_β n − c log_β log_β n ≤ D^{(n)} ≤ log_β n + c log_β log_β n) → 0`.
- **Formalization:** the limit is `1`, for every `c > 0`.
- **Reason:** the event is the concentration window of the maximal face degree (as the discussion after Conjecture 3.9 says); with limit `0` the statement would assert the opposite, and it cannot hold together with the proved version.

### Form choices

These change how a statement is written, not what is claimed.

#### D6 — Conventions and forms of the statements

- **Orientation.** The paper draws `P_n` with the roots of unity counterclockwise and the root side `[1, e^{2iπ/(n+1)}]`, but places leaves at `e^{-2iπ Λ/(n+1)}`, clockwise. The labels of `PolygonDissection n` run counterclockwise from the vertex `1` (the root side is `s(0,1)`), and the library draws the label `j` at `e^{-2iπj/(n+1)}`, clockwise, as in the paper's lamination and in formula (defbl). The set of dissections of `P_{n+1}` and the uniform law on it are invariant under complex conjugation, so the law of `𝒟_n` as a closed subset of the disk is the paper's; `definition_1_1_dissection` proves that the drawing is a bijection onto the dissections of the paper's polygon. Non-crossing trees are labelled clockwise from `1` as in Lemma 2.5.
- **Child order of the dual tree.** The children of the library's dual tree are taken in the order in which the face successor meets them, the mirror image of the paper's figures (its leftmost path is the library's rightmost one). Mirroring is a bijection of `𝐓^{(ℓ)}_n` preserving Galton–Watson laws; the bijection of Proposition 1.2 and all law statements are unaffected, and degree statements (Propositions 3.4–3.6, Theorem 3.7) are stated directly on the dissection.
- **`𝒯_n` through its law.** In Lemma 2.2 and Theorem 3.1, `𝒯_n` is taken with its law `P_μ(· | λ = n)`, which Proposition 1.4 identifies with that of `φ(𝒟_n)`; the paper does the same.
- **Theorem 3.1 setwise.** Stated as convergence of `P(truncate k 𝒯_n ∈ S)` for every set `S` of finite trees; on the countable discrete space of finite trees this is convergence in distribution (equivalently, of every atom, the limit being a probability measure). The limit `𝒯_∞` is the library's size-biased spinal construction `kestenLaw`, as described in Section 3.1; its characterisation as a limit of trees conditioned on large height is not formalized and not needed.
- **Remark 2.4 in Skorokhod form.** On one probability space, uniform dissections `K n` and a normalized excursion `e`, with almost surely `sup_{α,β∈[0,1]} |I^{α,β}(K n)/√n − (3√2−4)^{-1/2} d_e(α,β)| → 0`. Since the limit is continuous, this is the form equivalent to convergence in distribution in `ℓ^∞([0,1]²)` (Skorokhod–Dudley–Wichura; the equivalence itself is not formalized).
- **`n + 1` indexing.** Theorem 2.1 (ii) and Lemma 2.6 are stated along `n + 1` (non-crossing trees of `P_{n+1}`, `n ≥ 0`), to avoid `n = 0`; this is the same sequence.
- **`I^{α,β}` counts points.** `I_n^{α,β}` is the number of intersection points of `𝒟_n` with the chord `[e^{-2iπα}, e^{-2iπβ}]`, and `0` if the chord is contained in `𝒟_n`, the literal reading of the paper. At vertices of the polygon this counts each vertex once, whereas a count of edges met would count all incident edges; for a chord not contained in the drawing the two differ by at most `2(Δ^{(n)} + 1)` (the chord meets polygon vertices only at its endpoints, each on at most `Δ^{(n)} + 2` edges), which is `o(√n)`, so the limits are unchanged.
- **`ν_∅`, `ν` in Theorem 1.8.** The offspring laws are given by their atoms (`ν_∅(k) = 2·3^{-k}`, `k ≥ 1`; `ν(k) = 4(k+1)3^{-k-2}`, `k ≥ 0`), as hypotheses on arbitrary probability mass functions with these values; the first conjunct of the theorem says that such distributions exist (the atoms sum to 1). Valid for `n ≥ 3`.
- **Other ranges and indexing.** `n ≥ 2` for `𝐃_n`, `n ≥ 3` for `P_n` statements (Definition 1.7, Theorem 1.8, Lemma 2.5); child addresses are zero-based, so Lemma 2.5 has `i_0 ∈ {0, …, k_u}` (the paper's `i_0 ∈ {1, …, k_u + 1}`) and is quantified over every labelling `ψ` satisfying `IsShapeLabelling`. Convergence of integer-valued variables (Propositions 3.4, 3.6) is convergence of every atom; probabilities under uniform laws are outer measures of the mass function.

### Proof routes that differ from the paper

#### D7 — Different arguments

- **Proposition 2.3 and Remark 2.4 (no re-rooting, no bound on `Δ`).** The paper proves Proposition 2.3 with the re-rooting property of the excursion and the claim `Δ^{(n)}/√n → 0` (left to the reader, with a forward reference to Theorem 3.7). Here the functional statement of Remark 2.4 is proved first, by a Skorokhod coupling of the leaf-conditioned trees with the excursion, and the chord/contour comparison needs no bound on `Δ^{(n)}`: distances between consecutive leaves are controlled through the modulus of continuity of the contour process. Proposition 2.3 is then deduced from Remark 2.4 by the rotation invariance of the uniform dissection and the identity `d_e(0, γ) = e(γ)`, instead of re-rooting.
- **Proposition 3.5 (block coding with exact tails).** The paper deduces it from [K:leaves, Remark 7.3] on the maximal degree of a leaf-conditioned tree. Here it is proved directly, in both tails and for every `c > 0`: the leaf-conditioned tree is coded by blocks of a random walk with truncated weights, the first bad block is handled by a telescoping argument with exact tail probabilities and a uniform local bound, using Lemma 1.5; the transfer from leaf conditioning to the uniform dissection is exact.
- **Theorem 3.7 (uniform forest bound instead of truncation).** The paper truncates (the events `A_n = {θ ≤ n^ε}`) and uses Lemma 3.3 for sequences `i_n ≤ n^ε`, which it needs uniformly in the number of subtrees. Here, after rotation and a union bound, the bound on the spine uses the uniform forest bound of Remark 3.8 directly, and the conclusion is a squeeze by `(log_b n)^{-c}`; Lemma 3.3 is not used for it. This is the simplification that Remark 3.8 announces.
- **Lemma 2.5, Lemma 2.6.** Lemma 2.5 is proved from an exact formula for the clock of the shape labelling, with discrepancy bounded by the number of folded vertices plus one. Lemma 2.6 from the exact relation between the number of visited vertices and the contour at integer times, plus tightness of the normalised height.
- **Proposition 3.6.** The identity `∂^{(n)} = (length of the rightmost path of the library's dual tree) − 1` (the paper's leftmost path, by D6) is proved for all `n ≥ 2` through spanning trees of the dissection, then Theorem 3.1 and the spine computation of the paper.
- **Paper argument checked:** partly. Where the written proof is complete it is followed in outline; where it is a sketch (Proposition 2.3, Remark 2.4, Proposition 3.5, which is a pure citation, Theorem 2.7), the written step is not what was checked, and the Lean proofs do not repair a sketch, they prove the statement by other means.

#### D8 — Results that are essentially library theorems

The library `random-trees-lean` already treats this paper (its documentation cites it for the dissections and their dual trees, `prop:bijection`, `prop:unif`, `thm:MarckertPanholzer`, `thm:brownianlimit` (i) and (ii)). Proved here by a bridge from the library to the paper's formulation (the work of this repository is the bridge, not the underlying proof): Proposition 1.2 (bijection of the dual tree), Definition 1.3 (Galton–Watson law), Proposition 1.4, Lemma 1.5 (leaf local limit, with the constants), Theorem 1.8, Theorem 2.1 (i) and (ii) (convergence to the Brownian triangulation, identified with the paper's `𝓑` by `theorem_2_1_limit`), Theorem 3.1 (truncation atoms), Remark 3.2. Theorem 2.7 (ii) is the library's convergence theorem for the leaf-conditioned dissection applied to `ν_𝒜`, after the identification of `𝐃^{(𝒜)}_n` with the dual trees; Theorem 2.7 (i) rests on the library's lattice local limit theorem for the leaves, with a new counting identity; Lemma 3.3 and Remark 3.8 rest on the library's forest formula and local limit theorem. The geometric results (Definitions 1.1 and 1.7, Lemma 2.5), Proposition 2.3, Remark 2.4, Proposition 3.5 and Theorem 3.7 are not in the library and are proved here (with library ingredients).

## Results cited by the paper

None of the external results the paper cites is assumed: there is no axiom and no hypothesis standing for a literature result.

- **Lemma 1.5** ([K:leaves, Theorem 3.1]) and **Lemma 2.2** ([K:leaves, Corollary 3.3]) are proved (Lemma 1.5 compared with Comparator).
- **Theorem 1.8** ([MP02]) is proved. The invariance principle for the contour of the Marckert–Panholzer trees used for Theorem 2.1 (ii) is proved as part of Theorem 2.1 (ii).
- **Theorem 2.1 (i)** is proved in the library from Mathlib, not assumed: the normalized excursion is constructed (as the norm of three Brownian bridges built from Mathlib's Brownian motion; the Challenge reaches this construction), and the standard-axiom check covers the whole proof, so the invariance principle for leaf-conditioned trees and Skorokhod's representation, which the paper uses, are proved rather than taken as hypotheses. The identification of the limit with `⋃_{s~t}[e^{-2iπs}, e^{-2iπt}]` is `theorem_2_1_limit`.
- **Theorem 3.1** is proved for the spinal law of Section 3.1 (the Kesten tree defined by size-biased degrees along a spine), with Lemma 3.3 and the leaf local limit as ingredients; Kesten's result on conditioning on large height is not used.
- **Proposition 3.5**, which the paper obtains from [K:leaves, Remark 7.3], is proved directly (D7). **Corollary 1.6**, the asymptotics of [FN99], is re-proved from Proposition 1.4 and Lemma 1.5, as in the paper.
- Used but not numbered in the paper and not covered separately: the distance formula [DLG02] and the re-rooting property [MM06] (bypassed, D7); the large-deviation inequality of the proof of Theorem 3.7 (bypassed by Remark 3.8).

## Corrections to the paper

The errors found within the reviewed scope are the five of D1–D5, all in numbered statements (arXiv v1 numbering, then journal numbering):

1. Proposition 1.2 (journal Proposition 2.2): the trees must be finite (D1). Still in the journal.
2. Lemma 2.5 (journal Lemma 3.5): the bound must be `max(1, |u|)` (D2). Still in the journal.
3. Theorem 2.7 (i) (journal Theorem 3.7 (i)): the constant (the identity `ν_𝒜(2) = c_𝒜` needs `3 ∈ 𝒜`) and the span `d` along `n − 2 ∈ H` (D3). Part (ii) only makes the range and the mode of convergence precise. Still in the journal.
4. Remark 3.2 (journal Remark 4.2): criticality is missing (D4). Still in the journal.
5. Proposition 3.5 (journal Proposition 4.5): the limit is `1`, not `0` (D5). Already corrected in the journal.

An independent correction audit also confirmed errors that do not affect any numbered statement:
the normalisation `√ζ(𝒯_n)` in the invariance principle (cvcontour2) (the constant
`(3√2−4)^{-1/2}` goes with the normalisation `√n`, the one used in the proof of Proposition 2.3);
an extra `z²` term in the closed form of the generating function of the numbers `#𝐃_{n-1}`; an
off-by-one in the decomposition of the proof of Proposition 3.6 (the limit law is right); typos in
the proof of Theorem 3.7; a factor `π` missing in a constant of the proof of Theorem 2.1 (ii); the
"Euclidean length" of the longest diagonal, which is the fraction of the circle it cuts off; and a
few typos. The paper's remark that the lower bound of [BPS08] can be refined is asserted without
proof; Theorem 3.7 proves the upper bound only. No error was recorded in a work cited by the
paper. A separate corrigendum, keyed to the published version, is prepared for the authors; its text is not
part of this report.

## Verification and assumptions

- **Checked revision:** the first commit of the public repository, `b437a25`, checked in a fresh clone (later commits change documentation only: no Lean source, Lake configuration or `comparator.json` changes); Lean 4.35.0; Mathlib v4.35.0; random-trees-lean `3fe0ebb65a83f140bcdc288df6a00d659476cba3`, no local change to the dependencies.
- **Build:** `lake build NoncrossingConfigurations Solution` builds the statements, the definitions and the proofs; it passes with `--wfail` (any warning fails the build). `Challenge.lean` fails `--wfail` only on its intended `sorry`. To rebuild: `lake build`.
- **Axioms:** `#print axioms` on each of the 29 theorems prints `[propext, Classical.choice, Quot.sound]` and nothing else; checked when each proof was sealed (freeze check with `--axioms`) and again on the checked revision. There is no custom axiom, no `sorryAx`, no native-evaluation axiom.
- **Semantic dependencies:** the statements rest on `Defs.lean` and on the library definitions they reach: the combinatorial dissections `PolygonDissection n` and non-crossing trees `NoncrossingTree n` with their geometric realisation (proved equal to the paper's, Definitions 1.1 and 1.7); `faces`, the interior faces of a dissection as next-dart orbits, with `faceDegree` (proved to match the components of the complement of the dissection inside the polygon); `uniformDissectionPMF`; compact sets of the closed disk with the Hausdorff metric; the normalized Brownian excursion; `mu` (values proved in `proposition_1_4_offspring`); `kestenLaw`. Differences from the paper's conventions: the orientation, the form of Theorem 3.1, the point count `I^{α,β}`, the Skorokhod form of Remark 2.4, and `maxFaceDegree`, the maximum over the interior faces (the outer boundary adds no face). Junk values outside the paper's ranges (sizes below 2 or 3) are documented at each definition and never enter a statement.
- **Statement preservation:** the 29 theorems and `conjecture_3_9`, with `Defs.lean`, were approved by the author before the proofs began, on the basis of independent audits (the corrected statements D1–D5 included); a faces clause was added to `definition_1_1_faces` and approved. Frozen: `Defs.lean` whole and `Statements.lean` except the proof terms. Freeze record (30 declarations, 80 in all with the definitions they rest on): SHA-256 `b5ba69bf90535ef8a9454e426a28bb352e1564e282dae8fb6bb3a34b122d130e`; the freeze check passed for all 29 theorems (the frozen files' declarations are unchanged; a later record differs from the first only by two docstrings on Conjecture 3.9). The Challenge and `comparator.json` were frozen separately: SHA-256 `d28c717a61053cab7b21523360f994855969c50e843b9451d7accf48f4b9a144`. The check needs the checker script and the records; whether outsiders can replay it was not verified.
- **Source-fidelity review:** the statements were audited against the paper by independent reviewers, section by section; the main statements (Theorems 2.1, 2.7, 3.1, 3.7, Propositions 2.3, 3.5, Remark 2.4) were also read back blind; and the whole set was reviewed three more times, independently. No statement was found false; the points raised led to: the pointwise carrier conjunct in `definition_1_1_dissection` and `definition_1_7`, the faces clause in `definition_1_1_faces`, the existence conjunct for `ν_∅`, `ν` in Theorem 1.8, and a note on the child order in Proposition 1.2. The proofs of the main results, of the corrected statements and of the results whose proof must follow the source (Definition 1.1 faces, Propositions 1.2, 2.3, 3.5, 3.6, Lemma 2.5, Remark 2.4, Remark 3.2, Theorems 2.1 (i) and (ii), 2.7 (i) and (ii), 3.7) were re-audited by a reviewer other than their author (statement proved as frozen, no vacuity, no harmful junk value, axioms): all passed. The other proofs were checked at sealing (statement proved as frozen, standard axioms).
- **Comparator:** `Challenge.lean` restates, importing only Mathlib, Lemma 1.5, Corollary 1.6, Theorems 2.1 (i) and (ii), Proposition 2.3, Theorems 2.7 (i) and (ii), Propositions 3.4, 3.5, 3.6 and Theorem 3.7, with every definition they reach (the corrected Theorem 2.7 and Proposition 3.5, and Proposition 3.6 with its geometric law made explicit, are marked as such). `comparator.json` lists 48 theorem names (the 11 statements, `definition_1_7_shape`, and the well-definedness facts used inside definitions) and one definition hole, the shape `shape` of a non-crossing tree, pinned by the compared theorem `definition_1_7_shape` (it is the unique plane tree admitting a shape labelling; it does not affect the uniform law). Only `propext`, `Classical.choice` and `Quot.sound` are permitted. A local run of the Comparator procedure reports that the statements and the reachable constants match and that only permitted axioms occur. Theorem 3.1 is not compared (see the table); the other numbered results are proved in the repository and mapped above.
- **Kernel replay:** the exported solution was replayed by `leanchecker` and by an independent checker, both without error (local run). The official Palomar verification has not been run.

Building and kernel checking show that the Lean statements are proved from the listed axioms; they do not show that the statements say what the paper says, and a Challenge and a Solution can share a misreading of the paper.

## How the formalization was produced

The author made the decisions: the scope (every numbered statement, Conjecture 3.9 stated only), the reuse of the library statements after an independent check that each matches the paper, the rulings on the corrected statements (D1–D5), the approval of the statements, and the release metadata. Statements were drafted, audited and read back by independent reviewers. Proofs were written by language-model proof workers, from the paper and the library, under a frozen interface: two nodes (the faces of Definition 1.1 and Remark 2.4) needed a different worker after two failed attempts each. Reviewers were always a different family from the proof's author. The coordinator integrated the proofs, ran the builds, the freeze checks and the Comparator, and wrote this report; no transcripts are included.

A different Lean proof does not repair a gap in the manuscript: the errors of D1–D5 are recorded for the corrigendum.

## Unresolved coverage or correspondence obligations

- No numbered result in scope is unproved, except Conjecture 3.9, which is stated only (not proved here; proved by Rivera-Lopez and Rizzolo, arXiv:2204.01687, Theorem 1).
- Theorem 3.1 is proved but not among the compared statements: its Kesten law is defined by library declarations that a Mathlib-only Challenge cannot restate.
- The CI workflow of the public repository (strict build, Challenge, axioms of the 29 numbered declarations) passes. Not done at this revision: the official Palomar verification; the corrigendum for the authors is prepared separately.
- Not examined: the unnumbered claims outside the scope (Section 2.4 on other configurations, the longest-diagonal law, the refinement of the lower bound of [BPS08]).
