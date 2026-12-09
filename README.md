# Random non-crossing plane configurations: A conditioned Galton-Watson tree approach

[![CI](https://github.com/igor-kortchemski/random-noncrossing-configurations/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/igor-kortchemski/random-noncrossing-configurations/actions/workflows/lean_action_ci.yml?query=branch%3Amain)

The CI badge above shows the build of the current `main` (strict build, the Challenge, and the
axioms of the 29 numbered declarations). The official Palomar preflight has not yet been run; the
local verification is in the [report](FORMALIZATION_REPORT.md#verification-and-assumptions).

Lean 4 formalization of *Random non-crossing plane configurations: A conditioned Galton-Watson
tree approach* by Nicolas Curien and Igor Kortchemski
([arXiv:1201.3354v1](https://arxiv.org/abs/1201.3354v1)), published in *Random Structures &
Algorithms* 45(2) (2014) 236–260, [doi:10.1002/rsa.20481](https://doi.org/10.1002/rsa.20481).
**Every numbered result of arXiv v1 is stated in Lean and proved (29 theorems), except Conjecture
3.9, which is stated only; many are derived from the random-trees library. The proofs use only the
axioms `propext`, `Classical.choice` and `Quot.sound`, with no `sorry` outside the Challenge.**
Links: [statements](NoncrossingConfigurations/Statements.lean) ·
[correspondence record](FORMALIZATION_REPORT.md) · [verification](#verify).

The formalization follows arXiv v1. The journal version numbers results differently (see the
[correspondence table](FORMALIZATION_REPORT.md#versions-and-numbering)), adds a Theorem 3.8 on
non-crossing graphs and partitions, outside the scope, and has no numbered counterpart of Remark
3.8 of v1. Conjecture 3.9 (the
concentration of the maximal vertex degree) is the proposition `conjecture_3_9` in
[Defs.lean](NoncrossingConfigurations/Defs.lean); it has since been proved by K. Rivera-Lopez and
D. Rizzolo ([arXiv:2204.01687](https://arxiv.org/abs/2204.01687), Theorem 1), not here.

## Main results

A uniform dissection $\mathcal D_n$ of the polygon $P_{n+1}$ is coded by a critical Galton-Watson
tree conditioned on having $n$ leaves. The eleven results below are compared with a Mathlib-only
statement file; names are in the namespace `NoncrossingConfigurations`.

| Paper | Lean | Statement |
| --- | --- | --- |
| Lemma 1.5 | `lemma_1_5` | local limit for the number of leaves of the Galton-Watson tree, with its constant |
| Corollary 1.6 | `corollary_1_6` | asymptotics of the number of dissections of $P_n$ |
| Theorem 2.1 (i) | `theorem_2_1_i` | uniform dissections converge in law to the Brownian triangulation (Hausdorff metric) |
| Theorem 2.1 (ii) | `theorem_2_1_ii` | the same for uniform non-crossing trees |
| Proposition 2.3 | `proposition_2_3` | the number of intersections of $\mathcal D_n$ with a chord, over $\sqrt n$, converges in law |
| Theorem 2.7 (i) | `theorem_2_7_i` | asymptotics of the number of dissections with face degrees in $\mathcal A$, with the span $d$ |
| Theorem 2.7 (ii) | `theorem_2_7_ii` | such dissections converge to the Brownian triangulation, along admissible sizes |
| Proposition 3.4 | `proposition_3_4` | the degree of the root face converges in law to an explicit distribution |
| Proposition 3.5 | `proposition_3_5` | the maximal face degree concentrates around $\log_\beta n$, with the limit $1$ |
| Proposition 3.6 | `proposition_3_6` | the number of diagonals adjacent to the vertex 1 converges in law to a sum of two independent geometric variables |
| Theorem 3.7 | `theorem_3_7` | upper bound: the maximal number of diagonals at a vertex is below $\log_b n+(1+c)\log_b\log_b n$ with probability tending to 1, $b=1+\sqrt2$ |

The other numbered results are in [Statements.lean](NoncrossingConfigurations/Statements.lean),
named after the paper's results in lower case with underscores (some with a suffix, such as
`definition_1_1_faces` or `theorem_2_1_limit`):

| Paper | Lean |
| --- | --- |
| Definitions 1.1, 1.3, 1.7 | `definition_1_1_dissection`, `definition_1_1_faces`, `definition_1_3`, `definition_1_7`, `definition_1_7_shape` |
| Propositions 1.2, 1.4; Theorem 1.8 | `proposition_1_2`, `proposition_1_4_offspring`, `proposition_1_4`, `theorem_1_8` |
| Lemma 2.2, Remark 2.4, Lemmas 2.5, 2.6 | `lemma_2_2`, `remark_2_4`, `lemma_2_5`, `lemma_2_6` |
| Theorem 2.1, limit identified | `theorem_2_1_limit` (formula (defbl)) |
| Theorem 3.1, Remark 3.2, Lemma 3.3 | `theorem_3_1`, `remark_3_2`, `lemma_3_3` |
| Remark 3.8 | `remark_3_8` |

## Corrections and departures

The formalization found five errors in numbered statements, and the Lean statements are the
corrected ones: Proposition 1.2 (the trees are finite), Lemma 2.5 (the bound is $\max(1,|u|)$),
Theorem 2.7 (i) (the constant carries the span $d$, along $n-2\in H$), Remark 3.2 (the offspring
law is critical) and Proposition 3.5 (the limit is $1$; the journal's Proposition 4.5 already says
so). In Theorem 2.7 (ii), which the paper restricts to admissible sizes, the mode of convergence
(in distribution, for the Hausdorff metric), left implicit by the paper, is made explicit. See
[Corrections to the paper](FORMALIZATION_REPORT.md#corrections-to-the-paper) and
[Substantive differences](FORMALIZATION_REPORT.md#substantive-differences). Form choices: the
polygon is drawn clockwise (the uniform law is conjugation invariant); the children of the dual
tree are in the mirror order of the paper's figures; Theorem 3.1 is stated setwise; Remark 2.4 is
stated in Skorokhod form; $I^{\alpha,\beta}$ counts intersection points.

## Where to start

- [Challenge.lean](Challenge.lean): the eleven compared results with every definition they reach,
  importing only Mathlib. Its `sorry`s are deliberate holes, filled by
  [Solution.lean](Solution.lean): the statements, the construction facts used inside definitions,
  and the shape of a non-crossing tree, pinned by the compared `definition_1_7_shape`.
  Theorem 3.1 is proved but not compared (see the report).
- [Statements.lean](NoncrossingConfigurations/Statements.lean) and
  [Defs.lean](NoncrossingConfigurations/Defs.lean): the 29 statements and the definitions added.
- [Proofs/](NoncrossingConfigurations/Proofs): one module per result.
- [random-trees-lean](https://github.com/igor-kortchemski/random-trees-lean) (v1.0.1, a Lake
  dependency): plane trees, Galton-Watson laws, polygon dissections, the Brownian excursion. The
  report's [D8](FORMALIZATION_REPORT.md#d8--results-that-are-essentially-library-theorems) says
  which results are proved from it.

## Verify

The project pins Lean `v4.35.0`, Mathlib `v4.35.0` (commit `56a005855ea17e0b0958f73ec801ae140b0a1679`)
and random-trees-lean `v1.0.1` (commit `3fe0ebb65a83f140bcdc288df6a00d659476cba3`), all locked in
[lake-manifest.json](lake-manifest.json). Install Lean with the
[official guide](https://leanprover-community.github.io/install/project.html), then run:

```bash
git clone https://github.com/igor-kortchemski/random-noncrossing-configurations.git
cd random-noncrossing-configurations
lake exe cache get
lake build --wfail NoncrossingConfigurations Solution
lake build Challenge
```

Do not run `lake update`. To compare the Challenge with the Solution, run
`python3 -I scripts/local_compare.py ../compare-out` from the clone. The output folder must lie
outside the checkout and be new or empty. The script builds both, checks that the declarations of
[comparator.json](comparator.json) match and use only the permitted axioms, and replays the
Solution in `leanchecker` and NanoDa. It runs without the Linux sandbox of `lake comparator` and
is not an official Palomar report. The [CI workflow](.github/workflows/lean_action_ci.yml) runs
the builds above and checks the axioms of the 29 theorems; it does not run Comparator.

## How it was made

The formalization was produced with AI coding agents under the direction of Igor Kortchemski. The
statements were drafted, audited by independent agents, read back blind and approved by the author
before the proofs; every proof was kernel-checked against the frozen statements, and most were
re-audited by agents of another model family. No human line-by-line review of the proofs is
claimed.

## License and citation

The Lean code and documentation are licensed under [Apache-2.0](LICENSE). The license does not
cover the paper, which is not redistributed here. Author and maintainer of the formalization:
Igor Kortchemski. To cite the mathematics, cite the paper; to cite this formalization, see
[CITATION.cff](CITATION.cff) and give the commit used. Report problems or propose changes through
the [issue tracker](https://github.com/igor-kortchemski/random-noncrossing-configurations/issues)
or a pull request, keeping the pinned versions and the statements unchanged.
