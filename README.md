# Goodman 1961 (snowball sampling), in Lean

[![CI](https://github.com/formal-network-science/lean4-goodman1961/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-network-science/lean4-goodman1961/actions/workflows/lean_action_ci.yml)

A Lean 4 formalization of Leo A. Goodman (1961), "Snowball Sampling", Annals of Mathematical Statistics
32(1), 148–170, <https://doi.org/10.1214/aoms/1177705148>. It belongs to the hub
[lean4-netsci-sampling](https://github.com/formal-network-science/lean4-netsci-sampling)
(Sampling and estimation), in the collection rooted at
[lean4-netsci](https://github.com/formal-network-science/lean4-netsci).

Ask each person of a random sample to name `k` others, ask those who are named to do the same, and go on for `s`
stages. What does this snowball sample tell about the whole population? The paper estimates how many mutual
relationships there are (pairs of persons who would name each other), and more generally how many circles, cliques
and other closed groups. It compares the estimates with those from a larger sample without the last stage, and
finds how many persons are interviewed.

The mathematical claims of the paper are stated and proved, those in running text included, with the two results
that its proofs cite. Its Theorem 1 is false for a few very small populations. It is proved for all the others,
with a counterexample for these (E1 below).

## Status

| Part of the paper | Formalization |
| --- | --- |
| Section 1: binomial sampling | proved |
| Section 2, one stage and one name: the estimators of the number of mutual relationships, their laws and variances | proved |
| Section 2, Theorem 1: minimum variance | proved in corrected form: the populations with one mutual relationship and one or two other individuals are exceptions (E1) |
| Section 2, Theorem 2: the maximum expected number of individuals interviewed; the comparison with a sample without stages | proved |
| Section 3, `s` stages and one name: circular relationships | proved; the minimum variance in corrected form (E1) |
| Section 4, `s` stages and `k` names: the general relationships, Theorem 3, other kinds of relationships | proved; the minimum variance in corrected form (E1) |
| Section 5: random choices, expected numbers and limits | proved |
| Section 6: a sample of fixed size | proved |
| Practical advice, announcements without a statement | not formalized ([`REPORT.md`](docs/Goodman1961/REPORT.md), Section 9) |

## Main results

The theorems are in the Challenge,
[`palomar/Goodman1961/Challenge.lean`](palomar/Goodman1961/Challenge.lean), with their definitions, among them
[`Population`](palomar/Goodman1961/Challenge.lean#L59), [`stages`](palomar/Goodman1961/Challenge.lean#L78), [`IsRelationship`](palomar/Goodman1961/Challenge.lean#L103), [`observed`](palomar/Goodman1961/Challenge.lean#L124) and [`randomChoices`](palomar/Goodman1961/Challenge.lean#L145). `N` is the size of the population, `p` the
probability that an individual is in the initial sample, `M` the number of relationships of `s + k` persons, and `x`
the number of those observed with an individual or more in the initial sample.

| Paper | Lean | Statement |
| --- | --- | --- |
| Sections 1, 3 and 4 | [`mem_relationships_one_two`](Goodman1961/OneStage/Counts.lean#L44), [`relationships_eq_circular`](palomar/Goodman1961/Challenge.lean#L181), [`relationships_one_eq_cliques`](Goodman1961/General/Estimators.lean#L25) | the relationships are the mutual pairs for `s = k = 1`, the circles for `k = 1` and the cliques for `s = 1` |
| Sections 2 to 4 | [`estimator`](palomar/Goodman1961/Challenge.lean#L190) | `x` is binomial, and `M̂ = x / (1 - (1 - p)^(s+k))` is an unbiased estimator of `M`, with an explicit variance |
| Theorem 1, corrected | [`theorem1`](Goodman1961/OneStage/MinimumVariance.lean#L376) | for `s = k = 1`, `M̂` has the smallest variance among the unbiased estimators based on the simplified data, except at the populations with one mutual relationship and one or two other individuals |
| Theorem 1, the exceptions | [`theorem1_counterexample`](Goodman1961/OneStage/MinimumVariance.lean#L436) | at these populations another unbiased estimator has a smaller variance |
| Section 4, corrected | [`minimum_variance`](palomar/Goodman1961/Challenge.lean#L239) | the same for all `s` and `k`, with the corresponding exceptions |
| Theorem 2 | [`theorem2`](Goodman1961/OneStage/Interviewed.lean#L175), [`theorem2_attained`](Goodman1961/OneStage/Interviewed.lean#L188) | for `N > 1`, the maximum expected number of individuals interviewed is `N (1 - (1 - p)²)` |
| Theorem 3 | [`theorem3`](Goodman1961/General/Interviewed.lean#L476) | for `s` stages, `k` names and `N` large, it is `N (1 - (1 - p)^(c+1))`, with `c = k + k² + ⋯ + k^s` |
| Section 5 | [`expected_cliques`](palomar/Goodman1961/Challenge.lean#L275), [`expected_circles`](palomar/Goodman1961/Challenge.lean#L282) | the expected numbers of cliques and of circles when everybody names others at random |
| Section 5 | [`proportion_interviewed`](palomar/Goodman1961/Challenge.lean#L290) | with random choices, the proportion interviewed converges in probability to `I_s`, where `I_0 = p` and `I_s = 1 - (1 - p) e^(-k I_{s-1})` |

The other claims of the paper are theorems of the library, under the labels of
[`paper_routes.tsv`](docs/Goodman1961/paper_routes.tsv).

## What the audit found

| | Finding |
| --- | --- |
| E1 | Theorem 1 and its extensions are false at some populations with exactly one relationship. The proof assumes that the number of relationships and the number of other individuals can take all pairs of values, but for `s = k = 1` a population with no mutual relationship has no individual or at least three. The claim that the estimator is the only unbiased function of `(x, z)`, with `z` the number of the other sampled individuals, is false for the same reason |
| E2 | the approximation to the maximum likelihood estimator (p. 154) is not named; the exact likelihood gives a simpler equation, free of `p` |
| E3 | that each further stage finds a new member of a relationship, and that two relationships have no member in common, need arguments, which are given here |
| E4 | the proof that the bound of Theorem 3 is attained is omitted in the paper; it is supplied here |
| E5 | the formula for the expected proportions with random choices (p. 167) has denominators that can be 0 |

The full list, with the evidence, is in [`REPORT.md`](docs/Goodman1961/REPORT.md), Sections 3 to 5. The proofs
follow the paper's arguments, with one departure, which E1 forces (its Section 7).

## Trust

- `lake build` succeeds, with `sorry` only in the Challenge, whose statements the Solution proves. There is no
  axiom beyond Lean's [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound): [`scripts/Audit.lean`](scripts/Audit.lean) checks every
  declaration of the library.
- [`scripts/route_check.py`](scripts/route_check.py) compares the results that each proof uses with those that the paper's argument
  uses.
- Agents independent of the writers checked the statements, the proofs, the findings and the report against the
  pages of the paper. No person has reviewed the proofs.

## Dependencies

- [Mathlib](https://github.com/leanprover-community/mathlib4).
- [NetworkScience](https://github.com/formal-network-science/lean4-netsci), the root library of the
  collection: the multinomial distribution, random subsets with independent elements, and the mean and the
  variance of a binomial variable.
- [NetSciSampling](https://github.com/formal-network-science/lean4-netsci-sampling), the library of the hub.
  The proofs use nothing from it.

## Building

```sh
lake exe cache get
lake build
lake build NetworkScience NetSciSampling
lake env lean scripts/Audit.lean
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain), [`lake-manifest.json`](lake-manifest.json)).

## Palomar

The submission is in [`palomar/Goodman1961/`](palomar/Goodman1961): the Challenge, the Solution, the
configuration of Comparator and the metadata. To replay the proofs with Comparator (it needs bubblewrap):

```sh
lake env lake comparator --config=palomar/Goodman1961/comparator.json
```

## Layout

| Directory | Content |
| --- | --- |
| [`Goodman1961/`](Goodman1961) | the library: the definitions and the joint law of the data, then `OneStage/` (Section 2), `Circular.lean` (Section 3), `General/` (Section 4), `RandomChoices/` (Section 5) and `FixedSize.lean` (Section 6) |
| [`Goodman1961/Basic/`](Goodman1961/Basic) | general mathematics: random subsets, the completeness of the binomial family, bounds on variances, series |
| [`Goodman1961/External/`](Goodman1961/External) | the results the paper cites, one directory per source |
| [`palomar/Goodman1961/`](palomar/Goodman1961) | the Challenge, the Solution and the metadata |
| [`docs/Goodman1961/`](docs/Goodman1961) | the audit report, the credits, the routes of the paper's proofs |
| [`scripts/`](scripts) | the audit and the checks that CI runs |

## Related work and credits

- The report's Section 10 places the paper in the literature: random nets and mappings before it, and the
  estimators for samples that follow links since.
- Maintainer: The-Anh Vu-Le, who asked for the formalization. Claude Code with the model Claude Opus 5.6 wrote
  it in December 2026, with the
  [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill:
  [`CREDITS.md`](docs/Goodman1961/CREDITS.md).

## License

Apache-2.0: [LICENSE](LICENSE).
