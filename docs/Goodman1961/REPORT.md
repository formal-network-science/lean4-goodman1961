# Audit of the paper and the formalization

Paper: L. A. Goodman, *Snowball Sampling*, Annals of Mathematical Statistics 32 (1961), 148–170,
<https://doi.org/10.1214/aoms/1177705148>. The audit was made against the printed pages, since the paper
exists only as a scan. The paper numbers its three theorems and one equation, and states its other claims in
running text. Those have labels of their own, listed in [`paper_routes.tsv`](paper_routes.tsv).

Status of the formalization:

- The mathematical claims of the paper are stated and proved, those in running text included. Theorem 1 and
  its extensions are false at some populations. They are proved at all the others, with counterexamples at
  these (E1).
- The two results that the paper's proofs cite are proved in
  [`Goodman1961/External/`](../../Goodman1961/External): Blackwell's theorem and Jensen's inequality
  (Section 2).
- `lake build` succeeds, with `sorry` only in the Challenge, whose theorems the Solution proves. No
  declaration uses an axiom beyond [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound): [`scripts/Audit.lean`](../../scripts/Audit.lean)
  checks this for every declaration of the library.
- Comparator accepts the Solution of [`palomar/Goodman1961/`](../../palomar/Goodman1961).
- The proofs follow the arguments that the paper gives, with one departure, which E1 forces (Section 7).

Notation, as in the paper: a population of `N` individuals, each of whom would name `k` others; an initial
sample that contains each individual independently with probability `p`, and `q = 1 - p`; `M` for the number
of `s + k` person `s` step `k` direction relationships, `T` for the number of individuals who are in none, so
that `(s + k) M + T = N`; `x` for the number of relationships observed with an individual or more in the
sample, and `z` for the number of the other sampled individuals. `M̂ = x / (1 - q^(s+k))` is the paper's
estimator, and `c = k + k² + ⋯ + k^s`. For `s = k = 1`, `M` is the number of mutual relationships.

## 1. Summary

| Kind | Findings |
| --- | --- |
| False as printed | E1: `M̂` has minimum variance among the unbiased estimators based on the simplified set of data at every population except some of those with exactly one relationship: for `s = k = 1`, those with one mutual relationship and one or two other individuals. The claim that `M̂` is the only unbiased estimator among the functions of `(x, z)` (p. 153) is false too |
| Gaps | E2: an approximation and an equation that are not named. E3: two facts about relationships that are used without an argument. E4: the attainment in Theorem 3, whose proof the paper omits. E5: a formula with denominators that can be 0 |
| Typos | E6 |
| Missing hypotheses | `N ≥ 3` for the insufficiency of `x` when `N` is known; a positive sampling fraction for a comparison; a fixed `M` for the limits of Section 6 (Section 4) |
| Redundant hypotheses | "certain values" of `s` and `k`: for all `s ≥ 2` and `k ≥ 2`, the `s` stage sample is worse when `p_{s-1,k}` is close enough to one (p. 163); two of the conditions on other kinds of relationships (p. 165) (Section 5) |
| Use of cited results | correct, as far as the sources were read (Section 2) |

The estimators, their unbiasedness, their variances, Theorems 2 and 3, the comparisons of sampling
procedures and the results on random choices do not depend on Theorem 1, and hold as printed under the
conditions of Section 4 and the conventions of E5.

## 2. Results from prior work and how the paper uses them

### Proved in `External/`

| Result | Where the paper uses it | Source | Theorem | Argument |
| --- | --- | --- | --- | --- |
| The conditional expectation of an unbiased estimator, given a sufficient statistic, is unbiased | Theorem 1 (p. 153), and in the same way pp. 155, 158, 159, 161, 163 | Blackwell 1947, p. 106 | [`External.Blackwell1947.integral_condExp_eq`](../../Goodman1961/External/Blackwell1947/RaoBlackwell.lean#L46) | the source's: a conditional expectation has the expectation of the variable |
| Its variance is no larger | the same | Blackwell 1947, Theorem 2 | [`External.Blackwell1947.variance_condExp_le`](../../Goodman1961/External/Blackwell1947/RaoBlackwell.lean#L56) | the source's: the variance is that of the conditional expectation plus the expected square of the difference |
| Jensen's inequality for `-log` | Theorem 2 (p. 155); its analogue for `k = 1` (p. 159); Theorem 3, "the same method" (p. 162) | Hodges and Lehmann 1950, p. 186, as Goodman cites it | [`External.HodgesLehmann1950.mean_log_le_log_mean`](../../Goodman1961/External/HodgesLehmann1950/Jensen.lean#L35) | Mathlib's proof of Jensen's inequality |

The article of Hodges and Lehmann was not read. Its result is stated as Goodman uses it, and the attribution
is Goodman's. Blackwell's Theorem 2 also says when the two variances are equal, which Goodman does not use.

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| The number of independent events of the same probability that occur is binomial; the counts by class are multinomial | throughout | [`Goodman1961/Basic/Probability/BernoulliSet.lean`](../../Goodman1961/Basic/Probability/BernoulliSet.lean), [`Goodman1961/Multinomial.lean`](../../Goodman1961/Multinomial.lean) |
| Estimation from a binomial variable with an unknown number of trials: the unbiased estimator is unique | p. 153 | [`Goodman1961/Basic/Probability/BinomialCompleteness.lean`](../../Goodman1961/Basic/Probability/BinomialCompleteness.lean) |
| The Poisson limit of the binomial distribution | p. 167 | [`tendsto_Prk`](../../Goodman1961/RandomChoices/Limits.lean#L155) |
| Convergence in probability of a proportion (the paper gives no argument; the formalization bounds the variance) | p. 168 | [`Goodman1961/Basic/Probability/VarianceBounds.lean`](../../Goodman1961/Basic/Probability/VarianceBounds.lean) |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| Blackwell | pp. 153, 155, 158, 159, 161, 163 | correct: `(x, z)` is sufficient for the data, and `x` is sufficient for `(x, z)` when `T` is fixed, which is how the paper uses it. E1 concerns the next step, the uniqueness of the estimator |
| Hodges and Lehmann | pp. 155, 159, 162 | correct: the convexity of `-log` gives the inequality in the direction that the proof needs |

The other references give context: the origin of the procedure (Coleman, Trow), and earlier uses of binomial
sampling (Deming and Glasser, two papers of Goodman, Mosteller).

## 3. Errors and gaps in the paper

### E1. Theorem 1 (pp. 152–153) and its extensions (pp. 158, 161): exceptional populations

Theorem 1 says: "If the population characteristics (including its size) are completely unknown, then the
estimator `M̂₁₁` has minimum variance among all unbiased estimators of `M₁₁` based on the simplified set of data
when `s = k = 1`." The simplified set of data is `(w₁₁₁, w₁₁₂, z₁₁)`. The proof reduces an estimator to one based on `x₁₁` alone, and then solves the equations
for `M₁₁ = 0, 1, 2, …` one after the other. It takes `T₁₁` as fixed, and uses that the pair `(M₁₁, T₁₁)`
"ranges through a Cartesian product".

It does not. An individual who names somebody and is in no mutual relationship needs others to name. With no
mutual relationship at all, there are none or at least three individuals: `(0, 1)` and `(0, 2)` are not values
of `(M₁₁, T₁₁)`. For `T₁₁ = 1` and `T₁₁ = 2`, the equation for `M₁₁ = 0` is missing, and the others do not
determine the estimator.

A counterexample, with `p = 1/2`: let `V(0) = 0`, `V(1) = 2`, `V(2) = -4`, and in general let `V(z)` be the
function whose expectation is `1` when `T₁₁ = 1` and `0` for every other `T₁₁`. Then `U = (-1/3)^x V(z)` has
the expectation 0 at every population: the first factor has the expectation 0 when `M₁₁ ≥ 1`, and the second
when `T₁₁ ≠ 1`. So `M̂₁₁ + U/2` is unbiased for every population. At the populations with one mutual
relationship and one other individual, the variance of `M̂₁₁` is `1/3`, and that of `M̂₁₁ + U/2` is `1/6`.

What is true:

- `M̂₁₁` has minimum variance at every population except those with `M₁₁ = 1` and `T₁₁ = 1` or `2`
  ([`theorem1`](../../Goodman1961/OneStage/MinimumVariance.lean#L376)), and for `0 < p < 1` it does not have it at these ([`theorem1_counterexample`](../../Goodman1961/OneStage/MinimumVariance.lean#L436)).
- For any `s` and `k`, the exceptions are the populations with one relationship and `1 ≤ T ≤ k` other
  individuals, or `T = k + 1` when `s = 1` ([`variance_Mhat_le`](../../Goodman1961/General/Estimators.lean#L160), [`exists_variance_lt_Mhat`](../../Goodman1961/General/Estimators.lean#L190)). The same holds,
  with the same exceptions, for the estimator of the variance of `M̂`, to which the paper extends the theorem
  "Similarly" ([`variance_varhat_le`](../../Goodman1961/General/Estimators.lean#L255), [`exists_variance_lt_varhat`](../../Goodman1961/General/Estimators.lean#L294)): it is a constant multiple of `M̂`.
- Under the premise of the paper's proof, that all pairs `(M, T)` occur, the theorem and the uniqueness of
  the estimator hold ([`theorem1_cartesian`](../../Goodman1961/OneStage/MinimumVariance.lean#L362), [`unique_estimator_of_x₁₁_z₁₁_cartesian`](../../Goodman1961/OneStage/MinimumVariance.lean#L290),
  [`variance_Mhat_le_of_cartesian`](../../Goodman1961/General/Estimators.lean#L141)).
- The parenthetical claim of p. 153, that `M̂₁₁` is the only unbiased estimator among all functions of
  `(x₁₁, z₁₁)`, is false ([`not_unique_estimator_of_x₁₁_z₁₁`](../../Goodman1961/OneStage/MinimumVariance.lean#L319)). It is the only one among the functions of `x₁₁`
  ([`unique_estimator_of_x₁₁`](../../Goodman1961/OneStage/MinimumVariance.lean#L243)). The introduction (p. 149) makes the claim for "that sufficient statistic",
  which is right for `x₁₁` and wrong for the pair. It also says that the estimator "has uniformly smallest
  variance" (p. 149, and in similar words on p. 150): that is Theorem 1, with the same exceptions.
- `M̂₁₁` has the smallest variance among the unbiased functions of `w₁₁₁` and `w₁₁₂`
  ([`variance_Mhat_le_of_w`](../../Goodman1961/OneStage/MinimumVariance.lean#L408)), as the paper says before Theorem 1.
- The corresponding claims for the estimators `M*` from a sample with one stage less (pp. 155, 159, 163) are
  right, since `z` is not in the data of that sample ([`no_stage_minimum_variance`](../../Goodman1961/OneStage/Interviewed.lean#L310), [`variance_Mstar_le`](../../Goodman1961/General/Comparison.lean#L119)).

Here the population without individuals counts as a population. If it is left out, the pair `(0, 0)` is missing
as well, and the population that consists of one relationship is an exception too
([`theorem1_counterexample_of_nonempty`](../../Goodman1961/OneStage/MinimumVariance.lean#L468), [`exists_variance_lt_Mhat_of_nonempty`](../../Goodman1961/General/Estimators.lean#L222)).

No correction was found in the literature (Section 10). The practical content of the theorem is hardly
touched: the exceptions are populations of at most `s + 2k` individuals, or `2k + 2` when `s = 1`.

### E2. Section 2, p. 154: the approximation to the maximum likelihood estimator

The paper says that, when `N` is known and large, "an approximation to the maximum likelihood estimator" of
`M₁₁` can be obtained from the roots of a fourth degree equation. It gives neither the approximation nor the
equation. With normal distributions in the place of the two binomial ones, the critical points of the
likelihood are the roots of such an equation, with coefficients that are functions of `x₁₁`, `z₁₁`, `p` and
`N` ([`exists_quartic`](../../Goodman1961/OneStage/KnownSize.lean#L317)). This is the reading of the formalization, not the paper's text. The exact likelihood
leads to a simpler equation, of the second degree (Section 11).

### E3. Section 4, pp. 161, 162 and 164: two facts about the relationships

The paper says that `k` of the individuals of a relationship are observed in the first stage, "and the
remaining `s - 1`" in the stages up to the `s`th, when one of them is in the sample (p. 162). For
`M_{skg} = M_{g-k,k}` it counts one individual or more for each further step (p. 164). Both need that a stage or
a step that does not complete the relationship adds one of its members. The reason, which the paper does not
give, is that in every nonempty proper part of a relationship, some individual names a member of the relationship
outside this part: otherwise the steps from an individual of this part would never reach the rest ([`Population.IsRelationship.exists_mem_names`](../../Goodman1961/Population.lean#L197)).
Section 3 has the same fact for circular relationships, which are irreducible.

The binomial law of `x` (p. 161) rests on another fact that the paper does not state: two different relationships
have no individual in common. Each is what the steps from any of its members reach
([`Population.eq_of_mem_relationships`](../../Goodman1961/Population.lean#L213)).

### E4. Theorem 3, p. 162: the bound is attained

The paper says that "It is possible to prove that, for `N` sufficiently large, the bound can be attained", and
that "The detailed calculations will not be given here." The statement is right
([`exists_influenceProportion_eq_one`](../../Goodman1961/General/Interviewed.lean#L424)), by a construction of the formalization's own: a population in layers, in
which everybody is reached from `c` others in `s` steps or less. How large `N` has to be does not depend on `p`
([`theorem3`](../../Goodman1961/General/Interviewed.lean#L476)).

### E5. Section 5, p. 167: denominators that vanish

The formula for the expected proportions `Pr_k{i₁, …, i_s}` divides by `C(N - 2 - i₁ - ⋯ - i_{s-2}, k)`, which is 0
when `i₁ + ⋯ + i_{s-2} > N - 2 - k`. For `s ≥ 3` this occurs in every population, for some values of the `i`s. For `s = 2` it occurs when `N = k + 1`. The
formula is right for all values with the conventions `0/0 = 0` and `0⁰ = 1` ([`integral_profileProportion`](../../Goodman1961/RandomChoices/Influence.lean#L740)). The
limits for `N → ∞` do not meet these cases. The forms for `s = 2` and `s = 3` with descending factorials
(pp. 167–168) are proved for `2 + k + i₁ + i₂ ≤ N`, where the factorials have a meaning ([`Prk_two_three`](../../Goodman1961/RandomChoices/Influence.lean#L747)).

### E6. Typos

| Where | Printed | Correct |
| --- | --- | --- |
| p. 150 | "2M₁₁ , We now" | a full stop in the place of the comma |
| p. 154 | "The ratio of these two variance" | "variances" |
| p. 156, the definition of `w₁₁.₊.` | `Σ w₁₁.ᵢ` | `Σ w₁₁.ᵢ.`, with the last dot |
| p. 157, the parameters `M₁₁ᵢⱼ` on which the relative decrease depends | `(0 < i < j)` | `(0 < i ≦ j)`: the terms with `i = j` count, `M₁₁₁₁` among them. The next sentence has `(0 ≦ i ≦ j)` |
| p. 160 | "indidivuals" | "individuals" |
| p. 164 | "it is possible, to improve" | without the comma |
| p. 164 | "they are said to be step two" | "said to be on step two" |
| p. 164 | "an g person" | "a g person" |
| p. 165 | "where each individual, would name" | without the comma |

## 4. Missing hypotheses

| Where | Missing hypothesis | Without it | In the formalization |
| --- | --- | --- | --- |
| Section 2, p. 153: `x₁₁` is not sufficient for the simplified set of data when `N` is known | `N ≥ 3` | for `N = 2` there is one population, and every statistic is sufficient | [`not_sufficient_x₁₁`](../../Goodman1961/OneStage/KnownSize.lean#L49) |
| Section 4, p. 163: an inequality "when `p₀ₖ < 1`" | `p₀ₖ > 0` | for `p₀ₖ = 0` both of its sides are 0 | [`one_stage_inequality`](../../Goodman1961/General/Comparison.lean#L193) |
| Section 6, p. 169: the expected values, the variances, the distributions and the moments of `y₁`, `y₂` and `x₁₁` approach those of binomial sampling when `n / N = p` and `N → ∞` | `M₁₁` is fixed, which the paper says for the variance of `y` | if `N = 2 M₁₁`, everybody is in a mutual relationship. The expected value of `y₁` then exceeds that of binomial sampling by `p q N / (N - 1)`, which tends to `p q`, and the ratio of the variances of `x₁₁` tends to `p / (2 - p)` instead of 1 | [`fixedSize_tendsto`](../../Goodman1961/FixedSize.lean#L555), [`fixedSize_tendsto_explicit`](../../Goodman1961/FixedSize.lean#L583) |

Conditions that the paper's formulas presuppose are written out in Lean:

- `p > 0` where an estimator divides by the probability of observation, and `p < 1` where one divides by `q`;
- `p < 1` and at least one relationship, for a strict inequality or a ratio of variances;
- `p < 1` for the logarithm of `1 - p` in the proof of Theorem 2 (p. 155); for `p = 1` everybody is interviewed;
- `T ≥ 1` for the ratio `E` of p. 154, in which `T` is a denominator;
- `k < N` in Section 5, since each individual names `k` others, and `N ≥ 2` for the formulas with `N - 1` as a
  denominator.

## 5. Redundant hypotheses

| Result | Hypothesis that is not needed | Lean |
| --- | --- | --- |
| Section 4, p. 163: an `s` stage sample can be worse than a comparable `s - 1` stage sample, "for certain values of `s`, `k`, and `p_{s-1,k}`; e.g., `s = 2`, `k = 2`" and `p_{1,2}` "very close to one" | the choice of `s` and `k`: it holds for all `s ≥ 2` and `k ≥ 2`, when `p_{s-1,k}` is close enough to one | [`variance_Mstar_lt_variance_Mhat`](../../Goodman1961/General/Comparison.lean#L258) |
| Section 4, p. 165: an unbiased estimator of `N_g` when the condition (i) is not satisfied | (ii) and (iii): it is enough that the data determine the number of relationships to which each individual of the initial sample belongs | [`other_relationships_overlapping`](../../Goodman1961/General/OtherRelationships.lean#L159) |
| Section 6, p. 169: `n / N` is set equal to `p` | `n / N → p` is enough | [`fixedSize_tendsto`](../../Goodman1961/FixedSize.lean#L555) |

## 6. How the formalization reads the paper

- A population is a finite type with, for each individual, the set of the `k` others whom he would name
  ([`Population`](../../palomar/Goodman1961/Challenge.lean#L59)). The initial sample is a random subset with Mathlib's law `setBer(Set.univ, p)`. The stages are
  defined by recursion, as on p. 148 ([`stages`](../../palomar/Goodman1961/Challenge.lean#L78), [`interviewed`](../../palomar/Goodman1961/Challenge.lean#L88)).
- The relationships of Section 4 are defined by their steps ([`IsRelationship`](../../palomar/Goodman1961/Challenge.lean#L103)). That they are the mutual
  relationships, the circular relationships and the cliques in the cases that the paper names is proved
  ([`mem_relationships_one_two`](../../Goodman1961/OneStage/Counts.lean#L44), [`isCircular_iff_mem_relationships`](../../Goodman1961/Circular.lean#L180), [`relationships_one_eq_cliques`](../../Goodman1961/General/Estimators.lean#L25)).
- "Observed" means that all the individuals of a relationship are interviewed within the stages of the sample.
  "Based on" the sample means determined by the initial sample and the names given by the individuals interviewed:
  two populations with the same answers give the same value ([`Population.DeterminedByData`](../../Goodman1961/Population.lean#L374)).
- "The population characteristics are completely unknown" means that the estimator is unbiased for every
  population of every finite size, the empty one included. E1 says what changes without the empty population.
- "Sufficient" means that the conditional distribution of the data, given the statistic, is the same for all
  the parameters considered.
- The paper states Theorem 2 as a bound, which it shows to be attained after the proof (p. 155), and Theorem 3 as a
  maximum over the populations of `N` individuals. [`theorem2_attained`](../../Goodman1961/OneStage/Interviewed.lean#L188) and [`theorem3`](../../Goodman1961/General/Interviewed.lean#L476) state that the value is
  the greatest element of the set of expected numbers. "For `N` sufficiently large" is
  a bound on `N` that depends on `s` and `k` only.
- The number of individuals who name someone in `s` steps or less does not count that person, as p. 167 says for
  random choices. Pages 158 and 161 leave it open.
- The variables `w₁₁.ᵢⱼ` of pp. 155–156 count pairs by the numbers of *other* individuals who name each member, and who
  are in the sample. The formalization keeps the paper's parameters `M₁₁ᵢⱼ` as [`Population.pairs`](../../Goodman1961/OneStage/FirstStagePairs.lean#L32).
- "The relative decrease in the variance can be large" (p. 157) is read as: arbitrarily close to one, for every
  sampling fraction ([`exists_large_decrease`](../../Goodman1961/OneStage/FirstStagePairs.lean#L995)).
- "The weighted average will not in general be unbiased" (p. 154) is proved for an example: `p = 1/2` and `N = 3`,
  whatever value is chosen for the weight when both estimated variances are 0
  ([`weighted_average_estimated_biased`](../../Goodman1961/OneStage/KnownSize.lean#L265)).
- "Naming at random" is the uniform distribution on the populations ([`randomChoices`](../../palomar/Goodman1961/Challenge.lean#L145)). [`randomChoices_apply`](../../Goodman1961/RandomChoices/Relationships.lean#L82)
  proves that the individuals then choose independently, each a uniformly random set of `k` others.
- The conditions (i), (ii) and (iii) for other kinds of relationships (p. 165) are properties of a rule that
  gives each population its relationships ([`AtMostOne`](../../Goodman1961/General/OtherRelationships.lean#L25), [`MembershipDetermined`](../../Goodman1961/General/OtherRelationships.lean#L30), [`PairsDetermined`](../../Goodman1961/General/OtherRelationships.lean#L44)).
- The claims of Section 3, for `k = 1`, are stated in the vocabulary of that section and proved from the theorems of
  Section 4 where the paper leaves their proofs out as similar.
- Division by 0 is 0, as in Lean. The statements that would be affected carry the conditions of Section 4 of
  this report, except the formula of E5, which is right with this convention.

Corrected statement: Theorem 1, with its extensions to the `s` stage `k` name sample and to the estimator of
the variance (E1).

## 7. Departures from the paper's proofs

| Result | The paper's argument | The formalization's | Why it is necessary | E-item |
| --- | --- | --- | --- | --- |
| Theorem 1, and its extensions on pp. 158 and 161 ([`theorem1`](../../Goodman1961/OneStage/MinimumVariance.lean#L376), [`variance_Mhat_le`](../../Goodman1961/General/Estimators.lean#L160), [`variance_varhat_le`](../../Goodman1961/General/Estimators.lean#L255), [`circular_variance_Mhat_le`](../../Goodman1961/Circular.lean#L225), [`circular_variance_varhat_le`](../../Goodman1961/Circular.lean#L242)), when no population has `M = 0` with the given `T` | the equations for `M = 0, 1, 2, …` determine the unbiased estimator based on `x` | the equations for `M = 1, 2, …` determine it up to a multiple of `(-q^(s+k) / (1 - q^(s+k)))^x`, which is uncorrelated with `x` when `M ≥ 2`: the variance of `M̂` is still the smallest there ([`variance_binomial_le`](../../Goodman1961/Estimation.lean#L257)) | the equation for `M = 0` is missing, because the premise that `(M, T)` ranges through a Cartesian product is false | E1 |

Everything before this step (the joint distribution, the sufficiency of `(x, z)`, the product of
equation (1), Blackwell's method) is the paper's, and so is the whole argument when a population with
`M = 0` exists.

The paper states many claims without an argument, or says that the proof is similar to an earlier one. The
proofs of those are the formalization's own, and [`paper_routes.tsv`](paper_routes.tsv) marks them. The longest are:

- the construction for Theorem 3 (E4);
- that no relationship of two steps and two directions has `1 + 2 + 4` individuals (p. 164), by a count of closed
  walks modulo 3 ([`not_exists_relationship_two_two`](../../Goodman1961/General/OtherSizes.lean#L162));
- the variances and the covariance of `w₁₁.₀.` and `w₁₁.₊.` (p. 156);
- the expected proportions `Pr_k{i₁, …, i_s}` and their convergence in probability (pp. 167–168), with a bound on
  the variance by the Efron–Stein inequality;
- the limits of Section 6.

## 8. What each result depends on

| Result | Lean | Results from prior work used |
| --- | --- | --- |
| Theorem 1, corrected, and its step from `(x₁₁, z₁₁)` to `x₁₁` | [`theorem1`](../../Goodman1961/OneStage/MinimumVariance.lean#L376), [`theorem1_cartesian`](../../Goodman1961/OneStage/MinimumVariance.lean#L362), [`exists_estimator_of_x₁₁`](../../Goodman1961/OneStage/MinimumVariance.lean#L188) | Blackwell |
| `M̂₁₁` among the functions of `w₁₁₁` and `w₁₁₂` | [`variance_Mhat_le_of_w`](../../Goodman1961/OneStage/MinimumVariance.lean#L408) | Blackwell |
| Theorem 2, and its bound for `k = 1` | [`theorem2`](../../Goodman1961/OneStage/Interviewed.lean#L175), [`theorem2_attained`](../../Goodman1961/OneStage/Interviewed.lean#L188), [`circular_isGreatest`](../../Goodman1961/Circular.lean#L376) | Hodges and Lehmann (Jensen) |
| Comparison of a one stage sample with a sample without stages | [`compare_with_no_stage`](../../Goodman1961/OneStage/Interviewed.lean#L332), [`two_mul_variance_le`](../../Goodman1961/OneStage/Interviewed.lean#L364) | Hodges and Lehmann (Jensen) |
| Minimum variance for any `s` and `k` | [`variance_Mhat_le`](../../Goodman1961/General/Estimators.lean#L160), [`variance_Mhat_le_of_cartesian`](../../Goodman1961/General/Estimators.lean#L141), [`variance_varhat_le`](../../Goodman1961/General/Estimators.lean#L255), [`variance_Mstar_le`](../../Goodman1961/General/Comparison.lean#L119) and their cases in Sections 2 and 3 | Blackwell |
| Theorem 3 | [`theorem3`](../../Goodman1961/General/Interviewed.lean#L476) | Hodges and Lehmann (Jensen) |
| The bound on `I_s`, from Theorem 3 | [`limitProportion_le_of_theorem3`](../../Goodman1961/RandomChoices/Limits.lean#L812) | Hodges and Lehmann (Jensen) |
| All the other results | the modules of [`Goodman1961/`](../../Goodman1961) | none |

[`scripts/Audit.lean`](../../scripts/Audit.lean) prints the table for every result. [`scripts/route_check.py`](../../scripts/route_check.py) compares the results that
each proof uses with those that the paper's argument uses. The differences are recorded, each with its reason,
in [`route_differences.tsv`](route_differences.tsv).

## 9. Not formalized

- Practical advice: which estimator is easier to compute, when accuracy matters more than simplicity (p. 157),
  that a rough guess of `E` may help (p. 154), and that caution is needed with approximations, which are not always satisfactory (p. 168).
- Announcements with no precise statement: "various iterative procedures" for the estimation of `M₁₁` when `N` is
  known (p. 154), "other cases" of modified conditions (p. 165), and "even more general results" on samples of
  fixed size (p. 169).
- What the paper puts beyond its scope: the pairs observed outside the sample when `s` or `k` is greater
  than 1 (p. 157), and other uses of snowball sampling (p. 165).
- The remarks on other papers: binomial sampling in Goodman's earlier work, and the comparison of the variance
  formulas of Deming and Glasser with his own (pp. 149, 168).

## 10. The paper in the literature

Searched on 2026-12-26: the web, Crossref and arXiv, for work on the estimators of the paper, on random choices
and on the sizes of relationships, for errata, and for formalizations. The paper is cited thousands of times,
mostly for the name of the procedure. The works kept are those on its mathematical questions. Those marked with
an asterisk were read only as an abstract or as a record of the journal, and are described from that and from the
later papers that cite them. In the others the relevant passages were read. No erratum was found, and no work
that notes E1.

### Before the paper

- J. S. Coleman\*, *Relational analysis: the study of social organizations with survey methods*, Human Organization 17
  (1958), 28–36, [doi:10.17730/humo.17.4.q5604m676260q8n7](https://doi.org/10.17730/humo.17.4.q5604m676260q8n7):
  snowball sampling as a way to interview the social environment of a person. The paper credits it for the
  topic. Handcock and Gile (below) trace the practice to the 1940s, and to Trow's thesis of 1957.
- L. Katz, T. R. Wilson\*, *The variance of the number of mutual choices in sociometry*, Psychometrika 21 (1956),
  299–304, [doi:10.1007/BF02289141](https://doi.org/10.1007/BF02289141): the variance of the number of mutual
  relationships when each person makes a fixed number of choices at random. For one choice, the
  expected number is that of the two person cliques of Section 5. The paper does not cite it.
- B. Harris\*, *Probability distributions related to random mappings*, Ann. Math. Statist. 31 (1960), 1045–1062,
  [doi:10.1214/aoms/1177705677](https://doi.org/10.1214/aoms/1177705677), which extends work of Rubin and
  Sitgreaves, and L. Katz\*, *Probability of indecomposability of a random mapping function*, Ann. Math. Statist. 26
  (1955), 512–517, [doi:10.1214/aoms/1177728496](https://doi.org/10.1214/aoms/1177728496): the cycles and components
  of a random mapping. The circular relationships of Section 5 are the cycles of a random mapping in which nobody
  is mapped to himself, one of the cases that Harris treats.
- R. Solomonoff, A. Rapoport\*, *Connectivity of random nets*, Bull. Math. Biophys. 13 (1951), 107–117,
  [doi:10.1007/BF02478357](https://doi.org/10.1007/BF02478357): the expected fraction of a large random net that is
  reached from one point, as a function of the number `a` of connections of each point. For `a > 1` it is the
  solution `γ > 0` of `γ = 1 - e^(-aγ)`. The recursion for `I_s` of p. 168 has the fixed points
  `I = 1 - (1 - p) e^(-kI)`, which is this equation when `p = 0`. The paper does not cite it.

### Concurrent work

- A. Rapoport, W. J. Horvath\*, *A study of a large sociogram*, Behavioral Science 6 (1961), 279–291,
  [doi:10.1002/bs.3830060402](https://doi.org/10.1002/bs.3830060402): the fraction of a school population reached,
  stage by stage, by tracing the friends named from a small starting group, compared with a random net. This is the
  question of Section 5. No concurrent work on the estimators was found.

### Since the paper

- F. Göbel, *Mutual choices*, report S 317 of the Mathematisch Centrum, Amsterdam (1963),
  [PDF](https://ir.cwi.nl/pub/8573/8573D.pdf): the same expected number of circular relationships when each
  person names one other at random (its Eq. (10)), found without reference to Goodman, and the limits that the paper does
  not have: the number of cycles of each length, and the number of mutual choices for any `k`, are Poisson in the limit.
- O. Frank\*, *Survey sampling in graphs*, J. Statist. Plann. Inference 1 (1977), 235–264,
  [doi:10.1016/0378-3758(77)90011-8](https://doi.org/10.1016/0378-3758(77)90011-8), and *Estimation of population
  totals by use of snowball samples*, in Perspectives on Social Network Research (1979), 319–347,
  [doi:10.1016/b978-0-12-352550-5.50021-3](https://doi.org/10.1016/b978-0-12-352550-5.50021-3): the estimator
  of Horvitz and Thompson for totals over the vertices of a graph, from snowball samples with one stage. `M̂` is
  of the same kind: each relationship that meets the initial sample is weighted by the inverse of the probability
  that it does.
- I. B. Gertsbakh\*, *Epidemic process on a random graph: some preliminary results*, J. Appl. Probab. 14 (1977),
  427–438, [doi:10.2307/3213446](https://doi.org/10.2307/3213446); S. Berg\*, *On snowball sampling, random mappings
  and related problems*, J. Appl. Probab. 18 (1981), 283–290,
  [doi:10.2307/3213190](https://doi.org/10.2307/3213190), and *Random contact processes, snowball sampling and
  factorial series distributions*, J. Appl. Probab. 20 (1983), 31–46,
  [doi:10.2307/3213718](https://doi.org/10.2307/3213718): how many persons are reached when contacts are
  random, the question of Section 5. Berg studies the mean and the variation of this number, and its exact
  distributions.
- T. A. B. Snijders\*, *Estimation on the basis of snowball samples: how to weight?*, Bull. Méthodol. Sociol. 36
  (1992), 59–70, [doi:10.1177/075910639203600104](https://doi.org/10.1177/075910639203600104): the probabilities of
  inclusion after several stages, and what has to be observed to compute them.
- L. A. Goodman\*, *Comment: On respondent-driven sampling and snowball sampling in hard-to-reach populations and
  snowball sampling not in hard-to-reach populations*, Sociol. Methodol. 41 (2011), 347–353,
  [doi:10.1111/j.1467-9531.2011.01242.x](https://doi.org/10.1111/j.1467-9531.2011.01242.x): Goodman's own later
  account, which separates the procedure of the paper from the sampling of hidden populations that took its name.
  M. S. Handcock and K. J. Gile, *Comment: On the concept of snowball sampling*, in the same issue, 367–371,
  [arXiv:1108.0301](https://arxiv.org/abs/1108.0301), give the history of the term.
- J. Illenberger, G. Flötteröd, *Estimating network properties from snowball sampled data*, Social Networks 34
  (2012), 701–711, [doi:10.1016/j.socnet.2012.09.001](https://doi.org/10.1016/j.socnet.2012.09.001): estimators for
  other properties of a network, with a comparison of designs that starts with the paper's.
- K. Vincent, S. Thompson\*, *Estimating population size with link-tracing sampling*, J. Amer. Statist. Assoc. 112
  (2017), 1286–1295, [doi:10.1080/01621459.2016.1212712](https://doi.org/10.1080/01621459.2016.1212712): the
  method of Rao and Blackwell, which Theorem 1 uses, for samples that follow links.
- M. Oguz-Alper, L.-C. Zhang, *Probability snowball sampling from graphs, with an application to actor-actor
  network*, J. Surv. Statist. Methodol. (2026), [doi:10.1093/jssam/smag022](https://doi.org/10.1093/jssam/smag022),
  read as the preprint [arXiv:2003.09467](https://arxiv.org/abs/2003.09467): unbiased estimators of the numbers of
  triangles, cycles, stars and other subgraphs from samples with several stages, developed for an observation that
  reveals the links of a vertex in both directions. It names the paper's mutual relationships for `k = 1` as a
  special case. Goodman's sample reveals only the names given.
- P. García-Segador, L.-C. Zhang\*, *On admissibility in bipartite incidence graph sampling*, J. Surv. Statist.
  Methodol. 14 (2026), 1099–1124, [doi:10.1093/jssam/smaf042](https://doi.org/10.1093/jssam/smaf042), preprint
  [arXiv:2409.07970](https://arxiv.org/abs/2409.07970): admissible unbiased estimators other than that of Horvitz
  and Thompson, for designs in which a unit can be observed in several ways.
- J. Plesník, Š. Znám\*, *Strongly geodetic directed graphs*, Acta Fac. Rerum Natur. Univ. Comenian. Math. 29 (1974),
  29–34, and W. G. Bridges, S. Toueg\*, *On the impossibility of directed Moore graphs*, J. Combin. Theory Ser. B 29
  (1980), 339–341, [doi:10.1016/0095-8956(80)90091-X](https://doi.org/10.1016/0095-8956(80)90091-X), as
  reported in the survey of M. Miller and J. Širáň, *Moore graphs and beyond*, Electron. J. Combin. DS14 (2013),
  [Section 4.1](https://www.combinatorics.org/ds14). They answer a question that p. 164 leaves open, for which `s`
  and `k` a relationship can have `1 + c` individuals. Such a relationship is a directed graph with `k` arcs
  from each vertex, diameter at most `s` and `1 + k + ⋯ + k^s` vertices, that is, a directed Moore graph. These
  exist only for `s = 1` or `k = 1`. So the bound that the paper calls "not attainable for some values" is attained in
  no case with `s ≥ 2` and `k ≥ 2`. The survey does not mention the paper.

### Formalizations

No formalization of the paper or of its results was found, in Lean or in another system. Mathlib has Jensen's
inequality and the conditional variance, from which the results of Section 2 are proved.

## 11. What's next

### Open directions

- **The best estimators at the exceptional populations.** Let `0 < p < 1`, `g = s + k` and `a = -q^g / (1 - q^g)`. The
  unbiased estimators of 0 based on `(x, z)` are the linear combinations of the functions `a^x V_T(z)`, one for each
  exceptional `T`, with `V_T(z) = C(z, T) (-q)^(z-T) / p^z`. They are uncorrelated with `M̂` when `M ≥ 2`. An
  estimator with minimum variance at every population with `M ≥ 2` is therefore `M̂`, which is not the best at the exceptional
  populations: no unbiased estimator based on the simplified set of data has minimum variance at every population.
  The estimator `M̂ + a^x Σ_T (1 - q^T) V_T(z)`, summed over the exceptional `T`, is unbiased and has the smallest
  variance at each exceptional population. There it is 1 as soon as `z ≥ 1`, and its variance is `q^T` times that of `M̂`:
  for `s = k = 1` and `T = 1` this is the example of E1. When `T = 1` is the only exceptional value (`k = 1` and `s ≥ 2`),
  the admissible unbiased estimators are `M̂ + b a^x V_1(z)` with `0 ≤ b ≤ p`. It remains to describe them when there
  are several exceptional values. Checked on paper, and by exact computation for small values.
- **The information outside the sample.** For `s = k = 1`, the pairs observed from outside the sample improve
  `M̂₁₁` (p. 156). The paper puts the case of larger `s` or `k` beyond its scope (p. 157). It remains to extend
  the estimator, and to compare the unbiased estimators that are based on all the data.
- **The largest relationships.** For `s, k ≥ 2` the largest size of a relationship is less than `1 + c`
  (Section 10). It is the order of the largest directed graph with `k` arcs from each vertex and diameter at most
  `s`: the directed case of the degree/diameter problem. Kautz graphs give `k^s + k^(s-1)`. For `s = 2` this is `c`,
  the largest value possible, and for `k = 2` and `s = 3` it is 12, also the largest. In general the value is open
  (Miller and Širáň, Section 4.2).
- **Fluctuations with random choices.** Section 5 has the limits in probability. The proof here bounds the variance of
  the proportion interviewed by a constant over `N`. When the number of stages is not bounded, central limit theorems
  are known for close models: A. Martin-Löf\*, *Symmetric sampling procedures, general epidemic processes and their
  threshold limit theorems*, J. Appl. Probab. 23 (1986), 265–282,
  [doi:10.2307/3214172](https://doi.org/10.2307/3214172), and A. A. Grusho\*, *Limit distributions of certain
  characteristics of random automaton graphs*, Math. Notes 14 (1973), 633–637,
  [doi:10.1007/bf01095785](https://doi.org/10.1007/bf01095785), for the number reached from one vertex. For a fixed
  number of stages no statement was found.
- **Samples of fixed size.** Section 6 treats `s = k = 1` with `M₁₁` fixed. For any `s` and `k` with `M` fixed the same
  proof applies, since the observed numbers depend only on which of the `(s + k) M` members of the relationships are in
  the sample. The open case is `M` of the order of `N`, where the two kinds of sampling differ in the limit (Section 4).

### Simpler proofs

- **The variance of `M̄₁₁`** (p. 156). The paper computes the variances of `w₁₁.₀.` and `w₁₁.₊.` and their covariance, and
  combines them in several steps. More directly, `M̄₁₁` is a sum over the mutual pairs of independent terms,
  since each individual names one other only. For a pair whose members are named by `i` and `j` others, let `C` be the
  event that the sample meets both groups, with the probability `c = (1 - q^i)(1 - q^j)`. The term is 1 on `C`. Outside
  `C` it is `1/(1 - q²)` if the pair meets the sample, and 0 if not. Its variance is therefore
  `(1 - c) q² / (1 - q²)`. The sum over the pairs is the paper's last form, and shows at once that the variance is at
  most that of `M̂₁₁`. Checked on paper, and by enumeration on small populations.
- **The maximum likelihood estimator when `N` is known** (p. 154). No approximation is needed. The likelihood of `(x, z)`
  is `C(M, x) C(N - 2M, z)` times a factor without `M`, because `q^(2M)` from the first distribution cancels in the
  second. It does not depend on `p`. For `x < M ≤ (N - z)/2`, the value at `M` is at
  least that at `M - 1` if and only if
  `4(x + z) M² - [2x(2N + 3) + z(2N + 3 - z)] M + x(N + 1)(N + 2) ≥ 0`. The likelihood is log-concave in `M`, so the
  estimator is the largest such `M`, or `x` if there is none: an equation of the second degree, in the place of one
  of the fourth. If `x = z = 0` the likelihood is constant and there is no estimate. Checked on paper, and by
  enumeration for `N ≤ 40`.
- **The bound on the size of a relationship** (p. 164). The formalization excludes `s = k = 2` by closed walks of length
  three. The theorem of Section 10 excludes all `s, k ≥ 2` at once. If `A` is the adjacency matrix, `I + A + ⋯ + A^s = J`,
  so the eigenvalues `λ` other than `k` satisfy `λ^(s+1) = 1`, and `A` and `A^s` have trace 0. The sum of these `λ` is
  `-k`, and that of the `λ^s`, their conjugates, is `-k^s`. Hence `k = k^s`. Not checked in Lean.

### The formalization

- The theorem of Plesník and Znám and of Bridges and Toueg would complete [`not_exists_relationship_two_two`](../../Goodman1961/General/OtherSizes.lean#L162).
- [`Goodman1961/Basic/`](../../Goodman1961/Basic) holds what could go to Mathlib, one file per topic (its README lists them):
  - the random subset of a finite type (Mathlib's `setBer`): its integrals, the number of independent events that
    occur, and covariances. The independence of its traces on disjoint sets, for any type, is in the library
    NetworkScience ([`ProbabilityTheory.iIndepFun_inter_setBernoulli`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Probability/SetBernoulli.lean#L155));
  - the completeness of the binomial family with an unknown number of trials;
  - the Efron–Stein inequality for bounded differences.
- [`Goodman1961/External/Blackwell1947/`](../../Goodman1961/External/Blackwell1947) states the theorem of Rao and Blackwell with a Markov kernel as the conditional
  distribution given a sufficient statistic. Mathlib has no definition of a sufficient statistic. With one, the
  theorem would belong there, and other papers on estimation could use it.
- [`Goodman1961/Population.lean`](../../Goodman1961/Population.lean) and [`Goodman1961/Blocks.lean`](../../Goodman1961/Blocks.lean) could serve the other papers on samples
  that follow links, once a second one needs them.
