# Blackwell (1947)

D. Blackwell, *Conditional expectation and unbiased sequential estimation*, Annals of Mathematical
Statistics 18 (1947), 105–110, <https://doi.org/10.1214/aoms/1177730497>.

**The result** (`blackwell1947:sufficient`; p. 106, with Theorem 2). Let `t` be an unbiased estimator
and `u` a sufficient statistic. Then the conditional expectation of `t` given `u`, which does not
depend on the parameter, is an unbiased estimator based on `u`, and its variance is at most that of
`t`.

**Its use.** Goodman applies it in Section 2 (p. 153) to an unbiased estimator based on the simplified
set of data and the sufficient statistic `(x₁₁, z₁₁)`, and in the same way in Sections 3 and 4.

**In Lean** ([`RaoBlackwell.lean`](RaoBlackwell.lean)). A statistic `u` is sufficient when one Markov
kernel `κ` is the conditional law of the data given `u` for every distribution considered. The
estimator based on `u` is then `x ↦ ∫ t dκ(x)`.

| Theorem | Statement | Argument |
| --- | --- | --- |
| `integral_condExp_eq` | the estimator based on `u` has the expectation of `t` | Blackwell's: a conditional expectation has the expectation of the variable |
| `variance_condExp_le` | its variance is at most that of `t` | Blackwell's proof of Theorem 2: the variance of `t` is the variance of its conditional expectation plus the expected conditional variance |

The bridge to the paper is `improve` in [`Estimation.lean`](../../Estimation.lean), with the kernel of
`hasCondDistrib_simplifiedLaw`.

Theorem 2 of the source also says when the two variances are equal, which Goodman does not use.
