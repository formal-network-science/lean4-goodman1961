# Hodges and Lehmann (1950)

J. L. Hodges, Jr. and E. L. Lehmann, *Some problems in minimax point estimation*, Annals of
Mathematical Statistics 21 (1950), 182–197, <https://doi.org/10.1214/aoms/1177729838>.

**The result** (`hodgesLehmann1950:convex`). For a convex function `φ` and a random variable `X`,
`φ(E X) ≤ E φ(X)`: Jensen's inequality.

**Its use.** In the proof of Theorem 2 (p. 155), Goodman cites p. 186 for "the convexity of −log x",
from which `log E{(1 - p) ^ i} ≥ E{log (1 - p) ^ i}` follows, where `i` is the influence score of an
individual drawn at random. Theorem 3 is proved by the same method (p. 162). The article of Hodges
and Lehmann was not read: the statement is what Goodman's argument uses, and the attribution is
Goodman's.

**In Lean** ([`Jensen.lean`](Jensen.lean)), for a finite distribution with the probabilities `b i` and
the values `x i`:

| Theorem | Statement | Argument |
| --- | --- | --- |
| `map_mean_le_mean_map` | the inequality for a convex function | Mathlib's Jensen inequality, by induction on the number of values |
| `mean_log_le_log_mean` | the case `φ(x) = -log x` | the previous theorem, since `-log` is convex on the positive numbers |

The paper's library uses it in `pow_le_sum_pow_mul`
([`General/Interviewed.lean`](../../General/Interviewed.lean)), the step that Theorems 2 and 3 share.
