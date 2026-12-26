# General mathematics

Lemmas that say nothing about network science, filed by field as Mathlib files them and named as
Mathlib would name them. They import only Mathlib and, for random subsets and binomial variables,
`NetworkScience/ForMathlib/Probability/SetBernoulli` and `Probability/Binomial` of lean4-netsci.

| Module | Content |
| --- | --- |
| [`Analysis/Series.lean`](Analysis/Series.lean) | Fatou's lemma for sums, sums over tuples by the last coordinate, the generating function and the mean of the Poisson distribution as series |
| [`Combinatorics/Counting.lean`](Combinatorics/Counting.lean) | numbers of elements with a property, sums over subsets by their traces, a quotient of binomial coefficients, a count of residues |
| [`Probability/BernoulliSet.lean`](Probability/BernoulliSet.lean) | the random subset that contains each element of a finite type independently with probability `p`: its integrals, the number of its elements in a set, the number of independent events that occur, covariances |
| [`Probability/BinomialCompleteness.lean`](Probability/BinomialCompleteness.lean) | the binomial family with a fixed probability and an unknown number of trials is complete; the solutions when the case of no trial is left out |
| [`Probability/DiscreteCondDistrib.lean`](Probability/DiscreteCondDistrib.lean) | conditional laws on countable spaces, checked on points |
| [`Probability/UniformOn.lean`](Probability/UniformOn.lean) | the uniform distribution on a subset of a finite type, as a quotient of numbers of elements |
| [`Probability/VarianceBounds.lean`](Probability/VarianceBounds.lean) | the Efron–Stein inequality for bounded differences, and Chebyshev's inequality for a sequence of variables on different spaces |
