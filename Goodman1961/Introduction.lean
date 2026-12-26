module

public import Goodman1961.OneStage.Counts

/-!
# Section 1: binomial sampling and the number of mutual relationships

The initial sample contains each individual with probability `p`, independently of the others. The ratio
of the sample size to the population size has the expected value `p`, and its variance approaches zero as
the population becomes infinite.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval Filter Topology
open scoped Finset

namespace Goodman1961

variable {V : Type*} [Fintype V] [DecidableEq V] {p : I}

omit [DecidableEq V] in
/-- **Section 1** (`s1:binomial`). Binomial sampling: each individual is in the sample with probability `p`,
and the events that the different individuals are in the sample are independent. -/
theorem binomial_sampling :
    (∀ i : V, setBer((Set.univ : Set V), p).real {S | i ∈ S} = p) ∧
      iIndepSet (fun i : V => {S : Set V | i ∈ S}) setBer(Set.univ, p) := by
  sorry

omit [DecidableEq V] in
/-- **Section 1** (`s1:ratio`). The ratio of the sample size to the population size has the expected value
`p`, and the variance `p (1 - p) / N`. -/
theorem integral_variance_ratio [Nonempty V] :
    ∫ S, (S.ncard : ℝ) / Fintype.card V ∂setBer((Set.univ : Set V), p) = p ∧
      Var[fun S : Set V => (S.ncard : ℝ) / Fintype.card V; setBer(Set.univ, p)] =
        p * (1 - p) / Fintype.card V := by
  sorry

/-- **Section 1** (`s1:ratio-limit`). The variance of the ratio of the sample size to the population size
approaches zero as the population becomes infinite. -/
theorem tendsto_variance_ratio (p : I) :
    Tendsto (fun N : ℕ => Var[fun S : Set (Fin N) => (S.ncard : ℝ) / N; setBer(Set.univ, p)]) atTop
      (𝓝 0) := by
  sorry

/-- **Section 1** (`s1:mutual`). The number `M₁₁` of mutual relationships is the number of individuals `i`
such that `θ i j = θ j i = 1` for some `j > i`. -/
theorem numRelationships_one_two {N : ℕ} (P : Population (Fin N) 1) :
    P.numRelationships 1 2 =
      #(Finset.univ.filter fun i => ∃ j, i < j ∧ j ∈ P.names i ∧ i ∈ P.names j) := by
  sorry

end Goodman1961
