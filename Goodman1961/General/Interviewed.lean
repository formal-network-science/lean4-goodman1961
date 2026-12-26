module

public import Goodman1961.Population
public import Goodman1961.Basic.Probability.BernoulliSet
public import Goodman1961.External.HodgesLehmann1950.Jensen
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 4: the expected number of individuals interviewed

An individual is interviewed in an `s` stage sample when he, or one of the individuals who name him
directly or indirectly in `s` steps or less, is in the initial sample. The expected number of
individuals interviewed is thus a function of the influence scores, and by convexity it is at most
`N (1 - (1 - p) ^ (c_{sk} + 1))` (Theorem 3), with equality for some populations of each large size.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped Finset

namespace Goodman1961

variable {V : Type*} [Fintype V] [DecidableEq V] {k s : ℕ} {p : I} (P : Population V k)

/-- **Section 4** (`s4:interview`). The expected number of individuals interviewed in an `s` stage `k`
name snowball sample is `N ∑_i [1 - (1 - p) ^ (i + 1)] b_{sk}(i) = N {1 - ∑_i (1 - p) ^ (i + 1) b_{sk}(i)}`,
where `b_{sk}(i)` is the proportion of the individuals whose influence score is `i`. -/
theorem integral_interviewed (s : ℕ) :
    ∫ S, ((P.interviewed S s).ncard : ℝ) ∂setBer(Set.univ, p) =
        Fintype.card V * ∑ i ∈ Finset.range (Fintype.card V),
          (1 - (1 - (p : ℝ)) ^ (i + 1)) * P.influenceProportion s i ∧
      ∫ S, ((P.interviewed S s).ncard : ℝ) ∂setBer(Set.univ, p) =
        Fintype.card V * (1 - ∑ i ∈ Finset.range (Fintype.card V),
          (1 - (p : ℝ)) ^ (i + 1) * P.influenceProportion s i) := by
  sorry

/-- **Section 4** (`s4:sum-b`). The proportions `b_{sk}(i)` sum to one. -/
theorem sum_influenceProportion [Nonempty V] (s : ℕ) :
    ∑ i ∈ Finset.range (Fintype.card V), P.influenceProportion s i = 1 := by
  sorry

/-- **Section 4** (`s4:sum-ib`). The mean influence score is at most
`c_{sk} = k + k ^ 2 + ⋯ + k ^ s`. -/
theorem sum_mul_influenceProportion_le (s : ℕ) :
    ∑ i ∈ Finset.range (Fintype.card V), i * P.influenceProportion s i ≤ geomSum s k := by
  sorry

/-- **Theorem 3** (`thm:3`), the bound: the expected number of individuals interviewed is at most
`N (1 - (1 - p) ^ (c_{sk} + 1))`, for every population. -/
theorem integral_interviewed_le (s : ℕ) :
    ∫ S, ((P.interviewed S s).ncard : ℝ) ∂setBer(Set.univ, p) ≤
      Fintype.card V * (1 - (1 - (p : ℝ)) ^ (geomSum s k + 1)) := by
  sorry

/-- **Section 4** (`s4:attained`). The bound of Theorem 3 is attained whenever `b_{sk}(c_{sk}) = 1`. -/
theorem integral_interviewed_eq_of_influenceProportion
    (h : P.influenceProportion s (geomSum s k) = 1) :
    ∫ S, ((P.interviewed S s).ncard : ℝ) ∂setBer(Set.univ, p) =
      Fintype.card V * (1 - (1 - (p : ℝ)) ^ (geomSum s k + 1)) := by
  sorry

/-- **Theorem 3** (`thm:3`), attainment. For `N` sufficiently large, some population of `N` individuals
has `b_{sk}(c_{sk}) = 1`: each individual is named directly or indirectly, in `s` steps or less, by the
largest possible number of different individuals. The paper states this and omits the proof. -/
theorem exists_influenceProportion_eq_one (s k : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ P : Population (Fin N) k,
      P.influenceProportion s (geomSum s k) = 1 := by
  sorry

/-- **Theorem 3** (`thm:3`). When `s` and `k` are specified integers, the maximum expected number of
individuals interviewed is `N (1 - (1 - p) ^ (c_{sk} + 1))`, for `N` sufficiently large. How large `N` must
be does not depend on `p`. -/
theorem theorem3 (s k : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ p : I,
      IsGreatest {e : ℝ | ∃ P : Population (Fin N) k,
          e = ∫ S, ((P.interviewed S s).ncard : ℝ) ∂setBer(Set.univ, p)}
        (N * (1 - (1 - (p : ℝ)) ^ (geomSum s k + 1))) := by
  sorry

/-- **Section 4** (`s4:invert`). The value of `p` for which the maximum expected proportion of the
population interviewed is `f`: `p = 1 - (1 - f) ^ (1 / (c_{sk} + 1))`. -/
theorem eq_one_sub_rpow {p f : ℝ} (hp : p ≤ 1) (s k : ℕ) (hf : f = 1 - (1 - p) ^ (geomSum s k + 1)) :
    p = 1 - (1 - f) ^ (1 / ((geomSum s k : ℝ) + 1)) := by
  sorry

end Goodman1961
