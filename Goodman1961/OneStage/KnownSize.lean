module

public import Goodman1961.OneStage.MinimumVariance

/-!
# Section 2: estimation when the population size is known

When `N = 2 M₁₁ + T₁₁` is known, `x₁₁` is not a sufficient statistic, but `(x₁₁, z₁₁)` is, and
`M̃₁₁ = (N - z₁₁ / p) / 2` is another unbiased estimator of `M₁₁`. It is compared with `M̂₁₁` and averaged
with it.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped Finset

namespace Goodman1961

variable {V : Type*} [Fintype V] [DecidableEq V] {p : I} (P : Population V 1)

/-- The estimator `M̂₁₁ = x₁₁ / (p (2 - p))`. -/
noncomputable def Mhat (p : I) (P : Population V 1) (S : Set V) : ℝ :=
  (P.observedAtLeast 1 2 1 1 S : ℝ) / (p * (2 - p))

/-- The estimator `M̃₁₁ = (N - z₁₁ / p) / 2`, when the population size `N` is known. -/
noncomputable def Mtilde (p : I) (P : Population V 1) (S : Set V) : ℝ :=
  ((Fintype.card V : ℝ) - P.sampledOutside 1 2 S / p) / 2

/-- **Section 2** (`s2:N-known`). When `N` is known, `x₁₁` is not a sufficient statistic for
`(w₁₁₁, w₁₁₂, z₁₁)`, for each population size `N ≥ 3`: the conditional distribution given `x₁₁` is not the
same for all the populations of size `N`. (For `N = 2` there is one population.) -/
theorem not_sufficient_x₁₁ (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1) {N : ℕ} (hN : 3 ≤ N) :
    ¬ ∃ κ : ℕ → ℕ → ℕ → ℕ → ℝ, ∀ (Q : Population (Fin N) 1) (x a b c : ℕ),
      setBer(Set.univ, p).real {S | Q.observedAtLeast 1 2 1 1 S = x ∧ Q.observed 1 2 1 S 1 = a ∧
          Q.observed 1 2 1 S 2 = b ∧ Q.sampledOutside 1 2 S = c} =
        setBer(Set.univ, p).real {S | Q.observedAtLeast 1 2 1 1 S = x} * κ x a b c := by
  sorry

/-- **Section 2** (`s2:N-known-sufficient`). When `N` is known, `(x₁₁, z₁₁)` is a sufficient statistic for the
simplified set of data. -/
theorem sufficient_x₁₁_z₁₁ (hp : (0 : ℝ) < p) :
    ∃ κ : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ, ∀ (N : ℕ) (Q : Population (Fin N) 1) (x z a b c : ℕ),
      setBer(Set.univ, p).real {S | (Q.observedAtLeast 1 2 1 1 S = x ∧ Q.sampledOutside 1 2 S = z) ∧
          Q.observed 1 2 1 S 1 = a ∧ Q.observed 1 2 1 S 2 = b ∧ Q.sampledOutside 1 2 S = c} =
        setBer(Set.univ, p).real
          {S | Q.observedAtLeast 1 2 1 1 S = x ∧ Q.sampledOutside 1 2 S = z} * κ x z a b c := by
  sorry

/-- **Section 2** (`s2:z`). The variable `z₁₁` has a binomial distribution with expected value `T₁₁ p`;
`T̂₁₁ = z₁₁ / p` is an unbiased estimator of `T₁₁`, and `M̃₁₁ = (N - z₁₁ / p) / 2` is an unbiased estimator
of `M₁₁`, with variance `T₁₁ q / (4 p)`. -/
theorem hasLaw_z₁₁ (hp : (0 : ℝ) < p) :
    HasLaw (P.sampledOutside 1 2) Bin(P.numOutside 1 2, p) setBer(Set.univ, p) ∧
    ∫ S, (P.sampledOutside 1 2 S : ℝ) ∂setBer(Set.univ, p) = (P.numOutside 1 2 : ℝ) * p ∧
    ∫ S, (P.sampledOutside 1 2 S : ℝ) / p ∂setBer(Set.univ, p) = (P.numOutside 1 2 : ℝ) ∧
    ∫ S, Mtilde p P S ∂setBer(Set.univ, p) = (P.numRelationships 1 2 : ℝ) ∧
    Var[Mtilde p P; setBer(Set.univ, p)] = P.numOutside 1 2 * (1 - p) / (4 * p) := by
  sorry

/-- **Section 2** (`s2:E`). The ratio of the variances of `M̂₁₁` and `M̃₁₁` is
`E = 2 M₁₁ (1 - p) / (T₁₁ (1 - p / 2))`. It is better to use `M̂₁₁` when `2 M₁₁ / T₁₁` is small and `M̃₁₁` when it
is large: the threshold is `(1 - p / 2) / (1 - p)`. -/
theorem variance_ratio (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1) (hT : 1 ≤ P.numOutside 1 2) :
    Var[Mhat p P; setBer(Set.univ, p)] / Var[Mtilde p P; setBer(Set.univ, p)] =
      2 * P.numRelationships 1 2 * (1 - p) / (P.numOutside 1 2 * (1 - p / 2)) ∧
    (2 * (P.numRelationships 1 2 : ℝ) / P.numOutside 1 2 < (1 - p / 2) / (1 - p) →
      Var[Mhat p P; setBer(Set.univ, p)] < Var[Mtilde p P; setBer(Set.univ, p)]) ∧
    ((1 - (p : ℝ) / 2) / (1 - p) < 2 * (P.numRelationships 1 2 : ℝ) / P.numOutside 1 2 →
      Var[Mtilde p P; setBer(Set.univ, p)] < Var[Mhat p P; setBer(Set.univ, p)]) := by
  sorry

/-- **Section 2** (`s2:average`). Any weighted average `G M̂₁₁ + (1 - G) M̃₁₁` is unbiased, and `M̂₁₁` and `M̃₁₁` are
statistically independent. -/
theorem weighted_average (hp : (0 : ℝ) < p) :
    (∀ G : ℝ, ∫ S, (G * Mhat p P S + (1 - G) * Mtilde p P S) ∂setBer(Set.univ, p) =
      (P.numRelationships 1 2 : ℝ)) ∧
    IndepFun (Mhat p P) (Mtilde p P) setBer(Set.univ, p) := by
  sorry

/-- **Section 2** (`s2:G`). The value of `G` that minimizes the variance of the weighted average is
`G = 1 / (1 + E)`, where `E` is the ratio of the variances of `M̂₁₁` and `M̃₁₁`. -/
theorem weighted_average_min (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1) (hT : 1 ≤ P.numOutside 1 2)
    {E : ℝ} (hE : E = Var[Mhat p P; setBer(Set.univ, p)] / Var[Mtilde p P; setBer(Set.univ, p)])
    {G : ℝ} (hG : G ≠ 1 / (1 + E)) :
    Var[fun S => 1 / (1 + E) * Mhat p P S + (1 - 1 / (1 + E)) * Mtilde p P S; setBer(Set.univ, p)] <
      Var[fun S => G * Mhat p P S + (1 - G) * Mtilde p P S; setBer(Set.univ, p)] := by
  sorry

/-- **Section 2** (`s2:varhat`). Unbiased estimators of the variances of `M̂₁₁` and `M̃₁₁`:
`M̂₁₁ q ^ 2 / (p (2 - p))` and `T̂₁₁ q / (4 p)`. When `N` is known there are others, among them
`M̃₁₁ q ^ 2 / (p (2 - p))` and `(N - 2 M̂₁₁) q / (4 p)`. -/
theorem integral_varhat_Mhat_Mtilde (hp : (0 : ℝ) < p) :
    ∫ S, Mhat p P S * (1 - p) ^ 2 / (p * (2 - p)) ∂setBer(Set.univ, p) =
      Var[Mhat p P; setBer(Set.univ, p)] ∧
    ∫ S, (P.sampledOutside 1 2 S : ℝ) / p * (1 - p) / (4 * p) ∂setBer(Set.univ, p) =
      Var[Mtilde p P; setBer(Set.univ, p)] ∧
    ∫ S, Mtilde p P S * (1 - p) ^ 2 / (p * (2 - p)) ∂setBer(Set.univ, p) =
      Var[Mhat p P; setBer(Set.univ, p)] ∧
    ∫ S, ((Fintype.card V : ℝ) - 2 * Mhat p P S) * (1 - p) / (4 * p) ∂setBer(Set.univ, p) =
      Var[Mtilde p P; setBer(Set.univ, p)] := by
  sorry

/-- The estimate of `G = 1 / (1 + E) = σ²(M̃₁₁) / (σ²(M̃₁₁) + σ²(M̂₁₁))` from the data, with the unbiased
estimators of the two variances. When both are zero, the estimate is an arbitrary value `G₀`. -/
noncomputable def Ghat (p : I) (G₀ : ℝ) (P : Population V 1) (S : Set V) : ℝ :=
  if P.observedAtLeast 1 2 1 1 S = 0 ∧ P.sampledOutside 1 2 S = 0 then G₀ else
    ((P.sampledOutside 1 2 S : ℝ) / p * (1 - p) / (4 * p)) /
      ((P.sampledOutside 1 2 S : ℝ) / p * (1 - p) / (4 * p) +
        Mhat p P S * (1 - p) ^ 2 / (p * (2 - p)))

/-- **Section 2** (`s2:plugin`). If `E` and then `G` are estimated from the data used to compute `M̂₁₁` and
`M̃₁₁`, the weighted average is in general not unbiased: for `p = 1 / 2` and populations of three
individuals it is biased at some population, whatever value is given to the estimate of `G` when the
estimates of both variances are zero. -/
theorem weighted_average_estimated_biased (hp : (p : ℝ) = 1 / 2) (G₀ : ℝ) :
    ∃ Q : Population (Fin 3) 1,
      ∫ S, (Ghat p G₀ Q S * Mhat p Q S + (1 - Ghat p G₀ Q S) * Mtilde p Q S) ∂setBer(Set.univ, p) ≠
        (Q.numRelationships 1 2 : ℝ) := by
  sorry

/-- The logarithm of the likelihood of `M` given `x₁₁ = x` and `z₁₁ = z`, when `N` is known and the two
binomial distributions are replaced by the normal distributions with the same mean and variance. -/
noncomputable def approxLogLikelihood (p N x z M : ℝ) : ℝ :=
  -Real.log (2 * Real.pi * (M * (1 - (1 - p) ^ 2) * (1 - p) ^ 2)) / 2 -
      (x - M * (1 - (1 - p) ^ 2)) ^ 2 / (2 * (M * (1 - (1 - p) ^ 2) * (1 - p) ^ 2)) -
    Real.log (2 * Real.pi * ((N - 2 * M) * p * (1 - p))) / 2 -
      (z - (N - 2 * M) * p) ^ 2 / (2 * ((N - 2 * M) * p * (1 - p)))

/-- **Section 2** (`s2:quartic`). When `N` is large and `M₁₁ / N` is a fixed constant, the two binomial
distributions are approximately normal. The maximum likelihood estimator of `M₁₁` for the normal
distributions is then found among the roots of an equation of the fourth degree in `M`, with
coefficients that are functions of `x₁₁`, `z₁₁`, `p` and `N`: the critical points of the logarithm of the
likelihood in `0 < M < N / 2` are the roots of this equation. -/
theorem exists_quartic {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ c : Fin 5 → ℝ → ℝ → ℝ → ℝ, (∀ N x z, c 4 N x z ≠ 0) ∧
      ∀ N x z M : ℝ, 0 < M → 2 * M < N →
        (deriv (approxLogLikelihood p N x z) M = 0 ↔ ∑ i : Fin 5, c i N x z * M ^ (i : ℕ) = 0) := by
  sorry

end Goodman1961
