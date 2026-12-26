module

public import Goodman1961.OneStage.KnownSize
public import Goodman1961.General.Comparison

/-!
# Section 2: the number of individuals interviewed, and samples without stages

Theorem 2: in a one stage one name sample the expected number of individuals interviewed is at most
`N p (2 - p)`, and this bound is attained. A one stage sample is then compared with a sample without
stages (`s = 0`) whose expected size is the maximum expected number interviewed in the first:
the variance of the estimator of `M₁₁` is more than twice as large for the second.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped Finset

namespace Goodman1961

variable {V : Type*} [Fintype V] [DecidableEq V] {p : I} (P : Population V 1)

/-- **Section 2** (`s2:interview`). The expected number of individuals interviewed in a one stage one name
sample is the sum of the expected numbers of individuals in the random sample and in the first stage, in
its three forms, where `b₁₁(i)` is the proportion of the individuals who are named by `i` different
individuals. -/
theorem one_stage_integral_interviewed :
    ∫ S, ((P.interviewed S 1).ncard : ℝ) ∂setBer(Set.univ, p) =
        ∫ S, (S.ncard : ℝ) ∂setBer((Set.univ : Set V), p) +
          ∫ S, ((P.stage S 1).ncard : ℝ) ∂setBer(Set.univ, p) ∧
      ∫ S, (S.ncard : ℝ) ∂setBer((Set.univ : Set V), p) = Fintype.card V * p ∧
      ∫ S, ((P.stage S 1).ncard : ℝ) ∂setBer(Set.univ, p) =
        Fintype.card V * (1 - p) * ∑ i ∈ Finset.range (Fintype.card V),
          (1 - (1 - (p : ℝ)) ^ i) * P.influenceProportion 1 i ∧
      ∫ S, ((P.interviewed S 1).ncard : ℝ) ∂setBer(Set.univ, p) =
        Fintype.card V * ∑ i ∈ Finset.range (Fintype.card V),
          (1 - (1 - (p : ℝ)) ^ (i + 1)) * P.influenceProportion 1 i ∧
      ∫ S, ((P.interviewed S 1).ncard : ℝ) ∂setBer(Set.univ, p) =
        Fintype.card V * (1 - (1 - p) * ∑ i ∈ Finset.range (Fintype.card V),
          (1 - (p : ℝ)) ^ i * P.influenceProportion 1 i) := by
  sorry

/-- **Section 2** (`s2:sum-b`). `b₁₁(i)` is the proportion of the individuals who are named by `i` different
individuals; these proportions sum to one, and their mean is one. -/
theorem one_stage_influenceProportion [Nonempty V] :
    (∀ i : V, P.influence 1 i = #(Finset.univ.filter fun j => i ∈ P.names j)) ∧
      ∑ i ∈ Finset.range (Fintype.card V), P.influenceProportion 1 i = 1 ∧
      ∑ i ∈ Finset.range (Fintype.card V), i * P.influenceProportion 1 i = 1 := by
  sorry

/-- **Theorem 2** (`thm:2`). For all `N > 1`, the expected number of individuals interviewed is not
greater than `N p (2 - p) = N (1 - (1 - p) ^ 2)`. -/
theorem theorem2 {N : ℕ} (P : Population (Fin N) 1) (p : I) :
    ∫ S, ((P.interviewed S 1).ncard : ℝ) ∂setBer(Set.univ, p) ≤ N * p * (2 - p) ∧
      (N : ℝ) * p * (2 - p) = N * (1 - (1 - (p : ℝ)) ^ 2) := by
  sorry

/-- **Section 2** (`s2:attained`). The bound of Theorem 2 is attained when `b₁₁(1) = 1`, which occurs if each
individual is named by exactly one individual; for each `N > 1` there is such a population. Thus the
bound is the maximum expected number of individuals interviewed. -/
theorem theorem2_attained {N : ℕ} (hN : 1 < N) (p : I) :
    (∀ P : Population (Fin N) 1, P.influenceProportion 1 1 = 1 →
      ∫ S, ((P.interviewed S 1).ncard : ℝ) ∂setBer(Set.univ, p) = N * p * (2 - p)) ∧
    (∀ P : Population (Fin N) 1, (∀ i, #(Finset.univ.filter fun j => i ∈ P.names j) = 1) →
      P.influenceProportion 1 1 = 1) ∧
    (∃ P : Population (Fin N) 1, ∀ i, #(Finset.univ.filter fun j => i ∈ P.names j) = 1) ∧
    IsGreatest {e : ℝ | ∃ P : Population (Fin N) 1,
        e = ∫ S, ((P.interviewed S 1).ncard : ℝ) ∂setBer(Set.univ, p)} (N * p * (2 - p)) := by
  sorry

/-- **Section 2** (`s2:invert`). When the maximum expected number of individuals interviewed is specified as
`N f`, the appropriate value of `p` is `1 - (1 - f) ^ (1 / 2)`. -/
theorem one_stage_eq_one_sub_sqrt {p f : ℝ} (hp : p ≤ 1) (hf : f = 1 - (1 - p) ^ 2) :
    p = 1 - √(1 - f) := by
  sorry

/-- **Section 2** (`s2:zero-data`). In a sample without stages, `w₁₁₂` can be observed, and `w₁₁₁` and `z₁₁`
cannot: two populations can give the same data and differ in the number of mutual relationships with
one individual in the sample and in the number of sampled individuals who enter none. -/
theorem no_stage_data :
    Population.DeterminedByData V 1 0 (fun P S => P.observed 1 2 0 S 2) ∧
    (∀ (P : Population V 1) (S : Set V), P.observed 1 2 0 S 2 = P.observed 1 2 1 S 2) ∧
    ∃ (N : ℕ) (P P' : Population (Fin N) 1) (S : Set (Fin N)),
      (∀ i ∈ P.interviewed S 0, P.names i = P'.names i) ∧
        P.observed 1 2 1 S 1 ≠ P'.observed 1 2 1 S 1 ∧
        P.sampledOutside 1 2 S ≠ P'.sampledOutside 1 2 S := by
  sorry

/-- **Section 2** (`s2:Mstar`). In a sample without stages with sampling fraction `f`, the number `w₁₁₂` of
mutual relationships observed has a binomial distribution with expected value `M₁₁ f ^ 2`, and
`M*₁₁ = w₁₁₂ / f ^ 2` is an unbiased estimator of `M₁₁` with variance `M₁₁ (1 - f ^ 2) / f ^ 2`. -/
theorem no_stage_estimator {f : I} (hf : (0 : ℝ) < f) :
    (∃ r : I, (r : ℝ) = f ^ 2 ∧
      HasLaw (fun S => P.observed 1 2 0 S 2) Bin(P.numRelationships 1 2, r) setBer(Set.univ, f)) ∧
    ∫ S, (P.observed 1 2 0 S 2 : ℝ) ∂setBer(Set.univ, f) = (P.numRelationships 1 2 : ℝ) * f ^ 2 ∧
    ∫ S, (P.observed 1 2 0 S 2 : ℝ) / f ^ 2 ∂setBer(Set.univ, f) = (P.numRelationships 1 2 : ℝ) ∧
    Var[fun S => (P.observed 1 2 0 S 2 : ℝ) / f ^ 2; setBer(Set.univ, f)] =
      P.numRelationships 1 2 * (1 - f ^ 2) / f ^ 2 := by
  sorry

/-- **Section 2** (`s2:Mstar-mvu`). `M*₁₁` has minimum variance among the unbiased estimators of `M₁₁` based on
`w₁₁₂`, in a sample without stages, when the population characteristics are completely unknown. -/
theorem no_stage_minimum_variance {f : I} (hf : (0 : ℝ) < f) {φ : ℕ → ℝ}
    (hφ : ∀ (N : ℕ) (Q : Population (Fin N) 1),
      ∫ S, φ (Q.observed 1 2 0 S 2) ∂setBer(Set.univ, f) = Q.numRelationships 1 2) :
    Var[fun S => (P.observed 1 2 0 S 2 : ℝ) / f ^ 2; setBer(Set.univ, f)] ≤
      Var[fun S => φ (P.observed 1 2 0 S 2); setBer(Set.univ, f)] := by
  sorry

/-- **Section 2** (`s2:compare`). Let the sample without stages have the sampling fraction
`f = 1 - (1 - p) ^ 2`, so that its expected size `N f` is the maximum expected number of individuals
interviewed in the one stage sample. The variance of `M̂₁₁` is `M₁₁ (1 - f) / f`; the difference of the
variances of `M*₁₁` and `M̂₁₁` is `M₁₁ (1 - f) / f ^ 2`, their relative difference is `1 / f`, and the ratio of
the second to the first is `f / (1 + f)`. -/
theorem compare_with_no_stage {f : I} (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1)
    (hf : (f : ℝ) = 1 - (1 - (p : ℝ)) ^ 2) :
    ∫ S, (S.ncard : ℝ) ∂setBer((Set.univ : Set V), f) = Fintype.card V * f ∧
    Var[Mhat p P; setBer(Set.univ, p)] = P.numRelationships 1 2 * (1 - f) / f ∧
    Var[fun S => (P.observed 1 2 0 S 2 : ℝ) / f ^ 2; setBer(Set.univ, f)] -
        Var[Mhat p P; setBer(Set.univ, p)] = P.numRelationships 1 2 * (1 - f) / f ^ 2 ∧
    (1 ≤ P.numRelationships 1 2 →
      (Var[fun S => (P.observed 1 2 0 S 2 : ℝ) / f ^ 2; setBer(Set.univ, f)] -
          Var[Mhat p P; setBer(Set.univ, p)]) / Var[Mhat p P; setBer(Set.univ, p)] = 1 / f ∧
      Var[Mhat p P; setBer(Set.univ, p)] /
          Var[fun S => (P.observed 1 2 0 S 2 : ℝ) / f ^ 2; setBer(Set.univ, f)] = f / (1 + f)) := by
  sorry

/-- **Sections 1 and 2** (`s1:twice`). The variance of the estimator in the sample without stages is at least
twice as large as in the one stage sample. The latter is preferable when `f < 1`. -/
theorem two_mul_variance_le {f : I} (hp0 : (0 : ℝ) < p) (hf : (f : ℝ) = 1 - (1 - (p : ℝ)) ^ 2) :
    2 * Var[Mhat p P; setBer(Set.univ, p)] ≤
      Var[fun S => (P.observed 1 2 0 S 2 : ℝ) / f ^ 2; setBer(Set.univ, f)] ∧
    ((f : ℝ) < 1 → 1 ≤ P.numRelationships 1 2 →
      Var[Mhat p P; setBer(Set.univ, p)] <
        Var[fun S => (P.observed 1 2 0 S 2 : ℝ) / f ^ 2; setBer(Set.univ, f)]) := by
  sorry

end Goodman1961
