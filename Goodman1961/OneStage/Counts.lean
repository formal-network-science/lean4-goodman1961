module

public import Goodman1961.General.Estimators

/-!
# Section 2: unbiased linear estimators of the number of mutual relationships

One stage and one name, `s = k = 1`. The number `M₁₁` of mutual relationships is estimated from the
number `y` of individuals in the sample who enter mutual relationships, from the numbers `y₁` and `y₂` of
those whose partner is outside and inside the sample, and from the number `x₁₁ = y₂ / 2 + y₁` of mutual
relationships observed. Among the unbiased linear functions of `y₁` and `y₂`, the last has the smallest
variance.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval Filter Topology
open scoped Finset Nat

namespace Goodman1961

variable {V : Type*} [Fintype V] [DecidableEq V] {p : I} (P : Population V 1)

namespace Population

/-- The number `y` of individuals in the sample who enter mutual relationships. -/
noncomputable def y (S : Set V) : ℕ := {i ∈ S | ∃ A ∈ P.relationships 1 2, i ∈ A}.ncard

/-- The number `y₁` of individuals in the sample who enter mutual relationships with individuals who do
not appear in the sample. -/
noncomputable def y₁ (S : Set V) : ℕ :=
  {i ∈ S | ∃ A ∈ P.relationships 1 2, i ∈ A ∧ ∃ j ∈ A, j ∉ S}.ncard

/-- The number `y₂` of individuals in the sample who enter mutual relationships with other individuals
in the sample. -/
noncomputable def y₂ (S : Set V) : ℕ :=
  {i ∈ S | ∃ A ∈ P.relationships 1 2, i ∈ A ∧ (A : Set V) ⊆ S}.ncard

end Population

/-- The mutual relationships are the pairs of individuals who would name each other. -/
theorem mem_relationships_one_two {A : Finset V} :
    A ∈ P.relationships 1 2 ↔ ∃ i j, i ≠ j ∧ A = {i, j} ∧ j ∈ P.names i ∧ i ∈ P.names j := by
  sorry

/-- **Section 2** (`s2:members`). The number of individuals who enter mutual relationships is `2 M₁₁`, so
`2 M₁₁ + T₁₁ = N`. -/
theorem card_members :
    #(Finset.univ.filter fun i : V => ∃ A ∈ P.relationships 1 2, i ∈ A) = 2 * P.numRelationships 1 2 ∧
      2 * P.numRelationships 1 2 + P.numOutside 1 2 = Fintype.card V := by
  sorry

/-- **Section 2** (`s2:counts`). `y = y₁ + y₂`, and `y₂ / 2 = w₁₁₂` and `y₁ = w₁₁₁` are the numbers of
mutual relationships observed with both individuals and with only one individual in the sample. The
number of mutual relationships observed is `x₁₁ = y₂ / 2 + y₁`. -/
theorem counts (S : Set V) :
    P.y S = P.y₁ S + P.y₂ S ∧ P.y₂ S = 2 * P.observed 1 2 1 S 2 ∧ P.y₁ S = P.observed 1 2 1 S 1 ∧
      P.observedAtLeast 1 2 1 1 S = P.observed 1 2 1 S 2 + P.observed 1 2 1 S 1 := by
  sorry

/-- **Section 2** (`s2:y`). The variable `y` has a binomial distribution with expected value `2 M₁₁ p`,
so `y / (2 p)` is an unbiased estimator of `M₁₁`. -/
theorem hasLaw_y :
    HasLaw P.y Bin(2 * P.numRelationships 1 2, p) setBer(Set.univ, p) ∧
      ∫ S, (P.y S : ℝ) ∂setBer(Set.univ, p) = 2 * P.numRelationships 1 2 * p ∧
      (0 < (p : ℝ) →
        ∫ S, (P.y S : ℝ) / (2 * (p : ℝ)) ∂setBer(Set.univ, p) = (P.numRelationships 1 2 : ℝ)) := by
  sorry

/-- **Section 2** (`s2:y2`). The variable `y₂ / 2` has a binomial distribution with expected value
`M₁₁ p ^ 2`, so `y₂ / (2 p ^ 2)` is an unbiased estimator of `M₁₁`. -/
theorem hasLaw_y₂ :
    (∃ r : I, (r : ℝ) = p ^ 2 ∧
      HasLaw (fun S => P.y₂ S / 2) Bin(P.numRelationships 1 2, r) setBer(Set.univ, p)) ∧
      ∫ S, (P.y₂ S : ℝ) / 2 ∂setBer(Set.univ, p) = P.numRelationships 1 2 * p ^ 2 ∧
      (0 < (p : ℝ) →
        ∫ S, (P.y₂ S : ℝ) / (2 * p ^ 2) ∂setBer(Set.univ, p) = (P.numRelationships 1 2 : ℝ)) := by
  sorry

/-- **Section 2** (`s2:y1`). The variable `y₁` has a binomial distribution with expected value
`M₁₁ 2 p q`, where `q = 1 - p`, so `y₁ / (2 p q)` is an unbiased estimator of `M₁₁`. -/
theorem hasLaw_y₁ :
    (∃ r : I, (r : ℝ) = 2 * p * (1 - p) ∧
      HasLaw P.y₁ Bin(P.numRelationships 1 2, r) setBer(Set.univ, p)) ∧
      ∫ S, (P.y₁ S : ℝ) ∂setBer(Set.univ, p) = P.numRelationships 1 2 * (2 * p * (1 - p)) ∧
      (0 < (p : ℝ) → (p : ℝ) < 1 →
        ∫ S, (P.y₁ S : ℝ) / (2 * p * (1 - p)) ∂setBer(Set.univ, p) = (P.numRelationships 1 2 : ℝ)) := by
  sorry

/-- **Section 2** (`s2:Ey`). `E y = E y₁ + E y₂ = M₁₁ (2 p q + 2 p ^ 2) = 2 M₁₁ p`. -/
theorem integral_y_eq :
    ∫ S, (P.y S : ℝ) ∂setBer(Set.univ, p) =
        ∫ S, (P.y₁ S : ℝ) ∂setBer(Set.univ, p) + ∫ S, (P.y₂ S : ℝ) ∂setBer(Set.univ, p) ∧
      ∫ S, (P.y₁ S : ℝ) ∂setBer(Set.univ, p) + ∫ S, (P.y₂ S : ℝ) ∂setBer(Set.univ, p) =
        P.numRelationships 1 2 * (2 * p * (1 - p) + 2 * p ^ 2) ∧
      P.numRelationships 1 2 * (2 * (p : ℝ) * (1 - p) + 2 * p ^ 2) = 2 * P.numRelationships 1 2 * p := by
  sorry

/-- **Section 2** (`s2:x`). The number `x₁₁` of mutual relationships observed has a binomial distribution
with expected value `M₁₁ (1 - q ^ 2)`, so `M̂₁₁ = x₁₁ / (1 - q ^ 2) = x₁₁ / (p (2 - p))` is an unbiased
estimator of `M₁₁`. -/
theorem hasLaw_x₁₁ :
    (∃ r : I, (r : ℝ) = 1 - (1 - (p : ℝ)) ^ 2 ∧
      HasLaw (P.observedAtLeast 1 2 1 1) Bin(P.numRelationships 1 2, r) setBer(Set.univ, p)) ∧
      ∫ S, (P.observedAtLeast 1 2 1 1 S : ℝ) ∂setBer(Set.univ, p) =
        P.numRelationships 1 2 * (1 - (1 - (p : ℝ)) ^ 2) ∧
      1 - (1 - (p : ℝ)) ^ 2 = p * (2 - p) ∧
      (0 < (p : ℝ) → ∫ S, (P.observedAtLeast 1 2 1 1 S : ℝ) / (p * (2 - p)) ∂setBer(Set.univ, p) =
        (P.numRelationships 1 2 : ℝ)) := by
  sorry

/-- **Section 2** (`s2:zero`). When the observed values of `y₁` and `y₂` are both zero, all four
estimators give zero; in particular if no individual appears in the sample, which has the probability
`q ^ N`. -/
theorem estimators_eq_zero :
    (∀ S : Set V, P.y₁ S = 0 → P.y₂ S = 0 →
      (P.y S : ℝ) / (2 * p) = 0 ∧ (P.y₂ S : ℝ) / (2 * p ^ 2) = 0 ∧
        (P.y₁ S : ℝ) / (2 * p * (1 - p)) = 0 ∧
        (P.observedAtLeast 1 2 1 1 S : ℝ) / (p * (2 - p)) = 0) ∧
      P.y₁ ∅ = 0 ∧ P.y₂ ∅ = 0 ∧
      setBer((Set.univ : Set V), p).real {∅} = (1 - (p : ℝ)) ^ Fintype.card V := by
  sorry

/-- **Section 2** (`s2:zero-limit`). The probability `q ^ N` of an empty sample is very small when `N` is
large. -/
theorem tendsto_empty_sample (hp : (0 : ℝ) < p) :
    Tendsto (fun N : ℕ => setBer((Set.univ : Set (Fin N)), p).real {∅}) atTop (𝓝 0) := by
  sorry

/-- **Section 2** (`s2:linear`). All linear functions of `y₁` and `y₂` that are unbiased estimators of
`M₁₁` are of the form `M̂(A) = A Y₁ + (1 - A) Y₂`, where `Y₁ = y₁ / (2 p q)` and `Y₂ = y₂ / (2 p ^ 2)`. -/
theorem unbiased_linear_iff (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1) (a b c : ℝ) :
    (∀ (N : ℕ) (Q : Population (Fin N) 1),
      ∫ S, (a + b * Q.y₁ S + c * Q.y₂ S) ∂setBer(Set.univ, p) = Q.numRelationships 1 2) ↔
    ∃ A : ℝ, ∀ u v : ℝ,
      a + b * u + c * v = A * (u / (2 * p * (1 - p))) + (1 - A) * (v / (2 * p ^ 2)) := by
  sorry

/-- **Section 2** (`s2:trinomial`). The sampling scheme divides the `M₁₁` pairs into a trinomial with
probabilities `p ^ 2` (both individuals in the sample), `2 p q` (just one in) and `q ^ 2` (neither in):
`y₂ / 2` is the number in the first cell and `y₁` the number in the second. -/
theorem trinomial (a b : ℕ) (hab : a + b ≤ P.numRelationships 1 2) :
    setBer(Set.univ, p).real {S | P.y₂ S = 2 * a ∧ P.y₁ S = b} =
      ((P.numRelationships 1 2)! : ℝ) / (a ! * b ! * (P.numRelationships 1 2 - (a + b))!) *
        ((p : ℝ) ^ 2) ^ a * (2 * p * (1 - p)) ^ b *
        ((1 - (p : ℝ)) ^ 2) ^ (P.numRelationships 1 2 - (a + b)) := by
  sorry

/-- **Section 2** (`s2:moments`). The variances of `Y₁ = y₁ / (2 p q)` and `Y₂ = y₂ / (2 p ^ 2)`, and their
covariance `-M₁₁`. -/
theorem variance_Y (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1) :
    Var[fun S => (P.y₁ S : ℝ) / (2 * p * (1 - p)); setBer(Set.univ, p)] =
        P.numRelationships 1 2 * (1 - 2 * p * (1 - p)) / (2 * p * (1 - p)) ∧
      Var[fun S => (P.y₂ S : ℝ) / (2 * p ^ 2); setBer(Set.univ, p)] =
        P.numRelationships 1 2 * (1 - p ^ 2) / p ^ 2 ∧
      cov[fun S => (P.y₁ S : ℝ) / (2 * p * (1 - p)), fun S => (P.y₂ S : ℝ) / (2 * p ^ 2);
        setBer(Set.univ, p)] = -P.numRelationships 1 2 := by
  sorry

/-- **Section 2** (`s2:varA`). The variance of `M̂(A) = A Y₁ + (1 - A) Y₂`, in its two forms. -/
theorem variance_linear (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1) (A : ℝ) :
    Var[fun S => A * ((P.y₁ S : ℝ) / (2 * p * (1 - p))) + (1 - A) * ((P.y₂ S : ℝ) / (2 * p ^ 2));
        setBer(Set.univ, p)] =
      P.numRelationships 1 2 * (A ^ 2 * ((1 - 2 * p * (1 - p)) / (2 * p * (1 - p))) +
        (1 - A) ^ 2 * ((1 - p ^ 2) / p ^ 2) - 2 * A * (1 - A)) ∧
    P.numRelationships 1 2 * (A ^ 2 * ((1 - 2 * (p : ℝ) * (1 - p)) / (2 * p * (1 - p))) +
        (1 - A) ^ 2 * ((1 - p ^ 2) / p ^ 2) - 2 * A * (1 - A)) =
      P.numRelationships 1 2 * (A ^ 2 * (p + 2 * (1 - p)) - 4 * A * (1 - p) +
        (1 - p ^ 2) * (2 * (1 - p))) / (2 * p ^ 2 * (1 - p)) := by
  sorry

/-- **Section 2** (`s2:minA`). `A = 2 q / (p + 2 q)` minimizes the variance of `M̂(A)`, and it is the only
value that does if there is a mutual relationship. -/
theorem variance_linear_min (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1) (A : ℝ) :
    Var[fun S => 2 * (1 - (p : ℝ)) / (p + 2 * (1 - p)) * ((P.y₁ S : ℝ) / (2 * p * (1 - p))) +
          (1 - 2 * (1 - (p : ℝ)) / (p + 2 * (1 - p))) * ((P.y₂ S : ℝ) / (2 * p ^ 2));
        setBer(Set.univ, p)] ≤
      Var[fun S => A * ((P.y₁ S : ℝ) / (2 * p * (1 - p))) + (1 - A) * ((P.y₂ S : ℝ) / (2 * p ^ 2));
        setBer(Set.univ, p)] ∧
    (1 ≤ P.numRelationships 1 2 → A ≠ 2 * (1 - (p : ℝ)) / (p + 2 * (1 - p)) →
      Var[fun S => 2 * (1 - (p : ℝ)) / (p + 2 * (1 - p)) * ((P.y₁ S : ℝ) / (2 * p * (1 - p))) +
          (1 - 2 * (1 - (p : ℝ)) / (p + 2 * (1 - p))) * ((P.y₂ S : ℝ) / (2 * p ^ 2));
        setBer(Set.univ, p)] <
      Var[fun S => A * ((P.y₁ S : ℝ) / (2 * p * (1 - p))) + (1 - A) * ((P.y₂ S : ℝ) / (2 * p ^ 2));
        setBer(Set.univ, p)]) := by
  sorry

/-- **Section 2** (`s2:Mhat`). The unbiased linear estimator with the smallest variance is
`(Y₁ 2 q + Y₂ p) / (2 q + p) = (y₁ + y₂ / 2) / (p (2 - p)) = x₁₁ / (p (2 - p)) = M̂₁₁`, and its variance is
`M₁₁ q ^ 2 / (p (2 - p)) = M₁₁ q ^ 2 / (1 - q ^ 2)`. -/
theorem linear_min_eq_Mhat (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1) :
    (∀ S : Set V,
      2 * (1 - (p : ℝ)) / (p + 2 * (1 - p)) * ((P.y₁ S : ℝ) / (2 * p * (1 - p))) +
          (1 - 2 * (1 - (p : ℝ)) / (p + 2 * (1 - p))) * ((P.y₂ S : ℝ) / (2 * p ^ 2)) =
        (P.y₁ S + P.y₂ S / 2) / (p * (2 - p)) ∧
      ((P.y₁ S : ℝ) + P.y₂ S / 2) / (p * (2 - p)) =
        (P.observedAtLeast 1 2 1 1 S : ℝ) / (p * (2 - p))) ∧
    Var[fun S => (P.observedAtLeast 1 2 1 1 S : ℝ) / (p * (2 - p)); setBer(Set.univ, p)] =
      P.numRelationships 1 2 * (1 - p) ^ 2 / (p * (2 - p)) ∧
    P.numRelationships 1 2 * (1 - (p : ℝ)) ^ 2 / (p * (2 - p)) =
      P.numRelationships 1 2 * (1 - p) ^ 2 / (1 - (1 - p) ^ 2) := by
  sorry

/-- **Section 2** (`s2:A-q`). For `A = q`, the estimator is `Y₁ q + Y₂ p = (y₁ + y₂) / (2 p) = y / (2 p)`, and
its variance is `M₁₁ q / (2 p)`. -/
theorem linear_q (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1) :
    (∀ S : Set V,
      (1 - (p : ℝ)) * ((P.y₁ S : ℝ) / (2 * p * (1 - p))) + p * ((P.y₂ S : ℝ) / (2 * p ^ 2)) =
        (P.y₁ S + P.y₂ S) / (2 * p) ∧
      ((P.y₁ S : ℝ) + P.y₂ S) / (2 * p) = P.y S / (2 * p)) ∧
    Var[fun S => (P.y S : ℝ) / (2 * p); setBer(Set.univ, p)] =
      P.numRelationships 1 2 * (1 - p) / (2 * p) := by
  sorry

end Goodman1961
