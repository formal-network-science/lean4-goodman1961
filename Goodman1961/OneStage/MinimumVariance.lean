module

public import Goodman1961.General.Estimators

/-!
# Section 2: Theorem 1

One stage and one name. The estimator `M̂₁₁ = x₁₁ / (p (2 - p))` and the simplified set of data
`(w₁₁₁, w₁₁₂, z₁₁)`: its joint law, the sufficiency of `(x₁₁, z₁₁)`, the uniqueness of the unbiased
estimator based on `x₁₁`, and the minimum variance of `M̂₁₁`.

The paper's Theorem 1 makes no exception. Its proof uses that `(M₁₁, T₁₁)` ranges through a Cartesian
product, and with this premise the theorem holds (`theorem1_cartesian`). But no population has no mutual
relationship and exactly one or two individuals, so `(0, 1)` and `(0, 2)` are not values of
`(M₁₁, T₁₁)`, and the theorem fails at the populations with one mutual relationship and one or two other
individuals (`theorem1_counterexample`). It holds at all the others (`theorem1`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped Finset Nat

namespace Goodman1961

variable {V : Type*} [Fintype V] [DecidableEq V] {p : I} (P : Population V 1)

/-- **Section 2** (`s2:n`). With `y + z₁₁ = n`, the size of the sample:
`E n = N p = E y + E z₁₁ = 2 M₁₁ p + T₁₁ p`. -/
theorem integral_sample_size :
    ∫ S, (S.ncard : ℝ) ∂setBer((Set.univ : Set V), p) = Fintype.card V * p ∧
      (Fintype.card V : ℝ) * p = 2 * P.numRelationships 1 2 * p + P.numOutside 1 2 * p := by
  sorry

/-- **Section 2** (`s2:joint`). The joint distribution of `w₁₁₁, w₁₁₂, z₁₁` is the product of a trinomial
and a binomial distribution. -/
theorem joint_distribution (a b c : ℕ) (hab : a + b ≤ P.numRelationships 1 2) :
    setBer(Set.univ, p).real
        {S | P.observed 1 2 1 S 1 = a ∧ P.observed 1 2 1 S 2 = b ∧ P.sampledOutside 1 2 S = c} =
      ((p : ℝ) ^ 2) ^ b * (2 * p * (1 - p)) ^ a *
        ((1 - (p : ℝ)) ^ 2) ^ (P.numRelationships 1 2 - (a + b)) * (p : ℝ) ^ c *
        (1 - (p : ℝ)) ^ (P.numOutside 1 2 - c) *
        (((P.numRelationships 1 2)! : ℝ) / (a ! * b ! * (P.numRelationships 1 2 - (a + b))!) *
          (P.numOutside 1 2).choose c) := by
  sorry

/-- **Section 2** (`s2:Pr-x`). The distribution of `x₁₁`. -/
theorem distribution_x₁₁ (a : ℕ) :
    setBer(Set.univ, p).real {S | P.observedAtLeast 1 2 1 1 S = a} =
      ((1 - (p : ℝ)) ^ 2) ^ (P.numRelationships 1 2 - a) * (1 - (1 - (p : ℝ)) ^ 2) ^ a *
        (P.numRelationships 1 2).choose a := by
  sorry

/-- **Section 2** (`s2:cond`). The conditional distribution of `(w₁₁₁, w₁₁₂, z₁₁)` given `x₁₁` and `z₁₁` is
`r ^ w₁₁₂ h ^ w₁₁₁ C(x₁₁, w₁₁₁)`, with `r = p / (2 - p)` and `h = 1 - r`. It depends neither on `M₁₁` nor on
`T₁₁`: `x₁₁` and `z₁₁` are jointly sufficient. -/
theorem conditional_distribution (hp : (0 : ℝ) < p) (a b c : ℕ)
    (h : setBer(Set.univ, p) {S | P.observedAtLeast 1 2 1 1 S = a + b ∧ P.sampledOutside 1 2 S = c} ≠
      0) :
    (ProbabilityTheory.cond setBer(Set.univ, p)
        {S | P.observedAtLeast 1 2 1 1 S = a + b ∧ P.sampledOutside 1 2 S = c}).real
      {S | P.observed 1 2 1 S 1 = a ∧ P.observed 1 2 1 S 2 = b ∧ P.sampledOutside 1 2 S = c} =
      ((p : ℝ) / (2 - p)) ^ b * (1 - (p : ℝ) / (2 - p)) ^ a * (a + b).choose a := by
  sorry

/-- **Equation (1)** (`eq:1`). The joint distribution of `x₁₁` and `z₁₁` is the product of the distribution of
`x₁₁`, which depends on `M₁₁` only, and that of `z₁₁`, which depends on `T₁₁` only. -/
theorem equation1 :
    (∀ a c : ℕ, setBer(Set.univ, p).real
        {S | P.observedAtLeast 1 2 1 1 S = a ∧ P.sampledOutside 1 2 S = c} =
      setBer(Set.univ, p).real {S | P.observedAtLeast 1 2 1 1 S = a} *
        setBer(Set.univ, p).real {S | P.sampledOutside 1 2 S = c}) ∧
    IndepFun (P.observedAtLeast 1 2 1 1) (P.sampledOutside 1 2) setBer(Set.univ, p) := by
  sorry

/-- **Section 2** (`s2:blackwell`). Blackwell's method: to any estimator `M⁺` based on `(x₁₁, z₁₁)` and any
value `T` of `T₁₁` there corresponds an estimator `M⁺⁺` based on `x₁₁` that has at every population with
this `T₁₁` the expected value of `M⁺` and a variance no larger. -/
theorem exists_estimator_of_x₁₁ (hp : (0 : ℝ) < p) (Mplus : ℕ → ℕ → ℝ) (T : ℕ) :
    ∃ Mplusplus : ℕ → ℝ, ∀ (N : ℕ) (Q : Population (Fin N) 1), Q.numOutside 1 2 = T →
      ∫ S, Mplusplus (Q.observedAtLeast 1 2 1 1 S) ∂setBer(Set.univ, p) =
        ∫ S, Mplus (Q.observedAtLeast 1 2 1 1 S) (Q.sampledOutside 1 2 S) ∂setBer(Set.univ, p) ∧
      Var[fun S => Mplusplus (Q.observedAtLeast 1 2 1 1 S); setBer(Set.univ, p)] ≤
        Var[fun S => Mplus (Q.observedAtLeast 1 2 1 1 S) (Q.sampledOutside 1 2 S);
          setBer(Set.univ, p)] := by
  sorry

/-- **Section 2** (`s2:unique`). `M̂₁₁ = x₁₁ / (p (2 - p))` is the only unbiased estimator of `M₁₁` that is based
on `x₁₁`: the equations `∑ g(x₁₁) Pr{x₁₁} = M₁₁` for `M₁₁ = 0, 1, 2, …` define `g` recursively. -/
theorem unique_estimator_of_x₁₁ (hp : (0 : ℝ) < p) (f : ℕ → ℝ) :
    (∀ (N : ℕ) (Q : Population (Fin N) 1),
      ∫ S, f (Q.observedAtLeast 1 2 1 1 S) ∂setBer(Set.univ, p) = Q.numRelationships 1 2) ↔
    ∀ x : ℕ, f x = x / (p * (2 - p)) := by
  sorry

/-- **Section 2** (`s2:unique-xz`), under the premise of the paper: for a parameter `(M, T)` that ranges
through a Cartesian product, `M̂₁₁` is the only function of `(x₁₁, z₁₁)` that is an unbiased estimator of
`M`. -/
theorem unique_estimator_of_x₁₁_z₁₁_cartesian (hp : (0 : ℝ) < p) (f : ℕ → ℕ → ℝ) :
    (∀ M T : ℕ, ∫ y, f (total y) y.2 ∂simplifiedLaw 2 1 p M T = M) ↔
      ∀ x z : ℕ, f x z = x / (p * (2 - p)) := by
  sorry

/-- **Section 2** (`s2:unique-xz-false`). `M̂₁₁` is not the only function of `(x₁₁, z₁₁)` that is an unbiased
estimator of `M₁₁` for every population, because `(M₁₁, T₁₁)` is never `(0, 1)` nor `(0, 2)`. The paper
claims in parentheses that it is. -/
theorem not_unique_estimator_of_x₁₁_z₁₁ (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1) :
    ∃ f : ℕ → ℕ → ℝ,
      (∀ (N : ℕ) (Q : Population (Fin N) 1),
        ∫ S, f (Q.observedAtLeast 1 2 1 1 S) (Q.sampledOutside 1 2 S) ∂setBer(Set.univ, p) =
          Q.numRelationships 1 2) ∧
      ∃ x z : ℕ, f x z ≠ x / (p * (2 - p)) := by
  sorry

/-- **Section 2** (`s2:mvu-w`). `M̂₁₁` has the smallest variance among all functions of `w₁₁₁` and `w₁₁₂` that
are unbiased estimators of `M₁₁`. -/
theorem variance_Mhat_le_of_w (hp : (0 : ℝ) < p) {f : ℕ → ℕ → ℝ}
    (hf : ∀ (N : ℕ) (Q : Population (Fin N) 1),
      ∫ S, f (Q.observed 1 2 1 S 1) (Q.observed 1 2 1 S 2) ∂setBer(Set.univ, p) =
        Q.numRelationships 1 2) :
    Var[fun S => (P.observedAtLeast 1 2 1 1 S : ℝ) / (p * (2 - p)); setBer(Set.univ, p)] ≤
      Var[fun S => f (P.observed 1 2 1 S 1) (P.observed 1 2 1 S 2); setBer(Set.univ, p)] := by
  sorry

/-- **Theorem 1** (`thm:1`), under the premise of the paper's proof: if the parameter `(M, T)` of the joint
law of the simplified set of data ranges through the Cartesian product of `{0, 1, 2, …}` with itself,
`M̂₁₁` has minimum variance among all unbiased estimators of `M` based on these data. -/
theorem theorem1_cartesian (hp : (0 : ℝ) < p) {f : (Finset.Icc 1 2 → ℕ) × ℕ → ℝ}
    (hf : ∀ M T : ℕ, ∫ y, f y ∂simplifiedLaw 2 1 p M T = M) (M T : ℕ) :
    Var[fun y => (total y : ℝ) / (p * (2 - p)); simplifiedLaw 2 1 p M T] ≤
      Var[f; simplifiedLaw 2 1 p M T] := by
  sorry

/-- **Theorem 1** (`thm:1`), corrected. If the population characteristics, its size included, are
completely unknown, the estimator `M̂₁₁` has minimum variance among all unbiased estimators of `M₁₁` based
on the simplified set of data `(w₁₁₁, w₁₁₂, z₁₁)` when `s = k = 1`, at every population except those with
exactly one mutual relationship and one or two other individuals. -/
theorem theorem1 (hp : (0 : ℝ) < p) {f : ℕ → ℕ → ℕ → ℝ}
    (hf : ∀ (N : ℕ) (Q : Population (Fin N) 1),
      ∫ S, f (Q.observed 1 2 1 S 1) (Q.observed 1 2 1 S 2) (Q.sampledOutside 1 2 S)
        ∂setBer(Set.univ, p) = Q.numRelationships 1 2)
    (hP : ¬ (P.numRelationships 1 2 = 1 ∧ (P.numOutside 1 2 = 1 ∨ P.numOutside 1 2 = 2))) :
    Var[fun S => ((P.observed 1 2 1 S 1 : ℝ) + P.observed 1 2 1 S 2) / (p * (2 - p));
        setBer(Set.univ, p)] ≤
      Var[fun S => f (P.observed 1 2 1 S 1) (P.observed 1 2 1 S 2) (P.sampledOutside 1 2 S);
        setBer(Set.univ, p)] := by
  sorry

/-- **Theorem 1** (`thm:1-false`). Theorem 1 fails as stated in the paper: for `T = 1` and for `T = 2` there
is an estimator, based on the simplified set of data and unbiased for every population, that has a
smaller variance than `M̂₁₁` at every population with one mutual relationship and `T` other individuals;
and there are such populations. -/
theorem theorem1_counterexample (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1) {T : ℕ} (hT : T = 1 ∨ T = 2) :
    (∃ f : ℕ → ℕ → ℕ → ℝ,
      (∀ (N : ℕ) (Q : Population (Fin N) 1),
        ∫ S, f (Q.observed 1 2 1 S 1) (Q.observed 1 2 1 S 2) (Q.sampledOutside 1 2 S)
          ∂setBer(Set.univ, p) = Q.numRelationships 1 2) ∧
      ∀ (N : ℕ) (Q : Population (Fin N) 1), Q.numRelationships 1 2 = 1 → Q.numOutside 1 2 = T →
        Var[fun S => f (Q.observed 1 2 1 S 1) (Q.observed 1 2 1 S 2) (Q.sampledOutside 1 2 S);
            setBer(Set.univ, p)] <
          Var[fun S => ((Q.observed 1 2 1 S 1 : ℝ) + Q.observed 1 2 1 S 2) / (p * (2 - p));
            setBer(Set.univ, p)]) ∧
    ∃ (N : ℕ) (Q : Population (Fin N) 1), Q.numRelationships 1 2 = 1 ∧ Q.numOutside 1 2 = T := by
  sorry

end Goodman1961
