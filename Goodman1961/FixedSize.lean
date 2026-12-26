module

public import Goodman1961.OneStage.Counts

/-!
# Section 6: an initial sample of fixed size

One stage and one name, `s = k = 1`, with an initial sample of `n` individuals drawn at random without
replacement from the `N` individuals of the population. The expected values of `y`, `y₁`, `y₂` and `x₁₁`, the
variance of `y`, and the approximation of their distributions and moments by those of binomial sampling
when `N` is large.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval Filter Topology
open scoped Finset

namespace Goodman1961

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} {p : I} (P : Population V 1)

/-- The random sample of `n` individuals drawn without replacement: all the sets of `n` individuals are
equally likely. -/
noncomputable def fixedSize (V : Type*) (n : ℕ) : Measure (Set V) := uniformOn {S | S.ncard = n}

/-- **Section 6** (`s6:y`). The variable `y` has a hypergeometric distribution, with expected value
`n 2 M₁₁ / N` and variance `n (2 M₁₁ / N) (1 - 2 M₁₁ / N) (N - n) / (N - 1)`. -/
theorem fixedSize_y (hn : n ≤ Fintype.card V) (hN : 2 ≤ Fintype.card V) :
    (∀ a : ℕ, (fixedSize V n).real {S | P.y S = a} =
      ((2 * P.numRelationships 1 2).choose a : ℝ) *
        (if a ≤ n then ((Fintype.card V - 2 * P.numRelationships 1 2).choose (n - a) : ℝ) else 0) /
        (Fintype.card V).choose n) ∧
    ∫ S, (P.y S : ℝ) ∂fixedSize V n = n * (2 * P.numRelationships 1 2) / Fintype.card V ∧
    Var[fun S => (P.y S : ℝ); fixedSize V n] =
      n * (2 * P.numRelationships 1 2 / Fintype.card V) *
        (1 - 2 * P.numRelationships 1 2 / Fintype.card V) *
        (((Fintype.card V : ℝ) - n) / (Fintype.card V - 1)) := by
  sorry

/-- **Section 6** (`s6:binomial-y`). For binomial sampling, the expected value and the variance of `y` are
`2 M₁₁ p` and `2 M₁₁ p q`. If `n / N = p`, the expected values of the two sampling models are identical. -/
theorem fixedSize_y_binomial (hn : n ≤ Fintype.card V) (hN : 2 ≤ Fintype.card V) :
    ∫ S, (P.y S : ℝ) ∂setBer(Set.univ, p) = 2 * P.numRelationships 1 2 * p ∧
    Var[fun S => (P.y S : ℝ); setBer(Set.univ, p)] = 2 * P.numRelationships 1 2 * p * (1 - p) ∧
    ((n : ℝ) / Fintype.card V = p →
      ∫ S, (P.y S : ℝ) ∂fixedSize V n = ∫ S, (P.y S : ℝ) ∂setBer(Set.univ, p)) := by
  sorry

/-- **Section 6** (`s6:means`). The expected values of `y₁`, `y₂` and `x₁₁`. -/
theorem fixedSize_means (hn : n ≤ Fintype.card V) (hN : 2 ≤ Fintype.card V) :
    ∫ S, (P.y₁ S : ℝ) ∂fixedSize V n = n * (2 * P.numRelationships 1 2 / Fintype.card V) *
        (((Fintype.card V : ℝ) - n) / (Fintype.card V - 1)) ∧
      ∫ S, (P.y₂ S : ℝ) ∂fixedSize V n = n * (2 * P.numRelationships 1 2 / Fintype.card V) *
        (((n : ℝ) - 1) / (Fintype.card V - 1)) ∧
      ∫ S, (P.observedAtLeast 1 2 1 1 S : ℝ) ∂fixedSize V n =
        n * (P.numRelationships 1 2 / Fintype.card V) *
          ((2 * (Fintype.card V : ℝ) - n - 1) / (Fintype.card V - 1)) := by
  sorry

/-- **Section 6** (`s6:limits`). Let the population size `N` tend to infinity, with `n / N → p` (or `n / N = p`)
and `M₁₁` fixed. The expected value of any function of `(w₁₁₁, w₁₁₂) = (y₁, y₂ / 2)` for a sample of `n`
individuals approaches its expected value for binomial sampling. The latter depends on `M₁₁` and `p`
only. -/
theorem fixedSize_tendsto {M : ℕ} {N n : ℕ → ℕ} (Q : ∀ j, Population (Fin (N j)) 1)
    (hM : ∀ j, (Q j).numRelationships 1 2 = M) (hN : Tendsto N atTop atTop) (hn : ∀ j, n j ≤ N j)
    (hp : Tendsto (fun j => (n j : ℝ) / N j) atTop (𝓝 p)) (f : ℕ → ℕ → ℝ) :
    ∃ c : ℝ, (∀ j, ∫ S, f ((Q j).y₁ S) ((Q j).y₂ S) ∂setBer(Set.univ, p) = c) ∧
      Tendsto (fun j => ∫ S, f ((Q j).y₁ S) ((Q j).y₂ S) ∂fixedSize (Fin (N j)) (n j)) atTop (𝓝 c) := by
  sorry

/-- **Section 6** (`s6:limits-explicit`). In the situation of `fixedSize_tendsto`, the variances of `y`, `y₁`, `y₂`
and `x₁₁` approach those of binomial sampling, and so do their probability distributions and all their
moments. -/
theorem fixedSize_tendsto_explicit {M : ℕ} {N n : ℕ → ℕ} (Q : ∀ j, Population (Fin (N j)) 1)
    (hM : ∀ j, (Q j).numRelationships 1 2 = M) (hN : Tendsto N atTop atTop) (hn : ∀ j, n j ≤ N j)
    (hp : Tendsto (fun j => (n j : ℝ) / N j) atTop (𝓝 p))
    (X : ∀ j, Set (Fin (N j)) → ℕ)
    (hX : X = (fun j => (Q j).y) ∨ X = (fun j => (Q j).y₁) ∨ X = (fun j => (Q j).y₂) ∨
      X = fun j => (Q j).observedAtLeast 1 2 1 1) :
    Tendsto (fun j => Var[fun S => (X j S : ℝ); fixedSize (Fin (N j)) (n j)] -
        Var[fun S => (X j S : ℝ); setBer(Set.univ, p)]) atTop (𝓝 0) ∧
      (∀ a : ℕ, Tendsto (fun j => (fixedSize (Fin (N j)) (n j)).real {S | X j S = a} -
        setBer(Set.univ, p).real {S | X j S = a}) atTop (𝓝 0)) ∧
      ∀ r : ℕ, Tendsto (fun j => ∫ S, (X j S : ℝ) ^ r ∂fixedSize (Fin (N j)) (n j) -
        ∫ S, (X j S : ℝ) ^ r ∂setBer(Set.univ, p)) atTop (𝓝 0) := by
  sorry

end Goodman1961
