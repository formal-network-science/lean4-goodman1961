module

public import Goodman1961.General.OtherSizes
public import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Section 5: relationships in a population with random choices

Each individual names `k` others chosen at random, without replacement. The expected numbers of cliques
and of circular relationships, and of their members, their limits for a large population, and a bound for
the expected number of `s + k` person `s` step `k` direction relationships.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval Filter Topology
open scoped Finset Nat

namespace Goodman1961

variable {V : Type*} [Fintype V] [DecidableEq V] {k s : ℕ}

/-- The naming at random is a probability on the populations as soon as there are `k` other individuals
to name. Under it the individuals name independently, each a set of `k` others chosen uniformly. -/
theorem randomChoices_apply (hk : k < Fintype.card V) :
    IsProbabilityMeasure (randomChoices V k) ∧
      ∀ B : V → Set (Finset V), (randomChoices V k).real {P | ∀ i, P.names i ∈ B i} =
        ∏ i, ({A : Finset V | A ∈ B i ∧ i ∉ A ∧ #A = k}.ncard : ℝ) /
          (Fintype.card V - 1).choose k := by
  sorry

/-- **Section 5** (`s5:cliques`). The expected number of `k + 1` person cliques, in its two forms. -/
theorem integral_cliques (hk : k < Fintype.card V) :
    ∫ P, (P.numRelationships 1 (1 + k) : ℝ) ∂randomChoices V k =
        Fintype.card V * (((Fintype.card V - 1).choose k : ℝ) ^ k)⁻¹ / (k + 1) ∧
      ∫ P, (P.numRelationships 1 (1 + k) : ℝ) ∂randomChoices V k =
        (Fintype.card V).choose (k + 1) * (((Fintype.card V - 1).choose k : ℝ) ^ (k + 1))⁻¹ := by
  sorry

/-- **Section 5** (`s5:clique-members`). The expected number of individuals who are members of
`k + 1` person cliques. -/
theorem integral_clique_members (hk : k < Fintype.card V) :
    ∫ P, (#(Finset.univ.filter fun i : V => ∃ A ∈ P.relationships 1 (1 + k), i ∈ A) : ℝ)
        ∂randomChoices V k =
      Fintype.card V * (((Fintype.card V - 1).choose k : ℝ) ^ k)⁻¹ := by
  sorry

/-- **Section 5** (`s5:circles`). The expected number of `s + 1` person circular relationships, in its three
forms, where `x ^ [s] = x! / (x - s)!`. -/
theorem integral_circles (hs : 1 ≤ s) (hN : 2 ≤ Fintype.card V) :
    ∫ P, (P.numRelationships s (s + 1) : ℝ) ∂randomChoices V 1 =
        Fintype.card V * (((Fintype.card V - 2).descFactorial (s - 1) : ℝ) /
          ((Fintype.card V : ℝ) - 1) ^ s) / (s + 1) ∧
      ∫ P, (P.numRelationships s (s + 1) : ℝ) ∂randomChoices V 1 =
        (Fintype.card V).choose (s + 1) * ((s ! : ℝ) / ((Fintype.card V : ℝ) - 1) ^ (s + 1)) ∧
      ∫ P, (P.numRelationships s (s + 1) : ℝ) ∂randomChoices V 1 =
        ((Fintype.card V).descFactorial (s + 1) : ℝ) /
          (((Fintype.card V : ℝ) - 1) ^ (s + 1) * (s + 1)) := by
  sorry

/-- **Section 5** (`s5:circle-members`). The expected number of individuals who are members of `s + 1` person
circular relationships. -/
theorem integral_circle_members (hs : 1 ≤ s) (hN : 2 ≤ Fintype.card V) :
    ∫ P, (#(Finset.univ.filter fun i : V => ∃ A ∈ P.relationships s (s + 1), i ∈ A) : ℝ)
        ∂randomChoices V 1 =
      ((Fintype.card V).descFactorial (s + 1) : ℝ) / ((Fintype.card V : ℝ) - 1) ^ (s + 1) := by
  sorry

/-- **Section 5** (`s5:limits`). As `N → ∞`, the expected number of `s + 1` person circular relationships
approaches `1 / (s + 1)`, the expected number of `k + 1` person cliques approaches zero when `k > 1`, and the
expected number of two person cliques approaches `1 / 2`. -/
theorem tendsto_integral_circles_cliques :
    (∀ s : ℕ, 1 ≤ s → Tendsto (fun N : ℕ => ∫ P, (P.numRelationships s (s + 1) : ℝ)
        ∂randomChoices (Fin N) 1) atTop (𝓝 (1 / (s + 1)))) ∧
      (∀ k : ℕ, 1 < k → Tendsto (fun N : ℕ => ∫ P, (P.numRelationships 1 (1 + k) : ℝ)
        ∂randomChoices (Fin N) k) atTop (𝓝 0)) ∧
      Tendsto (fun N : ℕ => ∫ P, (P.numRelationships 1 2 : ℝ) ∂randomChoices (Fin N) 1) atTop
        (𝓝 (1 / 2)) := by
  sorry

/-- **Section 5** (`s5:bound`). The expected number of `s + k` person `s` step `k` direction relationships is at
most `C(N, s + k) [C(s + k - 1, k) / C(N - 1, k)] ^ (s + k)`. -/
theorem integral_numRelationships_le (hs : 1 ≤ s) (hk : k < Fintype.card V) :
    ∫ P, (P.numRelationships s (s + k) : ℝ) ∂randomChoices V k ≤
      (Fintype.card V).choose (s + k) *
        (((s + k - 1).choose k : ℝ) / (Fintype.card V - 1).choose k) ^ (s + k) := by
  sorry

/-- **Section 5** (`s5:bound-limit`). When `k > 1`, this bound approaches zero, and so does the expected number
of `s + k` person `s` step `k` direction relationships. -/
theorem tendsto_integral_numRelationships (hs : 1 ≤ s) (hk : 1 < k) :
    Tendsto (fun N : ℕ => (N.choose (s + k) : ℝ) *
        (((s + k - 1).choose k : ℝ) / (N - 1).choose k) ^ (s + k)) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ => ∫ P, (P.numRelationships s (s + k) : ℝ) ∂randomChoices (Fin N) k) atTop
        (𝓝 0) := by
  sorry

end Goodman1961
