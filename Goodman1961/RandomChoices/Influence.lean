module

public import Goodman1961.General.Interviewed
public import Goodman1961.RandomChoices.Relationships

/-!
# Section 5: influence scores in a population with random choices

For an individual, step minus one consists of those who name him, step minus two of the additional
individuals who name one of them, and so on. The expected proportion `Pr_k{i₁, …, i_s}` of the
individuals with given sizes of the steps minus `1, …, s` is computed, and with it the expected proportion
of the population interviewed.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval Filter Topology
open scoped Finset Nat

namespace Goodman1961

variable {V : Type*} [Fintype V] [DecidableEq V] {k s : ℕ} {p : I}

namespace Population

variable (P : Population V k)

/-- The individuals on the steps minus `0, …, t` of `i`, and those on step minus `t`: step minus `t + 1`
consists of the individuals who are on no step so far and name an individual on step minus `t`. -/
def minusSteps (i : V) : ℕ → Finset V × Finset V
  | 0 => ({i}, {i})
  | t + 1 =>
    ((minusSteps i t).1 ∪ Finset.univ.filter fun j =>
        j ∉ (minusSteps i t).1 ∧ ∃ u ∈ (minusSteps i t).2, u ∈ P.names j,
      Finset.univ.filter fun j => j ∉ (minusSteps i t).1 ∧ ∃ u ∈ (minusSteps i t).2, u ∈ P.names j)

/-- The additional individuals on step minus `t` of `i`; `i` himself is on step minus zero. -/
def minusStep (i : V) (t : ℕ) : Finset V := (P.minusSteps i t).2

/-- The proportion `b_k(i₁, …, i_s)` of the individuals whose step minus `t` consists of `i_t` additional
individuals, for `t = 1, …, s`. -/
noncomputable def profileProportion (s : ℕ) (m : Fin s → ℕ) : ℝ :=
  #(Finset.univ.filter fun i : V => ∀ t : Fin s, #(P.minusStep i (t + 1)) = m t) / Fintype.card V

end Population

/-- For `t ≥ 1`, the probability that an individual who is on none of the steps minus `0, …, t` names
nobody on step minus `t`, given that he names nobody on the earlier steps, where `a` is the number of
individuals on the steps minus `1, …, t - 1` and `b` the number on the steps minus `1, …, t`:
`C(N - 2 - b, k) / C(N - 2 - a, k)`. -/
noncomputable def avoidProb (N k a b : ℕ) : ℝ := ((N - 2 - b).choose k : ℝ) / (N - 2 - a).choose k

/-- The paper's `Pr_k{i₁, …, i_s}` for a population of `N` individuals. The factor of `i₁` is the binomial
probability with parameters `N - 1` and `k / (N - 1)`; the factor of `i_{t+1}` is the binomial probability
with parameters `N - 1 - i₁ - ⋯ - i_t` and
`1 - C(N - 2 - i₁ - ⋯ - i_t, k) / C(N - 2 - i₁ - ⋯ - i_{t-1}, k)`. -/
noncomputable def Prk (N k : ℕ) : (s : ℕ) → (Fin s → ℕ) → ℝ
  | 0, _ => 1
  | 1, m => (N - 1).choose (m 0) * ((k : ℝ) / (N - 1)) ^ m 0 *
      (1 - (k : ℝ) / (N - 1)) ^ (N - 1 - m 0)
  | s + 2, m =>
    Prk N k (s + 1) (fun t => m t.castSucc) *
      ((N - 1 - ∑ t : Fin (s + 1), m t.castSucc).choose (m (Fin.last (s + 1))) *
        (1 - avoidProb N k (∑ t : Fin s, m t.castSucc.castSucc) (∑ t : Fin (s + 1), m t.castSucc)) ^
          m (Fin.last (s + 1)) *
        avoidProb N k (∑ t : Fin s, m t.castSucc.castSucc) (∑ t : Fin (s + 1), m t.castSucc) ^
          (N - 1 - ∑ t : Fin (s + 2), m t))

/-- **Section 5** (`s5:b1`). When each individual names `k` others at random, the expected proportion of the
individuals who are named by `i` different individuals is the binomial probability `Pr_{1k}{i}` with
parameters `N - 1` and `k / (N - 1)`. -/
theorem integral_influenceProportion_one (hk : k < Fintype.card V) (hN : 2 ≤ Fintype.card V) (i : ℕ) :
    ∫ P, P.influenceProportion 1 i ∂randomChoices V k =
      (Fintype.card V - 1).choose i * ((k : ℝ) / (Fintype.card V - 1)) ^ i *
        (1 - (k : ℝ) / (Fintype.card V - 1)) ^ (Fintype.card V - 1 - i) := by
  sorry

/-- **Section 5** (`s5:prop1`). The expected proportion of the population interviewed when a one stage `k`
name snowball sample is drawn, in its four forms. -/
theorem integral_proportion_one_stage (hk : k < Fintype.card V) (hN : 2 ≤ Fintype.card V) :
    ∫ P, ∫ S, ((P.interviewed S 1).ncard : ℝ) / Fintype.card V ∂setBer(Set.univ, p)
        ∂randomChoices V k =
      1 - ∑ i ∈ Finset.range (Fintype.card V), (1 - (p : ℝ)) ^ (i + 1) *
        ((Fintype.card V - 1).choose i * ((k : ℝ) / (Fintype.card V - 1)) ^ i *
          (1 - (k : ℝ) / (Fintype.card V - 1)) ^ (Fintype.card V - 1 - i)) ∧
    ∫ P, ∫ S, ((P.interviewed S 1).ncard : ℝ) / Fintype.card V ∂setBer(Set.univ, p)
        ∂randomChoices V k =
      1 - (1 - p) * ((1 - p) * ((k : ℝ) / (Fintype.card V - 1)) + 1 -
        (k : ℝ) / (Fintype.card V - 1)) ^ (Fintype.card V - 1) ∧
    ∫ P, ∫ S, ((P.interviewed S 1).ncard : ℝ) / Fintype.card V ∂setBer(Set.univ, p)
        ∂randomChoices V k =
      1 - (1 - p) * (1 - (p : ℝ) * k / (Fintype.card V - 1)) ^ (Fintype.card V - 1) ∧
    ∫ P, ∫ S, ((P.interviewed S 1).ncard : ℝ) / Fintype.card V ∂setBer(Set.univ, p)
        ∂randomChoices V k =
      1 - (1 - p) * ∑ i ∈ Finset.range (Fintype.card V),
        (1 - (k : ℝ) / (Fintype.card V - 1)) ^ i * (Fintype.card V - 1).choose i * (p : ℝ) ^ i *
          (1 - p) ^ (Fintype.card V - 1 - i) := by
  sorry

/-- **Section 5** (`s5:sum-profile`). `∑_{i₁ + ⋯ + i_s = i} b_k(i₁, …, i_s) = b_{sk}(i)`: the influence score of
an individual is the number of individuals on his steps minus `1, …, s`. -/
theorem sum_profileProportion (P : Population V k) (s i : ℕ) :
    ∑ m ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) i, P.profileProportion s m =
      P.influenceProportion s i := by
  sorry

/-- **Section 5** (`s5:prop`). The expected proportion of the population interviewed when an `s` stage `k` name
snowball sample is drawn is `1 - (1 - p) ∑ (1 - p) ^ (i₁ + ⋯ + i_s) E b_k(i₁, …, i_s)`. The sum is over all
`i₁, …, i_s < N`: the other terms are zero. -/
theorem integral_proportion (hk : k < Fintype.card V) (s : ℕ) :
    ∫ P, ∫ S, ((P.interviewed S s).ncard : ℝ) / Fintype.card V ∂setBer(Set.univ, p)
        ∂randomChoices V k =
      1 - (1 - p) * ∑ m ∈ Fintype.piFinset fun _ : Fin s => Finset.range (Fintype.card V),
        (1 - (p : ℝ)) ^ (∑ t, m t) * ∫ P, P.profileProportion s m ∂randomChoices V k := by
  sorry

/-- **Section 5** (`s5:Pr`). The expected value of `b_k(i₁, …, i_s)` is `Pr_k{i₁, …, i_s}`. -/
theorem integral_profileProportion (hk : k < Fintype.card V) (hN : 2 ≤ Fintype.card V) (s : ℕ)
    (m : Fin s → ℕ) :
    ∫ P, P.profileProportion s m ∂randomChoices V k = Prk (Fintype.card V) k s m := by
  sorry

/-- **Section 5** (`s5:Pr-2`, `s5:Pr-3`). The formulas for `s = 2` and `s = 3`, with the descending factorials
`x ^ [i] = x! / (x - i)!`, for `N` large enough for them to have a meaning. -/
theorem Prk_two_three (N k i₁ i₂ i₃ : ℕ) (hN : 2 + k + i₁ + i₂ ≤ N) :
    Prk N k 2 ![i₁, i₂] = Prk N k 1 ![i₁] * (N - 1 - i₁).choose i₂ *
        (1 - ((N - 2 - k).descFactorial i₁ : ℝ) / (N - 2).descFactorial i₁) ^ i₂ *
        (((N - 2 - k).descFactorial i₁ : ℝ) / (N - 2).descFactorial i₁) ^ (N - 1 - i₁ - i₂) ∧
      Prk N k 3 ![i₁, i₂, i₃] = Prk N k 2 ![i₁, i₂] * (N - 1 - i₁ - i₂).choose i₃ *
        (1 - ((N - 2 - i₁ - k).descFactorial i₂ : ℝ) / (N - 2 - i₁).descFactorial i₂) ^ i₃ *
        (((N - 2 - i₁ - k).descFactorial i₂ : ℝ) / (N - 2 - i₁).descFactorial i₂) ^
          (N - 1 - i₁ - i₂ - i₃) := by
  sorry

end Goodman1961
