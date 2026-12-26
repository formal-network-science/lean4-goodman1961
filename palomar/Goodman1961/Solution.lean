module

public import Goodman1961.Introduction
public import Goodman1961.OneStage.Interviewed
public import Goodman1961.OneStage.FirstStagePairs
public import Goodman1961.Circular
public import Goodman1961.General.TwoStages
public import Goodman1961.General.OtherSizes
public import Goodman1961.General.OtherRelationships
public import Goodman1961.RandomChoices.Relationships
public import Goodman1961.RandomChoices.Influence
public import Goodman1961.RandomChoices.Limits
public import Goodman1961.FixedSize

/-! # Goodman 1961: the proofs of the statements of record

Restates each theorem of `Goodman1961.Challenge` word for word, in the namespace
`Goodman1961Challenge`, and proves it from the library. It is the entry point of the library. -/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval Filter Topology Goodman1961
open scoped Finset Nat

namespace Goodman1961Challenge

variable {V : Type*} [Fintype V] [DecidableEq V] {k s : ℕ} {p : I}

/-- The two person one step one direction relationships are the pairs of individuals who would name
each other. -/
theorem mem_relationships_one_two (P : Population V 1) (A : Finset V) :
    A ∈ P.relationships 1 2 ↔ ∃ i j, i ≠ j ∧ A = {i, j} ∧ j ∈ P.names i ∧ i ∈ P.names j := by
  exact Goodman1961.mem_relationships_one_two P

/-- The `1 + k` person one step `k` direction relationships are the cliques of `k + 1` persons. -/
theorem relationships_one_eq_cliques (P : Population V k) (A : Finset V) :
    A ∈ P.relationships 1 (1 + k) ↔ #A = k + 1 ∧ ∀ i ∈ A, P.names i = A.erase i := by
  rw [Goodman1961.relationships_one_eq_cliques P]; simp

/-- The `s + 1` person `s` step one direction relationships are the circular relationships: the
first individual would name the second, the second would name the third, …, and the last would name
the first. -/
theorem relationships_eq_circular (hs : 1 ≤ s) (P : Population V 1) (A : Finset V) :
    A ∈ P.relationships s (s + 1) ↔
      ∃ e : ZMod (s + 1) ↪ V, (∀ i, i ∈ A ↔ ∃ a, e a = i) ∧ ∀ a, e (a + 1) ∈ P.names (e a) := by
  exact (isCircular_iff_mem_relationships P hs A).symm

/-- **Sections 2, 3 and 4.** The number `x_{sk} = w_{s,k,1} + ⋯ + w_{s,k,s+k}` of relationships
observed in an `s` stage sample is binomial with parameters `M_{sk}` and `1 - (1 - p) ^ (s + k)`,
and `x_{sk} / (1 - (1 - p) ^ (s + k))` is an unbiased estimator of `M_{sk}` with variance
`M_{sk} (1 - p) ^ (s + k) / (1 - (1 - p) ^ (s + k))`. -/
theorem estimator (hp : (0 : ℝ) < p) (hs : 1 ≤ s) (P : Population V k) :
    (∃ r : I, (r : ℝ) = 1 - (1 - (p : ℝ)) ^ (s + k) ∧
      HasLaw (fun S => ∑ j ∈ Finset.Icc 1 (s + k), P.observed s (s + k) s S j)
        Bin(P.numRelationships s (s + k), r) setBer(Set.univ, p)) ∧
    ∫ S, (∑ j ∈ Finset.Icc 1 (s + k), (P.observed s (s + k) s S j : ℝ)) /
      (1 - (1 - (p : ℝ)) ^ (s + k))
      ∂setBer(Set.univ, p) = (P.numRelationships s (s + k) : ℝ) ∧
    Var[fun S => (∑ j ∈ Finset.Icc 1 (s + k), (P.observed s (s + k) s S j : ℝ)) /
        (1 - (1 - (p : ℝ)) ^ (s + k)); setBer(Set.univ, p)] =
      P.numRelationships s (s + k) * (1 - (p : ℝ)) ^ (s + k) / (1 - (1 - (p : ℝ)) ^ (s + k)) := by
  have h (S : Set V) : (∑ j ∈ Finset.Icc 1 (s + k), (P.observed s (s + k) s S j : ℝ)) =
      (P.observedAtLeast s (s + k) s 1 S : ℝ) := by
    rw [Population.observedAtLeast, Nat.cast_sum]
  simp_rw [h]
  obtain ⟨r, hr, hlaw, -⟩ := hasLaw_x (p := p) P s
  exact ⟨⟨r, hr, hlaw⟩, integral_Mhat P hp hs, variance_Mhat P hp hs⟩

/-- **Theorem 1**, corrected. If the population characteristics, its size included, are completely
unknown, the estimator `M̂₁₁ = (w₁₁₁ + w₁₁₂) / (p (2 - p))` has minimum variance among all unbiased
estimators of `M₁₁` based on the simplified set of data `(w₁₁₁, w₁₁₂, z₁₁)`, at every population
except those with exactly one mutual relationship and one or two other individuals. -/
theorem theorem1 (hp : (0 : ℝ) < p) (f : ℕ → ℕ → ℕ → ℝ)
    (hf : ∀ (N : ℕ) (Q : Population (Fin N) 1),
      ∫ S, f (Q.observed 1 2 1 S 1) (Q.observed 1 2 1 S 2) (Q.sampledOutside 1 2 S)
        ∂setBer(Set.univ, p) = Q.numRelationships 1 2)
    (P : Population V 1)
    (hP : ¬ (P.numRelationships 1 2 = 1 ∧ (P.numOutside 1 2 = 1 ∨ P.numOutside 1 2 = 2))) :
    Var[fun S => ((P.observed 1 2 1 S 1 : ℝ) + P.observed 1 2 1 S 2) / (p * (2 - p));
        setBer(Set.univ, p)] ≤
      Var[fun S => f (P.observed 1 2 1 S 1) (P.observed 1 2 1 S 2) (P.sampledOutside 1 2 S);
        setBer(Set.univ, p)] := by
  exact Goodman1961.theorem1 P hp hf hP

/-- The exceptions of `theorem1` are necessary: for `T = 1` and for `T = 2`, some estimator based on
the simplified set of data is unbiased for every population and has a smaller variance than `M̂₁₁`
at every population with one mutual relationship and `T` other individuals, and there are such
populations. -/
theorem theorem1_counterexample (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1) (T : ℕ)
    (hT : T = 1 ∨ T = 2) :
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
  exact Goodman1961.theorem1_counterexample hp0 hp1 hT

/-- **Section 4**, corrected: the extension of Theorem 1 to all `s` and `k`. The exceptions are the
populations with exactly one relationship and `T` other individuals, where `1 ≤ T ≤ k`, or
`T = k + 1` when `s = 1`. -/
theorem minimum_variance (hp : (0 : ℝ) < p) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (f : (Finset.Icc 1 (s + k) → ℕ) → ℕ → ℝ)
    (hf : ∀ (N : ℕ) (Q : Population (Fin N) k),
      ∫ S, f (fun j => Q.observed s (s + k) s S j)
        (Q.sampledOutside s (s + k) S) ∂setBer(Set.univ, p) =
        Q.numRelationships s (s + k))
    (P : Population V k)
    (hP : ¬ (P.numRelationships s (s + k) = 1 ∧
      (1 ≤ P.numOutside s (s + k) ∧ P.numOutside s (s + k) ≤ k ∨
        s = 1 ∧ P.numOutside s (s + k) = k + 1))) :
    Var[fun S => (∑ j ∈ Finset.Icc 1 (s + k), (P.observed s (s + k) s S j : ℝ)) /
        (1 - (1 - (p : ℝ)) ^ (s + k)); setBer(Set.univ, p)] ≤
      Var[fun S => f (fun j => P.observed s (s + k) s S j) (P.sampledOutside s (s + k) S);
        setBer(Set.univ, p)] := by
  have h (S : Set V) : (∑ j ∈ Finset.Icc 1 (s + k), (P.observed s (s + k) s S j : ℝ)) =
      (P.observedAtLeast s (s + k) s 1 S : ℝ) := by
    rw [Population.observedAtLeast, Nat.cast_sum]
  simp_rw [h]
  exact variance_Mhat_le P hp hs hk (f := fun y => f y.1 y.2) hf hP

/-- **Theorem 2.** For all `N > 1`, the maximum expected number of individuals interviewed in a one
stage one name sample is `N p (2 - p) = N (1 - (1 - p) ^ 2)`. -/
theorem theorem2 (N : ℕ) (hN : 1 < N) (p : I) :
    IsGreatest {e : ℝ | ∃ P : Population (Fin N) 1,
        e = ∫ S, ((P.interviewed S 1).ncard : ℝ) ∂setBer(Set.univ, p)} (N * p * (2 - p)) ∧
      (N : ℝ) * p * (2 - p) = N * (1 - (1 - (p : ℝ)) ^ 2) := by
  exact ⟨(theorem2_attained hN p).2.2.2, by ring⟩

/-- **Theorem 3.** When `s` and `k` are specified integers, the maximum expected number of
individuals interviewed is `N (1 - (1 - p) ^ (c + 1))`, `c = k + k ^ 2 + ⋯ + k ^ s`, for `N`
sufficiently large. -/
theorem theorem3 (s k : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ p : I,
      IsGreatest {e : ℝ | ∃ P : Population (Fin N) k,
          e = ∫ S, ((P.interviewed S s).ncard : ℝ) ∂setBer(Set.univ, p)}
        (N * (1 - (1 - (p : ℝ)) ^ (geomSum s k + 1))) := by
  exact Goodman1961.theorem3 s k

/-- **Section 5.** The expected number of `k + 1` person cliques when each individual names `k`
others at random. -/
theorem expected_cliques (hk : k < Fintype.card V) :
    ∫ P, (P.numRelationships 1 (1 + k) : ℝ) ∂randomChoices V k =
      (Fintype.card V).choose (k + 1) / ((Fintype.card V - 1).choose k : ℝ) ^ (k + 1) := by
  rw [(integral_cliques hk).2, div_eq_mul_inv]

/-- **Section 5.** The expected number of `s + 1` person circular relationships when each individual
names one other at random. -/
theorem expected_circles (hs : 1 ≤ s) (hN : 2 ≤ Fintype.card V) :
    ∫ P, (P.numRelationships s (s + 1) : ℝ) ∂randomChoices V 1 =
      (Fintype.card V).choose (s + 1) * ((s ! : ℝ) / ((Fintype.card V : ℝ) - 1) ^ (s + 1)) := by
  exact (integral_circles hs hN).2.1

/-- **Section 5.** When each individual names `k` others at random, the proportion of the population
interviewed in an `s` stage `k` name snowball sample converges in probability to `I_s` as `N → ∞`.
-/
theorem proportion_interviewed (k s : ℕ) (p : I) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun N : ℕ => ((randomChoices (Fin N) k).prod setBer((Set.univ : Set (Fin N)), p)).real
      {x | ε ≤ |((x.1.interviewed x.2 s).ncard : ℝ) / N - limitProportion k p s|}) atTop (𝓝 0) := by
  exact proportion_interviewed_tendsto k s p hε

end Goodman1961Challenge
