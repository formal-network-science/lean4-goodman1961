module

public import Goodman1961.Simplified

/-!
# Section 4: estimation of the number of `s + k` person `s` step `k` direction relationships

The estimator `x / (1 - (1 - p) ^ (s + k))` of `M` from an `s` stage `k` name snowball sample, and the
estimator based on the relationships with `d` or more individuals in the initial sample, which serves
for samples of fewer stages. Sections 2 and 3 are the cases `s = k = 1` and `k = 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped Finset

namespace Goodman1961

variable {V : Type*} [Fintype V] [DecidableEq V] {k s g t : ℕ} {p : I} (P : Population V k)

/-- **Section 4** (`s4:cliques`). The `1 + k` person one step `k` direction relationships are the
cliques of `k + 1` persons: the sets of `k + 1` individuals each of whom would name the `k` others. -/
theorem relationships_one_eq_cliques :
    P.relationships 1 (1 + k) =
      Finset.univ.filter fun A : Finset V => #A = k + 1 ∧ ∀ i ∈ A, P.names i = A.erase i := by
  sorry

/-- **Section 4** (`s4:detect`). If one individual or more of an `s + k` person `s` step `k` direction
relationship is in the sample, the relationship is detected in an `s` stage `k` name snowball sample;
if `k + 1` individuals or more are, it is detected in an `s - 1` stage sample. -/
theorem detected {A : Finset V} (hA : A ∈ P.relationships s (s + k)) (hs : 1 ≤ s) (S : Set V) :
    (1 ≤ ((A : Set V) ∩ S).ncard → (A : Set V) ⊆ P.interviewed S s) ∧
      (k + 1 ≤ ((A : Set V) ∩ S).ncard → (A : Set V) ⊆ P.interviewed S (s - 1)) := by
  sorry

/-- **Section 4** (`s4:detect-first`). When an individual of a relationship is in the sample, he and
the `k` individuals whom he names are in the sample or in the first stage. -/
theorem names_subset_interviewed_one {i : V} {S : Set V} (hi : i ∈ S) :
    insert i (P.names i) ⊆ (P.interviewed S 1).toFinite.toFinset ∧ #(insert i (P.names i)) = k + 1 := by
  sorry

/-- **Section 4** (`s4:observed`). The simplified set of data
`(w_{s,k,1}, …, w_{s,k,s+k}, z_{sk})` is determined by the data of an `s` stage sample, and
`(w_{s,k,k+1}, …, w_{s,k,s+k})` by those of an `s - 1` stage sample. -/
theorem determinedByData_simplified (s : ℕ) :
    Population.DeterminedByData V k s (fun P => P.simplified s (s + k) s 1) ∧
      Population.DeterminedByData V k (s - 1)
        (fun P S (j : Finset.Icc (k + 1) (s + k)) => P.observed s (s + k) (s - 1) S j) := by
  sorry

/-- **Section 4** (`s4:x`). The number `x_{sk} = w_{s,k,1} + ⋯ + w_{s,k,s+k}` has a binomial distribution
with expected value `M_{sk} (1 - (1 - p) ^ (s + k))`. -/
theorem hasLaw_x (s : ℕ) :
    ∃ r : I, (r : ℝ) = 1 - (1 - (p : ℝ)) ^ (s + k) ∧
      HasLaw (P.observedAtLeast s (s + k) s 1) Bin(P.numRelationships s (s + k), r)
        setBer(Set.univ, p) ∧
      ∫ S, (P.observedAtLeast s (s + k) s 1 S : ℝ) ∂setBer(Set.univ, p) =
        P.numRelationships s (s + k) * (1 - (1 - (p : ℝ)) ^ (s + k)) := by
  sorry

/-- **Section 4** (`s4:unbiased`). The estimator `x_{sk} / (1 - (1 - p) ^ (s + k))` of `M_{sk}` is
unbiased, whether or not the population size is known. -/
theorem integral_Mhat (hp : (0 : ℝ) < p) (hs : 1 ≤ s) :
    ∫ S, (P.observedAtLeast s (s + k) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + k)) ∂setBer(Set.univ, p) =
      P.numRelationships s (s + k) := by
  sorry

/-- **Section 4** (`s4:var`). The variance of `x_{sk} / (1 - (1 - p) ^ (s + k))`. -/
theorem variance_Mhat (hp : (0 : ℝ) < p) (hs : 1 ≤ s) :
    Var[fun S => (P.observedAtLeast s (s + k) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + k));
        setBer(Set.univ, p)] =
      P.numRelationships s (s + k) * (1 - (p : ℝ)) ^ (s + k) / (1 - (1 - (p : ℝ)) ^ (s + k)) := by
  sorry

/-- **Section 4** (`s4:varhat`). The estimator `M̂ (1 - p) ^ (s + k) / (1 - (1 - p) ^ (s + k))` of the
variance of `M̂` is unbiased. -/
theorem integral_varhat (hp : (0 : ℝ) < p) (hs : 1 ≤ s) :
    ∫ S, (P.observedAtLeast s (s + k) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + k)) *
        (1 - (p : ℝ)) ^ (s + k) / (1 - (1 - (p : ℝ)) ^ (s + k)) ∂setBer(Set.univ, p) =
      Var[fun S => (P.observedAtLeast s (s + k) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + k));
        setBer(Set.univ, p)] := by
  sorry

/-- **Section 4** (`s4:mvu-cartesian`). The argument of Theorem 1 for any `s` and `k`: if `f(w, z)` is
unbiased for `M` under the joint law of the simplified set of data for all the pairs `(M, T)` of the
Cartesian product of `{0, 1, 2, …}` with itself, its variance is no smaller than that of
`x / (1 - (1 - p) ^ (s + k))` for every `(M, T)`. -/
theorem variance_Mhat_le_of_cartesian (hp : (0 : ℝ) < p) (hs : 1 ≤ s)
    {f : (Finset.Icc 1 (s + k) → ℕ) × ℕ → ℝ}
    (hf : ∀ M T : ℕ, ∫ y, f y ∂simplifiedLaw (s + k) 1 p M T = M) (M T : ℕ) :
    Var[fun y => (total y : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + k)); simplifiedLaw (s + k) 1 p M T] ≤
      Var[f; simplifiedLaw (s + k) 1 p M T] := by
  sorry

/-- **Section 4** (`s4:mvu`), corrected. If the characteristics of the population, its size included,
are completely unknown, the estimator `M̂_{sk} = x_{sk} / (1 - (1 - p) ^ (s + k))` has minimum variance
among all unbiased estimators of `M_{sk}` based on the simplified set of data, at every population
except those with exactly one relationship and an exceptional number `T_{sk}` of other individuals:
`1 ≤ T ≤ k`, or `T = k + 1` when `s = 1`.

The paper makes no exception. It uses that `(M, T)` ranges through a Cartesian product, but no
population has `M = 0` and an exceptional `T`; the exceptions are necessary
(`exists_variance_lt_Mhat`). -/
theorem variance_Mhat_le (hp : (0 : ℝ) < p) (hs : 1 ≤ s) (hk : 1 ≤ k)
    {f : (Finset.Icc 1 (s + k) → ℕ) × ℕ → ℝ}
    (hf : ∀ (N : ℕ) (Q : Population (Fin N) k),
      ∫ S, f (Q.simplified s (s + k) s 1 S) ∂setBer(Set.univ, p) = Q.numRelationships s (s + k))
    (hP : ¬ (P.numRelationships s (s + k) = 1 ∧
      Population.Exceptional s k (P.numOutside s (s + k)))) :
    Var[fun S => (P.observedAtLeast s (s + k) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + k));
        setBer(Set.univ, p)] ≤
      Var[fun S => f (P.simplified s (s + k) s 1 S); setBer(Set.univ, p)] := by
  sorry

/-- **Section 4** (`s4:mvu-false`). The exceptions of `variance_Mhat_le` are necessary. For each
exceptional `T` there is an estimator that is unbiased for every population and has a smaller variance
than `M̂_{sk}` at every population with one relationship and `T` other individuals. -/
theorem exists_variance_lt_Mhat (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1) (hs : 1 ≤ s) (hk : 1 ≤ k)
    {T : ℕ} (hT : Population.Exceptional s k T) :
    ∃ f : (Finset.Icc 1 (s + k) → ℕ) × ℕ → ℝ,
      (∀ (N : ℕ) (Q : Population (Fin N) k),
        ∫ S, f (Q.simplified s (s + k) s 1 S) ∂setBer(Set.univ, p) = Q.numRelationships s (s + k)) ∧
      ∀ (N : ℕ) (Q : Population (Fin N) k),
        Q.numRelationships s (s + k) = 1 → Q.numOutside s (s + k) = T →
        Var[fun S => f (Q.simplified s (s + k) s 1 S); setBer(Set.univ, p)] <
          Var[fun S => (Q.observedAtLeast s (s + k) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + k));
            setBer(Set.univ, p)] := by
  sorry

/-- **Section 4** (`s4:var-mvu`), corrected. The estimator `M̂ (1 - p) ^ (s + k) / (1 - (1 - p) ^ (s + k))`
of the variance of `M̂_{sk}` has minimum variance among all unbiased estimators of this variance based
on the simplified set of data, with the exceptions of `variance_Mhat_le`. -/
theorem variance_varhat_le (hp : (0 : ℝ) < p) (hs : 1 ≤ s) (hk : 1 ≤ k)
    {f : (Finset.Icc 1 (s + k) → ℕ) × ℕ → ℝ}
    (hf : ∀ (N : ℕ) (Q : Population (Fin N) k),
      ∫ S, f (Q.simplified s (s + k) s 1 S) ∂setBer(Set.univ, p) =
        Var[fun S => (Q.observedAtLeast s (s + k) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + k));
          setBer(Set.univ, p)])
    (hP : ¬ (P.numRelationships s (s + k) = 1 ∧
      Population.Exceptional s k (P.numOutside s (s + k)))) :
    Var[fun S => (P.observedAtLeast s (s + k) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + k)) *
        (1 - (p : ℝ)) ^ (s + k) / (1 - (1 - (p : ℝ)) ^ (s + k)); setBer(Set.univ, p)] ≤
      Var[fun S => f (P.simplified s (s + k) s 1 S); setBer(Set.univ, p)] := by
  sorry

/-- The estimator based on the numbers `w_j`, `d ≤ j ≤ g`, only: `x / π` has minimum variance among the
unbiased estimators based on them, at every population, where `π` is the probability that `d` or more
of `g = s + k` individuals are in the sample. Without `z`, the equation for `M = 0` holds for every
population. -/
theorem variance_estimator_le_of_counts (hp : (0 : ℝ) < p) (hs : 1 ≤ s) (hk : 1 ≤ k) {d : ℕ}
    (hd : 1 ≤ d) (hdg : d ≤ s + k) (ht : s ≤ t ∨ s + k ≤ d + t) {f : (Finset.Icc d (s + k) → ℕ) → ℝ}
    (hf : ∀ (N : ℕ) (Q : Population (Fin N) k),
      ∫ S, f (fun j => Q.observed s (s + k) t S j) ∂setBer(Set.univ, p) =
        Q.numRelationships s (s + k)) :
    Var[fun S => (P.observedAtLeast s (s + k) t d S : ℝ) / tailProb (s + k) d p;
        setBer(Set.univ, p)] ≤
      Var[fun S => f (fun j => P.observed s (s + k) t S j); setBer(Set.univ, p)] := by
  sorry

/-- **Section 4** (`s4:N-known`). When the population size `N` is known, unbiased estimators can be
based on `(s + k) M + T = N`: the variable `z` is binomial, `z / p` is an unbiased estimator of `T`, and
`(N - z / p) / (s + k)` is an unbiased estimator of `M`, with variance `T (1 - p) / (p (s + k) ^ 2)`; it
is independent of `M̂`. -/
theorem known_size (hp : (0 : ℝ) < p) (hs : 1 ≤ s) :
    (s + k) * P.numRelationships s (s + k) + P.numOutside s (s + k) = Fintype.card V ∧
    HasLaw (P.sampledOutside s (s + k)) Bin(P.numOutside s (s + k), p) setBer(Set.univ, p) ∧
    ∫ S, (P.sampledOutside s (s + k) S : ℝ) / p ∂setBer(Set.univ, p) = P.numOutside s (s + k) ∧
    ∫ S, ((Fintype.card V : ℝ) - P.sampledOutside s (s + k) S / p) / (s + k : ℕ)
        ∂setBer(Set.univ, p) = P.numRelationships s (s + k) ∧
    Var[fun S => ((Fintype.card V : ℝ) - P.sampledOutside s (s + k) S / p) / (s + k : ℕ);
        setBer(Set.univ, p)] =
      P.numOutside s (s + k) * (1 - p) / (p * (s + k : ℕ) ^ 2) ∧
    IndepFun (fun S => (P.observedAtLeast s (s + k) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + k)))
      (fun S => ((Fintype.card V : ℝ) - P.sampledOutside s (s + k) S / p) / (s + k : ℕ))
      setBer(Set.univ, p) := by
  sorry

/-- **Section 4** (`s4:N-known-mvu`). When the population size is known, `M̂_{sk}` and the estimator of its
variance need not have minimum variance: for the populations of `s + k` individuals, `(N - z / p) / (s + k)`
and its multiple are unbiased, based on the simplified set of data, and have a smaller variance at the
population that is one relationship. -/
theorem known_size_not_minimum (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    ∃ f : (Finset.Icc 1 (s + k) → ℕ) × ℕ → ℝ,
      (∀ Q : Population (Fin (s + k)) k,
        ∫ S, f (Q.simplified s (s + k) s 1 S) ∂setBer(Set.univ, p) = Q.numRelationships s (s + k) ∧
        ∫ S, f (Q.simplified s (s + k) s 1 S) * ((1 - (p : ℝ)) ^ (s + k) / (1 - (1 - (p : ℝ)) ^ (s + k)))
          ∂setBer(Set.univ, p) =
          Var[fun S => (Q.observedAtLeast s (s + k) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + k));
            setBer(Set.univ, p)]) ∧
      ∃ Q : Population (Fin (s + k)) k,
        Var[fun S => f (Q.simplified s (s + k) s 1 S); setBer(Set.univ, p)] <
          Var[fun S => (Q.observedAtLeast s (s + k) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + k));
            setBer(Set.univ, p)] ∧
        Var[fun S => f (Q.simplified s (s + k) s 1 S) *
            ((1 - (p : ℝ)) ^ (s + k) / (1 - (1 - (p : ℝ)) ^ (s + k))); setBer(Set.univ, p)] <
          Var[fun S => (Q.observedAtLeast s (s + k) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + k)) *
            (1 - (p : ℝ)) ^ (s + k) / (1 - (1 - (p : ℝ)) ^ (s + k)); setBer(Set.univ, p)] := by
  sorry

end Goodman1961
