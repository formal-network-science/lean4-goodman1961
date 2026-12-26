module

public import Goodman1961.General.Comparison
public import Goodman1961.General.OtherSizes

/-!
# Section 3: circular relationships

The case `k = 1`: each individual would name one other individual. The `s + 1` person `s` step one
direction relationships are the circular relationships, and they are the closed irreducible systems of
`s + 1` individuals. The results of Section 2 extend to them.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped Finset

namespace Goodman1961

variable {V : Type*} [Fintype V] [DecidableEq V] {s t : ℕ} {p p' : I} (P : Population V 1)

/-- The `s + 1` individuals of `A` form a circular relationship: they can be arranged so that the first
would name the second, the second would name the third, …, and the last would name the first. -/
def IsCircular (P : Population V 1) (s : ℕ) (A : Finset V) : Prop :=
  ∃ e : ZMod (s + 1) ↪ V, (∀ i : V, i ∈ A ↔ ∃ a, e a = i) ∧ ∀ a, e (a + 1) ∈ P.names (e a)

/-- The individuals of `A` form a closed system: each of them names an individual of `A`. -/
def IsClosedSystem (P : Population V 1) (A : Finset V) : Prop := ∀ i ∈ A, ∃ j ∈ A, j ∈ P.names i

/-- A system is irreducible when no proper subset of its individuals forms a closed system. -/
def IsIrreducibleSystem (P : Population V 1) (A : Finset V) : Prop :=
  ∀ B ⊂ A, B.Nonempty → ¬ IsClosedSystem P B

/-- **Section 3** (`s3:closed`). The `s + 1` person circular relationships are the closed irreducible
systems of `s + 1` individuals. -/
theorem isCircular_iff_closed (A : Finset V) :
    IsCircular P s A ↔ #A = s + 1 ∧ IsClosedSystem P A ∧ IsIrreducibleSystem P A := by
  sorry

/-- **Section 3** (`s3:direction`). The `s + 1` person circular relationships are the `s + 1` person `s` step
one direction relationships. -/
theorem isCircular_iff_mem_relationships (hs : 1 ≤ s) (A : Finset V) :
    IsCircular P s A ↔ A ∈ P.relationships s (s + 1) := by
  sorry

/-- **Section 3** (`s3:x`). The number `x_{s1} = w_{s,1,1} + ⋯ + w_{s,1,s+1}` of circular relationships
observed in an `s` stage one name sample has a binomial distribution with expected value
`M_{s1} (1 - (1 - p) ^ (s + 1))`. -/
theorem circular_hasLaw_x (s : ℕ) :
    ∃ r : I, (r : ℝ) = 1 - (1 - (p : ℝ)) ^ (s + 1) ∧
      HasLaw (P.observedAtLeast s (s + 1) s 1) Bin(P.numRelationships s (s + 1), r)
        setBer(Set.univ, p) ∧
      ∫ S, (P.observedAtLeast s (s + 1) s 1 S : ℝ) ∂setBer(Set.univ, p) =
        P.numRelationships s (s + 1) * (1 - (1 - (p : ℝ)) ^ (s + 1)) := by
  sorry

/-- **Section 3** (`s3:Mhat`). The estimator `M̂_{s1} = x_{s1} / (1 - (1 - p) ^ (s + 1))` is unbiased, with
variance `M_{s1} (1 - p) ^ (s + 1) / (1 - (1 - p) ^ (s + 1))`, and the estimator
`M̂_{s1} (1 - p) ^ (s + 1) / (1 - (1 - p) ^ (s + 1))` of this variance is unbiased, whether or not the
population size is known. -/
theorem circular_Mhat (hp : (0 : ℝ) < p) (hs : 1 ≤ s) :
    ∫ S, (P.observedAtLeast s (s + 1) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + 1)) ∂setBer(Set.univ, p) =
      P.numRelationships s (s + 1) ∧
    Var[fun S => (P.observedAtLeast s (s + 1) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + 1));
        setBer(Set.univ, p)] =
      P.numRelationships s (s + 1) * (1 - (p : ℝ)) ^ (s + 1) / (1 - (1 - (p : ℝ)) ^ (s + 1)) ∧
    ∫ S, (P.observedAtLeast s (s + 1) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + 1)) *
        (1 - (p : ℝ)) ^ (s + 1) / (1 - (1 - (p : ℝ)) ^ (s + 1)) ∂setBer(Set.univ, p) =
      P.numRelationships s (s + 1) * (1 - (p : ℝ)) ^ (s + 1) / (1 - (1 - (p : ℝ)) ^ (s + 1)) := by
  sorry

/-- **Section 3** (`s3:mvu`), corrected. If the population characteristics, its size included, are
unknown, `M̂_{s1}` has minimum variance among all unbiased estimators of `M_{s1}` based on the simplified
set of data, at every population except those with one relationship and one other individual, or two
when `s = 1` (`variance_Mhat_le`, `exists_variance_lt_Mhat`). -/
theorem circular_variance_Mhat_le (hp : (0 : ℝ) < p) (hs : 1 ≤ s)
    {f : (Finset.Icc 1 (s + 1) → ℕ) × ℕ → ℝ}
    (hf : ∀ (N : ℕ) (Q : Population (Fin N) 1),
      ∫ S, f (Q.simplified s (s + 1) s 1 S) ∂setBer(Set.univ, p) = Q.numRelationships s (s + 1))
    (hP : ¬ (P.numRelationships s (s + 1) = 1 ∧
      (P.numOutside s (s + 1) = 1 ∨ s = 1 ∧ P.numOutside s (s + 1) = 2))) :
    Var[fun S => (P.observedAtLeast s (s + 1) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + 1));
        setBer(Set.univ, p)] ≤
      Var[fun S => f (P.simplified s (s + 1) s 1 S); setBer(Set.univ, p)] := by
  sorry

/-- **Section 3** (`s3:var-mvu`), corrected. The estimator of the variance of `M̂_{s1}` has minimum variance
among all unbiased estimators of this variance based on the simplified set of data, with the exceptions
of `circular_variance_Mhat_le`. -/
theorem circular_variance_varhat_le (hp : (0 : ℝ) < p) (hs : 1 ≤ s)
    {f : (Finset.Icc 1 (s + 1) → ℕ) × ℕ → ℝ}
    (hf : ∀ (N : ℕ) (Q : Population (Fin N) 1),
      ∫ S, f (Q.simplified s (s + 1) s 1 S) ∂setBer(Set.univ, p) =
        Q.numRelationships s (s + 1) * (1 - (p : ℝ)) ^ (s + 1) / (1 - (1 - (p : ℝ)) ^ (s + 1)))
    (hP : ¬ (P.numRelationships s (s + 1) = 1 ∧
      (P.numOutside s (s + 1) = 1 ∨ s = 1 ∧ P.numOutside s (s + 1) = 2))) :
    Var[fun S => (P.observedAtLeast s (s + 1) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + 1)) *
        (1 - (p : ℝ)) ^ (s + 1) / (1 - (1 - (p : ℝ)) ^ (s + 1)); setBer(Set.univ, p)] ≤
      Var[fun S => f (P.simplified s (s + 1) s 1 S); setBer(Set.univ, p)] := by
  sorry

/-- **Section 3** (`s3:N-known`). When the population size `N` is known, `(s + 1) M_{s1} + T_{s1} = N`, the
variable `z_{s1}` is binomial, `z_{s1} / p` is an unbiased estimator of `T_{s1}`, and
`M̃_{s1} = (N - z_{s1} / p) / (s + 1)` is an unbiased estimator of `M_{s1}`, with variance
`T_{s1} (1 - p) / (p (s + 1) ^ 2)` and independent of `M̂_{s1}`. -/
theorem circular_known_size (hp : (0 : ℝ) < p) (hs : 1 ≤ s) :
    (s + 1) * P.numRelationships s (s + 1) + P.numOutside s (s + 1) = Fintype.card V ∧
    HasLaw (P.sampledOutside s (s + 1)) Bin(P.numOutside s (s + 1), p) setBer(Set.univ, p) ∧
    ∫ S, (P.sampledOutside s (s + 1) S : ℝ) / p ∂setBer(Set.univ, p) = P.numOutside s (s + 1) ∧
    ∫ S, ((Fintype.card V : ℝ) - P.sampledOutside s (s + 1) S / p) / (s + 1 : ℕ)
        ∂setBer(Set.univ, p) = P.numRelationships s (s + 1) ∧
    Var[fun S => ((Fintype.card V : ℝ) - P.sampledOutside s (s + 1) S / p) / (s + 1 : ℕ);
        setBer(Set.univ, p)] =
      P.numOutside s (s + 1) * (1 - p) / (p * (s + 1 : ℕ) ^ 2) ∧
    IndepFun (fun S => (P.observedAtLeast s (s + 1) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + 1)))
      (fun S => ((Fintype.card V : ℝ) - P.sampledOutside s (s + 1) S / p) / (s + 1 : ℕ))
      setBer(Set.univ, p) := by
  sorry

/-- **Section 3** (`s3:N-known-mvu`). When the population size is known, `M̂_{s1}` need not have minimum
variance: for the populations of `s + 1` individuals, `M̃_{s1}` has a smaller variance at the population
that is one circular relationship. -/
theorem circular_known_size_not_minimum (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1) (hs : 1 ≤ s) :
    ∃ Q : Population (Fin (s + 1)) 1,
      Var[fun S => (((s + 1 : ℕ) : ℝ) - Q.sampledOutside s (s + 1) S / p) / (s + 1 : ℕ);
          setBer(Set.univ, p)] <
        Var[fun S => (Q.observedAtLeast s (s + 1) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + 1));
          setBer(Set.univ, p)] := by
  sorry

/-- **Section 3** (`s3:interview`). The expected number of individuals interviewed in an `s` stage one
name sample is `N ∑_i [1 - (1 - p) ^ (i + 1)] b_{s1}(i) = N {1 - ∑_i (1 - p) ^ (i + 1) b_{s1}(i)}`; the
proportions `b_{s1}(i)` sum to one and the mean influence score is at most `s`. -/
theorem circular_integral_interviewed [Nonempty V] (s : ℕ) :
    ∫ S, ((P.interviewed S s).ncard : ℝ) ∂setBer(Set.univ, p) =
        Fintype.card V * ∑ i ∈ Finset.range (Fintype.card V),
          (1 - (1 - (p : ℝ)) ^ (i + 1)) * P.influenceProportion s i ∧
      ∫ S, ((P.interviewed S s).ncard : ℝ) ∂setBer(Set.univ, p) =
        Fintype.card V * (1 - ∑ i ∈ Finset.range (Fintype.card V),
          (1 - (p : ℝ)) ^ (i + 1) * P.influenceProportion s i) ∧
      ∑ i ∈ Finset.range (Fintype.card V), P.influenceProportion s i = 1 ∧
      ∑ i ∈ Finset.range (Fintype.card V), i * P.influenceProportion s i ≤ s := by
  sorry

/-- **Section 3** (`s3:max`). For all `N > s`, the maximum expected number of individuals interviewed is
`N (1 - (1 - p) ^ (s + 1))`. It is attained when `b_{s1}(s) = 1`, for example if the individuals of the
population form an `N` person circular relationship. -/
theorem circular_isGreatest (hs : 1 ≤ s) {N : ℕ} (hN : s < N) (p : I) :
    IsGreatest {e : ℝ | ∃ Q : Population (Fin N) 1,
        e = ∫ S, ((Q.interviewed S s).ncard : ℝ) ∂setBer(Set.univ, p)}
      (N * (1 - (1 - (p : ℝ)) ^ (s + 1))) ∧
    (∀ Q : Population (Fin N) 1, Q.influenceProportion s s = 1 →
      ∫ S, ((Q.interviewed S s).ncard : ℝ) ∂setBer(Set.univ, p) =
        N * (1 - (1 - (p : ℝ)) ^ (s + 1))) ∧
    (∀ Q : Population (Fin N) 1, IsCircular Q (N - 1) Finset.univ → Q.influenceProportion s s = 1) ∧
    ∃ Q : Population (Fin N) 1, IsCircular Q (N - 1) Finset.univ := by
  sorry

/-- **Section 3** (`s3:invert`). The value of `p` for which the maximum expected proportion of the
population interviewed is `f`: `p = 1 - (1 - f) ^ (1 / (s + 1))`. -/
theorem circular_eq_one_sub_rpow {p f : ℝ} (hp : p ≤ 1) (s : ℕ) (hf : f = 1 - (1 - p) ^ (s + 1)) :
    p = 1 - (1 - f) ^ (1 / ((s : ℝ) + 1)) := by
  sorry

/-- **Section 3** (`s3:P`). For `k = 1`, `P_{s-1,1} = (1 - p') ^ (s + 1) + (s + 1) (1 - p') ^ s p'`. -/
theorem missProb_one (s : ℕ) (p' : I) :
    missProb s 1 p' = (1 - (p' : ℝ)) ^ (s + 1) + (s + 1) * (1 - (p' : ℝ)) ^ s * p' := by
  sorry

/-- **Section 3** (`s3:Mstar`). From an `s - 1` stage one name sample with sampling fraction `p'`, the
number `w_{s1} = w_{s,1,2} + ⋯ + w_{s,1,s+1}` is binomial with expected value `M_{s1} (1 - P_{s-1,1})`, and
`M*_{s1} = w_{s1} / (1 - P_{s-1,1})` is an unbiased estimator of `M_{s1}` with variance
`M_{s1} P_{s-1,1} / (1 - P_{s-1,1})`. -/
theorem circular_Mstar (hp : (0 : ℝ) < p') (hs : 1 ≤ s) :
    (∃ r : I, (r : ℝ) = 1 - missProb s 1 p' ∧
      HasLaw (P.observedAtLeast s (s + 1) (s - 1) 2) Bin(P.numRelationships s (s + 1), r)
        setBer(Set.univ, p')) ∧
    ∫ S, (P.observedAtLeast s (s + 1) (s - 1) 2 S : ℝ) ∂setBer(Set.univ, p') =
      P.numRelationships s (s + 1) * (1 - missProb s 1 p') ∧
    ∫ S, (P.observedAtLeast s (s + 1) (s - 1) 2 S : ℝ) / (1 - missProb s 1 p') ∂setBer(Set.univ, p') =
      P.numRelationships s (s + 1) ∧
    Var[fun S => (P.observedAtLeast s (s + 1) (s - 1) 2 S : ℝ) / (1 - missProb s 1 p');
        setBer(Set.univ, p')] =
      P.numRelationships s (s + 1) * missProb s 1 p' / (1 - missProb s 1 p') := by
  sorry

/-- **Section 3** (`s3:Mstar-mvu`). `M*_{s1}` has minimum variance among the unbiased estimators of
`M_{s1}` based on `(w_{s,1,2}, …, w_{s,1,s+1})`, when the population characteristics are unknown. -/
theorem circular_variance_Mstar_le (hp : (0 : ℝ) < p') (hs : 1 ≤ s)
    {f : (Finset.Icc 2 (s + 1) → ℕ) → ℝ}
    (hf : ∀ (N : ℕ) (Q : Population (Fin N) 1),
      ∫ S, f (fun j => Q.observed s (s + 1) (s - 1) S j) ∂setBer(Set.univ, p') =
        Q.numRelationships s (s + 1)) :
    Var[fun S => (P.observedAtLeast s (s + 1) (s - 1) 2 S : ℝ) / (1 - missProb s 1 p');
        setBer(Set.univ, p')] ≤
      Var[fun S => f (fun j => P.observed s (s + 1) (s - 1) S j); setBer(Set.univ, p')] := by
  sorry

/-- **Section 3** (`s3:compare`). Comparison of an `s` stage sample and an `s - 1` stage sample with the
same maximum expected proportion of the population interviewed, `(1 - p') ^ s = (1 - p) ^ (s + 1)`: the
relative difference of the variances of `M*` and `M̂` is `s p' / (1 - P_{s-1,1})`, and their ratio is
`(1 - P_{s-1,1}) / (1 + s p' - P_{s-1,1})`. The `s` stage sample is preferable when `p' < 1`. -/
theorem circular_compare (hp0 : (0 : ℝ) < p) (hp1 : (p' : ℝ) < 1) (hs : 1 ≤ s)
    (h : (1 - (p' : ℝ)) ^ s = (1 - (p : ℝ)) ^ (s + 1)) (hM : 1 ≤ P.numRelationships s (s + 1)) :
    (Var[fun S => (P.observedAtLeast s (s + 1) (s - 1) 2 S : ℝ) / (1 - missProb s 1 p');
            setBer(Set.univ, p')] -
          Var[fun S => (P.observedAtLeast s (s + 1) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + 1));
            setBer(Set.univ, p)]) /
        Var[fun S => (P.observedAtLeast s (s + 1) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + 1));
          setBer(Set.univ, p)] =
      s * p' / (1 - missProb s 1 p') ∧
    Var[fun S => (P.observedAtLeast s (s + 1) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + 1));
          setBer(Set.univ, p)] /
        Var[fun S => (P.observedAtLeast s (s + 1) (s - 1) 2 S : ℝ) / (1 - missProb s 1 p');
          setBer(Set.univ, p')] =
      (1 - missProb s 1 p') / (1 + s * p' - missProb s 1 p') ∧
    Var[fun S => (P.observedAtLeast s (s + 1) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + 1));
        setBer(Set.univ, p)] <
      Var[fun S => (P.observedAtLeast s (s + 1) (s - 1) 2 S : ℝ) / (1 - missProb s 1 p');
        setBer(Set.univ, p')] := by
  sorry

/-- **Section 3** (`s3:other-t`). From an `s` stage one name sample one can also estimate the number
`M_{t1}` of `t + 1` person circular relationships: for `t ≤ s`, with those that have an individual in the
initial sample, and for `t > s`, with those that have `t + 1 - s` or more. -/
theorem circular_other_sizes (hp : (0 : ℝ) < p) (s t : ℕ) :
    Population.DeterminedByData V 1 s
      (fun P => P.observedAtLeast t (t + 1) s (if t ≤ s then 1 else t + 1 - s)) ∧
    ∫ S, (P.observedAtLeast t (t + 1) s (if t ≤ s then 1 else t + 1 - s) S : ℝ) /
        tailProb (t + 1) (if t ≤ s then 1 else t + 1 - s) p ∂setBer(Set.univ, p) =
      P.numRelationships t (t + 1) := by
  sorry

end Goodman1961
