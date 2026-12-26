module

public import Goodman1961.General.Estimators
public import Goodman1961.General.Interviewed

/-!
# Section 4: comparison of samples of `s` and of `s - 1` stages

An `s` stage sample with sampling fraction `p` is compared with an `s - 1` stage sample whose sampling
fraction `p'` gives the same maximum expected proportion of the population interviewed:
`(1 - p') ^ (c_{s-1,k} + 1) = (1 - p) ^ (c_{sk} + 1)`. From the second sample, `M_{sk}` is estimated with the
relationships that have `k + 1` or more individuals in the initial sample.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped Finset

namespace Goodman1961

variable {V : Type*} [Fintype V] [DecidableEq V] {k s : ℕ} {p p' : I} (P : Population V k)

/-- The paper's `P_{s-1,k} = ∑_{i=0}^{k} C(s + k, i) p' ^ i (1 - p') ^ (s + k - i)`, where
`p' = p_{s-1,k}`: the probability that at most `k` of the `s + k` individuals of a relationship are in the
sample. -/
noncomputable def missProb (s k : ℕ) (p' : I) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), ((s + k).choose i : ℝ) * (p' : ℝ) ^ i * (1 - p') ^ (s + k - i)

/-- The paper's exponent `g_{sk} = (s + k) (c_{s-1,k} + 1) / (c_{sk} + 1)`. -/
noncomputable def compExponent (s k : ℕ) : ℝ :=
  (s + k : ℕ) * ((geomSum (s - 1) k : ℝ) + 1) / ((geomSum s k : ℝ) + 1)

/-- **Section 4** (`s4:fraction`). The sampling fraction of the `s - 1` stage sample with the maximum
expected proportion `f` is `p' = 1 - (1 - f) ^ (1 / (c_{s-1,k} + 1))`. Both samples have the maximum
expected proportion `f` exactly when `(1 - p') ^ (c_{s-1,k} + 1) = (1 - p) ^ (c_{sk} + 1)`. -/
theorem fraction_iff {f : ℝ} (hf : f = 1 - (1 - (p : ℝ)) ^ (geomSum s k + 1)) :
    ((p' : ℝ) = 1 - (1 - f) ^ (1 / ((geomSum (s - 1) k : ℝ) + 1))) ↔
      (1 - (p' : ℝ)) ^ (geomSum (s - 1) k + 1) = (1 - (p : ℝ)) ^ (geomSum s k + 1) := by
  sorry

/-- **Section 4** (`s4:w`). In an `s - 1` stage sample with sampling fraction `p'`, the number
`w_{sk} = w_{s,k,k+1} + ⋯ + w_{s,k,s+k}` of observed relationships with `k + 1` or more individuals in the
sample has a binomial distribution with expected value `M_{sk} (1 - P_{s-1,k})`. -/
theorem hasLaw_w (hs : 1 ≤ s) :
    ∃ r : I, (r : ℝ) = 1 - missProb s k p' ∧
      HasLaw (P.observedAtLeast s (s + k) (s - 1) (k + 1)) Bin(P.numRelationships s (s + k), r)
        setBer(Set.univ, p') ∧
      ∫ S, (P.observedAtLeast s (s + k) (s - 1) (k + 1) S : ℝ) ∂setBer(Set.univ, p') =
        P.numRelationships s (s + k) * (1 - missProb s k p') := by
  sorry

/-- **Section 4** (`s4:Mstar`). The estimator `M* = w_{sk} / (1 - P_{s-1,k})` of `M_{sk}` from an `s - 1`
stage sample is unbiased, with variance `M_{sk} P_{s-1,k} / (1 - P_{s-1,k})`. -/
theorem integral_variance_Mstar (hp : (0 : ℝ) < p') (hs : 1 ≤ s) :
    ∫ S, (P.observedAtLeast s (s + k) (s - 1) (k + 1) S : ℝ) / (1 - missProb s k p')
        ∂setBer(Set.univ, p') = P.numRelationships s (s + k) ∧
      Var[fun S => (P.observedAtLeast s (s + k) (s - 1) (k + 1) S : ℝ) / (1 - missProb s k p');
          setBer(Set.univ, p')] =
        P.numRelationships s (s + k) * missProb s k p' / (1 - missProb s k p') := by
  sorry

/-- **Section 4** (`s4:Mstar-mvu`). `M*` has minimum variance among the unbiased estimators of `M_{sk}`
based on `(w_{s,k,k+1}, …, w_{s,k,s+k})`, when the population characteristics are unknown. -/
theorem variance_Mstar_le (hp : (0 : ℝ) < p') (hs : 1 ≤ s) (hk : 1 ≤ k)
    {f : (Finset.Icc (k + 1) (s + k) → ℕ) → ℝ}
    (hf : ∀ (N : ℕ) (Q : Population (Fin N) k),
      ∫ S, f (fun j => Q.observed s (s + k) (s - 1) S j) ∂setBer(Set.univ, p') =
        Q.numRelationships s (s + k)) :
    Var[fun S => (P.observedAtLeast s (s + k) (s - 1) (k + 1) S : ℝ) / (1 - missProb s k p');
        setBer(Set.univ, p')] ≤
      Var[fun S => f (fun j => P.observed s (s + k) (s - 1) S j); setBer(Set.univ, p')] := by
  sorry

/-- **Section 4** (`s4:exponents`). The variance of `M̂_{sk}` as a function of the common maximum expected
proportion `f`, with the exponent `e_{sk} = (s + k) / (c_{sk} + 1)`, and as a function of the sampling
fraction `p'` of the `s - 1` stage sample, with the exponent `g_{sk}`. -/
theorem variance_Mhat_eq_rpow (hp : (0 : ℝ) < p) (hs : 1 ≤ s) {f : ℝ}
    (hf : f = 1 - (1 - (p : ℝ)) ^ (geomSum s k + 1))
    (h : (1 - (p' : ℝ)) ^ (geomSum (s - 1) k + 1) = (1 - (p : ℝ)) ^ (geomSum s k + 1)) :
    Var[fun S => (P.observedAtLeast s (s + k) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + k));
        setBer(Set.univ, p)] =
      P.numRelationships s (s + k) * (1 - f) ^ ((s + k : ℕ) / ((geomSum s k : ℝ) + 1)) /
        (1 - (1 - f) ^ ((s + k : ℕ) / ((geomSum s k : ℝ) + 1))) ∧
    Var[fun S => (P.observedAtLeast s (s + k) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + k));
        setBer(Set.univ, p)] =
      P.numRelationships s (s + k) * (1 - (p' : ℝ)) ^ compExponent s k /
        (1 - (1 - (p' : ℝ)) ^ compExponent s k) := by
  sorry

/-- **Section 4** (`s4:difference`). The difference of the variances of `M*` and `M̂`, in its two
forms. -/
theorem variance_Mstar_sub_variance_Mhat (hp : (0 : ℝ) < p) (hp' : (0 : ℝ) < p') (hs : 1 ≤ s)
    (h : (1 - (p' : ℝ)) ^ (geomSum (s - 1) k + 1) = (1 - (p : ℝ)) ^ (geomSum s k + 1)) :
    Var[fun S => (P.observedAtLeast s (s + k) (s - 1) (k + 1) S : ℝ) / (1 - missProb s k p');
          setBer(Set.univ, p')] -
        Var[fun S => (P.observedAtLeast s (s + k) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + k));
          setBer(Set.univ, p)] =
      P.numRelationships s (s + k) * (missProb s k p' / (1 - missProb s k p') -
        (1 - (p' : ℝ)) ^ compExponent s k / (1 - (1 - (p' : ℝ)) ^ compExponent s k)) ∧
    Var[fun S => (P.observedAtLeast s (s + k) (s - 1) (k + 1) S : ℝ) / (1 - missProb s k p');
          setBer(Set.univ, p')] -
        Var[fun S => (P.observedAtLeast s (s + k) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + k));
          setBer(Set.univ, p)] =
      P.numRelationships s (s + k) * (missProb s k p' - (1 - (p' : ℝ)) ^ compExponent s k) /
        ((1 - missProb s k p') * (1 - (1 - (p' : ℝ)) ^ compExponent s k)) := by
  sorry

/-- **Section 4** (`s4:s1-inequality`). The inequality from which the paper derives the case `s = 1`,
where the sampling fraction `p'` of the sample without stages is less than one. -/
theorem one_stage_inequality (hk : 1 ≤ k) (hp0 : (0 : ℝ) < p') (hp1 : (p' : ℝ) < 1) :
    (∑ i ∈ Finset.range (k + 1), ((k + 1).choose i : ℝ) * (p' : ℝ) ^ i * (1 - p') ^ (k + 1 - i) -
          (1 - p')) / (1 - p') >
        ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (p' : ℝ) ^ i * (1 - p') ^ (k - i) - 1 ∧
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (p' : ℝ) ^ i * (1 - p') ^ (k - i) - 1 = 0 := by
  sorry

/-- **Section 4** (`s4:s1`). For `s = 1`, a one stage sample is preferable to a sample without stages for
the estimation of the number of cliques of `k + 1` persons. -/
theorem variance_Mhat_lt_variance_Mstar_one (hk : 1 ≤ k) (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1)
    (h : 1 - (p' : ℝ) = (1 - (p : ℝ)) ^ (k + 1)) (hM : 1 ≤ P.numRelationships 1 (1 + k)) :
    Var[fun S => (P.observedAtLeast 1 (1 + k) 1 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (1 + k));
        setBer(Set.univ, p)] <
      Var[fun S => (P.observedAtLeast 1 (1 + k) 0 (k + 1) S : ℝ) / (1 - missProb 1 k p');
        setBer(Set.univ, p')] := by
  sorry

/-- **Section 4** (`s4:negative`). It is not always the case that an `s` stage sample is preferable to a
comparable `s - 1` stage sample, except when `k = 1` or `s = 1`: for all `s ≥ 2` and `k ≥ 2`, the
difference of the variances is negative when `p_{s-1,k}` is close enough to one. The paper gives the
example `s = k = 2`. -/
theorem variance_Mstar_lt_variance_Mhat (hs : 2 ≤ s) (hk : 2 ≤ k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p p' : I, (p : ℝ) < 1 → 1 - δ < (p' : ℝ) →
      (1 - (p' : ℝ)) ^ (geomSum (s - 1) k + 1) = (1 - (p : ℝ)) ^ (geomSum s k + 1) →
      ∀ (N : ℕ) (Q : Population (Fin N) k), 1 ≤ Q.numRelationships s (s + k) →
        Var[fun S => (Q.observedAtLeast s (s + k) (s - 1) (k + 1) S : ℝ) / (1 - missProb s k p');
            setBer(Set.univ, p')] <
          Var[fun S => (Q.observedAtLeast s (s + k) s 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ (s + k));
            setBer(Set.univ, p)] := by
  sorry

end Goodman1961
