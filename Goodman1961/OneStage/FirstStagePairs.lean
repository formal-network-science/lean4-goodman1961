module

public import Goodman1961.OneStage.KnownSize

/-!
# Section 2: mutual relationships observed with both individuals in the first stage

The estimator `M̄₁₁` also uses the mutual relationships whose two individuals are both in the first
stage. The mutual relationships are classified by the numbers `i ≤ j` of individuals who name one and
the other of their two individuals and do not enter the relationship. The variance of `M̄₁₁` is at most
that of `M̂₁₁`, and less when some relationship has `i ≥ 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped Finset

namespace Goodman1961

variable {V : Type*} [Fintype V] [DecidableEq V] {p : I} (P : Population V 1)

namespace Population

/-- The individuals outside `A` who name `u`. -/
def outsideNamers (A : Finset V) (u : V) : Finset V := {i | i ∉ A ∧ u ∈ P.names i}

/-- The number `M₁₁ᵢⱼ` of mutual relationships in the population where one of the individuals entering the
relationship is named by `i` individuals who do not enter the relationship and the other by `j`. -/
def pairs (i j : ℕ) : ℕ :=
  #((P.relationships 1 2).filter fun A : Finset V => ∃ u v, u ≠ v ∧ A = {u, v} ∧
    #(P.outsideNamers A u) = i ∧ #(P.outsideNamers A v) = j)

open Classical in
/-- The number `w₁₁.ᵢⱼ` of mutual relationships observed in a one stage sample, where none, one or both of
the individuals are in the sample, and where one of them is named by `i` individuals in the sample who
do not enter the relationship and the other by `j`. -/
noncomputable def observedPairs (S : Set V) (i j : ℕ) : ℕ :=
  #((P.relationships 1 2).filter fun A : Finset V => (A : Set V) ⊆ P.interviewed S 1 ∧
    ∃ u v, u ≠ v ∧ A = {u, v} ∧ ((P.outsideNamers A u : Set V) ∩ S).ncard = i ∧
      ((P.outsideNamers A v : Set V) ∩ S).ncard = j)

/-- `M₁₁ᵢ. = ∑_{j ≥ i} M₁₁ᵢⱼ`. -/
def pairsFrom (i : ℕ) : ℕ := ∑ j ∈ Finset.Icc i (Fintype.card V), P.pairs i j

/-- `M₁₁₊. = ∑_{i ≥ 1} M₁₁ᵢ.`. -/
def pairsPos : ℕ := ∑ i ∈ Finset.Icc 1 (Fintype.card V), P.pairsFrom i

/-- `w₁₁.ᵢ. = ∑_{j ≥ i} w₁₁.ᵢⱼ`. -/
noncomputable def observedPairsFrom (S : Set V) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc i (Fintype.card V), P.observedPairs S i j

/-- `w₁₁.₊. = ∑_{i ≥ 1} w₁₁.ᵢ.`. -/
noncomputable def observedPairsPos (S : Set V) : ℕ :=
  ∑ i ∈ Finset.Icc 1 (Fintype.card V), P.observedPairsFrom S i

end Population

/-- The estimator `M̄₁₁ = w₁₁.₀. / (1 - q ^ 2) + w₁₁.₊.`. -/
noncomputable def Mbar (p : I) (P : Population V 1) (S : Set V) : ℝ :=
  (P.observedPairsFrom S 0 : ℝ) / (1 - (1 - (p : ℝ)) ^ 2) + P.observedPairsPos S

/-- **Section 2** (`s2:wdot`). The number `w₁₁.` of mutual relationships observed, with none, one or both of
the individuals in the sample, is `w₁₁₀ + w₁₁₁ + w₁₁₂`, and it is `∑_{i ≥ 0} w₁₁.ᵢ. = w₁₁.₀. + w₁₁.₊.`. The
relationships counted in `w₁₁.₀.` have one individual or both in the sample. -/
theorem observed_pairs_sum (S : Set V) :
    P.observed 1 2 1 S 0 + P.observed 1 2 1 S 1 + P.observed 1 2 1 S 2 =
        ∑ i ∈ Finset.range (Fintype.card V + 1), P.observedPairsFrom S i ∧
      ∑ i ∈ Finset.range (Fintype.card V + 1), P.observedPairsFrom S i =
        P.observedPairsFrom S 0 + P.observedPairsPos S ∧
      ∀ A ∈ P.relationships 1 2, (A : Set V) ⊆ P.interviewed S 1 →
        (∃ u ∈ A, ((P.outsideNamers A u : Set V) ∩ S).ncard = 0) → 1 ≤ ((A : Set V) ∩ S).ncard := by
  sorry

/-- **Section 2** (`s2:Mdot`). `M₁₁ = ∑_{i ≥ 0} M₁₁ᵢ. = M₁₁₀. + M₁₁₊.`. -/
theorem pairs_sum :
    P.numRelationships 1 2 = ∑ i ∈ Finset.range (Fintype.card V + 1), P.pairsFrom i ∧
      P.numRelationships 1 2 = P.pairsFrom 0 + P.pairsPos := by
  sorry

/-- `M̄₁₁` is determined by the data of a one stage sample. -/
theorem determinedByData_Mbar : Population.DeterminedByData V 1 1 (Mbar (V := V) p) := by
  sorry

/-- **Section 2** (`s2:bar`). The expected values of `w₁₁.₀.` and `w₁₁.₊.`, with `q = 1 - p`. -/
theorem integral_observedPairs :
    ∫ S, (P.observedPairsFrom S 0 : ℝ) ∂setBer(Set.univ, p) =
      (1 - (1 - (p : ℝ)) ^ 2) * ∑ i ∈ Finset.range (Fintype.card V + 1),
        ∑ j ∈ Finset.Icc i (Fintype.card V),
          (P.pairs i j : ℝ) * (1 - (1 - (1 - p) ^ i) * (1 - (1 - p) ^ j)) ∧
    ∫ S, (P.observedPairsPos S : ℝ) ∂setBer(Set.univ, p) =
      ∑ i ∈ Finset.Icc 1 (Fintype.card V), ∑ j ∈ Finset.Icc i (Fintype.card V),
        (P.pairs i j : ℝ) * ((1 - (1 - (p : ℝ)) ^ i) * (1 - (1 - (p : ℝ)) ^ j)) := by
  sorry

/-- **Section 2** (`s2:bar-unbiased`). `M̄₁₁ = w₁₁.₀. / (1 - q ^ 2) + w₁₁.₊.` is an unbiased estimator of
`M₁₁`. -/
theorem integral_Mbar (hp : (0 : ℝ) < p) :
    ∫ S, Mbar p P S ∂setBer(Set.univ, p) = (P.numRelationships 1 2 : ℝ) := by
  sorry

/-- **Section 2** (`s2:bar-moments`). The variances of `w₁₁.₀.` and `w₁₁.₊.` and their covariance. -/
theorem variance_observedPairs :
    Var[fun S => (P.observedPairsFrom S 0 : ℝ); setBer(Set.univ, p)] =
      (1 - (1 - (p : ℝ)) ^ 2) * ∑ i ∈ Finset.range (Fintype.card V + 1),
        ∑ j ∈ Finset.Icc i (Fintype.card V),
          (P.pairs i j : ℝ) * ((1 - (p : ℝ)) ^ i + (1 - (p : ℝ)) ^ j - (1 - (p : ℝ)) ^ (i + j)) *
            (1 - (1 - (1 - (p : ℝ)) ^ 2) *
              ((1 - (p : ℝ)) ^ i + (1 - (p : ℝ)) ^ j - (1 - (p : ℝ)) ^ (i + j))) ∧
    Var[fun S => (P.observedPairsPos S : ℝ); setBer(Set.univ, p)] =
      ∑ i ∈ Finset.Icc 1 (Fintype.card V), ∑ j ∈ Finset.Icc i (Fintype.card V),
        (P.pairs i j : ℝ) * (1 - (1 - (p : ℝ)) ^ i) * (1 - (1 - (p : ℝ)) ^ j) *
          ((1 - (p : ℝ)) ^ i + (1 - (p : ℝ)) ^ j - (1 - (p : ℝ)) ^ (i + j)) ∧
    cov[fun S => (P.observedPairsFrom S 0 : ℝ), fun S => (P.observedPairsPos S : ℝ);
        setBer(Set.univ, p)] =
      -∑ i ∈ Finset.Icc 1 (Fintype.card V), ∑ j ∈ Finset.Icc i (Fintype.card V),
        (P.pairs i j : ℝ) * (1 - (1 - (p : ℝ)) ^ 2) *
          ((1 - (p : ℝ)) ^ i + (1 - (p : ℝ)) ^ j - (1 - (p : ℝ)) ^ (i + j)) *
          (1 - (1 - (p : ℝ)) ^ i) * (1 - (1 - (p : ℝ)) ^ j) := by
  sorry

/-- **Section 2** (`s2:bar-variance`). The variance of `M̄₁₁`, in the paper's four forms. -/
theorem variance_Mbar (hp : (0 : ℝ) < p) :
    Var[Mbar p P; setBer(Set.univ, p)] =
      ∑ i ∈ Finset.range (Fintype.card V + 1), ∑ j ∈ Finset.Icc i (Fintype.card V),
          (P.pairs i j : ℝ) * ((1 - (p : ℝ)) ^ i + (1 - (p : ℝ)) ^ j - (1 - (p : ℝ)) ^ (i + j)) *
            (1 - (1 - (1 - (p : ℝ)) ^ 2) *
              ((1 - (p : ℝ)) ^ i + (1 - (p : ℝ)) ^ j - (1 - (p : ℝ)) ^ (i + j))) /
            (1 - (1 - (p : ℝ)) ^ 2) -
        ∑ i ∈ Finset.Icc 1 (Fintype.card V), ∑ j ∈ Finset.Icc i (Fintype.card V),
          (P.pairs i j : ℝ) * (1 - (1 - (p : ℝ)) ^ i) * (1 - (1 - (p : ℝ)) ^ j) *
            ((1 - (p : ℝ)) ^ i + (1 - (p : ℝ)) ^ j - (1 - (p : ℝ)) ^ (i + j)) ∧
    Var[Mbar p P; setBer(Set.univ, p)] =
      ∑ i ∈ Finset.range (Fintype.card V + 1), ∑ j ∈ Finset.Icc i (Fintype.card V),
        (P.pairs i j : ℝ) * (((1 - (p : ℝ)) ^ i + (1 - (p : ℝ)) ^ j - (1 - (p : ℝ)) ^ (i + j)) *
          (1 - (p : ℝ)) ^ 2 / (1 - (1 - (p : ℝ)) ^ 2)) ∧
    Var[Mbar p P; setBer(Set.univ, p)] =
      ∑ i ∈ Finset.range (Fintype.card V + 1), ∑ j ∈ Finset.Icc i (Fintype.card V),
        (P.pairs i j : ℝ) * (1 - (1 - (1 - (p : ℝ)) ^ i) * (1 - (1 - (p : ℝ)) ^ j)) *
          (1 - (p : ℝ)) ^ 2 / (1 - (1 - (p : ℝ)) ^ 2) ∧
    Var[Mbar p P; setBer(Set.univ, p)] =
      ((P.numRelationships 1 2 : ℝ) -
        ∑ i ∈ Finset.Icc 1 (Fintype.card V), ∑ j ∈ Finset.Icc i (Fintype.card V),
          (P.pairs i j : ℝ) * (1 - (1 - (p : ℝ)) ^ i) * (1 - (1 - (p : ℝ)) ^ j)) *
        (1 - (p : ℝ)) ^ 2 / (1 - (1 - (p : ℝ)) ^ 2) := by
  sorry

/-- **Section 2** (`s2:bar-equal`). If `M₁₁ᵢⱼ = 0` for all `i ≥ 1`, then `M̄₁₁ = M̂₁₁`. -/
theorem Mbar_eq_Mhat (h : ∀ i j, 1 ≤ i → i ≤ j → P.pairs i j = 0) (S : Set V) :
    Mbar p P S = Mhat p P S := by
  sorry

/-- **Section 2** (`s2:bar-1111`). If `M₁₁ᵢⱼ = 0` for all `i ≥ 1` except `M₁₁₁₁`, the variance of `M̄₁₁` is
`(M₁₁ - M₁₁₁₁ p ^ 2) q ^ 2 / (1 - q ^ 2)`, and the ratio of the variances of `M̄₁₁` and `M̂₁₁` is
`1 - p ^ 2 (M₁₁₁₁ / M₁₁)`. The relative decrease in the variance is at most `p ^ 2`, which is attained only
when `M₁₁₁₁ = M₁₁`, that is, when `M₁₁₀. = 0`. -/
theorem variance_Mbar_of_pairs_one_one (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1)
    (h : ∀ i j, 1 ≤ i → i ≤ j → (i, j) ≠ (1, 1) → P.pairs i j = 0) (hM : 1 ≤ P.numRelationships 1 2) :
    Var[Mbar p P; setBer(Set.univ, p)] =
      ((P.numRelationships 1 2 : ℝ) - P.pairs 1 1 * p ^ 2) * (1 - p) ^ 2 / (1 - (1 - p) ^ 2) ∧
    Var[Mbar p P; setBer(Set.univ, p)] / Var[Mhat p P; setBer(Set.univ, p)] =
      1 - p ^ 2 * (P.pairs 1 1 / P.numRelationships 1 2) ∧
    1 - Var[Mbar p P; setBer(Set.univ, p)] / Var[Mhat p P; setBer(Set.univ, p)] ≤ p ^ 2 ∧
    (1 - Var[Mbar p P; setBer(Set.univ, p)] / Var[Mhat p P; setBer(Set.univ, p)] = p ^ 2 ↔
      P.pairs 1 1 = P.numRelationships 1 2) ∧
    (P.pairs 1 1 = P.numRelationships 1 2 ↔ P.pairsFrom 0 = 0) := by
  sorry

/-- **Section 2** (`s2:bar-large`). For some values of the `M₁₁ᵢⱼ`, the relative decrease in the variance is
large: it can be arbitrarily close to one, whatever the sampling fraction. -/
theorem exists_large_decrease (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (Q : Population (Fin N) 1), 1 ≤ Q.numRelationships 1 2 ∧
      1 - ε < 1 - Var[Mbar p Q; setBer(Set.univ, p)] / Var[Mhat p Q; setBer(Set.univ, p)] := by
  sorry

/-- **Section 2** (`s2:bar-le`). The variance of `M̂₁₁` is greater than or equal to that of `M̄₁₁`, and it is
greater whenever `M₁₁ > M₁₁₀.`. -/
theorem variance_Mbar_le (hp : (0 : ℝ) < p) :
    Var[Mbar p P; setBer(Set.univ, p)] ≤ Var[Mhat p P; setBer(Set.univ, p)] ∧
      ((p : ℝ) < 1 → P.pairsFrom 0 < P.numRelationships 1 2 →
        Var[Mbar p P; setBer(Set.univ, p)] < Var[Mhat p P; setBer(Set.univ, p)]) := by
  sorry

/-- **Section 2** (`s2:Mij`). An unbiased estimator for each `M₁₁ᵢⱼ`, `0 ≤ i ≤ j`, can be derived: there is
one that is determined by the data of a one stage sample. The paper states this and does not go into the details. -/
theorem exists_estimator_pairs (hp : (0 : ℝ) < p) {i j : ℕ} (hij : i ≤ j) :
    ∃ F : ∀ N : ℕ, Population (Fin N) 1 → Set (Fin N) → ℝ, ∀ N : ℕ,
      Population.DeterminedByData (Fin N) 1 1 (F N) ∧
        ∀ Q : Population (Fin N) 1,
          ∫ S, F N Q S ∂setBer(Set.univ, p) = (Q.pairs i j : ℝ) := by
  sorry

end Goodman1961
