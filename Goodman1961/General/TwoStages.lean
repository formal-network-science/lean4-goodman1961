module

public import Goodman1961.General.Estimators

/-!
# Section 4: mutual relationships in a two stage one name sample

The paper's example of information that the estimators for `t < s` do not use: from a two stage one name
sample, mutual relationships are also observed when one of their individuals is in the second stage. If
each individual who enters a mutual relationship is named by exactly two individuals, then each
relationship has exactly two individuals outside it who name one of its members, and it is observed when
one of these four is in the sample.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped Finset

namespace Goodman1961

variable {V : Type*} [Fintype V] [DecidableEq V] {p : I} (P : Population V 1)

open Classical in
/-- The number of mutual relationships observed in a two stage one name sample such that one of their
individuals, or of the individuals who name one of them, is in the initial sample. -/
noncomputable def observedWithNamers (P : Population V 1) (S : Set V) : ℕ :=
  #((P.relationships 1 2).filter fun A : Finset V => (A : Set V) ⊆ P.interviewed S 2 ∧
    ∃ i ∈ S, i ∈ A ∨ ∃ j ∈ A, j ∈ P.names i)

/-- **Section 4** (`s4:two-stage`). Suppose that each individual entering a mutual relationship is named
by exactly two individuals. From a two stage one name sample, the estimator `M̂₁₁`, which uses the first
stage only, is improved upon by the number of the mutual relationships observed with an individual of the
sample among their members and those who name them, divided by `1 - (1 - p) ^ 4`: it is determined by the
data, unbiased, and its variance `M₁₁ (1 - p) ^ 4 / (1 - (1 - p) ^ 4)` is smaller. -/
theorem two_stage_improvement (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1)
    (h : ∀ A ∈ P.relationships 1 2, ∀ i ∈ A, #(Finset.univ.filter fun j => i ∈ P.names j) = 2) :
    Population.DeterminedByData V 1 2 (observedWithNamers (V := V)) ∧
    ∫ S, (observedWithNamers P S : ℝ) / (1 - (1 - (p : ℝ)) ^ 4) ∂setBer(Set.univ, p) =
      (P.numRelationships 1 2 : ℝ) ∧
    Var[fun S => (observedWithNamers P S : ℝ) / (1 - (1 - (p : ℝ)) ^ 4); setBer(Set.univ, p)] =
      P.numRelationships 1 2 * (1 - (p : ℝ)) ^ 4 / (1 - (1 - (p : ℝ)) ^ 4) ∧
    (1 ≤ P.numRelationships 1 2 →
      Var[fun S => (observedWithNamers P S : ℝ) / (1 - (1 - (p : ℝ)) ^ 4); setBer(Set.univ, p)] <
        Var[fun S => (P.observedAtLeast 1 2 1 1 S : ℝ) / (1 - (1 - (p : ℝ)) ^ 2);
          setBer(Set.univ, p)]) := by
  sorry

end Goodman1961
