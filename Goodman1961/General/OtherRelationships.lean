module

public import Goodman1961.General.Estimators

/-!
# Section 4: other kinds of `g` person relationships

A kind of `g` person relationship is a function `R` that gives, for each population, the sets of `g`
individuals that form such a relationship. The paper gives three conditions on `R` and on the data of
the snowball sample under which the number `N_g` of these relationships has an unbiased estimator, and
three ways to weaken them. In each case the estimator is determined by the data.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped Finset

namespace Goodman1961

variable {V : Type*} [Fintype V] [DecidableEq V] {k s g : ℕ} {p : I}

/-- Condition (i): an individual can belong to at most one relationship. -/
def AtMostOne (R : Population V k → Finset (Finset V)) : Prop :=
  ∀ P, ∀ A ∈ R P, ∀ B ∈ R P, ∀ i, i ∈ A → i ∈ B → A = B

/-- Condition (ii): the data of an `s` stage sample determine whether or not any given individual of the
initial sample belongs to a relationship. -/
def MembershipDetermined (s : ℕ) (R : Population V k → Finset (Finset V)) : Prop :=
  ∀ (P P' : Population V k) (S : Set V), (∀ i ∈ P.interviewed S s, P.names i = P'.names i) →
    ∀ i ∈ S, (∃ A ∈ R P, i ∈ A) ↔ ∃ A ∈ R P', i ∈ A

/-- Condition (iii), and its form for `d` individuals: the data of an `s` stage sample determine whether
any set of `d` or more individuals of the initial sample belong to the very same relationship or
not. Condition (iii) is about two individuals; with (ii), it is the case `d = 1` for the relationships
that satisfy (i). -/
def TogetherDetermined (s d : ℕ) (R : Population V k → Finset (Finset V)) : Prop :=
  ∀ (P P' : Population V k) (S : Set V), (∀ i ∈ P.interviewed S s, P.names i = P'.names i) →
    ∀ B : Finset V, (B : Set V) ⊆ S → d ≤ #B → ((∃ A ∈ R P, B ⊆ A) ↔ ∃ A ∈ R P', B ⊆ A)

/-- Condition (iii): the data of an `s` stage sample determine whether any two individuals of the
initial sample belong to the very same relationship or not. -/
def PairsDetermined (s : ℕ) (R : Population V k → Finset (Finset V)) : Prop :=
  ∀ (P P' : Population V k) (S : Set V), (∀ i ∈ P.interviewed S s, P.names i = P'.names i) →
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ((∃ A ∈ R P, i ∈ A ∧ j ∈ A) ↔ ∃ A ∈ R P', i ∈ A ∧ j ∈ A)

/-- The number of relationships with `d` or more individuals in the sample. -/
noncomputable def numAtLeast (R : Population V k → Finset (Finset V)) (d : ℕ) (P : Population V k)
    (S : Set V) : ℕ := by
  classical exact #((R P).filter fun A : Finset V => d ≤ ((A : Set V) ∩ S).ncard)

/-- The number of relationships to which an individual belongs. -/
def numContaining (R : Population V k → Finset (Finset V)) (P : Population V k) (i : V) : ℕ :=
  #((R P).filter fun A => i ∈ A)

/-- **Section 4** (`s4:other`). Under the conditions (i), (ii) and (iii), the number `N_g` of
relationships is estimated as in the preceding cases: the number of relationships with an individual or
more in the sample is determined by the data, and divided by `1 - (1 - p) ^ g` it is an unbiased estimator
of `N_g`, with variance `N_g (1 - p) ^ g / (1 - (1 - p) ^ g)`. -/
theorem other_relationships (hp : (0 : ℝ) < p) (hg : 1 ≤ g) {R : Population V k → Finset (Finset V)}
    (hR : ∀ P, ∀ A ∈ R P, #A = g) (h1 : AtMostOne R) (h2 : MembershipDetermined s R)
    (h3 : PairsDetermined s R) :
    Population.DeterminedByData V k s (numAtLeast R 1) ∧ ∀ P : Population V k,
      ∫ S, (numAtLeast R 1 P S : ℝ) / (1 - (1 - (p : ℝ)) ^ g) ∂setBer(Set.univ, p) = #(R P) ∧
      Var[fun S => (numAtLeast R 1 P S : ℝ) / (1 - (1 - (p : ℝ)) ^ g); setBer(Set.univ, p)] =
        #(R P) * (1 - (p : ℝ)) ^ g / (1 - (1 - (p : ℝ)) ^ g) := by
  sorry

/-- **Section 4** (`s4:other-overlap`). If (i) is not satisfied, but the data also determine the number of
relationships to which each individual of the initial sample belongs, an unbiased estimator of `N_g`
is the sum of these numbers divided by `p g`. -/
theorem other_relationships_overlapping (hp : (0 : ℝ) < p) (hg : 1 ≤ g)
    {R : Population V k → Finset (Finset V)} (hR : ∀ P, ∀ A ∈ R P, #A = g)
    (h : ∀ (P P' : Population V k) (S : Set V), (∀ i ∈ P.interviewed S s, P.names i = P'.names i) →
      ∀ i ∈ S, numContaining R P i = numContaining R P' i) :
    Population.DeterminedByData V k s
        (fun P S => (∑ i ∈ S.toFinite.toFinset, (numContaining R P i : ℝ)) / (p * g)) ∧
      ∀ P : Population V k,
        ∫ S, (∑ i ∈ (S.toFinite.toFinset : Finset V), (numContaining R P i : ℝ)) / (p * g)
          ∂setBer(Set.univ, p) = #(R P) := by
  sorry

/-- **Section 4** (`s4:other-d`). If (ii) and (iii) are not satisfied, but the data determine whether any
set of `d` or more individuals of the initial sample belong to the very same relationship or not,
where `1 ≤ d ≤ g`, an unbiased estimator of `N_g` is the number of relationships with `d` or more
individuals in the sample, divided by the probability that `d` or more of `g` individuals are sampled. -/
theorem other_relationships_of_card (hp : (0 : ℝ) < p) {d : ℕ} (hd : 1 ≤ d) (hdg : d ≤ g)
    {R : Population V k → Finset (Finset V)} (hR : ∀ P, ∀ A ∈ R P, #A = g) (h1 : AtMostOne R)
    (h : TogetherDetermined s d R) :
    Population.DeterminedByData V k s (numAtLeast R d) ∧ ∀ P : Population V k,
      ∫ S, (numAtLeast R d P S : ℝ) / tailProb g d p ∂setBer(Set.univ, p) = #(R P) := by
  sorry

/-- **Section 4** (`s4:other-members`). If (iii) is not satisfied, but (i) and (ii) are, an unbiased
estimator of `N_g` is the number of individuals of the initial sample who belong to a relationship,
divided by `p g`. -/
theorem other_relationships_of_membership (hp : (0 : ℝ) < p) (hg : 1 ≤ g)
    {R : Population V k → Finset (Finset V)} (hR : ∀ P, ∀ A ∈ R P, #A = g) (h1 : AtMostOne R)
    (h2 : MembershipDetermined s R) :
    Population.DeterminedByData V k s (fun P S => {i ∈ S | ∃ A ∈ R P, i ∈ A}.ncard) ∧
      ∀ P : Population V k,
        ∫ S, ({i ∈ S | ∃ A ∈ R P, i ∈ A}.ncard : ℝ) / (p * g) ∂setBer(Set.univ, p) = #(R P) := by
  sorry

end Goodman1961
