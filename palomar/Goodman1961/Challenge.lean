module

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.UniformOn
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Goodman 1961: the statements of record

Leo A. Goodman, *Snowball Sampling*, Ann. Math. Statist. 32 (1961), 148–170,
<https://doi.org/10.1214/aoms/1177705148>.

Each individual of a finite population `V` would name `k` different other individuals if asked. In
an `s` stage `k` name snowball sample, the initial sample contains each individual independently
with probability `p` (the law `setBer(Set.univ, p)` of a random subset of `V`), its members are
interviewed, and each of the stages `1, …, s` consists of the individuals who are named in the stage
before and were not interviewed yet. The sample serves to estimate the number `M_{sk}` of `s + k`
person `s` step `k` direction relationships: sets of `s + k` individuals such that, starting with
any of them, `s` steps along the names reach all the others and nobody else. For `k = 1` they are
the circular relationships, for `s = 1` the cliques, and for `s = k = 1` the mutual relationships.

* `mem_relationships_one_two`, `relationships_one_eq_cliques`, `relationships_eq_circular`: what the
  relationships are in these cases.
* `estimator`: the number `x` of relationships that are observed with an individual or more in the
  initial sample is binomial, and `x / (1 - (1 - p) ^ (s + k))` is an unbiased estimator of `M_{sk}`
  with an explicit variance.
* `theorem1`: the paper's Theorem 1, corrected. For `s = k = 1` this estimator has minimum variance
  among all the estimators that are based on the numbers of observed relationships with one and with
  two individuals in the sample and on the number `z` of the other sampled individuals, and that are
  unbiased for every population. The paper states it for every population. It fails at the
  populations with one mutual relationship and one or two other individuals, which are excluded here
  (`theorem1_counterexample`).
* `minimum_variance`: the same for all `s` and `k` (Section 4), with the corresponding exceptions.
* `theorem2`, `theorem3`: the maximum expected number of individuals interviewed is
  `N (1 - (1 - p) ^ 2)` for `s = k = 1` and `N > 1`, and `N (1 - (1 - p) ^ (c + 1))` with
  `c = k + k ^ 2 + ⋯ + k ^ s` in general, for `N` sufficiently large.
* `expected_cliques`, `expected_circles`: the expected numbers of cliques and of circular
  relationships when each individual names `k` others at random (Section 5).
* `proportion_interviewed`: with random choices, the proportion of the population that is
  interviewed converges in probability to `I_s`, where `I_0 = p` and
  `I_s = 1 - (1 - p) exp (-k I_{s-1})` (Section 5).

A population may be empty: in `theorem1` and `minimum_variance` the competing estimators are also
unbiased, that is, have expected value zero, for the population without individuals. If only the
populations with an individual or more were considered, the populations that consist of the
individuals of one relationship (`T = 0`) would be exceptions too. -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS
open MeasureTheory ProbabilityTheory unitInterval
open scoped Finset

namespace Goodman1961

/-- A population in which each individual, if asked, would name `k` different individuals other than
himself. The entry `θ i j` of the paper's matrix is `1` when `j ∈ names i` and `0` otherwise. -/
@[ext]
structure Population (V : Type*) (k : ℕ) where
  /-- The individuals that an individual would name. -/
  names : V → Finset V
  /-- Nobody names himself. -/
  notMem_names : ∀ i, i ∉ names i
  /-- Everybody names `k` different individuals. -/
  card_names : ∀ i, #(names i) = k

/-- Every set of populations is an event. -/
instance {V : Type*} {k : ℕ} : MeasurableSpace (Population V k) := ⊤

namespace Population

variable {V : Type*} {k : ℕ} (P : Population V k)

/-- The state of the snowball sampling procedure after `t` stages, from the initial sample `S`: the
individuals of stage `t`, and all those of the initial sample and of the stages `1, …, t`. Stage
`t + 1` consists of the individuals who were in neither the sample nor an earlier stage and are
named by an individual of stage `t`. -/
def stages (S : Set V) : ℕ → Set V × Set V
  | 0 => (S, S)
  | t + 1 =>
    ({j | j ∉ (stages S t).2 ∧ ∃ i ∈ (stages S t).1, j ∈ P.names i},
      (stages S t).2 ∪ {j | j ∉ (stages S t).2 ∧ ∃ i ∈ (stages S t).1, j ∈ P.names i})

/-- The individuals of stage `t`; stage `0` is the initial sample `S`. -/
def stage (S : Set V) (t : ℕ) : Set V := (P.stages S t).1

/-- The individuals interviewed in an `s` stage `k` name snowball sample with initial sample `S`. -/
def interviewed (S : Set V) (s : ℕ) : Set V := (P.stages S s).2

variable [DecidableEq V]

/-- Starting with the individual `i`, the individuals on step `t`: `i` himself on step `0`, and on
step `t + 1` the individuals named by those on step `t`. -/
def step (i : V) : ℕ → Finset V
  | 0 => {i}
  | t + 1 => (step i t).biUnion P.names

/-- The individuals included when one starts with `i` and goes through steps `1, …, s`. -/
def within (s : ℕ) (i : V) : Finset V := (Finset.range (s + 1)).biUnion (P.step i)

/-- The individuals of `A` form an `s` step `k` direction relationship: starting with any individual
of `A`, steps `1, …, s` include, with him, all the individuals of `A` and no others. -/
def IsRelationship (s : ℕ) (A : Finset V) : Prop := ∀ i ∈ A, P.within s i = A

instance (s : ℕ) (A : Finset V) : Decidable (P.IsRelationship s A) :=
  inferInstanceAs (Decidable (∀ i ∈ A, P.within s i = A))

variable [Fintype V]

/-- The `g` person `s` step `k` direction relationships of the population. -/
def relationships (s g : ℕ) : Finset (Finset V) := {A | #A = g ∧ P.IsRelationship s A}

/-- The number `M_{skg}` of `g` person `s` step `k` direction relationships; `M_{sk}` is the case
`g = s + k`. -/
def numRelationships (s g : ℕ) : ℕ := #(P.relationships s g)

/-- The number `T` of individuals who are in no `g` person `s` step `k` direction relationship. -/
def numOutside (s g : ℕ) : ℕ := #{i : V | ∀ A ∈ P.relationships s g, i ∉ A}

open Classical in
/-- The number `w` of `g` person `s` step `k` direction relationships that are observed in a `t`
stage snowball sample with initial sample `S` (all their individuals are interviewed) and have
exactly `j` individuals in `S`. -/
noncomputable def observed (s g t : ℕ) (S : Set V) (j : ℕ) : ℕ :=
  #((P.relationships s g).filter fun A : Finset V ↦
    (A : Set V) ⊆ P.interviewed S t ∧ ((A : Set V) ∩ S).ncard = j)

/-- The number `z` of individuals of the initial sample `S` who are in no `g` person `s` step `k`
direction relationship. -/
noncomputable def sampledOutside (s g : ℕ) (S : Set V) : ℕ :=
  {i ∈ S | ∀ A ∈ P.relationships s g, i ∉ A}.ncard

/-- The influence score of `i`: the number of different individuals who name him directly or
indirectly, in `s` steps or less. -/
def influence (s : ℕ) (i : V) : ℕ := #{j | j ≠ i ∧ i ∈ P.within s j}

/-- The proportion `b_{sk}(m)` of the individuals whose influence score is `m`. -/
noncomputable def influenceProportion (s m : ℕ) : ℝ :=
  #{i | P.influence s i = m} / Fintype.card V

end Population

/-- The naming in which each individual names `k` others at random, independently: all the
populations on `V` are equally likely. -/
noncomputable def randomChoices (V : Type*) (k : ℕ) : Measure (Population V k) :=
  uniformOn Set.univ

/-- `c_{sk} = k + k² + ⋯ + k^s`. -/
def geomSum (s k : ℕ) : ℕ := ∑ t ∈ Finset.Icc 1 s, k ^ t

/-- The limit `I_s` of the proportion of a large population with random choices that is interviewed
in an `s` stage `k` name snowball sample: `I_0 = p` and `I_s = 1 - (1 - p) exp (-k I_{s-1})`. -/
noncomputable def limitProportion (k : ℕ) (p : I) : ℕ → ℝ
  | 0 => p
  | s + 1 => 1 - (1 - p) * Real.exp (-(k * limitProportion k p s))

end Goodman1961
-- END SHARED DEFINITIONS

open MeasureTheory ProbabilityTheory unitInterval Filter Topology Goodman1961
open scoped Finset Nat

namespace Goodman1961Challenge

variable {V : Type*} [Fintype V] [DecidableEq V] {k s : ℕ} {p : I}

/-- The two person one step one direction relationships are the pairs of individuals who would name
each other. -/
theorem mem_relationships_one_two (P : Population V 1) (A : Finset V) :
    A ∈ P.relationships 1 2 ↔ ∃ i j, i ≠ j ∧ A = {i, j} ∧ j ∈ P.names i ∧ i ∈ P.names j := by
  sorry

/-- The `1 + k` person one step `k` direction relationships are the cliques of `k + 1` persons. -/
theorem relationships_one_eq_cliques (P : Population V k) (A : Finset V) :
    A ∈ P.relationships 1 (1 + k) ↔ #A = k + 1 ∧ ∀ i ∈ A, P.names i = A.erase i := by
  sorry

/-- The `s + 1` person `s` step one direction relationships are the circular relationships: the
first individual would name the second, the second would name the third, …, and the last would name
the first. -/
theorem relationships_eq_circular (hs : 1 ≤ s) (P : Population V 1) (A : Finset V) :
    A ∈ P.relationships s (s + 1) ↔
      ∃ e : ZMod (s + 1) ↪ V, (∀ i, i ∈ A ↔ ∃ a, e a = i) ∧ ∀ a, e (a + 1) ∈ P.names (e a) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

/-- **Theorem 2.** For all `N > 1`, the maximum expected number of individuals interviewed in a one
stage one name sample is `N p (2 - p) = N (1 - (1 - p) ^ 2)`. -/
theorem theorem2 (N : ℕ) (hN : 1 < N) (p : I) :
    IsGreatest {e : ℝ | ∃ P : Population (Fin N) 1,
        e = ∫ S, ((P.interviewed S 1).ncard : ℝ) ∂setBer(Set.univ, p)} (N * p * (2 - p)) ∧
      (N : ℝ) * p * (2 - p) = N * (1 - (1 - (p : ℝ)) ^ 2) := by
  sorry

/-- **Theorem 3.** When `s` and `k` are specified integers, the maximum expected number of
individuals interviewed is `N (1 - (1 - p) ^ (c + 1))`, `c = k + k ^ 2 + ⋯ + k ^ s`, for `N`
sufficiently large. -/
theorem theorem3 (s k : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ p : I,
      IsGreatest {e : ℝ | ∃ P : Population (Fin N) k,
          e = ∫ S, ((P.interviewed S s).ncard : ℝ) ∂setBer(Set.univ, p)}
        (N * (1 - (1 - (p : ℝ)) ^ (geomSum s k + 1))) := by
  sorry

/-- **Section 5.** The expected number of `k + 1` person cliques when each individual names `k`
others at random. -/
theorem expected_cliques (hk : k < Fintype.card V) :
    ∫ P, (P.numRelationships 1 (1 + k) : ℝ) ∂randomChoices V k =
      (Fintype.card V).choose (k + 1) / ((Fintype.card V - 1).choose k : ℝ) ^ (k + 1) := by
  sorry

/-- **Section 5.** The expected number of `s + 1` person circular relationships when each individual
names one other at random. -/
theorem expected_circles (hs : 1 ≤ s) (hN : 2 ≤ Fintype.card V) :
    ∫ P, (P.numRelationships s (s + 1) : ℝ) ∂randomChoices V 1 =
      (Fintype.card V).choose (s + 1) * ((s ! : ℝ) / ((Fintype.card V : ℝ) - 1) ^ (s + 1)) := by
  sorry

/-- **Section 5.** When each individual names `k` others at random, the proportion of the population
interviewed in an `s` stage `k` name snowball sample converges in probability to `I_s` as `N → ∞`.
-/
theorem proportion_interviewed (k s : ℕ) (p : I) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun N : ℕ => ((randomChoices (Fin N) k).prod setBer((Set.univ : Set (Fin N)), p)).real
      {x | ε ≤ |((x.1.interviewed x.2 s).ncard : ℝ) / N - limitProportion k p s|}) atTop (𝓝 0) := by
  sorry

end Goodman1961Challenge
