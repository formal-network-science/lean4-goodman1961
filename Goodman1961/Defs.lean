module

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.UniformOn
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Snowball sampling: the definitions

The definitions that the statements of record use, in Mathlib's vocabulary. The block between the
two markers is copied word for word into the Challenge.
-/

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
